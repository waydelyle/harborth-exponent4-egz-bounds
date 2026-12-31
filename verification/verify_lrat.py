#!/usr/bin/env python3
"""
Standalone strict pure-RUP LRAT UNSAT proof verifier.
Verifies a DIMACS CNF + text LRAT proof (.lrat or .lrat.gz) from scratch:
  - Parses all original clauses (1-indexed IDs) and enforces header counts.
  - Replays every LRAT line with strict increasing fresh IDs and live deletions:
      * Deletion lines: `<id> d <cid1> <cid2> ... 0` (rejects deleting unknown IDs)
      * Clause addition lines: `<cid> <lit1> ... <litk> 0 <hint1> ... <hintm> 0`
  - Enforces the pure-RUP profile: rejects negative (RAT) hints, self-references,
    deleted-clause hints, satisfied hints, non-unit hints, trailing hints after
    conflict, and proofs that do not derive the empty clause.
"""

import sys

sys.dont_write_bytecode = True

import gzip
import os
import re
import tempfile
import time
from typing import Any, Dict, Iterable, List, Optional, Sequence, Tuple

_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

from release_guard import (
    decode_strict_utf8_lf,
    dumps_strict_json,
    read_regular_file_bytes,
    require,
    require_strict_bool,
    require_strict_bytes,
    require_strict_int,
    require_strict_str,
    split_lf_lines,
)

_CNF_HEADER_RE = re.compile(r"\Ap +cnf +(0|[1-9][0-9]*) +(0|[1-9][0-9]*)\Z")
_INT_TOK_RE = re.compile(r"\A-?(?:0|[1-9][0-9]*)\Z")
_LRAT_DEL_LINE_RE = re.compile(r"\A[1-9][0-9]* +d(?: +[1-9][0-9]*)* +0\Z")
_LRAT_ADD_LINE_RE = re.compile(r"\A[1-9][0-9]*(?: +-?[1-9][0-9]*)* +0(?: +-?[1-9][0-9]*)* +0\Z")
_LRAT_CTRL_RE = re.compile(r"[\x00-\x1f\x7f-\x9f\ud800-\udfff\u2028\u2029\ufeff]")


def parse_cnf_bytes(raw: bytes, *, source_name: str = "<cnf>") -> Tuple[int, Dict[int, List[int]]]:
    require_strict_bytes(raw, "raw")
    require_strict_str(source_name, "source_name")
    text = decode_strict_utf8_lf(raw, require_trailing_lf=False, source_name=source_name)
    lines = split_lf_lines(text)

    seen_header = False
    nvars = 0
    expected_clauses = 0
    clauses: Dict[int, List[int]] = {}
    cid = 1
    cur: List[int] = []

    for lineno, line in enumerate(lines, 1):
        s = line.strip(" ")
        if not s or s.startswith("c"):
            continue
        if s.startswith("p "):
            if seen_header:
                raise ValueError(f"{source_name}:{lineno}: duplicate DIMACS header")
            if cur:
                raise ValueError(f"{source_name}:{lineno}: clauses before DIMACS header")
            m = _CNF_HEADER_RE.fullmatch(s)
            if m is None:
                raise ValueError(f"{source_name}:{lineno}: malformed DIMACS header")
            nvars = int(m.group(1))
            expected_clauses = int(m.group(2))
            seen_header = True
            continue
        if not seen_header:
            raise ValueError(f"{source_name}:{lineno}: clause appeared before DIMACS header")
        for tok in s.split():
            if _INT_TOK_RE.fullmatch(tok) is None or tok == "-0":
                raise ValueError(f"{source_name}:{lineno}: invalid integer literal token {tok!r}")
            lit = int(tok)
            if lit == 0:
                clauses[cid] = cur
                cid += 1
                cur = []
            else:
                if abs(lit) > nvars:
                    raise ValueError(f"{source_name}:{lineno}: literal {lit} exceeds nvars={nvars}")
                cur.append(lit)

    require(seen_header, f"{source_name}: missing DIMACS header")
    require(len(cur) == 0, f"{source_name}: unterminated clause in CNF")
    if len(clauses) != expected_clauses:
        raise ValueError(
            f"{source_name}: clause count mismatch: {len(clauses)} != {expected_clauses}"
        )
    return nvars, clauses


def parse_cnf(
    raw_path: str,
    *,
    bytes_cache: Optional[Dict[str, bytes]] = None,
) -> Tuple[int, Dict[int, List[int]]]:
    raw = read_regular_file_bytes(raw_path, bytes_cache=bytes_cache)
    return parse_cnf_bytes(raw, source_name=raw_path)


def _validate_clause_db(nvars: int, orig_db: Any) -> Dict[int, List[int]]:
    require_strict_int(nvars, "nvars", lo=0)
    if type(orig_db) is not dict:
        raise ValueError("orig_db must be a dict mapping strict int -> list[int]")
    db: Dict[int, List[int]] = {}
    for cid, cl in orig_db.items():
        require_strict_int(cid, "clause_id", lo=1)
        if type(cl) not in (list, tuple):
            raise ValueError("Clause in orig_db must be a list or tuple of strict ints")
        cl_copy: List[int] = []
        for lit in cl:
            lv = require_strict_int(lit, "literal")
            if lv == 0 or abs(lv) > nvars:
                raise ValueError("Literal out of range for nvars")
            cl_copy.append(lv)
        db[cid] = cl_copy
    return db


def _check_rup_core(
    clause: Sequence[int],
    hints: Sequence[int],
    db: Dict[int, List[int]],
) -> Tuple[bool, str]:
    if not hints:
        return False, "Missing RUP hints"
    val: Dict[int, bool] = {}
    for lit in clause:
        v = abs(lit)
        want = lit < 0
        if v in val and val[v] != want:
            return False, "Tautological clause not expected in strict RUP"
        val[v] = want

    last_idx = len(hints) - 1
    for idx, hid in enumerate(hints):
        if hid <= 0:
            return False, f"Non-positive (RAT/invalid) hint {hid} rejected in pure-RUP mode"
        hcl = db.get(hid)
        if hcl is None:
            return False, f"Hint {hid} not in live clause database"
        unit_lit = 0
        unassigned = 0
        for lit in hcl:
            v = lit if lit > 0 else -lit
            assigned = val.get(v)
            if assigned is not None:
                if assigned if lit > 0 else (not assigned):
                    return False, f"Hint {hid} already satisfied under partial assignment"
            else:
                unit_lit = lit
                unassigned += 1
                if unassigned > 1:
                    return False, f"Hint {hid} has >= 2 unassigned literals (not unit)"
        if unassigned == 0:
            if idx != last_idx:
                return False, f"Trailing hints after conflict at hint index {idx}"
            return True, ""
        val[unit_lit if unit_lit > 0 else -unit_lit] = unit_lit > 0

    return False, "Hints ended without deriving a conflict"


def check_rup_strict(
    clause: Sequence[int],
    hints: Sequence[int],
    db: Dict[int, List[int]],
) -> Tuple[bool, str]:
    """
    Strictly verify that `clause` is RUP using ONLY the positive live clause IDs
    in `hints`, with every intermediate hint strictly unit and the final hint
    deriving conflict (no trailing hints permitted). Always validates all inputs.
    """
    if type(clause) not in (list, tuple):
        raise ValueError("clause must be a list or tuple of strict ints")
    for lit in clause:
        lv = require_strict_int(lit, "clause literal")
        if lv == 0:
            raise ValueError("Zero literal forbidden inside clause")
    if type(hints) not in (list, tuple):
        raise ValueError("hints must be a list or tuple of strict ints")
    for hid in hints:
        require_strict_int(hid, "hint id")
    if type(db) is not dict:
        raise ValueError("db must be a dict")
    for cid, cl in db.items():
        require_strict_int(cid, "db clause id", lo=1)
        if type(cl) not in (list, tuple):
            raise ValueError("db clause must be a list or tuple")
        for lit in cl:
            lv = require_strict_int(lit, "db literal")
            if lv == 0:
                raise ValueError("Zero literal forbidden in db clause")
    return _check_rup_core(clause, hints, db)


def _clean_lrat_line(line: Any, lineno: int) -> str:
    require_strict_int(lineno, "lineno", lo=1)
    if type(line) is not str:
        raise ValueError(f"Line {lineno}: LRAT line must be a strict str")
    if "\r" in line:
        raise ValueError(f"Line {lineno}: CR character rejected in LRAT")
    if line.endswith("\n"):
        line = line[:-1]
    if _LRAT_CTRL_RE.search(line) is not None:
        raise ValueError(f"Line {lineno}: forbidden control/newline character in LRAT")
    return line.strip(" ")


def verify_lrat_lines(
    nvars: int,
    orig_db: Dict[int, List[int]],
    lines: Iterable[str],
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    db = _validate_clause_db(nvars, orig_db)
    orig_clauses = len(db)
    last_id = max(db.keys(), default=0)
    added = 0
    deleted = 0
    total_hints = 0
    rat_steps = 0
    derived_empty = False

    for lineno, raw_line in enumerate(lines, 1):
        try:
            s = _clean_lrat_line(raw_line, lineno)
        except ValueError as exc:
            return {
                "valid": False,
                "reason": str(exc),
                "elapsed_sec": time.perf_counter() - t0,
            }
        if not s or s.startswith("c"):
            continue
        if " d " in s or s.endswith(" d"):
            if _LRAT_DEL_LINE_RE.fullmatch(s) is None:
                return {
                    "valid": False,
                    "reason": f"Line {lineno}: malformed deletion line",
                    "elapsed_sec": time.perf_counter() - t0,
                }
            toks = s.split()
            for tok in toks[2:-1]:
                cid = int(tok)
                if cid not in db:
                    return {
                        "valid": False,
                        "reason": f"Line {lineno}: attempt to delete non-live clause ID {cid}",
                        "elapsed_sec": time.perf_counter() - t0,
                    }
                del db[cid]
                deleted += 1
            continue

        if _LRAT_ADD_LINE_RE.fullmatch(s) is None:
            return {
                "valid": False,
                "reason": f"Line {lineno}: malformed LRAT addition line",
                "elapsed_sec": time.perf_counter() - t0,
            }

        toks = s.split()
        cid = int(toks[0])
        if cid <= last_id:
            return {
                "valid": False,
                "reason": f"Line {lineno}: clause ID {cid} is not strictly increasing (last={last_id})",
                "elapsed_sec": time.perf_counter() - t0,
            }
        nums = [int(x) for x in toks[1:]]
        z1 = nums.index(0)
        cl = nums[:z1]
        hints = nums[z1 + 1 : -1]

        for lit in cl:
            if abs(lit) > nvars:
                return {
                    "valid": False,
                    "reason": f"Line {lineno} (cid={cid}): literal {lit} exceeds nvars={nvars}",
                    "elapsed_sec": time.perf_counter() - t0,
                }

        if any(h < 0 for h in hints):
            rat_steps += 1
            return {
                "valid": False,
                "reason": f"Line {lineno} (cid={cid}): negative (RAT) hint rejected by pure-RUP profile",
                "rat_steps": rat_steps,
                "elapsed_sec": time.perf_counter() - t0,
            }
        if cid in hints:
            return {
                "valid": False,
                "reason": f"Line {lineno} (cid={cid}): self-referential hint rejected",
                "elapsed_sec": time.perf_counter() - t0,
            }

        ok, msg = _check_rup_core(cl, hints, db)
        if not ok:
            return {
                "valid": False,
                "reason": f"Line {lineno} (cid={cid}): {msg}",
                "elapsed_sec": time.perf_counter() - t0,
            }

        db[cid] = cl
        last_id = cid
        added += 1
        total_hints += len(hints)
        if len(cl) == 0:
            derived_empty = True
            break

    if not derived_empty:
        return {
            "valid": False,
            "reason": "LRAT proof ended without deriving the empty clause",
            "elapsed_sec": time.perf_counter() - t0,
        }
    return {
        "valid": True,
        "nvars": nvars,
        "orig_clauses": orig_clauses,
        "added_clauses": added,
        "deleted_clauses": deleted,
        "total_hints": total_hints,
        "rat_steps": rat_steps,
        "final_id": last_id,
        "elapsed_sec": time.perf_counter() - t0,
    }


def verify_lrat_bytes(
    nvars: int,
    orig_db: Dict[int, List[int]],
    raw_lrat: bytes,
    *,
    is_gzip: bool = False,
    source_name: str = "<lrat>",
) -> Dict[str, Any]:
    require_strict_bytes(raw_lrat, "raw_lrat")
    require_strict_bool(is_gzip, "is_gzip")
    require_strict_str(source_name, "source_name")
    if is_gzip:
        try:
            decomp = gzip.decompress(raw_lrat)
        except Exception as exc:
            raise ValueError(f"{source_name}: invalid gzip LRAT stream: {exc}") from exc
    else:
        decomp = raw_lrat
    text = decode_strict_utf8_lf(decomp, require_trailing_lf=False, source_name=source_name)
    lines = split_lf_lines(text)
    return verify_lrat_lines(nvars, orig_db, lines)


def verify_lrat(
    cnf_path: str,
    lrat_path: str,
    *,
    bytes_cache: Optional[Dict[str, bytes]] = None,
) -> Dict[str, Any]:
    nvars, db = parse_cnf(cnf_path, bytes_cache=bytes_cache)
    raw_lrat = read_regular_file_bytes(lrat_path, bytes_cache=bytes_cache)
    return verify_lrat_bytes(
        nvars,
        db,
        raw_lrat,
        is_gzip=lrat_path.endswith(".gz"),
        source_name=lrat_path,
    )


def run_selftest() -> Dict[str, Any]:
    """Run always-on self-tests for verify_lrat."""
    cnf_bytes = b"p cnf 1 2\n1 0\n-1 0\n"
    nvars, db = parse_cnf_bytes(cnf_bytes, source_name="selftest.cnf")
    require(nvars == 1 and len(db) == 2, "CNF parse selftest failed")

    ok = verify_lrat_lines(nvars, db, ["3 0 1 2 0"])
    require(ok["valid"] is True and ok["added_clauses"] == 1 and ok["rat_steps"] == 0, "Valid LRAT selftest failed")

    # Negative LRAT cases
    for bad_lines in (
        ["3 0 -1 2 0"],
        ["3 0 3 1 0"],
        ["3 0 1 0"],
        ["3 d 99 0", "4 0 1 2 0"],
        ["2 0 1 2 0"],
        ["3 0 1 2 0\r"],
    ):
        res = verify_lrat_lines(nvars, db, bad_lines)
        require(res["valid"] is False, f"Bad LRAT lines were not rejected: {bad_lines!r}")

    # Strict type checks (reject bool/float)
    bad_calls = [
        lambda: check_rup_strict([True], [1], db),
        lambda: check_rup_strict([1], [1.0], db),
        lambda: verify_lrat_lines(True, db, ["3 0 1 2 0"]),
        lambda: verify_lrat_lines(1.0, db, ["3 0 1 2 0"]),
        lambda: verify_lrat_bytes(1, db, b"3 0 1 2 0\n", is_gzip=1),
    ]
    for idx, fn in enumerate(bad_calls):
        try:
            fn()
        except ValueError:
            pass
        else:
            raise ValueError(f"LRAT selftest bad_calls[{idx}] did not raise ValueError")

    # Raw path trailing slash check
    with tempfile.TemporaryDirectory() as td:
        cp = os.path.join(td, "t.cnf")
        lp = os.path.join(td, "t.lrat.gz")
        with open(cp, "wb") as f:
            f.write(cnf_bytes)
        with open(lp, "wb") as f:
            f.write(gzip.compress(b"3 0 1 2 0\n"))
        res_f = verify_lrat(cp, lp)
        require(res_f["valid"] is True, "Temp gzip LRAT file failed")
        for bad_c, bad_l in ((cp + "/", lp), (cp, lp + "/.")):
            try:
                verify_lrat(bad_c, bad_l)
            except ValueError:
                pass
            else:
                raise ValueError("Bad raw path was not rejected in verify_lrat")

    return {"selftest": "PASS", "checks": 15}


def main(argv: Optional[List[str]] = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if len(args) == 1 and args[0] == "--selftest":
        res = run_selftest()
        print(dumps_strict_json(res, indent=2))
        return 0
    if len(args) != 2 or args[0].startswith("-") or args[1].startswith("-"):
        print("Usage: verify_lrat.py [--selftest | <formula.cnf> <proof.lrat[.gz]>]", file=sys.stderr)
        return 2
    res = verify_lrat(args[0], args[1])
    print(dumps_strict_json(res, indent=2))
    return 0 if res["valid"] else 1


if __name__ == "__main__":
    sys.exit(main())
