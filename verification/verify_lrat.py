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

import gzip
import json
import sys
import time
from typing import Dict, Iterable, List, Tuple


def parse_cnf(path: str) -> Tuple[int, Dict[int, List[int]]]:
    nvars = 0
    expected_clauses = 0
    clauses: Dict[int, List[int]] = {}
    cid = 1
    cur: List[int] = []
    with open(path, "r") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            if s.startswith("p "):
                parts = s.split()
                assert parts[1] == "cnf"
                nvars = int(parts[2])
                expected_clauses = int(parts[3])
                continue
            for tok in s.split():
                lit = int(tok)
                if lit == 0:
                    clauses[cid] = cur
                    cid += 1
                    cur = []
                else:
                    cur.append(lit)
    assert not cur, "Unterminated clause in CNF"
    assert len(clauses) == expected_clauses, f"Clause count mismatch: {len(clauses)} != {expected_clauses}"
    return nvars, clauses


def check_rup_strict(clause: List[int], hints: List[int], db: Dict[int, List[int]]) -> Tuple[bool, str]:
    """
    Strictly verify that `clause` is RUP using ONLY the positive live clause IDs
    in `hints`, with every intermediate hint strictly unit and the final hint
    deriving conflict (no trailing hints permitted).
    """
    if not hints:
        return False, "Missing RUP hints"
    val: Dict[int, bool] = {}
    for lit in clause:
        v = abs(lit)
        want = lit < 0
        if v in val and val[v] != want:
            return False, "Tautological clause not expected in strict RUP"
        val[v] = want

    for idx, hid in enumerate(hints):
        if hid <= 0:
            return False, f"Non-positive (RAT/invalid) hint {hid} rejected in pure-RUP mode"
        if hid not in db:
            return False, f"Hint {hid} not in live clause database"
        hcl = db[hid]
        unit_lit = 0
        unassigned = 0
        for lit in hcl:
            v = abs(lit)
            if v in val:
                is_true = val[v] if lit > 0 else (not val[v])
                if is_true:
                    return False, f"Hint {hid} already satisfied under partial assignment"
            else:
                unit_lit = lit
                unassigned += 1
                if unassigned > 1:
                    return False, f"Hint {hid} has >= 2 unassigned literals (not unit)"
        if unassigned == 0:
            if idx != len(hints) - 1:
                return False, f"Trailing hints after conflict at hint index {idx}"
            return True, ""
        val[abs(unit_lit)] = unit_lit > 0

    return False, "Hints ended without deriving a conflict"


def verify_lrat_lines(
    nvars: int,
    orig_db: Dict[int, List[int]],
    lines: Iterable[str],
) -> Dict:
    t0 = time.perf_counter()
    db: Dict[int, List[int]] = {cid: list(cl) for cid, cl in orig_db.items()}
    orig_clauses = len(db)
    last_id = orig_clauses
    added = 0
    deleted = 0
    total_hints = 0
    rat_steps = 0
    derived_empty = False

    for lineno, line in enumerate(lines, 1):
        s = line.strip()
        if not s or s.startswith("c"):
            continue
        toks = s.split()
        if len(toks) >= 2 and toks[1] == "d":
            if toks[-1] != "0":
                return {
                    "valid": False,
                    "reason": f"Line {lineno}: unterminated deletion line",
                    "elapsed_sec": time.perf_counter() - t0,
                }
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

        cid = int(toks[0])
        if cid <= last_id:
            return {
                "valid": False,
                "reason": f"Line {lineno}: clause ID {cid} is not strictly increasing (last={last_id})",
                "elapsed_sec": time.perf_counter() - t0,
            }
        nums = [int(x) for x in toks[1:]]
        try:
            z1 = nums.index(0)
            rest = nums[z1 + 1 :]
            z2 = rest.index(0)
        except ValueError:
            return {
                "valid": False,
                "reason": f"Line {lineno}: malformed LRAT addition line",
                "elapsed_sec": time.perf_counter() - t0,
            }
        if z2 != len(rest) - 1:
            return {
                "valid": False,
                "reason": f"Line {lineno}: trailing tokens after hint terminator",
                "elapsed_sec": time.perf_counter() - t0,
            }

        cl = nums[:z1]
        hints = rest[:z2]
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

        ok, msg = check_rup_strict(cl, hints, db)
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


def verify_lrat(cnf_path: str, lrat_path: str) -> Dict:
    nvars, db = parse_cnf(cnf_path)
    opener = gzip.open if lrat_path.endswith(".gz") else open
    with opener(lrat_path, "rt") as f:
        return verify_lrat_lines(nvars, db, f)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        print("Usage: verify_lrat.py <formula.cnf> <proof.lrat[.gz]>", file=sys.stderr)
        sys.exit(2)
    res = verify_lrat(sys.argv[1], sys.argv[2])
    print(json.dumps(res, indent=2))
    sys.exit(0 if res["valid"] else 1)
