#!/usr/bin/env python3
"""
Reproducible generator for:
  1. All 12 exponent-4 Harborth extremal witnesses in witnesses/.
  2. The Lift Lemma witness for A_6(C_6^4 + C_3) >= 116 in witnesses/.
  3. All 10 symmetry-broken DIMACS CNF formulas and compressed pure-RUP LRAT
     UNSAT proofs in certificates/ (requires `cadical` in PATH).

Protects immutable in-repository artifacts: use `--output-dir DIR` outside the
repository to regenerate files safely without overwriting pinned release files.
"""

import sys

sys.dont_write_bytecode = True

import gzip
import os
import re
import subprocess
import tempfile
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

from release_guard import (
    assert_no_git_component,
    decode_strict_utf8_lf,
    dumps_strict_json,
    is_path_inside_repo,
    open_bound_dir_fd,
    require,
    require_strict_int,
    require_strict_str,
    resolve_existing_dir_path,
    resolve_output_target_path,
    split_lf_lines,
)

REPO_ROOT = os.path.dirname(_THIS_DIR)
_INT_TOK_RE = re.compile(r"\A-?(?:0|[1-9][0-9]*)\Z")


def _validate_dims(dims: Any) -> Tuple[int, ...]:
    if type(dims) not in (tuple, list) or len(dims) < 1:
        raise ValueError("dims must be a non-empty tuple or list of strict ints >= 2")
    return tuple(require_strict_int(d, f"dims[{i}]", lo=2) for i, d in enumerate(dims))


def _validate_vec(vec: Any, dims: Tuple[int, ...]) -> Tuple[int, ...]:
    dims_t = _validate_dims(dims)
    if type(vec) not in (tuple, list) or len(vec) != len(dims_t):
        raise ValueError("vec must match group rank")
    return tuple(
        require_strict_int(c, f"vec[{i}]", lo=0, hi=dims_t[i] - 1) for i, c in enumerate(vec)
    )


def group_ops(dims: Sequence[int]) -> Tuple[int, Callable, Callable, Callable, Callable]:
    dims_t = _validate_dims(dims)
    r = len(dims_t)
    G = 1
    strides: List[int] = []
    for d in dims_t:
        strides.append(G)
        G *= d

    def enc(v: Sequence[int]) -> int:
        vt = _validate_vec(v, dims_t)
        return sum(vt[i] * strides[i] for i in range(r))

    def dec(idx: int) -> Tuple[int, ...]:
        val = require_strict_int(idx, "idx", lo=0, hi=G - 1)
        out: List[int] = []
        for i in range(r):
            out.append(val % dims_t[i])
            val //= dims_t[i]
        return tuple(out)

    def add(a: int, b: int) -> int:
        va, vb = dec(a), dec(b)
        return enc(tuple((va[i] + vb[i]) % dims_t[i] for i in range(r)))

    def neg(a: int) -> int:
        va = dec(a)
        return enc(tuple((-va[i]) % dims_t[i] for i in range(r)))

    return G, enc, dec, add, neg


def _write_atomic_bytes(raw_target_path: str, payload: bytes) -> None:
    parent_dir, basename = resolve_output_target_path(raw_target_path)
    assert_no_git_component(raw_target_path, os.path.join(parent_dir, basename))
    dir_fd, bound_id = open_bound_dir_fd(parent_dir)
    tmp_name = f".tmp.{os.getpid()}.{time.time_ns()}.{basename}"
    try:
        fd = os.open(
            tmp_name,
            os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0),
            0o644,
            dir_fd=dir_fd,
        )
        try:
            view = memoryview(payload)
            written = 0
            while written < len(payload):
                n = os.write(fd, view[written:])
                require(n > 0, "Short write while staging output file")
                written += n
            os.fsync(fd)
        finally:
            os.close(fd)
        st_now = os.fstat(dir_fd)
        require((st_now.st_dev, st_now.st_ino) == bound_id, "Output directory identity changed")
        os.replace(tmp_name, basename, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
    except Exception:
        try:
            os.unlink(tmp_name, dir_fd=dir_fd)
        except OSError:
            pass
        raise
    finally:
        os.close(dir_fd)


def build_harborth_cnf(
    dims: Sequence[int],
    K: int,
    true_vecs: Sequence[Sequence[int]],
    false_vecs: Sequence[Sequence[int]],
    cnf_path: str,
) -> Dict[str, Any]:
    dims_t = _validate_dims(dims)
    require_strict_int(K, "K", lo=1)
    require_strict_str(cnf_path, "cnf_path", non_empty=True)
    if type(true_vecs) not in (list, tuple):
        raise ValueError("true_vecs must be a list or tuple")
    if type(false_vecs) not in (list, tuple):
        raise ValueError("false_vecs must be a list or tuple")

    G, enc, _, add, neg = group_ops(dims_t)
    true_norm = [_validate_vec(v, dims_t) for v in true_vecs]
    false_norm = [_validate_vec(v, dims_t) for v in false_vecs]
    true_ids = [enc(v) for v in true_norm]
    false_set = set(enc(v) for v in false_norm)
    active = [a for a in range(G) if a not in false_set]
    require(K <= len(active), "K exceeds number of active elements")

    clauses: List[List[int]] = []
    for x in true_ids:
        clauses.append([x + 1])
    for x in sorted(false_set):
        clauses.append([-(x + 1)])

    neg_t = [neg(a) for a in range(G)]
    quad_cnt = 0
    for i, a in enumerate(active):
        for j in range(i + 1, len(active)):
            b = active[j]
            sab = add(a, b)
            for k in range(j + 1, len(active)):
                c = active[k]
                d = neg_t[add(sab, c)]
                if d > c and d not in false_set:
                    clauses.append([-(a + 1), -(b + 1), -(c + 1), -(d + 1)])
                    quad_cnt += 1

    nxt = G + 1

    def new_var() -> int:
        nonlocal nxt
        v = nxt
        nxt += 1
        return v

    def totalizer_ge(lits: List[int], cap: int) -> List[int]:
        if len(lits) == 1:
            return lits
        mid = len(lits) // 2
        L = totalizer_ge(lits[:mid], cap)
        R = totalizer_ge(lits[mid:], cap)
        m = min(cap, len(L) + len(R))
        O = [new_var() for _ in range(m)]
        for a in range(len(L) + 1):
            for b in range(len(R) + 1):
                if a + b >= m:
                    continue
                cl = [-O[a + b]]
                if a < len(L):
                    cl.append(L[a])
                if b < len(R):
                    cl.append(R[b])
                clauses.append(cl)
        return O

    O = totalizer_ge([a + 1 for a in active], K)
    clauses.append([O[K - 1]])

    out_lines = [f"p cnf {nxt - 1} {len(clauses)}\n"]
    for cl in clauses:
        out_lines.append(" ".join(map(str, cl)) + " 0\n")
    _write_atomic_bytes(cnf_path, "".join(out_lines).encode("utf-8"))

    return {
        "dims": list(dims_t),
        "K": K,
        "G": G,
        "active": len(active),
        "quad_clauses": quad_cnt,
        "total_vars": nxt - 1,
        "total_clauses": len(clauses),
        "true_vecs": [list(v) for v in true_norm],
        "false_count": len(false_set),
    }


def run_cadical_sat(
    dims: Sequence[int],
    K: int,
    out_witness_json: str,
    true_vecs: Optional[Sequence[Sequence[int]]] = None,
) -> Tuple[float, int]:
    dims_t = _validate_dims(dims)
    require_strict_int(K, "K", lo=1)
    require_strict_str(out_witness_json, "out_witness_json", non_empty=True)
    if true_vecs is None:
        true_vecs_use: Sequence[Sequence[int]] = [(0,) * len(dims_t)]
    else:
        true_vecs_use = true_vecs
    with tempfile.TemporaryDirectory() as td:
        cnf = os.path.join(td, "sat_query.cnf")
        build_harborth_cnf(dims_t, K, true_vecs_use, [], cnf)
        t0 = time.perf_counter()
        p = subprocess.run(["cadical", "-q", cnf], capture_output=True)
        dt = time.perf_counter() - t0
    require(p.returncode == 10, f"Expected SAT (rc=10), got rc={p.returncode}")
    stdout_text = decode_strict_utf8_lf(p.stdout, require_trailing_lf=False, source_name="cadical.stdout")
    G, _, dec, _, _ = group_ops(dims_t)
    vals: List[int] = []
    for line in split_lf_lines(stdout_text):
        if line.startswith("v "):
            for tok in line.split()[1:]:
                require(_INT_TOK_RE.fullmatch(tok) is not None, "Invalid integer in cadical assignment")
                vals.append(int(tok))
    vecs = [list(dec(x - 1)) for x in vals if 1 <= x <= G][:K]
    require(len(vecs) == K, "CaDiCaL assignment did not yield K group elements")
    obj = {
        "dims": list(dims_t),
        "mode": "g",
        "size": len(vecs),
        "terms": [{"vec": v, "mult": 1} for v in vecs],
    }
    _write_atomic_bytes(out_witness_json, dumps_strict_json(obj, indent=2).encode("utf-8"))
    return dt, len(vecs)


def run_cadical_unsat_lrat(
    dims: Sequence[int],
    K: int,
    true_vecs: Sequence[Sequence[int]],
    false_vecs: Sequence[Sequence[int]],
    cnf_path: str,
    lrat_gz_path: str,
) -> Dict[str, Any]:
    meta = build_harborth_cnf(dims, K, true_vecs, false_vecs, cnf_path)
    with tempfile.TemporaryDirectory() as td:
        raw_lrat = os.path.join(td, "proof.lrat")
        t0 = time.perf_counter()
        p = subprocess.run(
            ["cadical", "--lrat=true", "--binary=false", "-q", cnf_path, raw_lrat],
            capture_output=True,
        )
        dt = time.perf_counter() - t0
        require(p.returncode == 20, f"Expected UNSAT (rc=20), got rc={p.returncode}")
        with open(raw_lrat, "rb") as fin:
            lrat_data = fin.read()
        raw_bytes = len(lrat_data)
        gz_bytes = gzip.compress(lrat_data, compresslevel=9)
        _write_atomic_bytes(lrat_gz_path, gz_bytes)
    meta["solve_sec"] = round(dt, 4)
    meta["lrat_bytes"] = raw_bytes
    return meta


def crt_2_3(a2: int, a3: int) -> int:
    require_strict_int(a2, "a2")
    require_strict_int(a3, "a3")
    for q in range(6):
        if q % 2 == a2 % 2 and q % 3 == a3 % 3:
            return q
    raise ValueError("CRT failure")


def run_selftest() -> Dict[str, Any]:
    """Run always-on self-tests without modifying repository files."""
    G, enc, dec, add, neg = group_ops((2, 2, 4))
    require(G == 16, "Group size mismatch")
    for idx in range(G):
        require(enc(dec(idx)) == idx, "enc/dec roundtrip mismatch")
        require(add(idx, neg(idx)) == 0, "neg inverse mismatch")
    require(crt_2_3(1, 2) == 5, "CRT selftest mismatch")

    # Strict type rejections
    for fn in (
        lambda: group_ops((True, 4)),
        lambda: group_ops((2.0, 4)),
        lambda: enc((True, 0, 0)),
        lambda: dec(True),
        lambda: dec(1.0),
        lambda: crt_2_3(True, 1),
    ):
        try:
            fn()
        except ValueError:
            pass
        else:
            raise ValueError("Strict type check failed in generate_harborth_exp4 selftest")

    with tempfile.TemporaryDirectory() as td:
        cnf_p = os.path.join(td, "test.cnf")
        meta = build_harborth_cnf((2, 2, 4), 7, [(0, 0, 0)], [], cnf_p)
        require(meta["total_vars"] == 69 and meta["total_clauses"] == 254, "CNF selftest mismatch")

    return {"selftest": "PASS", "checks": 10}


def generate_all(output_root: str) -> None:
    resolved_out = resolve_existing_dir_path(output_root)
    assert_no_git_component(output_root, resolved_out)
    if is_path_inside_repo(resolved_out, REPO_ROOT):
        raise ValueError(
            "Refusing to overwrite immutable witnesses/certificates inside repository; "
            "pass --output-dir pointing to an external directory"
        )

    wdir = os.path.join(resolved_out, "witnesses")
    cdir = os.path.join(resolved_out, "certificates")
    os.makedirs(wdir, exist_ok=True)
    os.makedirs(cdir, exist_ok=True)

    # 1a. Theorem 1 product witnesses for C_4^b (b = 2..5)
    for b in (2, 3, 4, 5):
        dims = (4,) * b
        vecs = [[x0] + [(mask >> j) & 1 for j in range(b - 1)] for x0 in range(4) for mask in range(1 << (b - 1))]
        obj = {"dims": list(dims), "mode": "g", "size": len(vecs), "terms": [{"vec": v, "mult": 1} for v in vecs]}
        _write_atomic_bytes(
            os.path.join(wdir, f"harborth_C4_{b}_size{len(vecs)}.json"),
            dumps_strict_json(obj, indent=2).encode("utf-8"),
        )

    # 1b. Theorem 2 product witnesses for C_2 + C_4^b (b = 1..4)
    s1 = [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)]
    for b in (1, 2, 3, 4):
        dims = (2,) + (4,) * b
        vecs = [
            [s0, s1_v] + [(mask >> j) & 1 for j in range(b - 1)]
            for s0, s1_v in s1
            for mask in range(1 << (b - 1))
        ]
        obj = {"dims": list(dims), "mode": "g", "size": len(vecs), "terms": [{"vec": v, "mult": 1} for v in vecs]}
        _write_atomic_bytes(
            os.path.join(wdir, f"harborth_C2_C4_{b}_size{len(vecs)}.json"),
            dumps_strict_json(obj, indent=2).encode("utf-8"),
        )

    # 1c. SAT witnesses for C_2^a + C_4^b cases
    for name, dims, sz in [
        ("C2_2_C4", (2, 2, 4), 6),
        ("C2_3_C4", (2, 2, 2, 4), 8),
        ("C2_4_C4", (2, 2, 2, 2, 4), 12),
        ("C2_2_C4_2", (2, 2, 4, 4), 12),
    ]:
        run_cadical_sat(dims, sz, os.path.join(wdir, f"harborth_{name}_size{sz}.json"))

    # 2. Lift Lemma witness for A_6(C_6^4 + C_3) >= 116
    wz_rows = [
        ((0, 0, 0), lambda t: -t, [(0, 5), (1, 5)]),
        ((1, 0, 0), lambda t: -1, [(2, 5), (4, 2)]),
        ((0, 1, 0), lambda t: -1, [(0, 5), (1, 5)]),
        ((0, 0, 1), lambda t: -1, [(1, 5), (3, 2)]),
        ((1, 0, 1), lambda t: 1 - t, [(0, 5), (1, 5)]),
        ((0, 1, 1), lambda t: -1, [(0, 5), (1, 5)]),
        ((1, 1, 2), lambda t: 0, [(0, 5), (1, 5)]),
        ((1, 2, 2), lambda t: 0, [(0, 5), (1, 5)]),
        ((2, 1, 2), lambda t: 0, [(0, 5), (1, 5)]),
    ]
    lift_terms = []
    for (x, y, z), bf, tl in wz_rows:
        for t, mult in tl:
            v = [y % 6, (x - z) % 6, crt_2_3(bf(t), x) % 6, t % 6]
            lift_terms.append({"vec": v + [0], "mult": mult})
            if mult == 5:
                lift_terms.append({"vec": v + [1], "mult": 2})
    lift_obj = {
        "dims": [6, 6, 6, 6, 3],
        "mode": "s",
        "target_len": 6,
        "length": sum(t["mult"] for t in lift_terms),
        "terms": lift_terms,
    }
    _write_atomic_bytes(
        os.path.join(wdir, "egz_C6_4_C3_len116.json"),
        dumps_strict_json(lift_obj, indent=2).encode("utf-8"),
    )

    # 3. 10 symmetry-broken CNF + compressed LRAT proofs
    _, _, dec_c43, _, _ = group_ops((4, 4, 4))
    odd_x2 = [dec_c43(x) for x in range(64) if dec_c43(x)[2] in (1, 3)]

    _, _, dec_2244, _, _ = group_ops((2, 2, 4, 4))
    even_even = [
        dec_2244(x)
        for x in range(64)
        if (dec_2244(x)[0] or dec_2244(x)[1]) and (dec_2244(x)[2] % 2 == 0 and dec_2244(x)[3] % 2 == 0)
    ]
    one_odd = [
        dec_2244(x)
        for x in range(64)
        if (dec_2244(x)[0] or dec_2244(x)[1]) and ((dec_2244(x)[2] % 2) + (dec_2244(x)[3] % 2) == 1)
    ]

    _, _, dec_244, _, _ = group_ops((2, 2, 2, 2, 4))
    even_x4 = [dec_244(x) for x in range(64) if any(dec_244(x)[:4]) and dec_244(x)[4] % 2 == 0]

    specs = [
        ("C2_2_C4_K7", (2, 2, 4), 7, [(0, 0, 0)], [], "g_C2_2_C4_K7"),
        ("C2_3_C4_K9", (2, 2, 2, 4), 9, [(0, 0, 0, 0), (0, 0, 0, 1)], [], "g_C2_3_C4_K9"),
        ("C2_C4_2_K11", (2, 4, 4), 11, [(0, 0, 0)], [], "g_C2_C4_2_K11"),
        ("C4_3_K17_B1", (4, 4, 4), 17, [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)], [], "g_C4_3_K17_B1"),
        ("C4_3_K17_B2", (4, 4, 4), 17, [(0, 0, 0), (1, 0, 0), (0, 1, 0)], odd_x2, "g_C4_3_K17_B2"),
        ("C2_2_C4_2_K13_B1", (2, 2, 4, 4), 13, [(0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0)], [], "g_C2_2_C4_2_K13_B1"),
        ("C2_2_C4_2_K13_B2", (2, 2, 4, 4), 13, [(0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 0)], even_even, "g_C2_2_C4_2_K13_B2"),
        ("C2_2_C4_2_K13_B3", (2, 2, 4, 4), 13, [(0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 1)], even_even + one_odd, "g_C2_2_C4_2_K13_B3"),
        ("C2_4_C4_K13_B1", (2, 2, 2, 2, 4), 13, [(0, 0, 0, 0, 0), (0, 0, 0, 0, 1), (1, 0, 0, 0, 0)], [], "g_C2_4_C4_K13_B1"),
        ("C2_4_C4_K13_B2", (2, 2, 2, 2, 4), 13, [(0, 0, 0, 0, 0), (0, 0, 0, 0, 1), (1, 0, 0, 0, 1)], even_x4, "g_C2_4_C4_K13_B2"),
    ]
    manifest: Dict[str, Any] = {}
    for key, dims, K, tv, fv, base in specs:
        manifest[key] = run_cadical_unsat_lrat(
            dims,
            K,
            tv,
            fv,
            os.path.join(cdir, f"{base}.cnf"),
            os.path.join(cdir, f"{base}.lrat.gz"),
        )
    _write_atomic_bytes(
        os.path.join(cdir, "manifest.json"),
        dumps_strict_json(manifest, indent=2).encode("utf-8"),
    )
    print(f"Regenerated all 13 witnesses and 10 compressed LRAT certificates in {resolved_out}.")


def main(argv: Optional[List[str]] = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if len(args) == 1 and args[0] == "--selftest":
        res = run_selftest()
        print(dumps_strict_json(res, indent=2))
        return 0
    if len(args) == 2 and args[0] == "--output-dir":
        generate_all(args[1])
        return 0
    if len(args) == 0:
        raise ValueError(
            "Refusing to overwrite immutable witnesses/certificates inside repository; "
            "pass --output-dir <external_dir> or --selftest"
        )
    print("Usage: generate_harborth_exp4.py [--selftest | --output-dir <external_dir>]", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
