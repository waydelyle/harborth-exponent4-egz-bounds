#!/usr/bin/env python3
"""
Reproducible generator for:
  1. All 12 exponent-4 Harborth extremal witnesses in witnesses/.
  2. The Lift Lemma witness for A_6(C_6^4 + C_3) >= 116 in witnesses/.
  3. All 10 symmetry-broken DIMACS CNF formulas and compressed pure-RUP LRAT
     UNSAT proofs in certificates/ (requires `cadical` in PATH).
"""

import gzip
import json
import os
import subprocess
import tempfile
import time
from typing import Dict, List, Tuple

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def group_ops(dims: Tuple[int, ...]):
    r = len(dims)
    G = 1
    strides = []
    for d in dims:
        strides.append(G)
        G *= d

    def enc(v):
        return sum((v[i] % dims[i]) * strides[i] for i in range(r))

    def dec(idx):
        out = []
        for i in range(r):
            out.append(idx % dims[i])
            idx //= dims[i]
        return tuple(out)

    def add(a, b):
        va, vb = dec(a), dec(b)
        return enc(tuple((va[i] + vb[i]) % dims[i] for i in range(r)))

    def neg(a):
        va = dec(a)
        return enc(tuple((-va[i]) % dims[i] for i in range(r)))

    return G, enc, dec, add, neg


def build_harborth_cnf(
    dims: Tuple[int, ...],
    K: int,
    true_vecs: List[Tuple[int, ...]],
    false_vecs: List[Tuple[int, ...]],
    cnf_path: str,
) -> Dict:
    G, enc, _, add, neg = group_ops(dims)
    true_ids = [enc(v) for v in true_vecs]
    false_set = set(enc(v) for v in false_vecs)
    active = [a for a in range(G) if a not in false_set]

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

    def new_var():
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

    with open(cnf_path, "w") as f:
        f.write(f"p cnf {nxt - 1} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")

    return {
        "dims": list(dims),
        "K": K,
        "G": G,
        "active": len(active),
        "quad_clauses": quad_cnt,
        "total_vars": nxt - 1,
        "total_clauses": len(clauses),
        "true_vecs": [list(v) for v in true_vecs],
        "false_count": len(false_set),
    }


def run_cadical_sat(dims: Tuple[int, ...], K: int, out_witness_json: str, true_vecs=None):
    if true_vecs is None:
        true_vecs = [(0,) * len(dims)]
    with tempfile.TemporaryDirectory() as td:
        cnf = os.path.join(td, "sat_query.cnf")
        build_harborth_cnf(dims, K, true_vecs, [], cnf)
        t0 = time.perf_counter()
        p = subprocess.run(["cadical", "-q", cnf], capture_output=True, text=True)
        dt = time.perf_counter() - t0
    assert p.returncode == 10, f"Expected SAT for {dims} K={K}, got rc={p.returncode}"
    G, _, dec, _, _ = group_ops(dims)
    vals = []
    for line in p.stdout.splitlines():
        if line.startswith("v "):
            vals.extend(int(x) for x in line.split()[1:])
    vecs = [list(dec(x - 1)) for x in vals if 1 <= x <= G][:K]
    obj = {
        "dims": list(dims),
        "mode": "g",
        "size": len(vecs),
        "terms": [{"vec": v, "mult": 1} for v in vecs],
    }
    with open(out_witness_json, "w") as f:
        json.dump(obj, f, indent=2)
    return dt, len(vecs)


def run_cadical_unsat_lrat(
    dims: Tuple[int, ...],
    K: int,
    true_vecs: List[Tuple[int, ...]],
    false_vecs: List[Tuple[int, ...]],
    cnf_path: str,
    lrat_gz_path: str,
) -> Dict:
    meta = build_harborth_cnf(dims, K, true_vecs, false_vecs, cnf_path)
    with tempfile.TemporaryDirectory() as td:
        raw_lrat = os.path.join(td, "proof.lrat")
        t0 = time.perf_counter()
        p = subprocess.run(
            ["cadical", "--lrat=true", "--binary=false", "-q", cnf_path, raw_lrat],
            capture_output=True,
            text=True,
        )
        dt = time.perf_counter() - t0
        assert p.returncode == 20, f"Expected UNSAT for {cnf_path}, got rc={p.returncode}"
        raw_bytes = os.path.getsize(raw_lrat)
        with open(raw_lrat, "rb") as fin, gzip.open(lrat_gz_path, "wb", compresslevel=9) as fout:
            fout.write(fin.read())
    meta["solve_sec"] = round(dt, 4)
    meta["lrat_bytes"] = raw_bytes
    return meta


def main():
    wdir = os.path.join(REPO_ROOT, "witnesses")
    cdir = os.path.join(REPO_ROOT, "certificates")
    os.makedirs(wdir, exist_ok=True)
    os.makedirs(cdir, exist_ok=True)

    # 1a. Theorem 1 product witnesses for C_4^b (b = 2..5)
    for b in (2, 3, 4, 5):
        dims = (4,) * b
        vecs = [[x0] + [(mask >> j) & 1 for j in range(b - 1)] for x0 in range(4) for mask in range(1 << (b - 1))]
        obj = {"dims": list(dims), "mode": "g", "size": len(vecs), "terms": [{"vec": v, "mult": 1} for v in vecs]}
        with open(os.path.join(wdir, f"harborth_C4_{b}_size{len(vecs)}.json"), "w") as f:
            json.dump(obj, f, indent=2)

    # 1b. Theorem 2 product witnesses for C_2 + C_4^b (b = 1..4)
    S1 = [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)]
    for b in (1, 2, 3, 4):
        dims = (2,) + (4,) * b
        vecs = [
            [s0, s1] + [(mask >> j) & 1 for j in range(b - 1)]
            for s0, s1 in S1
            for mask in range(1 << (b - 1))
        ]
        obj = {"dims": list(dims), "mode": "g", "size": len(vecs), "terms": [{"vec": v, "mult": 1} for v in vecs]}
        with open(os.path.join(wdir, f"harborth_C2_C4_{b}_size{len(vecs)}.json"), "w") as f:
            json.dump(obj, f, indent=2)

    # 1c. SAT witnesses for C_2^a + C_4^b cases
    for name, dims, sz in [
        ("C2_2_C4", (2, 2, 4), 6),
        ("C2_3_C4", (2, 2, 2, 4), 8),
        ("C2_4_C4", (2, 2, 2, 2, 4), 12),
        ("C2_2_C4_2", (2, 2, 4, 4), 12),
    ]:
        run_cadical_sat(dims, sz, os.path.join(wdir, f"harborth_{name}_size{sz}.json"))

    # 2. Lift Lemma witness for A_6(C_6^4 + C_3) >= 116
    def crt_2_3(a2, a3):
        for q in range(6):
            if q % 2 == a2 % 2 and q % 3 == a3 % 3:
                return q
        raise ValueError("CRT failure")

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
    with open(os.path.join(wdir, "egz_C6_4_C3_len116.json"), "w") as f:
        json.dump(lift_obj, f, indent=2)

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
    manifest = {}
    for key, dims, K, tv, fv, base in specs:
        manifest[key] = run_cadical_unsat_lrat(
            dims,
            K,
            tv,
            fv,
            os.path.join(cdir, f"{base}.cnf"),
            os.path.join(cdir, f"{base}.lrat.gz"),
        )
    with open(os.path.join(cdir, "manifest.json"), "w") as f:
        json.dump(manifest, f, indent=2)
    print("Regenerated all 13 witnesses and 10 compressed LRAT certificates.")


if __name__ == "__main__":
    main()
