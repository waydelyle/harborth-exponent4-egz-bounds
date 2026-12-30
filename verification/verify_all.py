#!/usr/bin/env python3
"""
End-to-end verification suite for the repository:
  1. Exact DP verification of all 13 serialized witness JSONs in witnesses/.
  2. Exhaustive quartet sum verification of Theorems 1 and 2 for b = 1..5
     (2,351,257 quartets, 0 zero-sum quartets).
  3. Pairwise-sum bijection verification on all 8 extremal product witnesses.
  4. Exhaustive verification of the repaired Theorem 1 affine-plane inverse
     characterization across all 12,870 eight-subsets of C_4^2.
  5. Exact semantic reconstruction and verification of all 10 DIMACS CNF files
     in certificates/ (unit anchors, forbidden branches, every active 4-clause,
     and balanced totalizer cardinality clauses).
  6. Strict pure-RUP LRAT replay of all 10 .lrat.gz proofs in certificates/
     confirming 576,473 RUP additions, 586,254 deleted IDs, and 0 RAT steps.
  7. Thirteen hostile negative controls (5 witness/inverse + 4 CNF + 4 LRAT)
     all mutated in memory and strictly rejected.
"""

import glob
import gzip
import json
import os
import sys
import time
from typing import Dict, List, Tuple

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from verify_witnesses import (
    check_c4b_repaired_inverse,
    enumerate_product_quartets_b1_to_5,
    verify_c4_2_inverse_characterization,
    verify_group_sequence,
)
from verify_lrat import parse_cnf, verify_lrat, verify_lrat_lines


def verify_all_witnesses() -> Dict:
    print("=== 1. EXACT DP VERIFICATION OF ALL 13 WITNESSES ===")
    files = sorted(glob.glob(os.path.join(REPO_ROOT, "witnesses", "*.json")))
    assert len(files) == 13, f"Expected 13 witnesses, found {len(files)}"
    results = {}
    for path in files:
        with open(path, "r") as f:
            data = json.load(f)
        dims = tuple(data["dims"])
        mode = data["mode"]
        target_len = data.get("target_len", None)
        terms = [(tuple(t["vec"]), int(t["mult"])) for t in data["terms"]]
        res = verify_group_sequence(dims, mode, terms, target_len=target_len)
        name = os.path.basename(path)
        assert res["valid"], f"Witness failed: {name} -> {res}"
        print(
            f"  [PASS] {name}: len={res['length']}, reachable={res['reachable_L_sums']}/{res['group_size']}, "
            f"{res['bound_proven']} ({res['elapsed_sec']:.4f}s)"
        )
        results[name] = res
    return results


def verify_quartets_and_bijections() -> Dict:
    print("\n=== 2. EXHAUSTIVE QUARTET CHECK (b = 1..5) AND PAIRWISE-SUM BIJECTIONS ===")
    qres = enumerate_product_quartets_b1_to_5()
    assert qres["total_quartets"] == 2351257, f"Unexpected quartet total: {qres['total_quartets']}"
    assert qres["zero_sum_quartets"] == 0
    print(f"  [PASS] Theorem 1 quartets (b=1..5): {qres['thm1_quartets']}")
    print(f"  [PASS] Theorem 2 quartets (b=1..5): {qres['thm2_quartets']}")
    print(f"  [PASS] Total quartets checked: {qres['total_quartets']:,} (0 zero-sum, {qres['elapsed_sec']:.2f}s)")

    bijection_specs = [
        ("C_4^2", "harborth_C4_2_size8.json", 0, 2),
        ("C_4^3", "harborth_C4_3_size16.json", 0, 3),
        ("C_4^4", "harborth_C4_4_size32.json", 0, 4),
        ("C_4^5", "harborth_C4_5_size64.json", 0, 5),
        ("C_2+C_4^1", "harborth_C2_C4_1_size5.json", 1, 1),
        ("C_2+C_4^2", "harborth_C2_C4_2_size10.json", 1, 2),
        ("C_2+C_4^3", "harborth_C2_C4_3_size20.json", 1, 3),
        ("C_2+C_4^4", "harborth_C2_C4_4_size40.json", 1, 4),
    ]
    for label, fn, a, b in bijection_specs:
        with open(os.path.join(REPO_ROOT, "witnesses", fn)) as f:
            d = json.load(f)
        dims = tuple(d["dims"])
        vecs = [tuple(t["vec"]) for t in d["terms"]]
        cosets: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}
        for v in vecs:
            c = tuple(v[i] % 2 for i in range(a, a + b))
            cosets.setdefault(c, []).append(v)
        sums = []
        for lst in cosets.values():
            for i in range(len(lst)):
                for j in range(i + 1, len(lst)):
                    s = tuple((lst[i][k] + lst[j][k]) % dims[k] for k in range(a + b))
                    for k in range(a, a + b):
                        assert s[k] % 2 == 0
                    sums.append(s)
        M_size = 1 << (a + b)
        assert len(sums) == len(set(sums)) == M_size
        print(f"  [PASS] Bijection onto M for {label}: {len(set(sums))}/{M_size} distinct intra-coset sums")

    print("\n=== 3. REPAIRED THEOREM 1 INVERSE CHARACTERIZATION ON C_4^2 (12,870 SUBSETS) ===")
    inv = verify_c4_2_inverse_characterization()
    print(
        f"  [PASS] C_4^2 exhaustive check: {inv['total_8_subsets']:,} 8-subsets, "
        f"{inv['necessary_only_pass']} meet necessary (i)+(ii) ({inv['necessary_but_has_zero_quartet']} have zero-sum quartet), "
        f"{inv['repaired_criterion_pass']} meet repaired (i)+(ii)+(iii) == {inv['harborth_free_count']} Harborth-free "
        f"({inv['elapsed_sec']:.2f}s)"
    )
    return {"quartets": qres, "inverse": inv}


def reconstruct_expected_cnf(
    dims: Tuple[int, ...],
    K: int,
    true_vecs: List[Tuple[int, ...]],
    false_ids: List[int],
) -> Tuple[int, List[List[int]], int, int]:
    """Independently reconstruct the exact CNF clause list from group semantics."""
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

    false_set = set(false_ids)
    active = [a for a in range(G) if a not in false_set]
    clauses: List[List[int]] = []
    for v in true_vecs:
        clauses.append([enc(tuple(v)) + 1])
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

    card_cnt = 0

    def totalizer_ge(lits: List[int], cap: int) -> List[int]:
        nonlocal card_cnt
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
                card_cnt += 1
        return O

    O = totalizer_ge([a + 1 for a in active], K)
    clauses.append([O[K - 1]])
    card_cnt += 1
    return nxt - 1, clauses, quad_cnt, card_cnt


def verify_cnf_exact(cnf_path: str, dims: Tuple[int, ...], K: int, true_vecs: List[Tuple[int, ...]]) -> Dict:
    G = 1
    for d in dims:
        G *= d
    nvars, db = parse_cnf(cnf_path)
    false_ids = sorted(-cl[0] - 1 for cl in db.values() if len(cl) == 1 and cl[0] < 0 and -cl[0] <= G)
    exp_nvars, exp_clauses, quad_cnt, card_cnt = reconstruct_expected_cnf(dims, K, true_vecs, false_ids)
    assert nvars == exp_nvars, f"Variable count mismatch in {cnf_path}: {nvars} != {exp_nvars}"
    got_ms = sorted(tuple(cl) for cl in db.values())
    exp_ms = sorted(tuple(cl) for cl in exp_clauses)
    assert got_ms == exp_ms, f"Clause multiset mismatch in {cnf_path}!"
    return {
        "nvars": nvars,
        "total_clauses": len(db),
        "pos_units": len(true_vecs),
        "neg_units": len(false_ids),
        "quad_clauses": quad_cnt,
        "card_clauses": card_cnt,
    }


def verify_all_certificates() -> Dict:
    print("\n=== 4. EXACT CNF SEMANTIC CHECK + STRICT PURE-RUP LRAT REPLAY (10/10) ===")
    manifest_path = os.path.join(REPO_ROOT, "certificates", "manifest.json")
    with open(manifest_path) as f:
        manifest = json.load(f)

    name_to_file = {
        "C2_2_C4_K7": "g_C2_2_C4_K7",
        "C2_3_C4_K9": "g_C2_3_C4_K9",
        "C2_C4_2_K11": "g_C2_C4_2_K11",
        "C4_3_K17_B1": "g_C4_3_K17_B1",
        "C4_3_K17_B2": "g_C4_3_K17_B2",
        "C2_2_C4_2_K13_B1": "g_C2_2_C4_2_K13_B1",
        "C2_2_C4_2_K13_B2": "g_C2_2_C4_2_K13_B2",
        "C2_2_C4_2_K13_B3": "g_C2_2_C4_2_K13_B3",
        "C2_4_C4_K13_B1": "g_C2_4_C4_K13_B1",
        "C2_4_C4_K13_B2": "g_C2_4_C4_K13_B2",
    }

    tot_clauses = 0
    tot_quads = 0
    tot_card = 0
    tot_pos = 0
    tot_neg = 0
    tot_rup = 0
    tot_del = 0
    tot_hints = 0
    tot_rat = 0

    for name, meta in manifest.items():
        base = name_to_file[name]
        cnf = os.path.join(REPO_ROOT, "certificates", f"{base}.cnf")
        lrat = os.path.join(REPO_ROOT, "certificates", f"{base}.lrat.gz")
        cinfo = verify_cnf_exact(cnf, tuple(meta["dims"]), int(meta["K"]), meta["true_vecs"])
        lres = verify_lrat(cnf, lrat)
        assert lres["valid"], f"LRAT failed for {name}: {lres}"
        assert lres["rat_steps"] == 0, f"Unexpected RAT step in {name}"
        tot_clauses += cinfo["total_clauses"]
        tot_quads += cinfo["quad_clauses"]
        tot_card += cinfo["card_clauses"]
        tot_pos += cinfo["pos_units"]
        tot_neg += cinfo["neg_units"]
        tot_rup += lres["added_clauses"]
        tot_del += lres["deleted_clauses"]
        tot_hints += lres["total_hints"]
        tot_rat += lres["rat_steps"]
        print(
            f"  [PASS] {name:18s} clauses={cinfo['total_clauses']:5d} "
            f"(quads={cinfo['quad_clauses']:5d}, card={cinfo['card_clauses']:4d}) "
            f"RUP={lres['added_clauses']:6d} del={lres['deleted_clauses']:6d} "
            f"RAT={lres['rat_steps']} ({lres['elapsed_sec']:.3f}s)"
        )

    assert tot_clauses == 45853, f"Expected 45853 clauses, got {tot_clauses}"
    assert tot_quads == 39544, f"Expected 39544 quads, got {tot_quads}"
    assert tot_card == 6170, f"Expected 6170 card clauses, got {tot_card}"
    assert tot_pos == 29 and tot_neg == 110
    assert tot_rup == 576473, f"Expected 576473 RUP additions, got {tot_rup}"
    assert tot_del == 586254, f"Expected 586254 deleted IDs, got {tot_del}"
    assert tot_rat == 0
    print(
        f"  [TOTALS] 10/10 CNFs ({tot_clauses:,} clauses: {tot_pos} pos + {tot_neg} neg + "
        f"{tot_quads:,} quads + {tot_card:,} card), 10/10 LRAT proofs "
        f"({tot_rup:,} pure-RUP additions, {tot_del:,} deletions, {tot_hints:,} hints, {tot_rat} RAT)"
    )
    return {"tot_clauses": tot_clauses, "tot_rup": tot_rup, "tot_del": tot_del, "tot_hints": tot_hints}


def run_hostile_negative_controls() -> int:
    print("\n=== 5. HOSTILE NEGATIVE CONTROLS (13/13 MUST BE REJECTED) ===")
    rejected = 0

    # --- 5 Witness / Inverse Controls ---
    # 1. Duplicate replacement in Harborth witness
    with open(os.path.join(REPO_ROOT, "witnesses", "harborth_C4_2_size8.json")) as f:
        d = json.load(f)
    terms_c42 = [(tuple(t["vec"]), 1) for t in d["terms"]]
    try:
        verify_group_sequence((4, 4), "g", terms_c42[:-1] + [terms_c42[0]])
        raise AssertionError("Control 1 was not rejected")
    except ValueError:
        rejected += 1
        print("  [REJECTED 1/13] Duplicate element in Harborth witness")

    # 2. Add (0, 2) to C_4^2 size-8 witness -> zero-sum quartet
    res2 = verify_group_sequence((4, 4), "g", terms_c42 + [((0, 2), 1)])
    assert not res2["valid"]
    rejected += 1
    print(f"  [REJECTED 2/13] Augmented C_4^2 size-9 set -> zero-sum {res2['witness_zero_sum']}")

    # 3. Out-of-range coordinate
    try:
        verify_group_sequence((4, 4), "g", terms_c42[:-1] + [((4, 0), 1)])
        raise AssertionError("Control 3 was not rejected")
    except ValueError:
        rejected += 1
        print("  [REJECTED 3/13] Out-of-range coordinate in witness")

    # 4. Extra tagged zero in lifted C_6^4 + C_3 length-116 sequence -> length 117 fails
    with open(os.path.join(REPO_ROOT, "witnesses", "egz_C6_4_C3_len116.json")) as f:
        d_egz = json.load(f)
    terms_116 = [(tuple(t["vec"]), int(t["mult"])) for t in d_egz["terms"]]
    mut_117 = list(terms_116)
    for i, (v, m) in enumerate(mut_117):
        if v == (0, 0, 0, 0, 1):
            mut_117[i] = (v, m + 1)
            break
    res4 = verify_group_sequence((6, 6, 6, 6, 3), "s", mut_117, target_len=6)
    assert not res4["valid"]
    rejected += 1
    print(f"  [REJECTED 4/13] Lifted C_6^4+C_3 len-117 sequence -> zero-sum {res4['witness_zero_sum']}")

    # 5. False inverse counterexample in C_4^2 fails repaired criterion and DP
    cex = [(0, 0), (2, 0), (1, 0), (3, 0), (0, 1), (2, 1), (1, 3), (3, 3)]
    nec_ok, rep_ok = check_c4b_repaired_inverse(cex, 2)
    res5 = verify_group_sequence((4, 4), "g", [(v, 1) for v in cex])
    assert nec_ok and (not rep_ok) and (not res5["valid"])
    rejected += 1
    print(f"  [REJECTED 5/13] C_4^2 false-converse counterexample -> zero-sum {res5['witness_zero_sum']}")

    # --- 4 Formula Semantic Controls (in-memory mutations on g_C2_2_C4_K7.cnf) ---
    cnf_k7 = os.path.join(REPO_ROOT, "certificates", "g_C2_2_C4_K7.cnf")
    nvars_k7, db_k7 = parse_cnf(cnf_k7)
    exp_nvars, exp_clauses, _, _ = reconstruct_expected_cnf((2, 2, 4), 7, [(0, 0, 0)], [])
    exp_ms = sorted(tuple(c) for c in exp_clauses)

    # 6. Flip anchor sign [1] -> [-1]
    mut6 = {k: list(v) for k, v in db_k7.items()}
    mut6[1] = [-mut6[1][0]]
    assert sorted(tuple(c) for c in mut6.values()) != exp_ms
    rejected += 1
    print("  [REJECTED 6/13] CNF mutation: flipped anchor unit sign")

    # 7. Flip one literal sign in a quartet clause
    mut7 = {k: list(v) for k, v in db_k7.items()}
    q_cid = next(k for k, v in mut7.items() if len(v) == 4)
    mut7[q_cid][0] = -mut7[q_cid][0]
    assert sorted(tuple(c) for c in mut7.values()) != exp_ms
    rejected += 1
    print("  [REJECTED 7/13] CNF mutation: flipped quartet clause literal sign")

    # 8. Flip one literal sign in an internal totalizer clause
    mut8 = {k: list(v) for k, v in db_k7.items()}
    t_cid = next(k for k, v in mut8.items() if len(v) == 3 and abs(v[0]) > 16)
    mut8[t_cid][0] = -mut8[t_cid][0]
    assert sorted(tuple(c) for c in mut8.values()) != exp_ms
    rejected += 1
    print("  [REJECTED 8/13] CNF mutation: flipped internal totalizer clause sign")

    # 9. Flip root threshold unit sign
    mut9 = {k: list(v) for k, v in db_k7.items()}
    r_cid = max(mut9.keys())
    mut9[r_cid] = [-mut9[r_cid][0]]
    assert sorted(tuple(c) for c in mut9.values()) != exp_ms
    rejected += 1
    print("  [REJECTED 9/13] CNF mutation: flipped root threshold unit sign")

    # --- 4 LRAT Proof Controls (in-memory mutations on g_C2_2_C4_K7.lrat.gz) ---
    lrat_k7 = os.path.join(REPO_ROOT, "certificates", "g_C2_2_C4_K7.lrat.gz")
    with gzip.open(lrat_k7, "rt") as f:
        orig_lines = f.readlines()

    add_idx = next(i for i, ln in enumerate(orig_lines) if len(ln.split()) >= 2 and ln.split()[1] != "d")

    # 10. Flip one added literal in first addition line
    lines10 = list(orig_lines)
    toks = lines10[add_idx].split()
    toks[1] = str(-int(toks[1]))
    lines10[add_idx] = " ".join(toks) + "\n"
    r10 = verify_lrat_lines(nvars_k7, db_k7, lines10)
    assert not r10["valid"]
    rejected += 1
    print(f"  [REJECTED 10/13] LRAT mutation: altered added literal ({r10['reason']})")

    # 11. Self-referential hint
    lines11 = list(orig_lines)
    toks = lines11[add_idx].split()
    z1 = toks.index("0", 1)
    toks[z1 + 1] = toks[0]
    lines11[add_idx] = " ".join(toks) + "\n"
    r11 = verify_lrat_lines(nvars_k7, db_k7, lines11)
    assert not r11["valid"]
    rejected += 1
    print(f"  [REJECTED 11/13] LRAT mutation: self-referential hint ({r11['reason']})")

    # 12. Remove final conflict hint
    lines12 = list(orig_lines)
    toks = lines12[add_idx].split()
    z1 = toks.index("0", 1)
    z2 = toks.index("0", z1 + 1)
    del toks[z2 - 1]
    lines12[add_idx] = " ".join(toks) + "\n"
    r12 = verify_lrat_lines(nvars_k7, db_k7, lines12)
    assert not r12["valid"]
    rejected += 1
    print(f"  [REJECTED 12/13] LRAT mutation: dropped conflict hint ({r12['reason']})")

    # 13. Negative (RAT) hint rejected in pure-RUP mode
    lines13 = list(orig_lines)
    toks = lines13[add_idx].split()
    z1 = toks.index("0", 1)
    toks[z1 + 1] = "-" + toks[z1 + 1]
    lines13[add_idx] = " ".join(toks) + "\n"
    r13 = verify_lrat_lines(nvars_k7, db_k7, lines13)
    assert not r13["valid"]
    rejected += 1
    print(f"  [REJECTED 13/13] LRAT mutation: negative RAT hint ({r13['reason']})")

    assert rejected == 13
    return rejected


def main():
    t0 = time.perf_counter()
    verify_all_witnesses()
    verify_quartets_and_bijections()
    verify_all_certificates()
    rejected = run_hostile_negative_controls()
    dt = time.perf_counter() - t0
    print(f"\nALL VERIFICATION CHECKS PASSED 100% ({rejected}/13 hostile controls rejected, {dt:.2f}s total).")


if __name__ == "__main__":
    main()
