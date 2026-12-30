#!/usr/bin/env python3
"""
Standalone exact verifier for zero-sum constants in finite abelian groups
G = C_{d_0} + C_{d_1} + ... + C_{d_{r-1}}, plus exhaustive quartet verification
for Theorems 1 and 2 (b = 1..5) and the C_4^2 inverse affine-plane theorem.

Supported modes:
  - 's'   (Erdos-Ginzburg-Ziv constant s_L(G), default L = exp(G)):
      Checks that sequence S has NO zero-sum subsequence of length exactly L.
  - 'eta' (short zero-sum constant eta(G)):
      Checks that S has NO nonempty zero-sum subsequence of length in [1, exp(G)].
  - 'g'   (Harborth constant g(G)):
      Checks that S is a set of distinct elements (all multiplicities == 1)
      with NO zero-sum subset of cardinality exactly exp(G).
"""

from functools import reduce
from itertools import combinations
import json
import math
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple


def lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


def encode_vec(vec: Tuple[int, ...], dims: Tuple[int, ...]) -> int:
    idx = 0
    stride = 1
    for c, d in zip(vec, dims):
        idx += (c % d) * stride
        stride *= d
    return idx


def build_add_table(dims: Tuple[int, ...], vec: Tuple[int, ...]) -> List[int]:
    """Precompute g -> g + vec in G = prod C_{d_i}."""
    table = [0]
    stride = 1
    for ec, d in zip(vec, dims):
        ec_m = ec % d
        old_len = len(table)
        new_table = [0] * (old_len * d)
        for c in range(d):
            nc = (c + ec_m) % d
            base_dst = c * old_len
            offset = nc * stride
            for j, val in enumerate(table):
                new_table[base_dst + j] = val + offset
        table = new_table
        stride *= d
    return table


def verify_group_sequence(
    dims: Tuple[int, ...],
    mode: str,
    terms: List[Tuple[Tuple[int, ...], int]],
    target_len: Optional[int] = None,
    reconstruct_on_fail: bool = True,
) -> Dict:
    t0 = time.perf_counter()
    assert len(dims) >= 1 and all(d >= 2 for d in dims)
    assert mode in ("s", "eta", "g"), f"Unknown mode: {mode}"
    r = len(dims)
    exp_g = reduce(lcm, dims, 1)
    L = exp_g if target_len is None else int(target_len)
    assert L >= 1 and L % exp_g == 0

    merged: Dict[Tuple[int, ...], int] = {}
    for vec, mult in terms:
        if len(vec) != r:
            raise ValueError(f"Vector {vec} does not have rank {r}")
        if not isinstance(mult, int) or mult < 0:
            raise ValueError(f"Invalid multiplicity {mult}")
        for c, d in zip(vec, dims):
            if not isinstance(c, int) or c < 0 or c >= d:
                raise ValueError(f"Coordinate {c} out of range [0, {d - 1}] in {vec}")
        if mult == 0:
            continue
        nv = tuple(int(c) for c in vec)
        merged[nv] = merged.get(nv, 0) + mult

    if mode == "g":
        for nv, m in merged.items():
            if m != 1:
                raise ValueError(f"Mode 'g' requires distinct elements (mult==1), got mult={m} for {nv}")

    total_len = sum(merged.values())
    support_size = len(merged)

    for nv, m in merged.items():
        if m >= L:
            return {
                "valid": False,
                "mode": mode,
                "dims": list(dims),
                "exp": exp_g,
                "target_len": L,
                "length": total_len,
                "support": support_size,
                "witness_zero_sum": [list(nv)] * L,
                "reason": f"Element {nv} has multiplicity {m} >= {L}",
                "elapsed_sec": time.perf_counter() - t0,
            }

    if mode == "eta" and (0,) * r in merged:
        return {
            "valid": False,
            "mode": mode,
            "dims": list(dims),
            "exp": exp_g,
            "target_len": L,
            "length": total_len,
            "support": support_size,
            "witness_zero_sum": [[0] * r],
            "reason": "Zero vector present in sequence (length-1 zero-sum)",
            "elapsed_sec": time.perf_counter() - t0,
        }

    G_size = 1
    for d in dims:
        G_size *= d

    dp_seen = [bytearray(G_size) for _ in range(L + 1)]
    dp_list: List[List[int]] = [[] for _ in range(L + 1)]
    dp_seen[0][0] = 1
    dp_list[0].append(0)

    seq_elems: List[Tuple[int, Tuple[int, ...]]] = []
    for nv in sorted(merged.keys()):
        enc = encode_vec(nv, dims)
        for _ in range(merged[nv]):
            seq_elems.append((enc, nv))

    parent: Dict[Tuple[int, int], Tuple[int, int]] = {}
    fail_k: Optional[int] = None

    idx_in_seq = 0
    for nv in sorted(merged.keys()):
        m = merged[nv]
        shift = build_add_table(dims, nv)
        for _ in range(m):
            max_k = min(L, idx_in_seq + 1)
            for k in range(max_k, 0, -1):
                prev_states = dp_list[k - 1]
                cur_seen = dp_seen[k]
                cur_list = dp_list[k]
                for g in prev_states:
                    ng = shift[g]
                    if not cur_seen[ng]:
                        cur_seen[ng] = 1
                        cur_list.append(ng)
                        if reconstruct_on_fail:
                            parent[(k, ng)] = (g, idx_in_seq)
                        if ng == 0:
                            if mode == "eta" and 1 <= k <= L:
                                fail_k = k
                            elif mode in ("s", "g") and k == L:
                                fail_k = k
            idx_in_seq += 1
            if fail_k is not None:
                break
        if fail_k is not None:
            break

    if fail_k is not None:
        witness = []
        if reconstruct_on_fail:
            cur_k, cur_g = fail_k, 0
            while cur_k > 0:
                prev_g, eidx = parent[(cur_k, cur_g)]
                witness.append(list(seq_elems[eidx][1]))
                cur_k -= 1
                cur_g = prev_g
            assert len(witness) == fail_k
            for coord, d in enumerate(dims):
                assert sum(v[coord] for v in witness) % d == 0
        return {
            "valid": False,
            "mode": mode,
            "dims": list(dims),
            "exp": exp_g,
            "target_len": L,
            "length": total_len,
            "support": support_size,
            "witness_zero_sum": witness,
            "reason": f"Found forbidden zero-sum subsequence of length {fail_k}",
            "elapsed_sec": time.perf_counter() - t0,
        }

    if mode == "eta":
        for k in range(1, L + 1):
            assert dp_seen[k][0] == 0
        bound_str = f"eta({dims}) >= {total_len + 1}"
    elif mode == "s":
        assert dp_seen[L][0] == 0
        bound_str = f"s_{L}({dims}) >= {total_len + 1}"
    else:
        assert dp_seen[L][0] == 0
        bound_str = f"g({dims}) >= {total_len + 1}"

    return {
        "valid": True,
        "mode": mode,
        "dims": list(dims),
        "exp": exp_g,
        "target_len": L,
        "length": total_len,
        "support": support_size,
        "bound_proven": bound_str,
        "reachable_L_sums": len(dp_list[L]),
        "group_size": G_size,
        "elapsed_sec": time.perf_counter() - t0,
    }


def enumerate_product_quartets_b1_to_5() -> Dict:
    """
    Directly construct Theorem 1 (C_4^b) and Theorem 2 (C_2 + C_4^b) extremal
    sets for b = 1..5 and sum EVERY 4-subset (2,351,257 quartets total).
    Confirm 0 zero-sum quartets.
    """
    t0 = time.perf_counter()
    thm1_counts: Dict[int, int] = {}
    thm2_counts: Dict[int, int] = {}
    total_quartets = 0

    for b in range(1, 6):
        # Theorem 1: {0,1,2,3} x {0,1}^{b-1} in C_4^b
        pts1 = []
        for x0 in range(4):
            for mask in range(1 << (b - 1)):
                pts1.append((x0,) + tuple((mask >> j) & 1 for j in range(b - 1)))
        cnt1 = 0
        for p0, p1, p2, p3 in combinations(pts1, 4):
            cnt1 += 1
            if all((p0[k] + p1[k] + p2[k] + p3[k]) % 4 == 0 for k in range(b)):
                raise AssertionError(f"Zero-sum quartet in Theorem 1 b={b}: {(p0, p1, p2, p3)}")
        thm1_counts[b] = cnt1
        total_quartets += cnt1

        # Theorem 2: S_1 x {0,1}^{b-1} in C_2 + C_4^b
        s1 = [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)]
        pts2 = []
        for a0, x0 in s1:
            for mask in range(1 << (b - 1)):
                pts2.append((a0, x0) + tuple((mask >> j) & 1 for j in range(b - 1)))
        cnt2 = 0
        for p0, p1, p2, p3 in combinations(pts2, 4):
            cnt2 += 1
            if (p0[0] + p1[0] + p2[0] + p3[0]) % 2 == 0 and all(
                (p0[k] + p1[k] + p2[k] + p3[k]) % 4 == 0 for k in range(1, b + 1)
            ):
                raise AssertionError(f"Zero-sum quartet in Theorem 2 b={b}: {(p0, p1, p2, p3)}")
        thm2_counts[b] = cnt2
        total_quartets += cnt2

    return {
        "thm1_quartets": thm1_counts,
        "thm2_quartets": thm2_counts,
        "total_quartets": total_quartets,
        "zero_sum_quartets": 0,
        "elapsed_sec": time.perf_counter() - t0,
    }


def check_c4b_repaired_inverse(subset: Sequence[Tuple[int, ...]], b: int) -> Tuple[bool, bool]:
    """
    Test a size-2^(b+1) subset S of C_4^b against:
      (necessary_ok): (i) 2 points per coset of 2C_4^b AND (ii) intra-coset pair sums
                      form a bijection onto 2C_4^b.
      (repaired_ok):  necessary_ok AND (iii) for every affine 2-plane P in F_2^b,
                      (sum_{c in P} r_c) / 2 not in span_{F_2}{d_c : c in P}.
    """
    q = 1 << b
    if len(subset) != 2 * q or len(set(subset)) != 2 * q:
        return False, False

    cosets: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}
    for v in subset:
        c = tuple(x % 2 for x in v)
        cosets.setdefault(c, []).append(v)

    if len(cosets) != q or any(len(pts) != 2 for pts in cosets.values()):
        return False, False

    pair_sums = set()
    rep_r: Dict[Tuple[int, ...], Tuple[int, ...]] = {}
    diff_d: Dict[Tuple[int, ...], int] = {}
    for c, pts in cosets.items():
        u, v = pts[0], pts[1]
        s = tuple((u[k] + v[k]) % 4 for k in range(b))
        pair_sums.add(s)
        rep_r[c] = u
        d_mask = 0
        for k in range(b):
            delta = ((v[k] - u[k]) % 4) // 2
            d_mask |= delta << k
        diff_d[c] = d_mask

    if len(pair_sums) != q:
        return False, False

    # Check condition (iii) over every affine 2-plane P = {c0, c1, c2, c0^c1^c2} in F_2^b
    all_c = sorted(cosets.keys())
    seen_planes = set()
    for c0, c1, c2 in combinations(all_c, 3):
        c3 = tuple(c0[k] ^ c1[k] ^ c2[k] for k in range(b))
        plane = tuple(sorted((c0, c1, c2, c3)))
        if plane in seen_planes:
            continue
        seen_planes.add(plane)
        half_sum_mask = 0
        for k in range(b):
            total = sum(rep_r[c][k] for c in plane) % 4
            assert total % 2 == 0
            half_sum_mask |= (total // 2) << k
        # Compute F_2-span of {d_c : c in plane}
        span = {0}
        for c in plane:
            dc = diff_d[c]
            span |= {x ^ dc for x in span}
        if half_sum_mask in span:
            return True, False

    return True, True


def verify_c4_2_inverse_characterization() -> Dict:
    """
    Exhaustively check all C(16, 8) = 12,870 eight-element subsets of C_4^2:
      - Confirm exactly 144 satisfy the two necessary conditions (coset size 2 + pair bijection).
      - Confirm 120 of those 144 contain a zero-sum 4-subset (disproving sufficiency of (i)+(ii)).
      - Confirm exactly 24 satisfy the repaired affine-plane condition (i)+(ii)+(iii),
        and that these 24 coincide 100% with the 24 Harborth-free 8-subsets of C_4^2.
      - Confirm the explicit published counterexample meets (i)+(ii) and fails (iii).
    """
    t0 = time.perf_counter()
    elems = [(x, y) for x in range(4) for y in range(4)]

    total = 0
    necessary_cnt = 0
    necessary_with_zero_quartet = 0
    repaired_cnt = 0
    harborth_free_cnt = 0
    exact_matches = 0

    for sub in combinations(elems, 8):
        total += 1
        has_zero_q = False
        for p0, p1, p2, p3 in combinations(sub, 4):
            if (p0[0] + p1[0] + p2[0] + p3[0]) % 4 == 0 and (p0[1] + p1[1] + p2[1] + p3[1]) % 4 == 0:
                has_zero_q = True
                break
        is_free = not has_zero_q
        nec_ok, rep_ok = check_c4b_repaired_inverse(sub, 2)
        if nec_ok:
            necessary_cnt += 1
            if not is_free:
                necessary_with_zero_quartet += 1
        if rep_ok:
            repaired_cnt += 1
        if is_free:
            harborth_free_cnt += 1
        if rep_ok == is_free:
            exact_matches += 1

    # Explicit counterexample check
    cex = [(0, 0), (2, 0), (1, 0), (3, 0), (0, 1), (2, 1), (1, 3), (3, 3)]
    cex_nec, cex_rep = check_c4b_repaired_inverse(cex, 2)
    cex_dp = verify_group_sequence((4, 4), "g", [(v, 1) for v in cex])
    assert cex_nec and (not cex_rep) and (not cex_dp["valid"]), "Counterexample check failed!"
    assert total == 12870
    assert necessary_cnt == 144
    assert necessary_with_zero_quartet == 120
    assert repaired_cnt == 24
    assert harborth_free_cnt == 24
    assert exact_matches == 12870

    return {
        "total_8_subsets": total,
        "necessary_only_pass": necessary_cnt,
        "necessary_but_has_zero_quartet": necessary_with_zero_quartet,
        "repaired_criterion_pass": repaired_cnt,
        "harborth_free_count": harborth_free_cnt,
        "exact_agreement": exact_matches == total,
        "counterexample_verified": True,
        "elapsed_sec": time.perf_counter() - t0,
    }


def main():
    if len(sys.argv) != 2:
        print("Usage: verify_witnesses.py <witness.json>", file=sys.stderr)
        sys.exit(2)
    with open(sys.argv[1], "r") as f:
        data = json.load(f)
    if "dims" in data:
        dims = tuple(int(d) for d in data["dims"])
    else:
        dims = (int(data["n"]),) * int(data["r"])
    terms = [(tuple(t["vec"]), int(t["mult"])) for t in data["terms"]]
    target_len = data.get("target_len", None)
    res = verify_group_sequence(dims, str(data["mode"]), terms, target_len=target_len)
    print(json.dumps(res, indent=2))
    sys.exit(0 if res["valid"] else 1)


if __name__ == "__main__":
    main()
