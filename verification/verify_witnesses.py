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

import sys

sys.dont_write_bytecode = True

from functools import reduce
from itertools import combinations
import math
import os
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

from release_guard import (
    dumps_strict_json,
    parse_strict_json,
    read_regular_file_bytes,
    require,
    require_strict_bool,
    require_strict_int,
    require_strict_str,
)


def lcm(a: int, b: int) -> int:
    require_strict_int(a, "a", lo=1)
    require_strict_int(b, "b", lo=1)
    return a * b // math.gcd(a, b)


def _validate_dims(dims: Any) -> Tuple[int, ...]:
    if type(dims) not in (tuple, list) or len(dims) < 1:
        raise ValueError("dims must be a non-empty tuple or list of strict ints >= 2")
    out: List[int] = []
    for idx, d in enumerate(dims):
        out.append(require_strict_int(d, f"dims[{idx}]", lo=2))
    return tuple(out)


def _validate_vec(vec: Any, dims: Tuple[int, ...], *, require_canonical: bool = True) -> Tuple[int, ...]:
    dims_t = _validate_dims(dims)
    require_strict_bool(require_canonical, "require_canonical")
    if type(vec) not in (tuple, list):
        raise ValueError("vec must be a tuple or list of strict ints")
    if len(vec) != len(dims_t):
        raise ValueError(f"Vector length {len(vec)} does not match rank {len(dims_t)}")
    out: List[int] = []
    for idx, (c, d) in enumerate(zip(vec, dims_t)):
        cv = require_strict_int(c, f"vec[{idx}]")
        if require_canonical and (cv < 0 or cv >= d):
            raise ValueError(f"Coordinate {cv} out of range [0, {d - 1}]")
        out.append(cv)
    return tuple(out)


def encode_vec(vec: Sequence[int], dims: Sequence[int]) -> int:
    dims_t = _validate_dims(dims)
    vec_t = _validate_vec(vec, dims_t, require_canonical=True)
    idx = 0
    stride = 1
    for c, d in zip(vec_t, dims_t):
        idx += c * stride
        stride *= d
    return idx


def build_add_table(dims: Sequence[int], vec: Sequence[int]) -> List[int]:
    """Precompute g -> g + vec in G = prod C_{d_i}."""
    dims_t = _validate_dims(dims)
    vec_t = _validate_vec(vec, dims_t, require_canonical=True)
    table = [0]
    stride = 1
    for ec, d in zip(vec_t, dims_t):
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
    dims: Sequence[int],
    mode: str,
    terms: Sequence[Tuple[Sequence[int], int]],
    target_len: Optional[int] = None,
    reconstruct_on_fail: bool = True,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    dims_t = _validate_dims(dims)
    require_strict_str(mode, "mode")
    if mode not in ("s", "eta", "g"):
        raise ValueError(f"Unknown mode: {mode!r}")
    require_strict_bool(reconstruct_on_fail, "reconstruct_on_fail")

    r = len(dims_t)
    exp_g = reduce(lcm, dims_t, 1)
    if target_len is None:
        L = exp_g
    else:
        L = require_strict_int(target_len, "target_len", lo=1)
    require(L % exp_g == 0, "target_len must be a positive multiple of exp(G)")

    if type(terms) not in (list, tuple):
        raise ValueError("terms must be a list or tuple of (vec, mult) pairs")

    merged: Dict[Tuple[int, ...], int] = {}
    for idx, entry in enumerate(terms):
        if type(entry) not in (list, tuple) or len(entry) != 2:
            raise ValueError(f"terms[{idx}] must be a (vec, mult) pair")
        vec_raw, mult_raw = entry
        mult = require_strict_int(mult_raw, f"terms[{idx}].mult", lo=0)
        nv = _validate_vec(vec_raw, dims_t, require_canonical=True)
        if mult == 0:
            continue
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
                "dims": list(dims_t),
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
            "dims": list(dims_t),
            "exp": exp_g,
            "target_len": L,
            "length": total_len,
            "support": support_size,
            "witness_zero_sum": [[0] * r],
            "reason": "Zero vector present in sequence (length-1 zero-sum)",
            "elapsed_sec": time.perf_counter() - t0,
        }

    G_size = 1
    for d in dims_t:
        G_size *= d

    dp_seen = [bytearray(G_size) for _ in range(L + 1)]
    dp_list: List[List[int]] = [[] for _ in range(L + 1)]
    dp_seen[0][0] = 1
    dp_list[0].append(0)

    seq_elems: List[Tuple[int, Tuple[int, ...]]] = []
    for nv in sorted(merged.keys()):
        enc = encode_vec(nv, dims_t)
        for _ in range(merged[nv]):
            seq_elems.append((enc, nv))

    parent: Dict[Tuple[int, int], Tuple[int, int]] = {}
    fail_k: Optional[int] = None

    idx_in_seq = 0
    for nv in sorted(merged.keys()):
        m = merged[nv]
        shift = build_add_table(dims_t, nv)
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
        witness: List[List[int]] = []
        if reconstruct_on_fail:
            cur_k, cur_g = fail_k, 0
            while cur_k > 0:
                prev_g, eidx = parent[(cur_k, cur_g)]
                witness.append(list(seq_elems[eidx][1]))
                cur_k -= 1
                cur_g = prev_g
            require(len(witness) == fail_k, "Reconstructed zero-sum witness length mismatch")
            for coord, d in enumerate(dims_t):
                require(
                    sum(v[coord] for v in witness) % d == 0,
                    "Reconstructed zero-sum witness coordinate sum is not zero",
                )
        return {
            "valid": False,
            "mode": mode,
            "dims": list(dims_t),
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
            require(dp_seen[k][0] == 0, "Unexpected zero-sum in eta DP table")
        bound_str = f"eta({dims_t}) >= {total_len + 1}"
    elif mode == "s":
        require(dp_seen[L][0] == 0, "Unexpected zero-sum in s DP table")
        bound_str = f"s_{L}({dims_t}) >= {total_len + 1}"
    else:
        require(dp_seen[L][0] == 0, "Unexpected zero-sum in g DP table")
        bound_str = f"g({dims_t}) >= {total_len + 1}"

    return {
        "valid": True,
        "mode": mode,
        "dims": list(dims_t),
        "exp": exp_g,
        "target_len": L,
        "length": total_len,
        "support": support_size,
        "bound_proven": bound_str,
        "reachable_L_sums": len(dp_list[L]),
        "group_size": G_size,
        "elapsed_sec": time.perf_counter() - t0,
    }


def enumerate_product_quartets_b1_to_5() -> Dict[str, Any]:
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
        pts1 = []
        for x0 in range(4):
            for mask in range(1 << (b - 1)):
                pts1.append((x0,) + tuple((mask >> j) & 1 for j in range(b - 1)))
        cnt1 = 0
        for p0, p1, p2, p3 in combinations(pts1, 4):
            cnt1 += 1
            if all((p0[k] + p1[k] + p2[k] + p3[k]) % 4 == 0 for k in range(b)):
                raise ValueError(f"Zero-sum quartet in Theorem 1 b={b}: {(p0, p1, p2, p3)}")
        thm1_counts[b] = cnt1
        total_quartets += cnt1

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
                raise ValueError(f"Zero-sum quartet in Theorem 2 b={b}: {(p0, p1, p2, p3)}")
        thm2_counts[b] = cnt2
        total_quartets += cnt2

    return {
        "thm1_quartets": thm1_counts,
        "thm2_quartets": thm2_counts,
        "total_quartets": total_quartets,
        "zero_sum_quartets": 0,
        "elapsed_sec": time.perf_counter() - t0,
    }


def check_c4b_repaired_inverse(subset: Sequence[Sequence[int]], b: int) -> Tuple[bool, bool]:
    """
    Test a size-2^(b+1) subset S of C_4^b against:
      (necessary_ok): (i) 2 points per coset of 2C_4^b AND (ii) intra-coset pair sums
                      form a bijection onto 2C_4^b.
      (repaired_ok):  necessary_ok AND (iii) for every affine 2-plane P in F_2^b,
                      (sum_{c in P} r_c) / 2 not in span_{F_2}{d_c : c in P}.
    """
    require_strict_int(b, "b", lo=1)
    if type(subset) not in (list, tuple):
        raise ValueError("subset must be a list or tuple of vectors")
    dims_c4b = (4,) * b
    pts_norm: List[Tuple[int, ...]] = []
    for v in subset:
        pts_norm.append(_validate_vec(v, dims_c4b, require_canonical=True))

    q = 1 << b
    if len(pts_norm) != 2 * q or len(set(pts_norm)) != 2 * q:
        return False, False

    cosets: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}
    for v in pts_norm:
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
            require(total % 2 == 0, "Coset plane sum must be even modulo 4")
            half_sum_mask |= (total // 2) << k
        span = {0}
        for c in plane:
            dc = diff_d[c]
            span |= {x ^ dc for x in span}
        if half_sum_mask in span:
            return True, False

    return True, True


def verify_c4_2_inverse_characterization() -> Dict[str, Any]:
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

    cex = [(0, 0), (2, 0), (1, 0), (3, 0), (0, 1), (2, 1), (1, 3), (3, 3)]
    cex_nec, cex_rep = check_c4b_repaired_inverse(cex, 2)
    cex_dp = verify_group_sequence((4, 4), "g", [(v, 1) for v in cex])
    require(cex_nec and (not cex_rep) and (not cex_dp["valid"]), "Counterexample check failed")
    require(total == 12870, "Expected 12870 eight-subsets of C_4^2")
    require(necessary_cnt == 144, "Expected 144 necessary-condition subsets")
    require(necessary_with_zero_quartet == 120, "Expected 120 necessary-only subsets with zero quartet")
    require(repaired_cnt == 24, "Expected 24 repaired-criterion subsets")
    require(harborth_free_cnt == 24, "Expected 24 Harborth-free subsets")
    require(exact_matches == 12870, "Repaired criterion did not match Harborth-free on all 12870 subsets")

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


def parse_witness_object(data: Any, *, source_name: str = "<witness>") -> Tuple[Tuple[int, ...], str, List[Tuple[Tuple[int, ...], int]], Optional[int]]:
    """Validate closed witness JSON object with strict integer enforcement."""
    require_strict_str(source_name, "source_name")
    if type(data) is not dict:
        raise ValueError(f"{source_name}: witness JSON root must be an object")

    allowed_keys = frozenset(("dims", "n", "r", "mode", "size", "length", "target_len", "terms"))
    extra = sorted(set(data.keys()) - allowed_keys)
    if extra:
        raise ValueError(f"{source_name}: unexpected witness keys {extra}")

    has_dims = "dims" in data
    has_nr = "n" in data or "r" in data
    if has_dims == has_nr:
        raise ValueError(f"{source_name}: witness must specify either 'dims' or both 'n' and 'r'")

    if has_dims:
        dims = _validate_dims(data["dims"])
    else:
        if "n" not in data or "r" not in data:
            raise ValueError(f"{source_name}: both 'n' and 'r' are required when 'dims' is omitted")
        n_val = require_strict_int(data["n"], f"{source_name}.n", lo=2)
        r_val = require_strict_int(data["r"], f"{source_name}.r", lo=1)
        dims = (n_val,) * r_val

    if "mode" not in data or "terms" not in data:
        raise ValueError(f"{source_name}: witness missing required 'mode' or 'terms'")
    mode = require_strict_str(data["mode"], f"{source_name}.mode")
    if mode not in ("s", "eta", "g"):
        raise ValueError(f"{source_name}: invalid mode {mode!r}")

    target_len: Optional[int] = None
    if "target_len" in data and data["target_len"] is not None:
        target_len = require_strict_int(data["target_len"], f"{source_name}.target_len", lo=1)

    raw_terms = data["terms"]
    if type(raw_terms) is not list:
        raise ValueError(f"{source_name}: 'terms' must be a list")
    term_keys = frozenset(("vec", "mult"))
    terms: List[Tuple[Tuple[int, ...], int]] = []
    total_mult = 0
    for idx, t_obj in enumerate(raw_terms):
        if type(t_obj) is not dict or frozenset(t_obj.keys()) != term_keys:
            raise ValueError(f"{source_name}: terms[{idx}] must be an object with exact keys 'vec', 'mult'")
        vec_t = _validate_vec(t_obj["vec"], dims, require_canonical=True)
        mult_v = require_strict_int(t_obj["mult"], f"{source_name}.terms[{idx}].mult", lo=0)
        terms.append((vec_t, mult_v))
        total_mult += mult_v

    if "size" in data:
        sz = require_strict_int(data["size"], f"{source_name}.size", lo=0)
        require(sz == total_mult, f"{source_name}: declared size does not match sum of multiplicities")
    if "length" in data:
        ln = require_strict_int(data["length"], f"{source_name}.length", lo=0)
        require(ln == total_mult, f"{source_name}: declared length does not match sum of multiplicities")

    return dims, mode, terms, target_len


def verify_witness_file(
    raw_path: str,
    *,
    bytes_cache: Optional[Dict[str, bytes]] = None,
) -> Dict[str, Any]:
    raw = read_regular_file_bytes(raw_path, bytes_cache=bytes_cache)
    data = parse_strict_json(raw, source_name=raw_path)
    dims, mode, terms, target_len = parse_witness_object(data, source_name=raw_path)
    return verify_group_sequence(dims, mode, terms, target_len=target_len)


def run_selftest() -> Dict[str, Any]:
    """Run always-on self-tests for verify_witnesses."""
    # 1. Valid C_4^2 witness
    valid_pts = [(x0, y0) for x0 in range(4) for y0 in (0, 1)]
    r_ok = verify_group_sequence((4, 4), "g", [(v, 1) for v in valid_pts])
    require(r_ok["valid"] is True and r_ok["length"] == 8, "Valid C_4^2 selftest failed")

    # 2. Invalid augmented witness
    r_bad = verify_group_sequence((4, 4), "g", [(v, 1) for v in valid_pts] + [((0, 2), 1)])
    require(r_bad["valid"] is False, "Invalid C_4^2 size-9 selftest was not rejected")

    # 3. Strict int checks (reject bool/float on public & private APIs)
    bad_calls = [
        lambda: lcm(True, 4),
        lambda: lcm(4.0, 2),
        lambda: encode_vec((True, 0), (4, 4)),
        lambda: build_add_table((4, 4.0), (0, 0)),
        lambda: verify_group_sequence((4, 4), "g", [((0, 0), True)]),
        lambda: verify_group_sequence((4, 4), "s", [((0, 0), 1)], target_len=4.0),
        lambda: verify_group_sequence((4, 4), "s", [((0, 0), 1)], reconstruct_on_fail=1),
        lambda: check_c4b_repaired_inverse(valid_pts, True),
        lambda: check_c4b_repaired_inverse([(True, 0)] + valid_pts[1:], 2),
    ]
    for idx, fn in enumerate(bad_calls):
        try:
            fn()
        except ValueError:
            pass
        else:
            raise ValueError(f"Selftest bad_calls[{idx}] did not raise ValueError")

    # 4. Raw path trailing slash and /. rejection
    with tempfile.TemporaryDirectory() as td:
        p = os.path.join(td, "w.json")
        obj = {"dims": [4, 4], "mode": "g", "size": 8, "terms": [{"vec": list(v), "mult": 1} for v in valid_pts]}
        with open(p, "w", encoding="utf-8") as f:
            f.write(dumps_strict_json(obj))
        r_file = verify_witness_file(p)
        require(r_file["valid"] is True, "Valid temp witness file failed")
        for bad_path in (p + "/", p + "/.", p + "/../w.json"):
            try:
                verify_witness_file(bad_path)
            except ValueError:
                pass
            else:
                raise ValueError(f"Bad raw path was not rejected: {bad_path!r}")

    return {"selftest": "PASS", "checks": 14}


def main(argv: Optional[List[str]] = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if len(args) == 1 and args[0] == "--selftest":
        res = run_selftest()
        print(dumps_strict_json(res, indent=2))
        return 0
    if len(args) != 1 or args[0].startswith("-"):
        print("Usage: verify_witnesses.py [--selftest | <witness.json>]", file=sys.stderr)
        return 2
    raw_path = args[0]
    res = verify_witness_file(raw_path)
    print(dumps_strict_json(res, indent=2))
    return 0 if res["valid"] else 1


if __name__ == "__main__":
    sys.exit(main())
