#!/usr/bin/env python3
"""
End-to-end verification suite for the repository (semantic checks first,
followed by release integrity checks reusing a single-read bytes_cache):
  1. Exact DP verification of all 13 serialized witness JSONs in witnesses/.
  2. Exhaustive quartet sum verification of Theorems 1 and 2 for b = 1..5
     (2,351,257 quartets, 0 zero-sum quartets).
  3. Pairwise-sum bijection verification on all 8 extremal product witnesses.
  4. Exhaustive verification of the repaired Theorem 1 affine-plane inverse
     characterization across all 12,870 eight-subsets of C_4^2.
  5. Exact semantic reconstruction and verification of all 10 DIMACS CNF files
     in certificates/ plus strict pure-RUP LRAT replay (576,473 RUP additions,
     586,254 deleted IDs, 0 RAT steps).
  6. Strict RFC 4180 CSV verification and cross-checking of data/records.csv
     and data/dead_end_ledger.csv.
  7. Thirteen hostile negative controls (5 witness/inverse + 4 CNF + 4 LRAT)
     mutated in memory and strictly rejected.
  8. Release integrity verification: zero-exclusion repository inventory,
     strict .git validation, closed-schema .zenodo.json with ORCID checksum,
     sorted LF-only SHA256SUMS, pinned IMMUTABLE_RELEASE_SHA256 digests, and
     full PNG structural/CRC/tRNS/zlib/scanline/palette/Pillow verification.
"""

import sys

sys.dont_write_bytecode = True

import gzip
import os
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

from release_guard import (
    DEAD_END_LEDGER_HEADERS,
    RECORDS_CSV_HEADERS,
    _adam7_pass_dims,
    _check_palette_bounds,
    _paeth_predictor,
    _unfilter_scanlines,
    _validate_git_ref_name,
    _validate_json_tree,
    build_minimal_png,
    decode_strict_utf8_lf,
    dumps_strict_json,
    parse_strict_csv,
    parse_strict_json,
    read_regular_file_bytes,
    require,
    require_strict_finite_real,
    require_strict_int,
    require_strict_str,
    resolve_existing_dir_path,
    split_lf_lines,
    validate_orcid,
    validate_png_bytes,
    validate_zenodo_json,
    verify_sha256sums_and_pins,
)
from verify_lrat import parse_cnf, verify_lrat, verify_lrat_lines
from verify_witnesses import (
    check_c4b_repaired_inverse,
    enumerate_product_quartets_b1_to_5,
    parse_witness_object,
    verify_c4_2_inverse_characterization,
    verify_group_sequence,
)

REPO_ROOT = os.path.dirname(_THIS_DIR)

EXPECTED_WITNESS_SPECS: Dict[str, Tuple[Tuple[int, ...], str, int, Optional[int]]] = {
    "egz_C6_4_C3_len116.json": ((6, 6, 6, 6, 3), "s", 116, 6),
    "harborth_C2_2_C4_2_size12.json": ((2, 2, 4, 4), "g", 12, None),
    "harborth_C2_2_C4_size6.json": ((2, 2, 4), "g", 6, None),
    "harborth_C2_3_C4_size8.json": ((2, 2, 2, 4), "g", 8, None),
    "harborth_C2_4_C4_size12.json": ((2, 2, 2, 2, 4), "g", 12, None),
    "harborth_C2_C4_1_size5.json": ((2, 4), "g", 5, None),
    "harborth_C2_C4_2_size10.json": ((2, 4, 4), "g", 10, None),
    "harborth_C2_C4_3_size20.json": ((2, 4, 4, 4), "g", 20, None),
    "harborth_C2_C4_4_size40.json": ((2, 4, 4, 4, 4), "g", 40, None),
    "harborth_C4_2_size8.json": ((4, 4), "g", 8, None),
    "harborth_C4_3_size16.json": ((4, 4, 4), "g", 16, None),
    "harborth_C4_4_size32.json": ((4, 4, 4, 4), "g", 32, None),
    "harborth_C4_5_size64.json": ((4, 4, 4, 4, 4), "g", 64, None),
}

EXPECTED_CERT_MAP: Dict[str, str] = {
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

EXPECTED_RECORDS_EXACT: Dict[str, str] = {
    "g(C_4^b) (all b>=3)": "2^(b+1)+1 (Exact)",
    "g(C_4^3)": "17 (Exact)",
    "g(C_4^4)": "33 (Exact)",
    "g(C_4^5)": "65 (Exact)",
    "g(C_2+C_4^b) (all b>=2)": "5*2^(b-1)+1 (Exact)",
    "g(C_2+C_4^2)": "11 (Exact)",
    "g(C_2+C_4^3)": "21 (Exact)",
    "g(C_2+C_4^4)": "41 (Exact)",
    "g(C_2^2+C_4)": "7 (Exact)",
    "g(C_2^3+C_4)": "9 (Exact)",
    "g(C_2^4+C_4)": "13 (Exact)",
    "g(C_2^2+C_4^2)": "13 (Exact)",
    "A_6(C_6^4+C_3)": ">= 116",
    "s(C_6^9)": ">= 3041",
    "eta(C_6^9)": ">= 3036",
}


def verify_all_witnesses(
    repo_root: str = REPO_ROOT,
    *,
    bytes_cache: Optional[Dict[str, bytes]] = None,
    quiet: bool = False,
) -> Dict[str, Any]:
    root = resolve_existing_dir_path(repo_root)
    if not quiet:
        print("=== 1. EXACT DP VERIFICATION OF ALL 13 WITNESSES ===")
    wdir = resolve_existing_dir_path(os.path.join(root, "witnesses"))
    actual_names = sorted(os.listdir(wdir))
    expected_names = sorted(EXPECTED_WITNESS_SPECS.keys())
    require(
        actual_names == expected_names,
        f"Witness file set mismatch: found {len(actual_names)} files, expected {len(expected_names)}",
    )
    results: Dict[str, Any] = {}
    for name in expected_names:
        path = os.path.join(wdir, name)
        raw = read_regular_file_bytes(path, bytes_cache=bytes_cache)
        data = parse_strict_json(raw, source_name=f"witnesses/{name}")
        dims, mode, terms, target_len = parse_witness_object(data, source_name=f"witnesses/{name}")
        exp_dims, exp_mode, exp_len, exp_tlen = EXPECTED_WITNESS_SPECS[name]
        require(dims == exp_dims, f"Witness {name} dims mismatch")
        require(mode == exp_mode, f"Witness {name} mode mismatch")
        require(target_len == exp_tlen, f"Witness {name} target_len mismatch")
        res = verify_group_sequence(dims, mode, terms, target_len=target_len)
        require(res["valid"] is True, f"Witness failed mathematical DP verification: {name}")
        require(res["length"] == exp_len, f"Witness {name} length mismatch")
        if not quiet:
            print(
                f"  [PASS] {name}: len={res['length']}, reachable={res['reachable_L_sums']}/{res['group_size']}, "
                f"{res['bound_proven']} ({res['elapsed_sec']:.4f}s)"
            )
        results[name] = res
    return results


def verify_quartets_and_bijections(
    repo_root: str = REPO_ROOT,
    *,
    bytes_cache: Optional[Dict[str, bytes]] = None,
    quiet: bool = False,
) -> Dict[str, Any]:
    root = resolve_existing_dir_path(repo_root)
    if not quiet:
        print("\n=== 2. EXHAUSTIVE QUARTET CHECK (b = 1..5) AND PAIRWISE-SUM BIJECTIONS ===")
    qres = enumerate_product_quartets_b1_to_5()
    require(qres["total_quartets"] == 2351257, "Unexpected quartet total")
    require(qres["zero_sum_quartets"] == 0, "Non-zero count of zero-sum quartets")
    if not quiet:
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
        raw = read_regular_file_bytes(os.path.join(root, "witnesses", fn), bytes_cache=bytes_cache)
        d = parse_strict_json(raw, source_name=f"witnesses/{fn}")
        dims, _, terms, _ = parse_witness_object(d, source_name=f"witnesses/{fn}")
        vecs = [v for v, _ in terms]
        cosets: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}
        for v in vecs:
            c = tuple(v[i] % 2 for i in range(a, a + b))
            cosets.setdefault(c, []).append(v)
        sums: List[Tuple[int, ...]] = []
        for lst in cosets.values():
            for i in range(len(lst)):
                for j in range(i + 1, len(lst)):
                    s = tuple((lst[i][k] + lst[j][k]) % dims[k] for k in range(a + b))
                    for k in range(a, a + b):
                        require(s[k] % 2 == 0, f"Intra-coset sum not in 2G for {label}")
                    sums.append(s)
        m_size = 1 << (a + b)
        require(len(sums) == len(set(sums)) == m_size, f"Bijection check failed for {label}")
        if not quiet:
            print(f"  [PASS] Bijection onto M for {label}: {len(set(sums))}/{m_size} distinct intra-coset sums")

    if not quiet:
        print("\n=== 3. REPAIRED THEOREM 1 INVERSE CHARACTERIZATION ON C_4^2 (12,870 SUBSETS) ===")
    inv = verify_c4_2_inverse_characterization()
    if not quiet:
        print(
            f"  [PASS] C_4^2 exhaustive check: {inv['total_8_subsets']:,} 8-subsets, "
            f"{inv['necessary_only_pass']} meet necessary (i)+(ii) ({inv['necessary_but_has_zero_quartet']} have zero-sum quartet), "
            f"{inv['repaired_criterion_pass']} meet repaired (i)+(ii)+(iii) == {inv['harborth_free_count']} Harborth-free "
            f"({inv['elapsed_sec']:.2f}s)"
        )
    return {"quartets": qres, "inverse": inv}


def reconstruct_expected_cnf(
    dims: Sequence[int],
    K: int,
    true_vecs: Sequence[Sequence[int]],
    false_ids: Sequence[int],
) -> Tuple[int, List[List[int]], int, int]:
    """Independently reconstruct the exact CNF clause list from group semantics."""
    if type(dims) not in (tuple, list) or len(dims) < 1:
        raise ValueError("dims must be a non-empty tuple or list of strict ints >= 2")
    dims_t = tuple(require_strict_int(d, f"dims[{i}]", lo=2) for i, d in enumerate(dims))
    require_strict_int(K, "K", lo=1)
    if type(true_vecs) not in (list, tuple):
        raise ValueError("true_vecs must be a list or tuple")
    if type(false_ids) not in (list, tuple):
        raise ValueError("false_ids must be a list or tuple")

    r = len(dims_t)
    G = 1
    strides: List[int] = []
    for d in dims_t:
        strides.append(G)
        G *= d

    def enc(v: Sequence[int]) -> int:
        if type(v) not in (list, tuple) or len(v) != r:
            raise ValueError("Vector does not match group rank")
        total = 0
        for i in range(r):
            ci = require_strict_int(v[i], f"vec[{i}]", lo=0, hi=dims_t[i] - 1)
            total += ci * strides[i]
        return total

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

    false_norm: List[int] = [require_strict_int(fid, "false_id", lo=0, hi=G - 1) for fid in false_ids]
    false_set = set(false_norm)
    active = [a for a in range(G) if a not in false_set]
    require(K <= len(active), "K exceeds active group elements")

    clauses: List[List[int]] = []
    for v in true_vecs:
        clauses.append([enc(v) + 1])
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


def verify_cnf_exact(
    cnf_path: str,
    dims: Sequence[int],
    K: int,
    true_vecs: Sequence[Sequence[int]],
    *,
    bytes_cache: Optional[Dict[str, bytes]] = None,
) -> Dict[str, int]:
    if type(dims) not in (tuple, list) or len(dims) < 1:
        raise ValueError("dims must be a non-empty tuple or list of strict ints >= 2")
    dims_t = tuple(require_strict_int(d, f"dims[{i}]", lo=2) for i, d in enumerate(dims))
    require_strict_int(K, "K", lo=1)
    G = 1
    for d in dims_t:
        G *= d
    nvars, db = parse_cnf(cnf_path, bytes_cache=bytes_cache)
    false_ids = sorted(-cl[0] - 1 for cl in db.values() if len(cl) == 1 and cl[0] < 0 and -cl[0] <= G)
    exp_nvars, exp_clauses, quad_cnt, card_cnt = reconstruct_expected_cnf(dims_t, K, true_vecs, false_ids)
    require(nvars == exp_nvars, f"Variable count mismatch in {cnf_path}")
    got_ms = sorted(tuple(cl) for cl in db.values())
    exp_ms = sorted(tuple(cl) for cl in exp_clauses)
    require(got_ms == exp_ms, f"Clause multiset mismatch in {cnf_path}")
    return {
        "nvars": nvars,
        "total_clauses": len(db),
        "pos_units": len(true_vecs),
        "neg_units": len(false_ids),
        "quad_clauses": quad_cnt,
        "card_clauses": card_cnt,
    }


def _validate_manifest_object(manifest: Any) -> Dict[str, Dict[str, Any]]:
    if type(manifest) is not dict:
        raise ValueError("certificates/manifest.json must be a JSON object")
    if set(manifest.keys()) != set(EXPECTED_CERT_MAP.keys()):
        raise ValueError("certificates/manifest.json entry keys mismatch")
    required_entry_keys = frozenset(
        (
            "dims",
            "K",
            "G",
            "active",
            "quad_clauses",
            "total_vars",
            "total_clauses",
            "true_vecs",
            "false_count",
            "solve_sec",
            "lrat_bytes",
        )
    )
    for name, meta in manifest.items():
        if type(meta) is not dict or frozenset(meta.keys()) != required_entry_keys:
            raise ValueError(f"certificates/manifest.json entry {name} has unexpected schema")
        if type(meta["dims"]) is not list or len(meta["dims"]) < 1:
            raise ValueError(f"manifest[{name}].dims must be a non-empty list")
        dim_prod = 1
        for idx, d in enumerate(meta["dims"]):
            dv = require_strict_int(d, f"manifest[{name}].dims[{idx}]", lo=2)
            dim_prod *= dv
        for field in ("K", "G", "active", "quad_clauses", "total_vars", "total_clauses", "false_count", "lrat_bytes"):
            require_strict_int(meta[field], f"manifest[{name}].{field}", lo=0)
        require(meta["G"] == dim_prod, f"manifest[{name}].G != product(dims)")
        require(
            meta["active"] == meta["G"] - meta["false_count"],
            f"manifest[{name}].active != G - false_count",
        )
        require(meta["lrat_bytes"] >= 1, f"manifest[{name}].lrat_bytes must be positive")
        solve_sec = require_strict_finite_real(meta["solve_sec"], f"manifest[{name}].solve_sec")
        require(solve_sec >= 0.0, f"manifest[{name}].solve_sec must be non-negative")
        if type(meta["true_vecs"]) is not list:
            raise ValueError(f"manifest[{name}].true_vecs must be a list")
        for v in meta["true_vecs"]:
            if type(v) is not list or len(v) != len(meta["dims"]):
                raise ValueError(f"manifest[{name}].true_vecs contains invalid vector")
            for ci, di in zip(v, meta["dims"]):
                require_strict_int(ci, "true_vec coord", lo=0, hi=di - 1)
    return manifest


def verify_all_certificates(
    repo_root: str = REPO_ROOT,
    *,
    bytes_cache: Optional[Dict[str, bytes]] = None,
    quiet: bool = False,
) -> Dict[str, int]:
    root = resolve_existing_dir_path(repo_root)
    if not quiet:
        print("\n=== 4. EXACT CNF SEMANTIC CHECK + STRICT PURE-RUP LRAT REPLAY (10/10) ===")
    manifest_path = os.path.join(root, "certificates", "manifest.json")
    manifest_raw = read_regular_file_bytes(manifest_path, bytes_cache=bytes_cache)
    manifest = _validate_manifest_object(
        parse_strict_json(manifest_raw, source_name="certificates/manifest.json")
    )

    tot_clauses = 0
    tot_quads = 0
    tot_card = 0
    tot_pos = 0
    tot_neg = 0
    tot_rup = 0
    tot_del = 0
    tot_hints = 0
    tot_rat = 0

    for name, base in EXPECTED_CERT_MAP.items():
        meta = manifest[name]
        cnf = os.path.join(root, "certificates", f"{base}.cnf")
        lrat = os.path.join(root, "certificates", f"{base}.lrat.gz")
        dims_t = tuple(meta["dims"])
        k_val = require_strict_int(meta["K"], f"manifest[{name}].K", lo=1)
        cinfo = verify_cnf_exact(cnf, dims_t, k_val, meta["true_vecs"], bytes_cache=bytes_cache)
        require(cinfo["nvars"] == meta["total_vars"], f"Manifest total_vars mismatch for {name}")
        require(cinfo["total_clauses"] == meta["total_clauses"], f"Manifest total_clauses mismatch for {name}")
        require(cinfo["quad_clauses"] == meta["quad_clauses"], f"Manifest quad_clauses mismatch for {name}")
        require(cinfo["neg_units"] == meta["false_count"], f"Manifest false_count mismatch for {name}")

        lres = verify_lrat(cnf, lrat, bytes_cache=bytes_cache)
        require(lres["valid"] is True, f"LRAT verification failed for {name}")
        require(lres["rat_steps"] == 0, f"Unexpected RAT step in {name}")

        tot_clauses += cinfo["total_clauses"]
        tot_quads += cinfo["quad_clauses"]
        tot_card += cinfo["card_clauses"]
        tot_pos += cinfo["pos_units"]
        tot_neg += cinfo["neg_units"]
        tot_rup += lres["added_clauses"]
        tot_del += lres["deleted_clauses"]
        tot_hints += lres["total_hints"]
        tot_rat += lres["rat_steps"]
        if not quiet:
            print(
                f"  [PASS] {name:18s} clauses={cinfo['total_clauses']:5d} "
                f"(quads={cinfo['quad_clauses']:5d}, card={cinfo['card_clauses']:4d}) "
                f"RUP={lres['added_clauses']:6d} del={lres['deleted_clauses']:6d} "
                f"RAT={lres['rat_steps']} ({lres['elapsed_sec']:.3f}s)"
            )

    require(tot_clauses == 45853, "Expected 45853 total CNF clauses")
    require(tot_quads == 39544, "Expected 39544 total quartet clauses")
    require(tot_card == 6170, "Expected 6170 total cardinality clauses")
    require(tot_pos == 29 and tot_neg == 110, "Unexpected unit anchor counts")
    require(tot_rup == 576473, "Expected 576473 total pure-RUP additions")
    require(tot_del == 586254, "Expected 586254 total deleted IDs")
    require(tot_hints == 12955358, "Expected 12955358 total propagation hints")
    require(tot_rat == 0, "Expected 0 RAT steps")
    if not quiet:
        print(
            f"  [TOTALS] 10/10 CNFs ({tot_clauses:,} clauses: {tot_pos} pos + {tot_neg} neg + "
            f"{tot_quads:,} quads + {tot_card:,} card), 10/10 LRAT proofs "
            f"({tot_rup:,} pure-RUP additions, {tot_del:,} deletions, {tot_hints:,} hints, {tot_rat} RAT)"
        )
    return {
        "tot_clauses": tot_clauses,
        "tot_quads": tot_quads,
        "tot_card": tot_card,
        "tot_pos": tot_pos,
        "tot_neg": tot_neg,
        "tot_rup": tot_rup,
        "tot_del": tot_del,
        "tot_hints": tot_hints,
        "tot_rat": tot_rat,
    }


def verify_csv_tables(
    repo_root: str = REPO_ROOT,
    *,
    bytes_cache: Optional[Dict[str, bytes]] = None,
    quiet: bool = False,
) -> Dict[str, Any]:
    root = resolve_existing_dir_path(repo_root)
    if not quiet:
        print("\n=== 5. STRICT RFC 4180 CSV VERIFICATION (records.csv + dead_end_ledger.csv) ===")

    rec_raw = read_regular_file_bytes(
        os.path.join(root, "data", "records.csv"), bytes_cache=bytes_cache
    )
    rec_rows = parse_strict_csv(rec_raw, RECORDS_CSV_HEADERS, source_name="data/records.csv")
    require(len(rec_rows) == 15, f"Expected 15 rows in data/records.csv, got {len(rec_rows)}")

    rec_map: Dict[str, Dict[str, str]] = {}
    for row in rec_rows:
        key = row["constant"]
        require(key not in rec_map, f"Duplicate constant in data/records.csv: {key}")
        rec_map[key] = row

    require(
        set(rec_map.keys()) == set(EXPECTED_RECORDS_EXACT.keys()),
        "data/records.csv constant rows do not match expected release dataset",
    )
    for const_key, exp_val in EXPECTED_RECORDS_EXACT.items():
        require(
            rec_map[const_key]["certified_result"] == exp_val,
            f"data/records.csv certified_result mismatch for {const_key}",
        )

    led_raw = read_regular_file_bytes(
        os.path.join(root, "data", "dead_end_ledger.csv"), bytes_cache=bytes_cache
    )
    led_rows = parse_strict_csv(led_raw, DEAD_END_LEDGER_HEADERS, source_name="data/dead_end_ledger.csv")
    require(len(led_rows) == 25, f"Expected 25 rows in data/dead_end_ledger.csv, got {len(led_rows)}")
    seen_ledger_rows = set()
    for idx, row in enumerate(led_rows, start=2):
        row_sig = tuple(row[h] for h in DEAD_END_LEDGER_HEADERS)
        require(row_sig not in seen_ledger_rows, f"Duplicate row in data/dead_end_ledger.csv at line {idx}")
        seen_ledger_rows.add(row_sig)

    if not quiet:
        print(f"  [PASS] data/records.csv: {len(rec_rows)} rows, exact headers & certified constants verified")
        print(f"  [PASS] data/dead_end_ledger.csv: {len(led_rows)} rows, exact headers verified")
    return {"records_rows": len(rec_rows), "ledger_rows": len(led_rows), "records": rec_rows}


def run_hostile_negative_controls(
    repo_root: str = REPO_ROOT,
    *,
    bytes_cache: Optional[Dict[str, bytes]] = None,
    quiet: bool = False,
) -> int:
    root = resolve_existing_dir_path(repo_root)
    if not quiet:
        print("\n=== 6. HOSTILE NEGATIVE CONTROLS (13/13 MUST BE REJECTED) ===")
    rejected = 0

    # --- 5 Witness / Inverse Controls ---
    raw_c42 = read_regular_file_bytes(
        os.path.join(root, "witnesses", "harborth_C4_2_size8.json"), bytes_cache=bytes_cache
    )
    d = parse_strict_json(raw_c42, source_name="witnesses/harborth_C4_2_size8.json")
    _, _, terms_c42, _ = parse_witness_object(d, source_name="witnesses/harborth_C4_2_size8.json")

    # 1. Duplicate replacement in Harborth witness
    try:
        verify_group_sequence((4, 4), "g", terms_c42[:-1] + [terms_c42[0]])
        raise RuntimeError("Control 1 was not rejected")
    except ValueError:
        rejected += 1
        if not quiet:
            print("  [REJECTED 1/13] Duplicate element in Harborth witness")

    # 2. Add (0, 2) to C_4^2 size-8 witness -> zero-sum quartet
    res2 = verify_group_sequence((4, 4), "g", terms_c42 + [((0, 2), 1)])
    require(res2["valid"] is False, "Control 2 was not rejected")
    rejected += 1
    if not quiet:
        print(f"  [REJECTED 2/13] Augmented C_4^2 size-9 set -> zero-sum {res2['witness_zero_sum']}")

    # 3. Out-of-range coordinate
    try:
        verify_group_sequence((4, 4), "g", terms_c42[:-1] + [((4, 0), 1)])
        raise RuntimeError("Control 3 was not rejected")
    except ValueError:
        rejected += 1
        if not quiet:
            print("  [REJECTED 3/13] Out-of-range coordinate in witness")

    # 4. Extra tagged zero in lifted C_6^4 + C_3 length-116 sequence -> length 117 fails
    raw_egz = read_regular_file_bytes(
        os.path.join(root, "witnesses", "egz_C6_4_C3_len116.json"), bytes_cache=bytes_cache
    )
    d_egz = parse_strict_json(raw_egz, source_name="witnesses/egz_C6_4_C3_len116.json")
    _, _, terms_116, _ = parse_witness_object(d_egz, source_name="witnesses/egz_C6_4_C3_len116.json")
    mut_117 = list(terms_116)
    for i, (v, m) in enumerate(mut_117):
        if v == (0, 0, 0, 0, 1):
            mut_117[i] = (v, m + 1)
            break
    res4 = verify_group_sequence((6, 6, 6, 6, 3), "s", mut_117, target_len=6)
    require(res4["valid"] is False, "Control 4 was not rejected")
    rejected += 1
    if not quiet:
        print(f"  [REJECTED 4/13] Lifted C_6^4+C_3 len-117 sequence -> zero-sum {res4['witness_zero_sum']}")

    # 5. False inverse counterexample in C_4^2 fails repaired criterion and DP
    cex = [(0, 0), (2, 0), (1, 0), (3, 0), (0, 1), (2, 1), (1, 3), (3, 3)]
    nec_ok, rep_ok = check_c4b_repaired_inverse(cex, 2)
    res5 = verify_group_sequence((4, 4), "g", [(v, 1) for v in cex])
    require(nec_ok and (not rep_ok) and (not res5["valid"]), "Control 5 was not rejected")
    rejected += 1
    if not quiet:
        print(f"  [REJECTED 5/13] C_4^2 false-converse counterexample -> zero-sum {res5['witness_zero_sum']}")

    # --- 4 Formula Semantic Controls (in-memory mutations on g_C2_2_C4_K7.cnf) ---
    cnf_k7 = os.path.join(root, "certificates", "g_C2_2_C4_K7.cnf")
    nvars_k7, db_k7 = parse_cnf(cnf_k7, bytes_cache=bytes_cache)
    _, exp_clauses, _, _ = reconstruct_expected_cnf((2, 2, 4), 7, [(0, 0, 0)], [])
    exp_ms = sorted(tuple(c) for c in exp_clauses)

    # 6. Flip anchor sign [1] -> [-1]
    mut6 = {k: list(v) for k, v in db_k7.items()}
    mut6[1] = [-mut6[1][0]]
    require(sorted(tuple(c) for c in mut6.values()) != exp_ms, "Control 6 was not rejected")
    rejected += 1
    if not quiet:
        print("  [REJECTED 6/13] CNF mutation: flipped anchor unit sign")

    # 7. Flip one literal sign in a quartet clause
    mut7 = {k: list(v) for k, v in db_k7.items()}
    q_cid = next(k for k, v in mut7.items() if len(v) == 4)
    mut7[q_cid][0] = -mut7[q_cid][0]
    require(sorted(tuple(c) for c in mut7.values()) != exp_ms, "Control 7 was not rejected")
    rejected += 1
    if not quiet:
        print("  [REJECTED 7/13] CNF mutation: flipped quartet clause literal sign")

    # 8. Flip one literal sign in an auxiliary totalizer clause
    mut8 = {k: list(v) for k, v in db_k7.items()}
    t_cid = next(k for k, v in mut8.items() if len(v) == 3 and abs(v[0]) > 16)
    mut8[t_cid][0] = -mut8[t_cid][0]
    require(sorted(tuple(c) for c in mut8.values()) != exp_ms, "Control 8 was not rejected")
    rejected += 1
    if not quiet:
        print("  [REJECTED 8/13] CNF mutation: flipped auxiliary totalizer clause sign")

    # 9. Flip root threshold unit sign
    mut9 = {k: list(v) for k, v in db_k7.items()}
    r_cid = max(mut9.keys())
    mut9[r_cid] = [-mut9[r_cid][0]]
    require(sorted(tuple(c) for c in mut9.values()) != exp_ms, "Control 9 was not rejected")
    rejected += 1
    if not quiet:
        print("  [REJECTED 9/13] CNF mutation: flipped root threshold unit sign")

    # --- 4 LRAT Proof Controls (in-memory mutations on g_C2_2_C4_K7.lrat.gz) ---
    lrat_k7 = os.path.join(root, "certificates", "g_C2_2_C4_K7.lrat.gz")
    raw_lrat_k7 = read_regular_file_bytes(lrat_k7, bytes_cache=bytes_cache)
    lrat_text = decode_strict_utf8_lf(
        gzip.decompress(raw_lrat_k7), require_trailing_lf=False, source_name=lrat_k7
    )
    orig_lines = split_lf_lines(lrat_text)

    add_idx = next(i for i, ln in enumerate(orig_lines) if len(ln.split()) >= 2 and ln.split()[1] != "d")

    # 10. Flip one added literal in first addition line
    lines10 = list(orig_lines)
    toks = lines10[add_idx].split()
    toks[1] = str(-int(toks[1]))
    lines10[add_idx] = " ".join(toks)
    r10 = verify_lrat_lines(nvars_k7, db_k7, lines10)
    require(r10["valid"] is False, "Control 10 was not rejected")
    rejected += 1
    if not quiet:
        print(f"  [REJECTED 10/13] LRAT mutation: altered added literal ({r10['reason']})")

    # 11. Self-referential hint
    lines11 = list(orig_lines)
    toks = lines11[add_idx].split()
    z1 = toks.index("0", 1)
    toks[z1 + 1] = toks[0]
    lines11[add_idx] = " ".join(toks)
    r11 = verify_lrat_lines(nvars_k7, db_k7, lines11)
    require(r11["valid"] is False, "Control 11 was not rejected")
    rejected += 1
    if not quiet:
        print(f"  [REJECTED 11/13] LRAT mutation: self-referential hint ({r11['reason']})")

    # 12. Remove final conflict hint
    lines12 = list(orig_lines)
    toks = lines12[add_idx].split()
    z1 = toks.index("0", 1)
    z2 = toks.index("0", z1 + 1)
    del toks[z2 - 1]
    lines12[add_idx] = " ".join(toks)
    r12 = verify_lrat_lines(nvars_k7, db_k7, lines12)
    require(r12["valid"] is False, "Control 12 was not rejected")
    rejected += 1
    if not quiet:
        print(f"  [REJECTED 12/13] LRAT mutation: dropped conflict hint ({r12['reason']})")

    # 13. Negative (RAT) hint rejected in pure-RUP mode
    lines13 = list(orig_lines)
    toks = lines13[add_idx].split()
    z1 = toks.index("0", 1)
    toks[z1 + 1] = "-" + toks[z1 + 1]
    lines13[add_idx] = " ".join(toks)
    r13 = verify_lrat_lines(nvars_k7, db_k7, lines13)
    require(r13["valid"] is False, "Control 13 was not rejected")
    rejected += 1
    if not quiet:
        print(f"  [REJECTED 13/13] LRAT mutation: negative RAT hint ({r13['reason']})")

    require(rejected == 13, "Expected exactly 13 rejected hostile controls")
    return rejected


def verify_semantic_suite(
    repo_root: str = REPO_ROOT,
    *,
    bytes_cache: Optional[Dict[str, bytes]] = None,
    quiet: bool = False,
) -> Dict[str, Any]:
    """Run all semantic/mathematical verifications first using the shared bytes_cache."""
    cache = {} if bytes_cache is None else bytes_cache
    witnesses = verify_all_witnesses(repo_root, bytes_cache=cache, quiet=quiet)
    qb = verify_quartets_and_bijections(repo_root, bytes_cache=cache, quiet=quiet)
    certs = verify_all_certificates(repo_root, bytes_cache=cache, quiet=quiet)
    csvs = verify_csv_tables(repo_root, bytes_cache=cache, quiet=quiet)
    rejected = run_hostile_negative_controls(repo_root, bytes_cache=cache, quiet=quiet)
    return {
        "witnesses": witnesses,
        "quartets_and_inverse": qb,
        "certificates": certs,
        "csvs": csvs,
        "hostile_controls_rejected": rejected,
    }


def verify_release_integrity(
    repo_root: str = REPO_ROOT,
    *,
    bytes_cache: Optional[Dict[str, bytes]] = None,
    quiet: bool = False,
) -> Dict[str, Any]:
    """Run release integrity checks reusing single-read bytes_cache."""
    cache = {} if bytes_cache is None else bytes_cache
    if not quiet:
        print("\n=== 7. RELEASE INTEGRITY (INVENTORY, .git, .zenodo.json, SHA256SUMS, PINS, PNGs) ===")
    res = verify_sha256sums_and_pins(repo_root, bytes_cache=cache)
    if not quiet:
        print(
            f"  [PASS] Inventory: {res['inventory_dirs']} dirs, {res['inventory_files']} files; "
            f"SHA256SUMS: {res['sha256sums_verified']}; immutable pins: {res['immutable_pins_verified']}; "
            f".zenodo.json={res['zenodo_version']}; PNGs verified={len(res['png_verified'])}"
        )
    return res


def run_selftest() -> Dict[str, Any]:
    """Run fast always-on self-tests covering guards, parsers, PNG rules, git refs, and helpers."""
    # 1. Strict int bounds/bool/float checks
    for fn in (
        lambda: require_strict_int(True, "x"),
        lambda: require_strict_int(1.0, "x"),
        lambda: require_strict_int(1, "x", lo=False),
        lambda: require_strict_int(1, "x", hi=True),
        lambda: require_strict_int(1, "x", max_digits=True),
        lambda: require_strict_int(1000, "x", max_digits=3),
        lambda: _paeth_predictor(True, 0, 0),
        lambda: _adam7_pass_dims(10, 10, False),
        lambda: _unfilter_scanlines(b"\x00\x00\x00\x00", 1, 1, True),
        lambda: _check_palette_bounds([[0]], 1, 8, 2),
        lambda: _validate_json_tree({}, max_depth=True),
        lambda: reconstruct_expected_cnf((2, 2, 4), True, [(0, 0, 0)], []),
    ):
        try:
            fn()
        except ValueError:
            pass
        else:
            raise ValueError("Expected ValueError in strict-type selftest")

    # 2. Strict JSON rejections
    for bad_json in (
        '{"a": NaN}',
        '{"a": Infinity}',
        '{"a": -Infinity}',
        '{"a": -0}',
        '{"a": -0.0}',
        '{"a": 1e500}',
        '{"a": 1e-400}',
        '{"a": 1, "a": 2}',
        '{"a": "\x01"}',
    ):
        try:
            parse_strict_json(bad_json)
        except ValueError:
            pass
        else:
            raise ValueError(f"Bad JSON was not rejected: {bad_json!r}")

    # 3. ORCID ISO 7064 MOD 11-2
    validate_orcid("0009-0002-3379-4540")
    for bad_orcid in ("0009-0002-3379-4541", "0009-0002-3379-4540\n"):
        try:
            validate_orcid(bad_orcid)
        except ValueError:
            pass
        else:
            raise ValueError(f"Bad ORCID was not rejected: {bad_orcid!r}")

    # 4. Strict RFC 4180 CSV rejections
    for bad_csv in (
        'a,b\nex"act,3\n',
        'a,b\n"unclosed,3\n',
        'a,b\n"ok"trail,3\n',
        'a,b\n"multi\nline",3\n',
        'b,a\n1,2\n',
    ):
        try:
            parse_strict_csv(bad_csv, ("a", "b"))
        except ValueError:
            pass
        else:
            raise ValueError(f"Bad CSV was not rejected: {bad_csv!r}")

    # 5. PNG structural + unknown critical chunk + tRNS rules
    good_png = build_minimal_png(2, 2, bit_depth=8, color_type=2)
    validate_png_bytes(good_png, expected_size=(2, 2))
    # Unknown critical chunk ABCD
    bad_crit = build_minimal_png(2, 2, bit_depth=8, color_type=2, extra_chunks_before_idat=[(b"ABCD", b"")])
    # tRNS before PLTE
    bad_trns_order = build_minimal_png(
        2, 2, bit_depth=8, color_type=3,
        plte=b"\x00\x00\x00",
        extra_chunks_before_idat=[(b"tRNS", b"\xff")],
    )
    # tRNS sample >= 2**bit_depth for color_type=0 (bit_depth=4 -> max 15, sample=16)
    bad_trns_gray = build_minimal_png(2, 2, bit_depth=4, color_type=0, trns=b"\x00\x10")
    # tRNS forbidden on color_type=6
    bad_trns_rgba = build_minimal_png(2, 2, bit_depth=8, color_type=6, trns=b"\x00\x00")
    for label, blob in (
        ("ABCD", bad_crit),
        ("tRNS_before_PLTE", bad_trns_order),
        ("tRNS_gray_oob", bad_trns_gray),
        ("tRNS_rgba", bad_trns_rgba),
    ):
        try:
            validate_png_bytes(blob)
        except ValueError:
            pass
        else:
            raise ValueError(f"Bad PNG ({label}) was not rejected")

    # 6. Git ref validation
    _validate_git_ref_name("refs/heads/main")
    for bad_ref in ("refs/heads/main.", "refs/heads/main.lock", "refs/heads/a..b", "refs/heads/main\n"):
        try:
            _validate_git_ref_name(bad_ref)
        except ValueError:
            pass
        else:
            raise ValueError(f"Bad git ref was not rejected: {bad_ref!r}")

    return {"selftest": "PASS", "checks": 36}


def main(argv: Optional[List[str]] = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if len(args) == 1 and args[0] == "--selftest":
        res = run_selftest()
        print(dumps_strict_json(res, indent=2))
        return 0

    repo_root = REPO_ROOT
    if len(args) == 2 and args[0] == "--repo-root":
        repo_root = args[1]
    elif len(args) != 0:
        print("Usage: verify_all.py [--selftest | --repo-root <dir>]", file=sys.stderr)
        return 2

    t0 = time.perf_counter()
    bytes_cache: Dict[str, bytes] = {}
    sem = verify_semantic_suite(repo_root, bytes_cache=bytes_cache, quiet=False)
    verify_release_integrity(repo_root, bytes_cache=bytes_cache, quiet=False)
    dt = time.perf_counter() - t0
    print(
        f"\nALL VERIFICATION CHECKS PASSED 100% "
        f"({sem['hostile_controls_rejected']}/13 hostile controls rejected, "
        f"{len(bytes_cache)} files verified via single-read cache, {dt:.2f}s total)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
