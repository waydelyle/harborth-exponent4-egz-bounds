# Exact Harborth Constants for Exponent-4 Abelian Groups (`C_4^b`, `C_2 + C_4^b`) and Secondary EGZ Bounds for `C_6^9`

Self-contained proofs, explicit extremal witnesses, symmetry-broken DIMACS CNF encodings, pure-RUP LRAT UNSAT certificates, and standalone verification scripts for exact Harborth constants of finite abelian groups of exponent 4, together with a secondary Lift Lemma witness for `A_6(C_6^4 + C_3) >= 116` implying lower bounds on `s(C_6^9)` and `eta(C_6^9)`.

## Main Results

Following Gao and Thangadurai (2004, *JCTA* 107, Definition 1), for a finite abelian group `G` of exponent `exp(G)`, the **Harborth constant** `g(G)` is the smallest integer `k` such that every `k`-element subset of `G` (distinct elements) contains a zero-sum subset of cardinality `exp(G)`.

1. **Theorem 1 (Homocyclic 4-groups `C_4^b`, all `b >= 1`):**
   ```
   g(C_4^b) = 2^(b+1) + 1   for every integer b >= 1.
   ```
   Previously known in print for `b = 1` (`g(C_4) = 5`) and `b = 2` (`g(C_4^2) = 9`, Gao and Thangadurai 2004, Theorem 4.2). For `b >= 3`, the exact value does not appear in the literature surveyed; the standard bounds of Kemnitz (1983) and Harborth (1973) left the interval `[2^(b+1) + 1, 3 * 2^b + 1]`. Every Harborth-free subset `S subset C_4^b` of maximum cardinality `2^(b+1)` necessarily satisfies two conditions: (i) `|S cap C_c| = 2` for every coset `C_c` of `2C_4^b`, and (ii) its `2^b` intra-coset pair sums form a bijection onto `2C_4^b`. Conditions (i) and (ii) are **not sufficient** on their own (in `C_4^2`, 120 of the 144 eight-subsets meeting (i) and (ii) contain a zero-sum quartet); adding an explicit affine 2-plane non-span condition (iii) yields an exact necessary-and-sufficient characterization (see [paper/MANUSCRIPT.md](paper/MANUSCRIPT.md), Theorem 1B).

2. **Theorem 2 (`C_2 + C_4^b`, all `b >= 1`):**
   ```
   g(C_2 + C_4^b) = 5 * 2^(b-1) + 1   for every integer b >= 1.
   ```
   Previously known in print for `b = 1` (`g(C_2 + C_4) = 6`, Marchan, Ordaz, Ramos, and Schmid 2013, `arXiv:1308.3315`). Closes the prior sequence upper bound `s(C_2 + C_4^b) = 2^(b+2) + 1` (Edel, Elsholtz, Geroldinger, Kubertin, and Rackham 2007, *Quarterly J. Math.* 58) for all `b >= 2` (e.g., `g(C_2 + C_4^2) = 11` vs prior UB `17`; `g(C_2 + C_4^3) = 21` vs prior UB `33`; `g(C_2 + C_4^4) = 41` vs prior UB `65`).

3. **Theorem 3 (Coset weak-Sidon inequality for all `C_2^a + C_4^b`, `a >= 0, b >= 1`):**
   Extending the weak Sidon counting bound `2^r >= binom(m, 2)` for `C_2^r` (Bajnok, *Menu of Research Problems*, `arXiv:1705.07444`, Propositions C.56 and F.76) coset by coset across the `2^b` cosets of `M = C_2^a + (2C_4)^b = G[2]`, every Harborth-free subset `S subset C_2^a + C_4^b` satisfies
   ```
   sum_{c in F_2^b} binom(n_c, 2) <= 2^(a+b),
   ```
   which yields for every integer `t >= 1`:
   ```
   g(C_2^a + C_4^b) <= floor( (2^a + binom(t+1, 2)) / t * 2^b ) + 1.
   ```
   Choosing `t = ceil(2^((a+1)/2))` gives `g(C_2^a + C_4^b) <= floor((2^((a+1)/2) + 1) * 2^b) + 1 = O(2^(a/2 + b))`, a quadratic improvement in `2^a` over the sequence-embedding upper bounds `s(C_2 + C_4^(a+b-1)) = 2^(a+b+1) + 1` and `s(C_4^(a+b)) = 3 * 2^(a+b) + 1`.

4. **Six LRAT-Certified Exact Constants (Four Corollaries of Theorems 1-3 + Two `-1` Sharpenings):**
   Ten symmetry-broken DIMACS CNF formulas (`45,853` clauses) and ten compressed pure-RUP LRAT UNSAT certificates (**`576,473` pure-RUP additions**, `586,254` deleted clause IDs, `12,955,358` propagation hints, `0` RAT steps) independently certify six exact values up to rank 5 and order 64:
   - **Four corollaries of Theorems 1-3 (cross-checked by LRAT):** `g(C_2^2 + C_4) = 7` (prior UB `11`, Fan and Zhong 2016), `g(C_2 + C_4^2) = 11` (prior UB `17`, Edel et al. 2007), `g(C_2^4 + C_4) = 13` (pigeonhole UB `37`), and `g(C_4^3) = 17` (prior UB `25`, Harborth 1973).
   - **Two strict `-1` sharpenings beyond Theorem 3:**
     - `g(C_2^3 + C_4) = 9` (prior UB `13`, Zerdoum 2021; Theorem 3 gives `10`), which also admits a 5-line hand proof via the sum of all elements of `M = C_2^4` (see [paper/MANUSCRIPT.md](paper/MANUSCRIPT.md), Section 4.1).
     - `g(C_2^2 + C_4^2) = 13` (prior UB `33` via embedding in `C_2 + C_4^3`; Theorem 3 gives `14`), the sole exact constant here that relies on the 3-branch SAT/LRAT proof.

5. **Secondary Note: Lift Lemma Witness for `A_6(C_6^4 + C_3) >= 116` and Lower Bounds on `s(C_6^9)` and `eta(C_6^9)`:**
   Lifting Wang and Zeng's length-84 witness over `C_6^4` (`arXiv:2610.25271v2`) yields an explicitly materialized, exact-DP-verified length-`116` 6-term zero-sum-free sequence in `C_6^4 + C_3` (`witnesses/egz_C6_4_C3_len116.json`), improving the `16 * 7 = 112` baseline derived from Bhowmick (`arXiv:2611.15210v1`, Lemma 2.2). Substituting `116` together with Elsholtz's length-`176` witness in `C_6^5` (`arXiv:2610.35819v2`) into Bhowmick's Theorem 3.1 fiber transfer yields
   ```
   s(C_6^9) >= 12 * 176 + 8 * 116 + 1 = 3041,      eta(C_6^9) >= 3036,
   ```
   where `eta(C_6^9) >= 3036` follows from translating one of the 512 multiplicity-five elements in the assembled length-`3040` sequence to `0` and deleting those 5 zeros.
   - **Attribution and caveats:** Neither `3009` nor `112` appears verbatim in Bhowmick (`arXiv:2611.15210v1`); `3009 = 12 * 176 + 8 * 112 + 1` is the baseline derived by combining Bhowmick's Theorem 3.1 and Lemma 2.2 with Elsholtz's `176`, and `2945` is evaluated from Elsholtz's Theorem 1.4(c) at `r = 9`. Both `s(C_6^9) >= 3041` and `eta(C_6^9) >= 3036` rely on unrefereed preprints (`arXiv:2611.15210v1`, `arXiv:2610.35819v2`, `arXiv:2610.25271v2`), and the full length-`3040` sequence in `C_6^9` is not materialized here (the length-`116` witness in `C_6^4 + C_3` is explicitly materialized and DP-verified).

## Figures

![Exact Harborth constants for C_4^b and C_2 + C_4^b vs prior upper bounds](figures/fig1_harborth_families.png)

![Certified exponent-4 Harborth landscape vs Theorem 3 and prior literature upper bounds](figures/fig2_exponent4_landscape.png)

## Prior-Art Disclosures

- **Zerdoum (2017 talk abstract and 2021 doctoral thesis):** H. Zerdoum's abstract at *Journees Arithmetiques 2017* announces ongoing joint work with Marchan, Guillot, Ordaz, and Schmid on the Harborth constant for certain groups of exponent 4 (giving no explicit values). No exponent-4 values beyond `C_4^2` and `C_2 + C_{2n}` appear in her 2021 thesis (Table VI.1) or in Guillot et al. (`arXiv:1808.00722`). Values of order `<= 45` (`g(C_2^2 + C_4) = 7`, `g(C_2^3 + C_4) = 9`, `g(C_2 + C_4^2) = 11`) were within computational reach of Zerdoum's 2018 public bitmap program (`github.com/Zerdoum/Harborth_constant`).
- **Zhixuan Li Zenodo record `24974388` (2026-12-08):** Directly fetched and inspected on `2026-12-30` (`egz_rank3_saturation_paper.tar.gz`, *"Two saturation results for Harborth sequences, and a structural obstruction in rank three for the Erdos-Ginzburg-Ziv constant"*). Confirmed zero overlap: Li studies Harborth saturation and rank-3 `s(C_n^3)` obstructions, with no improved lower bounds and no exponent-4 `g(C_4^b)`/`g(C_2 + C_4^b)` or `s(C_6^9)` results. See [data/sources.md](data/sources.md) for the full literature record.

## Repository Layout

- `paper/MANUSCRIPT.md`: Complete self-contained mathematical proofs (Theorems 1, 1B, 2, 3, hand proof for `g(C_2^3 + C_4) = 9`, symmetry-branch exhaustiveness, totalizer soundness, Lift Lemma, and multiplicity-five `eta(C_6^9) >= 3036` proof).
- `data/records.csv`: Certified results table with corrected prior literature bounds.
- `data/dead_end_ledger.csv`: Complete log of all 25 parameter configurations tested, including unsuccessful probes.
- `data/sources.md`: Full prior-art and literature survey.
- `witnesses/`: All 13 serialized JSON witnesses (12 exponent-4 Harborth witnesses + 1 length-116 `C_6^4 + C_3` EGZ witness).
- `certificates/`: All 10 DIMACS CNF formulas, 10 compressed pure-RUP LRAT UNSAT proofs (`.lrat.gz`), and `manifest.json`.
- `verification/`: Standalone Python 3 (standard library only) verification suite (`verify_all.py`, `verify_witnesses.py`, `verify_lrat.py`) and proof/witness generator (`generate_harborth_exp4.py`).
- `figures/`: Publication-grade PNG figures (`fig1_harborth_families.png`, `fig2_exponent4_landscape.png`) and `generate_figures.py`.
- `SHA256SUMS`: Cryptographic checksums for every file in the repository.

## Reproducing All Checks

No third-party Python packages are required (Python 3 standard library only):

```bash
# Verify file integrity
shasum -a 256 -c SHA256SUMS

# Run full end-to-end verification (13 witnesses, 2,351,257 quartets, C_4^2 inverse check,
# 10/10 CNF semantic checks, 10/10 pure-RUP LRAT proofs totaling 576,473 additions, 13 hostile controls)
python3 verification/verify_all.py
```

## License

Released under the [MIT License](LICENSE).
