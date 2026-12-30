# Literature Survey and Prior-Art Record

Survey completed on 2026-12-30. This document records the definitions, prior bounds, methodological precedents, and direct prior-art checks underlying the results in this repository.

## 1. Definitions and Core Harborth Literature

1. **Harborth (1973).** H. Harborth, "Ein Extremalproblem fur Gitterpunkte", *J. Reine Angew. Math.* 262/263 (1973), 356-360. Introduces the Harborth constant for `C_n^d` and establishes sequence upper bounds including `s(C_4^b) = 3 * 2^b + 1` (note: quoted via subsequent zero-sum literature; original 1973 article not inspected directly).
2. **Kemnitz (1983).** A. Kemnitz, "On a lattice point problem", *Ars Combin.* 16b (1983), 151-160. Establishes the product lower bound `g(C_4^b) >= 2^(b+1) + 1` (restated as Bajnok Prop. F.97) and general upper bound `3 * 4^(b-1) + 1` (quoted via Bajnok and Gao-Thangadurai; original 1983 article not inspected directly).
3. **Gao and Thangadurai (2004).** W. D. Gao and R. Thangadurai, "On zero-sum sequences of prescribed length", *J. Combin. Theory Ser. A* 107 (2004), 69-86 (`https://www.hri.res.in/~thanga/papers/paper16.pdf`). Definition 1 defines `g(G)` for every finite abelian group `G` as the smallest integer `k` such that every `k`-element subset of `G` contains a zero-sum subset of cardinality `exp(G)`. Theorem 4.2 proves `g(C_4^2) = 9` via a rank-2 case analysis (no higher-rank `C_4^b` remark).
4. **Edel, Elsholtz, Geroldinger, Kubertin, and Rackham (2007).** Y. Edel, C. Elsholtz, A. Geroldinger, S. Kubertin, and L. Rackham, "Zero-sum problems in finite abelian groups and affine caps", *Quarterly J. Math.* 58 (2007), 159-186 (`https://www.math.tugraz.at/~elsholtz/WWW/papers/papers21edel-elsholtz-etal-dez06.pdf`). Supplies `s(C_{2^a} + C_{2^b}^{r-1}) = 2^{r-1}(2^a + 2^b - 2) + 1`, which gives the prior upper bounds `g(G) <= s(G)`:
   - `s(C_2 + C_4^2) = 17`
   - `s(C_2 + C_4^3) = 33`
   - `s(C_2 + C_4^b) = 2^{b+2} + 1` for all `b >= 1`
   - `g(C_2^2 + C_4^2) <= s(C_2 + C_4^3) = 33` (via subgroup embedding).
5. **Marchan, Ordaz, Ramos, and Schmid (2013).** L. E. Marchan, O. Ordaz, D. Ramos, and W. A. Schmid, "Some exact values of the Harborth constant and its plus-minus weighted analogue", *Arch. Math.* 101 (2013), 501-512 (`arXiv:1308.3315`). Theorem 1.1 proves `g(C_2 + C_4) = 6` (`b = 1` case of Theorem 2).
6. **Fan and Zhong (2016).** Y. Fan and Q. Zhong, "On the Erdos-Ginzburg-Ziv constant of finite abelian groups of high rank", *J. Number Theory* 167 (2016), 315-333 (quoted in Zerdoum 2021, ch. IV). Gives `s(C_2^2 + C_{2n}) = 4n + 3`, hence `s(C_2^2 + C_4) = 11` as a prior upper bound for `g(C_2^2 + C_4)`.
7. **Bajnok (2018 / arXiv:1705.07444).** B. Bajnok, *Additive Combinatorics: A Menu of Research Problems*, CRC Press (2018), Sections C.3 and F.3. Notation `g(G) = tau^(G, exp(G)) + 1`. Propositions C.56 and F.76 give the weak Sidon counting bound `2^r >= binom(m, 2)` for weak zero-4-sum-free subsets of `C_2^r`, of which Theorem 3 in this repository is the coset-by-coset extension for `C_2^a + C_4^b`. Proposition F.97 restates Kemnitz's lower bound for `C_4^b`.
8. **Zerdoum (2017 talk abstract) and Zerdoum (2021 doctoral thesis).**
   - H. Zerdoum, talk abstract at *Journees Arithmetiques 2017* (`https://conf.lmno.cnrs.fr/Ja2017/resumpdf/zerdoum.pdf`), announcing ongoing joint work with Marchan, Guillot, Ordaz, and Schmid on the Harborth constant for certain groups of exponent 4 as well as `C_2^2 + C_{2n}` and `C_3 + C_{3n}`. The abstract states no explicit values.
   - P. Guillot, L. E. Marchan, O. Ordaz, W. A. Schmid, and H. Zerdoum, `arXiv:1808.00722` (2018), covers `C_3 + C_{3n}` and computed values up to small order; no `C_4^b` (`b >= 3`) or `C_2 + C_4^b` (`b >= 2`) closed forms appear.
   - H. Zerdoum, *Constante de Harborth et constantes a somme nulle associees*, Doctoral Thesis, Universite Paris 8 (2021), `https://theses.fr/2021PA080086` / `https://hal.science/tel-04031298v1`. Chapter IV quotes `s(C_2^3 + C_4) = 13` (giving the prior upper bound `13` for `g(C_2^3 + C_4)`). Table VI.1 lists known Harborth constants and thesis results; no exponent-4 values beyond `C_4^2` and `C_2 + C_{2n}` appear.
   - H. Zerdoum, public bitmap program (`https://github.com/Zerdoum/Harborth_constant`), covers groups of rank `<= 4` and order up to approximately 45; thus `g(C_2^2 + C_4) = 7`, `g(C_2^3 + C_4) = 9`, and `g(C_2 + C_4^2) = 11` were within computational reach of that program even though not printed in the surveyed literature, whereas the order-64 and higher groups (`C_4^3`, `C_2^4 + C_4`, `C_2^2 + C_4^2`, and all `b >= 3`) exceed its reported range.
9. **Lemos, Moriya, Moura, and Silva (2022).** `arXiv:2209.14784`. Uses `g^k(G)` for fixed subset size `k`; thus `g^4(C_2^r)` differs from `g(C_2^r)` (where `exp(C_2^r) = 2`).
10. **Wang and Yang (2026).** `arXiv:2611.19508`. Rank 2, large `n`; no overlap with exponent-4 higher-rank groups.

## 2. Direct Prior-Art Check of Zenodo Record 24974388 (Zhixuan Li, 2026-12-08)

On `2026-12-30`, Zhixuan Li's Zenodo record `24974388` (`https://zenodo.org/records/24974388`, dated `2026-12-08`, titled *"Two saturation results for Harborth sequences, and a structural obstruction in rank three for the Erdos-Ginzburg-Ziv constant"*, archive `egz_rank3_saturation_paper.tar.gz`) was directly fetched and inspected in full.

- **Confirmed zero overlap:** Li studies saturation phenomena for Harborth sequences and a structural obstruction in rank three for `s(C_n^3)`, explicitly claiming no improved lower bounds and containing no results on exponent-4 groups `g(C_4^b)`, `g(C_2 + C_4^b)`, `g(C_2^a + C_4^b)`, or `s(C_6^9)` / `eta(C_6^9)`.

## 3. Unrefereed Preprints Underlying the Secondary EGZ Bound

The secondary bounds `s(C_6^9) >= 3041` and `eta(C_6^9) >= 3036` rely on three unrefereed 2026 arXiv preprints:

1. **Wang and Zeng (Oct 2026).** `arXiv:2610.25271v2` (Table 1 and Proposition 3.5). Supplies the length-84 6-term zero-sum-free sequence `S_4(6)` over `C_6^4` (16 elements of multiplicity 5 and 2 elements of multiplicity 2), independently verified by exact DP in this repository.
2. **Elsholtz (Oct 2026).** `arXiv:2610.35819v2` (Table 1, Table 3, Theorem 1.4(c), Lemma 2.2, Theorem 7.2). Supplies the length-176 6-term zero-sum-free sequence `S_5(6)` over `C_6^5` (32 elements of multiplicity 5 and 8 of multiplicity 2) and the asymptotic excess yielding `s(C_6^9) >= 5*512 + 2*512*(3/8) + 1 = 2945` (evaluated from Theorem 1.4(c) / Table 1; `2945` is not printed verbatim).
3. **Bhowmick (Nov 2026).** `arXiv:2611.15210v1` (Lemma 2.2, Theorem 3.1 equation (3.1), Lemma 3.2, Section 3.3). Supplies the `n = 6` fiber transfer `A_6(C_6^9) >= 12 * A_6(C_6^5) + 8 * A_6(C_6^4 + C_3)`. Neither `112` nor `3009` appears verbatim in `arXiv:2611.15210v1`: both are baselines derived by combining Lemma 2.2 (`A_6(C_6^4 + C_3) >= 16 * 7 = 112`) with Elsholtz's `176` in Theorem 3.1 (`12 * 176 + 8 * 112 + 1 = 3009`). Note that Bhowmick's Lemma 3.2 fiber-separation condition at `n = 6` (96 distinct points across 12 order-6 fibers and 8 order-3 fibers) can be verified directly by finite exhaustion over all `152,096` triples with repetition; however, the full length-`3040` sequence in `C_6^9` is not materialized or directly DP-tested here.

## 4. Other Recent Preprints and Registries Checked (Zero Overlap)

- arXiv zero-sum preprints checked: `2610.40095`, `2611.01972`, `2611.25050`, `2612.03591` (Olson constants), `2612.32250` (Davenport constants), `2612.26343`, `2612.27052`, `2612.45852`, `2612.46627`, `2612.46654`.
- OEIS (`A292773`, `A034463`), MathWorld (`HarborthConstant.html`, updated 2026-12-29): no exponent-4 `C_4^b` (`b >= 3`) entry found.
