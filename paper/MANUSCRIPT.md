# Exact Harborth Constants for `C_4^b` and `C_2 + C_4^b` by a Coset Weak-Sidon Count, Six LRAT-Certified Constants, and a Secondary Lower Bound for `s(C_6^9)`

**Author:** Wayde Lyle (Independent, Isle of Man; ORCID: `0009-0002-3379-4540`)  
**Date:** 2026-12-30

---

## Abstract

We determine the exact Harborth constant `g(G)` for two infinite families of finite abelian groups of exponent 4:
$$g(C_4^b) = 2^{b+1} + 1 \qquad\text{and}\qquad g(C_2 \oplus C_4^b) = 5 \cdot 2^{b-1} + 1 \qquad (b \ge 1).$$
Both upper bounds follow from a coset-by-coset extension of the weak Sidon counting bound on `C_2^r` (Bajnok, Propositions C.56 and F.76) applied to the elementary 2-subgroup `M = G[2] = C_2^a \oplus (2C_4)^b` of `G = C_2^a \oplus C_4^b`, which yields for every integer `t \ge 1`
$$g(C_2^a \oplus C_4^b) \le \left\lfloor \frac{2^a + \binom{t+1}{2}}{t} \cdot 2^b \right\rfloor + 1,$$
and hence `g(C_2^a \oplus C_4^b) = O(2^{a/2 + b})` upon choosing `t = \lceil 2^{(a+1)/2} \rceil`. For `C_4^b`, equality `|S| = 2^{b+1}` necessitates two points per coset of `2C_4^b` and a bijection of intra-coset pair sums onto `2C_4^b`; we prove by explicit counterexample in `C_4^2` (120 of 144 subsets satisfying both conditions contain a zero-sum quartet) that these two necessary conditions are not sufficient, and we establish the exact necessary-and-sufficient inverse characterization by adding an affine 2-plane non-span condition. Six exact constants up to rank 5 and order 64 are additionally certified by 10 symmetry-broken DIMACS CNF formulas and pure-RUP LRAT UNSAT proofs totaling `576,473` RUP additions (`0` RAT steps): four corollaries of the analytic bounds (`g(C_2^2 \oplus C_4) = 7`, `g(C_2 \oplus C_4^2) = 11`, `g(C_2^4 \oplus C_4) = 13`, `g(C_4^3) = 17`) and two `-1` sharpenings (`g(C_2^3 \oplus C_4) = 9`, for which we also give a 5-line hand proof, and `g(C_2^2 \oplus C_4^2) = 13`). In a secondary note, a Lift Lemma applied to Wang and Zeng's length-84 sequence over `C_6^4` yields a DP-verified length-`116` witness for `A_6(C_6^4 \oplus C_3) \ge 116`, which via Bhowmick's fiber transfer implies `s(C_6^9) \ge 3041` and (by multiplicity-five translation and deletion) `\eta(C_6^9) \ge 3036`.

---

## 1. Definitions, Notation, and Prior Art

Let `G` be a finite abelian group written additively with exponent `\exp(G)`. Following Gao and Thangadurai (2004, Definition 1; building on Harborth 1973 for `C_n^d`), the **Harborth constant** `g(G)` is the smallest positive integer `k` such that every `k`-element **subset** `S \subseteq G` (distinct elements) contains a subset of cardinality `\exp(G)` whose elements sum to `0` in `G` (with the convention `g(G) = |G| + 1` when `G` itself has no such subset, as in `C_4` where `g(C_4) = 5`). Because being zero-sum-free is downward closed, `g(G)` equals one plus the maximum cardinality of a Harborth-free subset `S \subseteq G`. In Bajnok's notation (`arXiv:1705.07444`, Section F.3), `g(G) = \tau^{\wedge}(G, \exp(G)) + 1`.

For sequences (allowing repetition), the **Erdos-Ginzburg-Ziv constant** `s_L(G)` is the smallest `k` such that every sequence of length `k` over `G` contains a zero-sum subsequence of length `L`, with `s(G) = s_{\exp(G)}(G)` and `A_L(G) = s_L(G) - 1`. The **short zero-sum constant** `\eta(G)` is the smallest `k` such that every sequence of length `k` over `G` contains a nonempty zero-sum subsequence of length at most `\exp(G)`. Clearly `g(G) \le s(G)` for every finite abelian group `G`.

### Literature context and prior-art disclosures

- **Homocyclic `C_4^b`:** Kemnitz (1983; restated as Bajnok Prop. F.97) established `g(C_4^b) \ge 2^{b+1} + 1` via the product set `\{0,1,2,3\} \times \{0,1\}^{b-1}` and gave the upper bound `3 \cdot 4^{b-1} + 1`. Harborth (1973) established `s(C_4^b) = 3 \cdot 2^b + 1`. Gao and Thangadurai (2004, Theorem 4.2) proved `g(C_4^2) = 9` by a rank-2 case analysis. For `b \ge 3`, the exact value of `g(C_4^b)` does not appear in the literature surveyed; the standard bounds left the interval `[2^{b+1} + 1, 3 \cdot 2^b + 1]`.
- **Mixed exponent-4 groups `C_2^a \oplus C_4^b`:** Marchan, Ordaz, Ramos, and Schmid (2013, `arXiv:1308.3315`, Theorem 1.1) proved `g(C_2 \oplus C_4) = 6`. Prior upper bounds from published EGZ values `g(G) \le s(G)` include:
  - `s(C_2 \oplus C_4^b) = 2^{b+2} + 1` (Edel, Elsholtz, Geroldinger, Kubertin, and Rackham 2007, *Quarterly J. Math.* 58, as quoted in Zerdoum 2021, ch. IV), giving prior upper bounds `17` for `C_2 \oplus C_4^2`, `33` for `C_2 \oplus C_4^3`, `65` for `C_2 \oplus C_4^4`, and `33` for `C_2^2 \oplus C_4^2` (via embedding in `C_2 \oplus C_4^3`).
  - `s(C_2^2 \oplus C_4) = 11` (Fan and Zhong 2016, `s(C_2^2 \oplus C_{2n}) = 4n + 3`, quoted in Zerdoum 2021, ch. IV).
  - `s(C_2^3 \oplus C_4) = 13` (Zerdoum 2021, ch. IV).
  - For `C_2^4 \oplus C_4`, pigeonhole on `G / 2G \cong C_2^5` gives `s(C_2^4 \oplus C_4) \le 37` (three disjoint mod-`2G` pairs suffice to produce two equal sums in `2G = C_2`), and subgroup embedding into `C_2 \oplus C_4^4` gives `65`.
- **Zerdoum 2017 announcement and 2021 thesis:** A talk abstract by H. Zerdoum (*Journees Arithmetiques 2017*, `conf.lmno.cnrs.fr/Ja2017/resumpdf/zerdoum.pdf`) describes ongoing joint work with Marchan, Guillot, Ordaz, and Schmid on the Harborth constant for certain groups of exponent 4 as well as `C_2^2 \oplus C_{2n}` and `C_3 \oplus C_{3n}`, without stating explicit values. Inspection of Zerdoum's 2021 doctoral thesis (`theses.fr/2021PA080086`, Table VI.1) and Guillot, Marchan, Ordaz, Schmid, and Zerdoum (`arXiv:1808.00722`) shows no exponent-4 values beyond `C_4^2` and `C_2 \oplus C_{2n}`. Zerdoum's public bitmap program (`github.com/Zerdoum/Harborth_constant`) covers groups of rank `\le 4` and order up to roughly `45`, so the smaller values `g(C_2^2 \oplus C_4) = 7`, `g(C_2^3 \oplus C_4) = 9`, and `g(C_2 \oplus C_4^2) = 11` were within reach of that program even though not printed in the surveyed literature.
- **Direct check of Zenodo record `24974388` (Zhixuan Li, 2026-12-08):** The archive `egz_rank3_saturation_paper.tar.gz` (*"Two saturation results for Harborth sequences, and a structural obstruction in rank three for the Erdos-Ginzburg-Ziv constant"*) was fetched and inspected on `2026-12-30`. Confirmed zero overlap: Li studies saturation of Harborth sequences and rank-3 `s(C_n^3)` obstructions, claiming no improved lower bounds and containing no exponent-4 `g(C_4^b)`/`g(C_2 \oplus C_4^b)` or `s(C_6^9)` results.

---

## 2. Theorem 3: Coset Weak-Sidon Master Inequality for `C_2^a \oplus C_4^b`

The argument below is a coset-by-coset extension of the standard weak Sidon counting bound `2^r \ge \binom{m}{2}` for weak zero-4-sum-free subsets of `C_2^r` (Bajnok, `arXiv:1705.07444`, Propositions C.56 and F.76).

**Theorem 3.** *Let `G = C_2^a \oplus C_4^b` with integers `a \ge 0` and `b \ge 1`, and let `M = G[2] = C_2^a \oplus (2C_4)^b \cong C_2^{a+b}`. Index the `q = 2^b` cosets of `M` in `G` by `c \in \mathbb{F}_2^b` via `C_c = \{(x, c + 2w) : x \in C_2^a,\; w \in \{0,1\}^b\}`. For every Harborth-free subset `S \subseteq G`, setting `n_c = |S \cap C_c|`:*
$$\sum_{c \in \mathbb{F}_2^b} \binom{n_c}{2} \le 2^{a+b}. \tag{1}$$
*Consequently, for every positive integer `t \ge 1`,*
$$g(C_2^a \oplus C_4^b) \le \left\lfloor \frac{2^a + \binom{t+1}{2}}{t} \cdot 2^b \right\rfloor + 1. \tag{2}$$
*In particular, taking `t = \lceil 2^{(a+1)/2} \rceil` yields*
$$g(C_2^a \oplus C_4^b) \le \left\lfloor \left(2^{(a+1)/2} + 1\right) 2^b \right\rfloor + 1 = O\!\left(2^{a/2 + b}\right). \tag{3}$$

**Proof.** Every element `z \in M` satisfies `2z = 0` in `G`, and `|M| = 2^{a+b}`. Also `2G = 0^a \oplus (2C_4)^b \subseteq M`. For any two distinct elements `u, v \in S \cap C_c` lying in the same coset of `M`, we have `u - v \in M` and `2v \in 2G \subseteq M`, hence `u + v = (u - v) + 2v \in M`.

Define `\Phi : \bigsqcup_{c \in \mathbb{F}_2^b} \binom{S \cap C_c}{2} \to M` by `\Phi(\{u, v\}) = u + v`. We claim `\Phi` is injective:
- Suppose `\{u_1, v_1\} \neq \{u_2, v_2\}` satisfy `u_1 + v_1 = u_2 + v_2 = z \in M`.
- If the two pairs share an element, say `u_1 = u_2`, cancellation gives `v_1 = v_2`, contradicting `\{u_1, v_1\} \neq \{u_2, v_2\}`.
- Otherwise `u_1, v_1, u_2, v_2` are four pairwise distinct elements of `S`, and `u_1 + v_1 + u_2 + v_2 = z + z = 2z = 0` in `G`, contradicting that `S` is Harborth-free.

Note that a single pair may sum to `0 \in M` (for example `\{1, 3\}` in `C_4`), so `0` is not excluded from the codomain `M`. Injectivity of `\Phi` immediately gives (1).

For every positive integer `t \ge 1` and every integer `n`, the identity
$$\binom{n}{2} - t n + \binom{t+1}{2} = \frac{(n - t)(n - t - 1)}{2} \ge 0 \tag{4}$$
holds with equality if and only if `n \in \{t, t+1\}`. Summing (4) over all `2^b` cosets `c \in \mathbb{F}_2^b` and applying (1) gives
$$2^{a+b} \ge \sum_{c \in \mathbb{F}_2^b} \binom{n_c}{2} \ge t |S| - \binom{t+1}{2} 2^b,$$
whence `|S| \le \lfloor (2^a + \binom{t+1}{2}) / t \cdot 2^b \rfloor`, proving (2).

To obtain the asymptotic bound (3), note that the coefficient of `2^b` in (2) is `2^a / t + (t + 1) / 2`. (At fixed `t = 1`, this grows as `2^a + 1`, giving only `O(2^{a+b})`.) Choosing `t = \lceil 2^{(a+1)/2} \rceil` gives `2^{(a+1)/2} \le t < 2^{(a+1)/2} + 1`, hence
$$\frac{2^a}{t} + \frac{t + 1}{2} \le \frac{2^a}{2^{(a+1)/2}} + \frac{2^{(a+1)/2} + 2}{2} = 2^{(a-1)/2} + 2^{(a-1)/2} + 1 = 2^{(a+1)/2} + 1,$$
proving (3). Since embedding `C_2^a \oplus C_4^b` into `C_2 \oplus C_4^{a+b-1}` (`a \ge 1`) or `C_4^{a+b}` preserves exponent 4 and yields the `O(2^{a+b})` sequence upper bounds `s(C_2 \oplus C_4^{a+b-1}) = 2^{a+b+1} + 1` and `s(C_4^{a+b}) = 3 \cdot 2^{a+b} + 1`, bound (3) gives a quadratic improvement in `2^a` over these sequence-embedding bounds. QED.

---

## 3. Theorems 1, 1B, and 2: Exact Closed Forms and Repaired Inverse Characterization

### Theorem 1 (Exact Harborth Constant of `C_4^b`)

**Theorem 1.** *For every integer `b \ge 1`,*
$$g(C_4^b) = 2^{b+1} + 1.$$
*Moreover, every Harborth-free subset `S \subseteq C_4^b` of maximum cardinality `|S| = 2^{b+1}` satisfies the two necessary conditions:*
1. *`|S \cap C_c| = 2` for every coset `C_c` of `2C_4^b` (`c \in \mathbb{F}_2^b`), and*
2. *the `2^b` intra-coset pair sums `\{u + v : \{u, v\} = S \cap C_c\}` form a bijection onto `2C_4^b`.*

**Proof.**
- *Upper bound and necessity:* Set `a = 0` and `t = 2` in (2): `g(C_4^b) \le \lfloor (1 + 3)/2 \cdot 2^b \rfloor + 1 = 2^{b+1} + 1`. Suppose `|S| = 2^{b+1}`. By (4) at `t = 1` and `t = 2`, both `n_c - 1 \le \binom{n_c}{2}` and `2 n_c - 3 \le \binom{n_c}{2}` sum to `2^b`, matching the right-hand side of (1). (Equivalently, `\sum_c \binom{n_c}{2} - 2^b = \frac{1}{2} \sum_c (n_c - 2)^2` whenever `\sum_c n_c = 2^{b+1}`.) Therefore `n_c = 2` for every `c \in \mathbb{F}_2^b`, giving `2^b` intra-coset pairs whose injective image under `\Phi` fills all `2^b` elements of `2C_4^b`.
- *Lower bound (Kemnitz 1983):* Let `S = \{0, 1, 2, 3\} \times \{0, 1\}^{b-1} \subset C_4^b`, which has size `4 \cdot 2^{b-1} = 2^{b+1}`. In any 4-element subset of `S` summing to `0` in `C_4^b`, each of the last `b - 1` coordinates consists of four values in `\{0, 1\}` summing to `0 \pmod 4`, which forces all four elements to agree on every coordinate `2, \dots, b`. Their first coordinates must therefore be `0, 1, 2, 3` in some order, summing to `6 \equiv 2 \not\equiv 0 \pmod 4`, a contradiction. (For `b = 1` the tail is empty and the same sum `6 \equiv 2` applies.) QED.

### Failure of the Converse and Exact Repaired Characterization (Theorem 1B)

Conditions (1) and (2) of Theorem 1 are **necessary but not sufficient** for a size-`2^{b+1}` subset of `C_4^b` to be Harborth-free when `b \ge 2`, because a zero-sum 4-subset can choose one element from each of four distinct cosets.

**Explicit counterexample in `C_4^2`:** Take the four parity pairs
$$\{(0,0), (2,0)\},\quad \{(1,0), (3,0)\},\quad \{(0,1), (2,1)\},\quad \{(1,3), (3,3)\}.$$
Their intra-coset pair sums are `(2,0), (0,0), (2,2), (0,2)`, which form a bijection onto `2C_4^2`. Yet `(0,0) + (1,0) + (0,1) + (3,3) = (4,4) \equiv (0,0) \pmod 4`. Exhaustive enumeration of all `\binom{16}{8} = 12{,}870` eight-element subsets of `C_4^2` (`verification/verify_witnesses.py`) shows:
- `144` subsets satisfy necessary conditions (1) and (2);
- `120` of those `144` contain a zero-sum 4-subset;
- exactly `24` are Harborth-free.

**Theorem 1B (Exact Necessary-and-Sufficient Inverse Characterization for `C_4^b`).** *Let `S \subseteq C_4^b` have cardinality `2^{b+1}`. Suppose `S` satisfies conditions (1) and (2) of Theorem 1, and write each coset pair `S \cap C_c = \{r_c, r_c + 2 d_c\}` with `d_c \in \mathbb{F}_2^b \setminus \{0\}`. Identifying `2C_4^b` with `\mathbb{F}_2^b` via division by 2, `S` is Harborth-free if and only if for every 2-dimensional affine plane `P \subset \mathbb{F}_2^b` (four distinct cosets summing to `0` in `\mathbb{F}_2^b`),*
$$\frac{1}{2} \sum_{c \in P} r_c \;\notin\; \operatorname{span}_{\mathbb{F}_2}\{d_c : c \in P\}. \tag{5}$$

**Proof.** Any 4-element subset `Q \subseteq S` with sum `0` in `C_4^b` has its four coset labels summing to `0` in `\mathbb{F}_2^b`. Because `|S \cap C_c| = 2` for every `c`, there are only two possible coset-multiplicity patterns:
1. *Repeated cosets (`2 + 2`):* `Q` is the union of two distinct coset pairs `S \cap C_{c_1}` and `S \cap C_{c_2}`. Their sum is `\Phi(S \cap C_{c_1}) + \Phi(S \cap C_{c_2}) \in 2C_4^b`, which vanishes if and only if `\Phi(S \cap C_{c_1}) = \Phi(S \cap C_{c_2})`, ruled out by injectivity (condition (2)).
2. *Four distinct cosets (`1 + 1 + 1 + 1`):* Four distinct vectors in `\mathbb{F}_2^b` sum to `0` if and only if they form an affine 2-plane `P = \{c_0, c_0 + u, c_0 + v, c_0 + u + v\}` (translating by `c_0` leaves three distinct nonzero vectors summing to `0`, i.e., `u, v, u + v`). For any choice `x_c = r_c + 2 \varepsilon_c d_c \in S \cap C_c` (`\varepsilon_c \in \{0, 1\}`), since `\sum_{c \in P} r_c \equiv \sum_{c \in P} c \equiv 0 \pmod 2`, the sum `\sum_{c \in P} x_c` lies in `2C_4^b`, and its half-vector in `\mathbb{F}_2^b` is `(\frac{1}{2}\sum_{c \in P} r_c) + \sum_{c \in P} \varepsilon_c d_c`. As `(\varepsilon_c)_{c \in P}` ranges over `\{0, 1\}^4`, the attainable values cover the coset `(\frac{1}{2}\sum_{c \in P} r_c) + \operatorname{span}_{\mathbb{F}_2}\{d_c : c \in P\}`. Hence `0` is avoided over `P` if and only if (5) holds. Replacing `r_c` by `r_c + 2 d_c` shifts `\frac{1}{2}\sum_{c \in P} r_c` by `d_c`, leaving (5) invariant. QED.

Exhaustive programmatic verification in `verification/verify_all.py` confirms that Theorem 1B agrees with direct zero-sum quartet testing on all `12,870 / 12,870` eight-subsets of `C_4^2` (identifying the exact `24` Harborth-free subsets).

### Theorem 2 (Exact Harborth Constant of `C_2 \oplus C_4^b`)

**Theorem 2.** *For every integer `b \ge 1`,*
$$g(C_2 \oplus C_4^b) = 5 \cdot 2^{b-1} + 1.$$

**Proof.**
- *Upper bound:* Set `a = 1` and `t = 2` in (2):
  $$g(C_2 \oplus C_4^b) \le \left\lfloor \frac{2 + 3}{2} \cdot 2^b \right\rfloor + 1 = 5 \cdot 2^{b-1} + 1.$$
  (Equality `|S| = 5 \cdot 2^{b-1}` forces `n_c \in \{2, 3\}` for all `c`, with `2^{b-1}` cosets of size `2` and `2^{b-1}` cosets of size `3`.)
- *Lower bound:* Let `S_1 = \{(0,0), (0,1), (0,2), (0,3), (1,0)\} \subset C_2 \oplus C_4`. The sum of all five elements of `S_1` is `(1, 2)`; omitting each element in turn gives the five 4-subset sums `(1,2), (1,1), (1,0), (1,3), (0,2)`, none of which is `(0,0)`. For any `b \ge 1`, define `S_b = S_1 \times \{0, 1\}^{b-1} \subset C_2 \oplus C_4^b`, which has cardinality `5 \cdot 2^{b-1}`. As in Theorem 1, any four distinct elements of `S_b` summing to `0` must agree on all last `b - 1` coordinates, yielding four distinct elements of `S_1` summing to `(0,0)`, a contradiction. QED.

In addition to these analytic proofs, `verification/verify_witnesses.py` explicitly constructs both product families for `b = 1, 2, 3, 4, 5` and sums every 4-subset (`2,351,257` quartets total: `1 + 70 + 1{,}820 + 35{,}960 + 635{,}376 = 673{,}227` for Theorem 1 and `5 + 210 + 4{,}845 + 91{,}390 + 1{,}581{,}580 = 1{,}678{,}030` for Theorem 2), confirming zero vanishing quartets.

---

## 4. Six LRAT-Certified Exact Constants (Four Corollaries + Two `-1` Sharpenings)

Table 1 summarizes the certified exponent-4 constants, corrected prior literature upper bounds, Theorem 3 bounds, and classification.

| Group `G` | Order | Prior LB | Prior UB (Source) | Thm 3 UB | Exact `g(G)` | Classification |
|---|---:|---:|---|---:|---:|---|
| `C_2^2 \oplus C_4` | 16 | 7 | `11` (Fan & Zhong 2016) | 7 | **7** | Corollary of Thm 3 + LRAT (1 branch) |
| `C_2^3 \oplus C_4` | 32 | 9 | `13` (Zerdoum 2021) | 10 | **9** | Sharpens Thm 3 by `-1` (hand proof + LRAT) |
| `C_2 \oplus C_4^2` | 32 | 11 | `17` (Edel et al. 2007) | 11 | **11** | Corollary of Thm 2 + LRAT (1 branch) |
| `C_2^4 \oplus C_4` | 64 | 13 | `37` (pigeonhole; `65` emb) | 13 | **13** | Corollary of Thm 3 + LRAT (2 branches) |
| `C_2^2 \oplus C_4^2` | 64 | 13 | `33` (embeds in `C_2 \oplus C_4^3`) | 14 | **13** | Sharpens Thm 3 by `-1` (3-branch LRAT only) |
| `C_4^3` | 64 | 17 | `25` (Harborth 1973) | 17 | **17** | Corollary of Thm 1 + LRAT (2 branches) |
| `C_2 \oplus C_4^3` | 128 | 21 | `33` (Edel et al. 2007) | 21 | **21** | Theorem 2 + DP witness |
| `C_4^4` | 256 | 33 | `49` (Harborth 1973) | 33 | **33** | Theorem 1 + DP witness |
| `C_2 \oplus C_4^4` | 512 | 41 | `65` (Edel et al. 2007) | 41 | **41** | Theorem 2 + DP witness |
| `C_4^5` | 1024 | 65 | `97` (Harborth 1973) | 65 | **65** | Theorem 1 + DP witness |

### 4.1 Short Hand Proof for `g(C_2^3 \oplus C_4) = 9`

Theorem 3 at `a = 3, b = 1, t = 4` gives `g(C_2^3 \oplus C_4) \le \lfloor (8 + 10)/4 \cdot 2 \rfloor + 1 = 10`. The `-1` sharpening to `9` does not require SAT:

**Proposition 4.** *`g(C_2^3 \oplus C_4) = 9`.*

**Proof.** The serialized 8-element witness `witnesses/harborth_C2_3_C4_size8.json` gives `g(C_2^3 \oplus C_4) \ge 9`. Suppose for contradiction that `S \subset C_2^3 \oplus C_4` is Harborth-free with `|S| = 9`. Let `M = C_2^3 \oplus 2C_4 \cong C_2^4` (`|M| = 16`), with two cosets `C_0, C_1`. By (1), `\binom{n_0}{2} + \binom{n_1}{2} \le 16` with `n_0 + n_1 = 9`. The only integer solution is `\{n_0, n_1\} = \{5, 4\}`, where `\binom{5}{2} + \binom{4}{2} = 10 + 6 = 16`, so `\Phi` is a bijection onto `M`. Write `A_5, A_4` for the two coset intersections of sizes 5 and 4. Summing all 16 elements of `M \cong C_2^4` yields `0` (every coordinate is nonzero on 8 elements). Summing the 16 intra-coset pairs in `G` counts each element of `A_5` four times and each element of `A_4` three times:
$$0 = \sum_{z \in M} z = 4 \sum_{u \in A_5} u + 3 \sum_{v \in A_4} v \qquad\text{in } G.$$
Because `\exp(G) = 4`, `4 \sum_{u \in A_5} u = 0`. Because all four elements of `A_4` lie in the same coset of `M`, their `C_4`-coordinates share a common parity, so their sum has even `C_4`-coordinate, i.e., `\sum_{v \in A_4} v \in M = G[2]`. Since `2z = 0` for all `z \in M`, we have `3 \sum_{v \in A_4} v = \sum_{v \in A_4} v`, whence `\sum_{v \in A_4} v = 0`. Thus `A_4` is a zero-sum 4-subset of `S`, contradiction. QED.

Consequently, `g(C_2^2 \oplus C_4^2) = 13` is the sole exact constant in Table 1 whose upper bound relies on the SAT/LRAT proof.

### 4.2 Symmetry-Branch Exhaustiveness and Cardinality Encoding Soundness

The LRAT certificates refute the supplied DIMACS CNF formulas. Connecting those UNSAT verdicts to `g(G) \le K` requires two group-theoretic/logical steps: (a) branch exhaustiveness under `\operatorname{Aff}(G)`, and (b) exactness of the totalizer cardinality encoding.

#### (a) Branch exhaustiveness

Translation `y \mapsto y + g` preserves zero-sum 4-subsets because `4g = 0` in every exponent-4 group. Thus we may assume `0 \in S`. Write elements of `G = C_2^a \oplus C_4^b` as `(x, z)` with `x \in C_2^a`, `z \in C_4^b`, and parity vector `p = z \bmod 2 \in \mathbb{F}_2^b`. Any set of chosen points in `S` whose parity vectors `p_1, \dots, p_k` are `\mathbb{F}_2`-independent can be completed to a basis of `\mathbb{F}_2^b`; lifting the extra basis vectors and keeping the actual `z_1, \dots, z_k` columns gives a matrix over `\mathbb{Z}/4\mathbb{Z}` with odd determinant, hence in `\mathrm{GL}(b, \mathbb{Z}/4\mathbb{Z})`, whose inverse maps `z_i \mapsto e_i`. A shear `(x, z) \mapsto (x + Lp, z)` then clears their binary parts while fixing `0` and all `z`-coordinates. Write `f = (1, 0, \dots, 0) \in C_2^a`.

- **`C_2^2 \oplus C_4`, `K = 7`, and `C_2 \oplus C_4^2`, `K = 11`:** Single branch with anchor `0` only.
- **`C_2^3 \oplus C_4`, `K = 9`:** All 9 points cannot share one parity (`\binom{9}{2} = 36 > 16 = |M|`). Pick an odd point and normalize to `(0, 1)`; single branch with anchors `0, (0, 0, 0, 1)`.
- **`C_4^3`, `K = 17`:** If the `\mathbb{F}_2`-span of parities has dimension `\le 1`, at most 2 cosets are occupied, giving at most `2 \cdot 8 = 16 < 17` points. Dimension 3 normalizes to anchors `0, e_1, e_2, e_3` (**B1**). Dimension 2 normalizes to anchors `0, e_1, e_2` with all 32 elements having `z_3 \equiv 1 \pmod 2` forbidden (**B2**).
- **`C_2^4 \oplus C_4`, `K = 13`:** A single parity class would require `\binom{13}{2} = 78 > 32 = |M|` pairs; normalize an odd point to `(0, 1)`. Not all points can have `x = 0` (only 4 such points exist in `G`). **B1** takes a point with `x \neq 0` and even `z`, normalizing it via `\mathrm{GL}(4, \mathbb{F}_2)` and a shear `z \mapsto z + 2Bx` (which fixes `x = 0` anchors and preserves parity) to `(f, 0)`. **B2** forbids all 30 points with `x \neq 0` and even `z`, takes a point with `x \neq 0` and odd `z`, and normalizes it to `(f, 1)`.
- **`C_2^2 \oplus C_4^2`, `K = 13`:** Parity span of dimension `\le 1` occupies at most 2 cosets, requiring at least `\binom{6}{2} + \binom{7}{2} = 36 > 16 = |M|` pairs. Hence parity span has dimension 2; normalize two points to `(0, 0, 1, 0)` and `(0, 0, 0, 1)`. Not all 13 points can have `x = 0` (some coset would hold `\ge 4` points with `x = 0`, giving `\ge 6` pairs in the 4-element subgroup `0^2 \oplus 2C_4^2`). Branch by the minimum Hamming weight of `p = z \bmod 2` among points in `S` with `x \neq 0`: weight 0 (**B1**, anchor `(1, 0, 0, 0)`), weight 1 (**B2**, anchor `(1, 0, 1, 0)` via swapping the two `C_4` coordinates if needed, forbidding the 12 weight-0 points with `x \neq 0`), and weight 2 (**B3**, anchor `(1, 0, 1, 1)`, forbidding the 36 weight-0 and weight-1 points with `x \neq 0`). As above, `x`-basis change plus `z \mapsto z + 2Bx` clears even corrections while preserving all `x = 0` anchors, parities, and exclusions.

#### (b) Exactness of the totalizer cardinality encoding

Each CNF constructs a balanced binary tree on the sorted active element variables, splitting each node after its floor half. At an internal node of size `s`, outputs `P_1, \dots, P_{\min(K, s)}` represent "at least `r` active leaves selected", encoded by the clauses
$$\neg P_r \;\lor\; L_{i+1} \;\lor\; R_{j+1} \qquad (i + j = r - 1,\; 0 \le i \le |L|,\; 0 \le j \le |R|),$$
omitting any literal whose index exceeds its child size, together with the root unit `P_K`. Setting every `P_r` to its true threshold semantics satisfies every clause (if `\ge r` leaves are true, they cannot fit into `i` left and `j` right slots with `i + j = r - 1`), proving every qualifying subset of size `\ge K` extends to a satisfying assignment of the totalizer. Conversely, if fewer than `r` leaves are true in a node of size `\ge r`, padding actual child counts up to `i + j = r - 1` falsifies both `L_{i+1}` and `R_{j+1}` by induction, forcing `P_r` false.

### 4.3 Pure-RUP LRAT Certificate Summary

All 10 DIMACS CNFs and 10 compressed pure-RUP LRAT proofs in `certificates/` are independently reconstructed and verified by `verification/verify_all.py`:

| Formula | Active vars | Pos / Neg units | Quartet clauses | Cardinality clauses | Total clauses | Pure-RUP additions | Deleted IDs | RAT steps |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `g_C2_2_C4_K7` | 16 | 1 / 0 | 124 | 129 | 254 | 439 | 438 | 0 |
| `g_C2_3_C4_K9` | 32 | 2 / 0 | 1,176 | 344 | 1,522 | 17,368 | 16,738 | 0 |
| `g_C2_C4_2_K11` | 32 | 1 / 0 | 1,144 | 395 | 1,540 | 17,694 | 17,700 | 0 |
| `g_C2_2_C4_2_K13_B1` | 64 | 4 / 0 | 10,032 | 974 | 11,010 | 141,823 | 151,330 | 0 |
| `g_C2_2_C4_2_K13_B2` | 52 | 4 / 12 | 4,229 | 782 | 5,027 | 36,367 | 36,394 | 0 |
| `g_C2_2_C4_2_K13_B3` | 28 | 4 / 36 | 327 | 378 | 745 | 864 | 646 | 0 |
| `g_C2_4_C4_K13_B1` | 64 | 3 / 0 | 10,160 | 974 | 11,137 | 323,985 | 314,404 | 0 |
| `g_C2_4_C4_K13_B2` | 34 | 3 / 30 | 1,240 | 476 | 1,749 | 2,258 | 2,895 | 0 |
| `g_C4_3_K17_B1` | 64 | 4 / 0 | 9,968 | 1,196 | 11,168 | 35,148 | 45,174 | 0 |
| `g_C4_3_K17_B2` | 32 | 3 / 32 | 1,144 | 522 | 1,701 | 527 | 535 | 0 |
| **Total** | **418** | **29 / 110** | **39,544** | **6,170** | **45,853** | **576,473** | **586,254** | **0** |

Total propagation hints verified across the 10 traces: `12,955,358`.

---

## 5. Secondary Note: Lift Lemma for `A_6(C_6^4 \oplus C_3) \ge 116` and Lower Bounds on `s(C_6^9)` and `\eta(C_6^9)`

### 5.1 Lift Lemma

**Lemma 5 (Lift Lemma for `C_6^d \oplus C_3`).** *Let `S` be a sequence over `C_6^d` with no 6-term zero-sum subsequence, and let `H = \{x \in \operatorname{supp}(S) : m_S(x) = 5\}` be its set of multiplicity-5 elements. Define the lifted sequence `S'` over `C_6^d \oplus C_3` by*
$$m_{S'}(x, 0) = m_S(x) \quad (x \in \operatorname{supp}(S)), \qquad m_{S'}(h, 1) = 2 \quad (h \in H).$$
*Then `S'` has length `|S| + 2|H|` and contains no 6-term zero-sum subsequence.*

**Proof.** Every element of `S` has multiplicity at most `5` (since six copies sum to `0`). Suppose `T \mid S'` has length `6` and sum `(0, 0)` in `C_6^d \oplus C_3`. Write `a(x)` and `b(x)` for the multiplicities of `(x, 0)` and `(x, 1)` in `T`, so `\sum_x (a(x) + b(x)) = 6`, `0 \le a(x) \le m_S(x) \le 5`, `0 \le b(h) \le 2` for `h \in H`, and `b(x) = 0` for `x \notin H`. Looking at the `C_3`-coordinate gives `\sum_x b(x) \equiv 0 \pmod 3`, hence `\sum_x b(x) \in \{0, 3, 6\}`. Could `a(x) + b(x) > m_S(x)` for some `x`? Since `b(x) = 0` for `x \notin H`, this can only occur when `x \in H` (`m_S(x) = 5`) and `a(x) + b(x) = 6`, which forces `T` to consist solely of copies of `(x, 0)` and `(x, 1)`. Then `a(x) \le 5` and `b(x) \le 2` force `b(x) \in \{1, 2\}`, contradicting `\sum b \equiv 0 \pmod 3`. Thus `a(x) + b(x) \le m_S(x)` for every `x`, so projecting `T` onto `C_6^d` yields a valid 6-term zero-sum subsequence of `S`, contradiction. QED.

Applying Lemma 5 to Wang and Zeng's length-84 6-term zero-sum-free sequence `S_4(6)` over `C_6^4` (`arXiv:2610.25271v2`, Table 1 and Proposition 3.5; `|H| = 16` multiplicity-5 elements and `2` multiplicity-2 elements) produces the explicit length-`116` sequence `witnesses/egz_C6_4_C3_len116.json` over `C_6^4 \oplus C_3` (16 elements of multiplicity `5` and 18 elements of multiplicity `2`). Independent exact subset-sum DP in `verification/verify_all.py` verifies that it avoids `0` among all 6-term sums (`3,887` of `3,888` elements of `C_6^4 \oplus C_3` are reachable).

### 5.2 Transfer to `s(C_6^9)` and Multiplicity-Five Proof for `\eta(C_6^9) \ge 3036`

**Caveat and attribution.** The bounds below depend on three unrefereed 2026 arXiv preprints: Wang and Zeng (`arXiv:2610.25271v2`), Elsholtz (`arXiv:2610.35819v2`), and Bhowmick (`arXiv:2611.15210v1`). The explicit length-`3040` sequence in `C_6^9` is **not** materialized or directly DP-tested in this repository (only the length-`116` fiber witness in `C_6^4 \oplus C_3` is materialized and DP-verified here). Furthermore, neither `112` nor `3009` appears verbatim in Bhowmick (`arXiv:2611.15210v1`): `112 = 16 \cdot 7` is the baseline obtained by applying Bhowmick's Lemma 2.2 to `0^5 1^2` over `C_3` with four added `C_6` coordinates, and `3009 = 12 \cdot 176 + 8 \cdot 112 + 1` is the baseline derived by substituting `112` and Elsholtz's `176` (`arXiv:2610.35819v2`, Table 3 and Theorem 7.2) into Bhowmick's Theorem 3.1. Similarly, `2945 = 5 \cdot 512 + 2 \cdot 512 \cdot (3/8) + 1` is evaluated from Elsholtz's Theorem 1.4(c) (`\mu(9) = 3/8`) and Table 1.

**Corollary 6 (Conditional on Bhowmick Theorem 3.1 and Elsholtz `A_6(C_6^5) \ge 176`).**
$$s(C_6^9) \ge 3041 \qquad\text{and}\qquad \eta(C_6^9) \ge 3036.$$

**Proof.** Bhowmick (`arXiv:2611.15210v1`, Theorem 3.1 equation (3.1) and Section 3.3, with odd `m = 3`, `n = 2m = 6`, and `H = C_6^4`) constructs a 6-term zero-sum-free sequence in `C_6^9` from 12 disjoint order-6 fibers carrying copies of any valid 6-term zero-sum-free witness over `C_6^5` and 8 disjoint order-3 fibers carrying copies of any valid 6-term zero-sum-free witness over `C_6^4 \oplus C_3`, giving
$$A_6(C_6^9) \ge 12 \cdot A_6(C_6^5) + 8 \cdot A_6(C_6^4 \oplus C_3) \ge 12 \cdot 176 + 8 \cdot 116 = 3040,$$
hence `s(C_6^9) \ge 3041` (`+32` over the derived `3009` baseline and `+96` over Elsholtz's `2945`).

To prove `\eta(C_6^9) \ge 3036`, note that a lower bound on `s(G)` alone does not imply `\eta(G) \ge s(G) - 5`; one needs a multiplicity-5 element. In the explicit block assembly of Bhowmick Section 3.3, Elsholtz's length-176 block over `C_6^5` contains `32` elements of multiplicity `5` and `8` elements of multiplicity `2`, while our lifted length-116 block over `C_6^4 \oplus C_3` contains `16` elements of multiplicity `5` and `18` elements of multiplicity `2`. Because the 20 fibers are pairwise disjoint and each fiber parametrization is injective, the assembled length-`3040` sequence `W` over `C_6^9` contains `12 \cdot 32 + 8 \cdot 16 = 512` distinct elements of multiplicity `5` and `12 \cdot 8 + 8 \cdot 18 = 240` distinct elements of multiplicity `2` (`512 \cdot 5 + 240 \cdot 2 = 3040`).

Pick any element `x_0 \in C_6^9` occurring with multiplicity `5` in `W`, and translate `W` by `-x_0`: `W' = W - x_0`. Because `6 x_0 = 0` in `C_6^9`, `W'` remains 6-term zero-sum-free and contains `0` with multiplicity `5`. Let `T` be the sequence of length `3040 - 5 = 3035` obtained by deleting those `5` copies of `0` from `W'`. If `T` contained a nonempty zero-sum subsequence `U` of length `j \in \{1, 2, 3, 4, 5, 6\}`, then padding `U` with `6 - j \le 5` of the deleted zeros would yield a 6-term zero-sum subsequence of `W'`, a contradiction (see also Elsholtz `arXiv:2610.35819v2`, Lemma 2.2). Therefore `T` has no nonempty zero-sum subsequence of length `\le 6`, proving `\eta(C_6^9) \ge 3035 + 1 = 3036`. QED.

---

## 6. Verification Summary

Running `python3 verification/verify_all.py` executes the complete verification pipeline using only the Python 3 standard library:
1. Exact subset-sum DP on all `13/13` serialized witnesses in `witnesses/`.
2. Direct summation of all `2,351,257` quartets across Theorems 1 and 2 (`b = 1..5`), confirming `0` zero-sum quartets.
3. Exact pairwise-sum bijection check on all `8` extremal product witnesses (`C_4^2..C_4^5` and `C_2 \oplus C_4^1..C_2 \oplus C_4^4`).
4. Exhaustive verification of Theorem 1B over all `12,870` eight-subsets of `C_4^2` (`144` necessary, `120` counterexamples, `24` Harborth-free matching Theorem 1B).
5. Exact clause-multiset reconstruction of all `10/10` DIMACS CNFs (`45,853` clauses).
6. Strict pure-RUP LRAT replay of all `10/10` `.lrat.gz` proofs (`576,473` RUP additions, `586,254` deletions, `12,955,358` hints, `0` RAT steps).
7. Thirteen in-memory hostile negative controls (`5` witness/inverse + `4` CNF + `4` LRAT, including negative RAT hint rejection): `13/13` strictly rejected.

---

## References

1. B. Bajnok, *Additive Combinatorics: A Menu of Research Problems*, CRC Press (2018), `arXiv:1705.07444`.
2. S. Bhowmick, *On the Erdos-Ginzburg-Ziv constant of finite abelian groups*, `arXiv:2611.15210v1` (Nov 2026, unrefereed preprint).
3. Y. Edel, C. Elsholtz, A. Geroldinger, S. Kubertin, and L. Rackham, "Zero-sum problems in finite abelian groups and affine caps", *Quarterly J. Math.* 58 (2007), 159-186.
4. C. Elsholtz, *Lower bounds for the Erdos-Ginzburg-Ziv constant*, `arXiv:2610.35819v2` (Oct 2026, unrefereed preprint).
5. Y. Fan and Q. Zhong, "On the Erdos-Ginzburg-Ziv constant of finite abelian groups of high rank", *J. Number Theory* 167 (2016), 315-333.
6. W. D. Gao and R. Thangadurai, "On zero-sum sequences of prescribed length", *J. Combin. Theory Ser. A* 107 (2004), 69-86.
7. P. Guillot, L. E. Marchan, O. Ordaz, W. A. Schmid, and H. Zerdoum, `arXiv:1808.00722` (2018).
8. H. Harborth, "Ein Extremalproblem fur Gitterpunkte", *J. Reine Angew. Math.* 262/263 (1973), 356-360.
9. A. Kemnitz, "On a lattice point problem", *Ars Combin.* 16b (1983), 151-160.
10. Z. Li, "Two saturation results for Harborth sequences, and a structural obstruction in rank three for the Erdos-Ginzburg-Ziv constant", Zenodo record `24974388` (2026-12-08; inspected `2026-12-30`, zero overlap).
11. L. E. Marchan, O. Ordaz, D. Ramos, and W. A. Schmid, "Some exact values of the Harborth constant and its plus-minus weighted analogue", *Arch. Math.* 101 (2013), 501-512 (`arXiv:1308.3315`).
12. Y. Wang and J. Zeng, `arXiv:2610.25271v2` (Oct 2026, unrefereed preprint).
13. H. Zerdoum, Talk abstract, *Journees Arithmetiques 2017* (`https://conf.lmno.cnrs.fr/Ja2017/resumpdf/zerdoum.pdf`).
14. H. Zerdoum, *Constante de Harborth et constantes a somme nulle associees*, Doctoral Thesis, Universite Paris 8 (2021), `https://theses.fr/2021PA080086`.
