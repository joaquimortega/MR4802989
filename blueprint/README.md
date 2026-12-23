# Blueprint
Paper: O. F. Brevig, A. Chirre, J. Ortega-Cerdà, K. Seip, *Point evaluation in Paley–Wiener spaces*, J. Anal. Math. 153 (2024), 595–670. The printed PDF is the source.
Namespace `PointEval`. `PW p` = `PW^p`; `normPow p f` = `‖f‖_p^p`; `pointConst p` = `C_p`; `IsExtremal p φ` = solution of (1.6); `IsZeroSeq φ t`: the positive zeros, `t 0 < t 1 < …` (the paper starts at `t_1`).

| Doc | Lean file | Content | Depends on |
|---|---|---|---|
| M01 | `Defs`, `Basic` | (1.1), (1.2), (1.6), Lemma 2.1, Theorem 2.2, Lemma 2.3 | library |
| M02 | `Zeros` | Hadamard factorization, consequences | Tau Ceti |
| M03 | `PowerFormula` | Theorem 2.4 | M01, M02 |
| M04 | `Variation`, `Variation/Bernstein` | Lemmas 3.1–3.4 | M01, M02 |
| M05 | `ConvexAux`, `Convex` | Lemma 3.5, Theorem 3.6, Corollaries 3.7–3.9, Theorem 3.10 | M04 |
| M06 | `Prolate` | Section 3.3, bounds that replace Table 1 (**numerical**) | M01 |
| M07 | `SeparatedAux`, `Separated` | Theorem 1.4 (a), (b), Lemma 4.1 | M02, M04 |
| M08 | `WeightedProd`, `PsiShape`, `DenseAux`, `Dense` | Theorem 1.4 (c), Lemmas 4.2–4.4 | M05, M07 |
| M10 | `GapsAux`, `GapsCommon`, `GapsFirst`, `Gaps` | Theorem 5.1, Lemmas 5.2, 5.3, Theorem 1.5 (**numerical constants**) | M05, M06 |
| M11 | `Combinatorics`, `UpperBound` | Section 6, Theorem 1.1 | M03, M10 |
| M12 | `GammaFun` | Section 7.1 | M01 |
| M13 | `LargeP` | Theorem 1.2 | M05, M12 |
| M14 | `SmallPNumerics`, `SmallP` | Lemmas 7.2, 7.3, Theorem 1.3, Corollary 7.4, Theorems 7.5, 7.6 (**(b) numerical**) | M03, M04, M12 |
| M15 | `Harnack`, `DualityAux`, `Duality` | Lemmas 8.2, 8.3, (8.4), (8.5), Theorem 8.1 | M01, M02, M04, M08 |
| M16 | `Quotient`, `DeBrangesBasis`, `DeBrangesExpansion`, `DeBrangesMidpoint`, `DeBranges` | Lemma 8.4, (8.10), Theorems 8.5, 8.6 | M04, M15 |

**Numerical parts.** (1) Table 1: replaced by weaker upper bounds with a proof (M06). (2) The integrals `A`, `B` of Theorem 1.5(b): replaced by explicit logarithms (M10). (3) Theorem 1.3(b): the paper's interval has margins of `10^{-8}`; we prove `[1.13, 1.149]` (M14).
**Literature.** Everything that is quoted and needed is proved or in the libraries (Hadamard, Phragmén–Lindelöf, Plancherel–Pólya, Montel, Paley–Wiener). Avoided: Carleson measures for `H¹`, Levinson's density theorem, the theorem of Duffin and Schaeffer, Binet's formula, prolate spheroidal functions.
**Not formalized:**
* (1.3) (quoted from Hörmander and Bernhardsson); (1.4), (1.5), Figure 1 and `C_p > p/2` for `1 ≤ p < 2` (numerical evidence); `C_p ≤ p/2-A(p-2)` (announced without proof); the remark that `2/3` in Theorem 1.5(b) can be `0.6778` (p. 600, no proof); `C_1 ≥ 0.53997…` (p. 642, numerical).
* The remark `limsup(t_{n+1}-t_n) ≤ 1.0805` for `p = 1`, and the last row of Table 1, which it uses.
* (3.10), `Φ̂ ∈ L^p` for `p ≥ 2`, `Φ*φ₂ = φ₂` (p. 613), (3.12) (Hausdorff–Young).
* The spectral facts of Section 3.3 quoted from Landau, Pollak and Slepian: only an upper bound is needed and proved.
* Lemmas 6.4–6.6 as separate statements: they are steps of the algorithm that `integral_kernelK_le` replaces.
* The first equality of (7.1) (Ramanujan's integral).
* Section 9: the conjectures, and the results that the paper proves or announces there, which are not used in Sections 1–8: the asymptotic formula (9.2) for `H^p`; the property of uniqueness sets for `p ≥ 2`, before Conjecture 9.11 (p. 664); the computations with the convolution equation of Section 9.4 (pp. 667–669).

**Statements that differ from the paper:**
* **Theorem 8.6 is false as printed** for every `p` in its range (`IsExtremal.not_summable_midpoint`); proved with `n⁴` for `n²`.
* Theorem 1.3(b): `[1.13, 1.149]` for `[1.1393830, 1.1481785]`. Table 1: upper bounds.
* Lemma 4.4: `p > 1` (its proof needs it), and neighbouring gaps at most `K` times the gap (`K = 1` in the paper, which uses more in Theorem 8.6).
* Theorem 3.10 for `p = 1`: the functional is defined on `PW^1`. Lemma 5.3: at the points where the quotient is `0/0` Lean gives the value `0`, so these points are excluded. Lemma 4.1: better constant, `(2/π)^{2m}`.
