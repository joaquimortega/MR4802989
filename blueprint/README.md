# Blueprint
Paper: O. F. Brevig, A. Chirre, J. Ortega-Cerdà, K. Seip, *Point evaluation in Paley–Wiener spaces*, J. Anal. Math. 153 (2024), 595–670. The printed PDF is the source.
Namespace `PointEval`. `PW p` = `PW^p`; `normPow p f` = `‖f‖_p^p`; `pointConst p` = `C_p`; `IsExtremal p φ` = solution of (1.6); `IsZeroSeq φ t`: the positive zeros, `t 0 < t 1 < …` (the paper starts at `t_1`).

| Doc | Lean file | Content | Depends on |
|---|---|---|---|
| M01 | `Defs`, `Basic` | (1.1), (1.2), (1.6), Lemma 2.1, Theorem 2.2, Lemma 2.3 | library |
| M02 | `Zeros` | Hadamard factorization, consequences | Tau Ceti |
| M03 | `PowerFormula` | Theorem 2.4 | M01, M02 |
| M04 | `Variation` | Lemmas 3.1–3.4 | M01, M02 |
| M05 | `Convex` | Lemma 3.5, Theorem 3.6, Corollaries 3.7–3.9, Theorem 3.10 | M04 |
| M06 | `Prolate` | Section 3.3, bounds that replace Table 1 (**numerical**) | M01 |
| M07 | `Separated` | Theorem 1.4 (a), (b), Lemma 4.1 | M02, M04 |
| M08 | `Dense` | Theorem 1.4 (c), Lemmas 4.2–4.4 | M05, M07 |
| M10 | `Gaps` | Theorem 5.1, Lemmas 5.2, 5.3, Theorem 1.5 (**numerical constants**) | M05, M06 |
| M11 | `UpperBound` | Section 6, Theorem 1.1 | M03, M10 |
| M12 | `GammaFun` | Section 7.1 | M01 |
| M13 | `LargeP` | Theorem 1.2 | M05, M12 |
| M14 | `SmallP` | Lemmas 7.2, 7.3, Theorem 1.3, Corollary 7.4, Theorems 7.5, 7.6 (**(b) numerical**) | M03, M04, M12 |
| M15 | `Duality` | Lemmas 8.2, 8.3, (8.4), (8.5), Theorem 8.1 | M08 |
| M16 | `DeBranges` | Lemma 8.4, Theorems 8.5, 8.6 | M15 |

**Numerical parts.** (1) Table 1: replaced by weaker upper bounds with a proof (M06). (2) The integrals `A`, `B` of Theorem 1.5(b): replaced by explicit logarithms (M10). (3) Theorem 1.3(b): the paper's interval has margins of `10^{-8}`; we prove `[1.13, 1.149]` (M14).
**Literature.** Everything that is quoted and needed is proved or in the libraries (Hadamard, Phragmén–Lindelöf, Plancherel–Pólya, Montel, Paley–Wiener). Avoided: Carleson measures for `H¹`, Levinson's density theorem, the theorem of Duffin and Schaeffer, Binet's formula, prolate spheroidal functions.
**Not formalized:** (1.3) (quoted from Hörmander and Bernhardsson), (1.4)/(1.5) and Figure 1 (numerical evidence), the first equality of (7.1), (3.12) (Hausdorff–Young), the bound `C_p ≤ p/2-A(p-2)` (announced without proof in the introduction), the remark `limsup(t_{n+1}-t_n) ≤ 1.0805` for `p = 1`, Lemmas 6.4–6.6 as separate statements, the conjectures of Section 9.
