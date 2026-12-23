# Formalization of Brevig, Chirre, Ortega-Cerdà and Seip, *Point evaluation in Paley–Wiener spaces* (2024)

A Lean 4 / Mathlib formalization of

> O. F. Brevig, A. Chirre, J. Ortega-Cerdà, K. Seip, *Point evaluation in Paley–Wiener spaces*, J. Anal. Math. **153** (2024), 595–670. [doi:10.1007/s11854-024-0338-z](https://doi.org/10.1007/s11854-024-0338-z). MR4802989.

Page numbers are those of the journal. The formalization was directed by one of the authors.

The paper studies the smallest constant `C_p` with `|f(0)|^p ≤ C_p ‖f‖_p^p` for the entire functions of exponential type at most `π` in `L^p(ℝ)`, `0 < p < ∞`, and the extremal functions `φ_p`: their zeros, their orthogonality properties, and the behaviour of `C_p` when `p → 0` and `p → ∞`.

## What is proved

All the theorems, corollaries and lemmas of Sections 1–8, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. One theorem is false as printed (Theorem 8.6), and is proved in a corrected form. Lemma 4.4 is proved for `p > 1`, the range in which it is used. Two numerical results are proved with weaker constants. Lemmas 6.4–6.6 are not stated separately, because another proof replaces them.

| Paper | Lean (namespace `PointEval`) | File |
|---|---|---|
| Existence in (1.6); `C_p` increases with `p` | `exists_isExtremal`, `pointConst_mono` | `Basic.lean` |
| Theorem 1.1: `C_p ≤ p/2` for `2 ≤ p ≤ 4`; `C_p < p/2` for `p > 2` | `pointConst_le_of_mem_Icc`, `pointConst_lt_half` | `UpperBound.lean` |
| Theorem 1.2: `C_p` for `p → ∞` | `exists_pointConst_sub_sqrt_bounds` | `LargeP.lean` |
| Theorem 1.3 (a), and (b) with `1.13 ≤ c₀ ≤ 1.149` | `tendsto_two_div_mul_pointConst`, `smallPConst_mem_Icc` | `SmallP.lean` |
| Theorem 1.4: the zeros are real; (a), (b) | `IsExtremal.im_eq_zero_of_apply_eq_zero`, `IsExtremal.exists_iUnion_uniformlyDiscrete`, `IsExtremal.uniformlyDiscrete` | `Variation.lean`, `Separated.lean` |
| Theorem 1.4 (c) | `IsExtremal.uniformlyDense` | `Dense.lean` |
| Theorem 1.5: gaps between the zeros | `IsExtremal.three_fifths_le_sub`, `IsExtremal.two_div_pi_le`, `IsExtremal.two_thirds_le_sub` | `Gaps.lean` |
| Lemma 2.1, (2.1), Theorem 2.2, Lemma 2.3 | `pointConst_nat_mul_le`, `two_mul_integral_normSq_mul_sinc`, `pointConst_four_le`, `IsExtremal.im_ofReal_eq_zero` | `Basic.lean` |
| Theorem 2.4 | `norm_rpow_eq_integral_zerosBetween` | `PowerFormula.lean` |
| Lemmas 3.1–3.4 | `IsExtremal.integral_mul_rational_eq_zero`, `IsExtremal.deriv_ne_zero`, `IsExtremal.analyticOrderNatAt_le`, `IsExtremal.integral_mul_sq_div_eq_zero`, `norm_mul_cos_le_norm` | `Variation.lean`, `Variation/Bernstein.lean` |
| Lemma 3.5, Theorem 3.6, Corollaries 3.7–3.9, Theorem 3.10 | `existsUnique_isExtremal`, `IsExtremal.exists_zeros`, `isExtremal_iff_forall_integral_mul_dualFun`, `IsExtremal.lintegral_sq_mul_eq_top`, `isExtremal_two_iff`, `isExtremal_iff_forall_schwartz`, `pointConst_rpow_le_of_dual`, `pointConst_rpow_le_eLpNorm` | `Convex.lean` |
| Section 3.3, upper bounds in place of Table 1 | `concentration_three_fifths`, `concentration_two_div_pi`, `concentration_two_thirds` | `Prolate.lean` |
| Lemmas 4.1–4.4 | `symmetrization_lower_bound`, `weightedProd_logDeriv_strictAntiOn`, `IsExtremal.exists_forall_isMaxOn_dist`, `IsExtremal.exists_psiFun_le_midpoint` | `Separated.lean`, `Dense.lean` |
| Theorem 5.1, Lemmas 5.2, 5.3 | `IsExtremal.half_le_abs_of_apply_eq_zero`, `IsExtremal.one_sub_le_mul_max`, `ratioFun_antitoneOn_right` | `Gaps.lean` |
| Section 6, Corollary 6.1 | `integral_kernelK_le`, `IsExtremal.pointConst_le_integral_kernelK` | `UpperBound.lean` |
| Lemma 7.1 | `hasProd_gammaFun`, `norm_gammaFun_le_left`, `norm_gammaFun_le_of_le`, `norm_gammaFun_le_cos` | `GammaFun.lean` |
| Lemmas 7.2, 7.3, Corollary 7.4, Theorems 7.5, 7.6 | `zeroCount_le_of_norm_le`, `pointConst_le_mul`, `tendsto_two_div_mul_evenPointConst`, `smallPConst_le`, `inv_smallPConst_le` | `SmallP.lean` |
| Theorem 8.1, Lemmas 8.2, 8.3, (8.4), (8.5) | `IsExtremal.integral_mul_dualFun_of_schwartz`, `exists_tsum_norm_deriv_rpow_le`, `IsExtremal.exists_infDist_le`, `IsExtremal.exists_infDist_le_of_one_le`, `IsExtremal.tendsto_infDist_div` | `Duality.lean` |
| Lemma 8.4, Theorem 8.5: the de Branges space `B_p` | `IsExtremal.lintegral_normSq_mul_eq_top`, `dBSpace_add_smul_mem`, `dBSpace_complete`, `dBBasis_orthogonal`, `dBBasis_dense`, `dBSpace_H1`, `dBSpace_H2`, `dBSpace_H3` | `DeBranges.lean` |
| Theorem 8.6, corrected; the printed form is false | `IsExtremal.summable_midpoint`, `IsExtremal.not_summable_midpoint` | `DeBranges.lean` |

**The main correction.** Theorem 8.6 says that `∑ 1/(|φ_p(μ_n)|^p n²) < ∞`, where `μ_n` are the midpoints between consecutive zeros. The series diverges for every `p` in the range of the theorem; the theorem is true with `n⁴` in place of `n²`. All the corrections are in [`NOTEBOOK.md`](NOTEBOOK.md), and in the corrected paper [`fixed/paley_wiener_point_evaluation_fixed.pdf`](fixed/paley_wiener_point_evaluation_fixed.pdf).

**Numerical parts.** All the constants are proved with exact rational arithmetic in Lean.
- *Theorem 1.3 (b).* The paper has `1.1393830 ≤ c₀ ≤ 1.1481785`, with margins of about `10⁻⁸` found by computer. Here `1.13 ≤ c₀ ≤ 1.149`.
- *Table 1.* The paper takes the largest eigenvalue `λ₀` of the time–frequency concentration operator from tables and programs. Here three upper bounds are proved, a little larger than the values of the table, and they are enough for Section 5.
- *Theorem 1.5 (b).* The two integrals that the paper computes numerically are bounded by explicit logarithms. The constants of the theorem do not change.

**Not proved:** what the paper only quotes, announces or supports with numerical evidence, that is (1.3), (1.4), (1.5), `C_p > p/2` for `1 ≤ p < 2`, `C_p ≤ p/2 - A(p-2)`, the constants `0.6778` (p. 600), `1.0805` and `0.53997…`, and the last row of Table 1; the remarks (3.10) and (3.12); the first equality of (7.1); and Section 9 (conjectures and some related remarks and computations, which Sections 1–8 do not use). The complete list is in [`blueprint/README.md`](blueprint/README.md).

## Statements

- `PW p` is the space `PW^p`: the entire functions of exponential type at most `π` with restriction to the real line in `L^p`. `normPow p f` is `‖f‖_p^p`, `pointConst p` is `C_p`, and `IsExtremal p φ` says that `φ` solves (1.6).
- `IsZeroSeq φ t`: the positive zeros of `φ` are `t 0 < t 1 < …`. The paper starts at `t_1`.
- `zerosBetween f x` is the number of zeros between `0` and `x`, with multiplicities; with it, Theorem 2.4 is one integral instead of a sum over the gaps.
- `𝓕` is Mathlib's Fourier transform: the band `|ξ| < π` of the paper is `|ξ| < 1/2`.
- Statements that differ from the paper: the list at the end of [`blueprint/README.md`](blueprint/README.md).

## Repository

| Path | Content |
|---|---|
| `PointEvaluation/` | the formalization |
| `PointEvaluationChallenge.lean`, `PointEvaluationSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and one detailed proof document per module |
| `reviews/` | independent reviews of the blueprint and of the statements |
| `NOTEBOOK.md` | mistakes, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- `lake build PointEvaluation`: no errors, no warnings (Mathlib standard linter set).
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator` accepts the 42 main theorems of [`comparator/config.json`](comparator/config.json) against `PointEvaluationChallenge.lean`, which depends only on Mathlib. The log is [`comparator/last_run.log`](comparator/last_run.log), the instructions are in [`comparator/README.md`](comparator/README.md).
- `blueprint/QUALITY_PASS.md` has the details, and a list of general lemmas that could go to a library.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.3.0` (a private library of the same author; Mathlib and Tau Ceti come through it). The two commands work only with access to that library.

```sh
lake exe cache get
lake build PointEvaluation
```
