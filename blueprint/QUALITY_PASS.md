# Quality pass (Tau Ceti filters)

Final pass (2026-12-23) on the finished formalization, with the criteria Q1–Q6 of `GUIDE_quality.md`, in six parts by independent agents, and a last pass for the duplicates between the parts.

## Mechanical checks on the final tree
* `scripts/lbuild PointEvaluation PointEvaluationChallenge PointEvaluationSolution`: success; the only warnings are the 42 intended `sorry`s of `PointEvaluationChallenge.lean`.
* `#lint in PointEvaluation` (14 linters): no error.
* Axioms of all the constants of the project modules (about 1970): `propext`, `Classical.choice`, `Quot.sound` only.
* `scripts/check_constants.sh`: the constants of `PointEvaluationChallenge.lean` are equal to those of the project. `lake comparator`: see `comparator/last_run.log`.
* No `sorry`, `axiom`, `native_decide`, `set_option` or `nolint` in `PointEvaluation/`. 33 files, about 25000 lines.
* `scripts/check_statements.py` was used at every merge. The reviewed statements did not change, except three from which unused hypotheses were removed: `IsExtremal.comp_neg` (`0 < p`), `weightedProd_logDeriv_strictAntiOn` (`s` injective, `ι` countable), `hasSum_logDeriv_weightedProd` (`ι` countable).
* Not run: `linter.flexible`.

## Q1–Q6
* **Q1, library duplicates: changed.** Tau Ceti: Cauchy–Schwarz for integrals, logarithms of holomorphic functions without zeros, integrability of powers at infinity, the Beta integral, the norm of a class in `L²`. Mathlib: divisor and order of an entire function, entire functions of polynomial growth, the remainder of the
  exponential series. The search was by name and keyword. Two modules of Tau Ceti that are not compiled in the shared store could shorten `LargeP` (sums of `1/(2n+1)²`) and the proofs that use `sinc ≥ 0`.
* **Q2, project duplicates: changed.** One copy of the reproducing kernel at the origin and `∫ sinc² = 1` (`Basic`), of the Hadamard factorization, the countability of the zeros and the facts on the sequence of zeros (`Zeros`). Kept: `sin_le_sin_of_mem` in `SmallP` and `DualityAux` are different lemmas with the same name, both
  private; the balance of `Ψ` inside and outside an interval is proved for one use in `DualityAux` and for another one in `GapsCommon`.
* **Q3, hypotheses and imports: changed.** Unused hypotheses, `have`s, `classical`s and imports removed. Superfluous hypotheses that were kept, because they are in the paper or make the statement clearer: `φ ≠ 0` in Theorem 3.6 and Corollary 3.9, `0 ≤ D` in `pointConst_rpow_le_of_dual`.
* **Q4, proofs: changed.** No proof has more than about 100 lines. Before, about 40 had. No `maxHeartbeats` is needed.
* **Q5, names and docstrings: changed.** Every declaration has a docstring, private ones included.
* **Q6, blueprint: changed.** All the documents end with "Implementation notes". The plans above them are the original ones and may name helpers that were not used.

## Numerical proofs
`decide +kernel` is used in six lemmas of `Prolate.lean` (exact rational sums, about 18 s in total). It is checked by the kernel and adds no axiom. `SmallPNumerics.lean` takes about 5 s.

## Candidates for the library
General lemmas that could go to a common library; (p) marks private ones. That they are missing from Mathlib and Tau Ceti was only checked by name.

| Name | File | Statement |
|---|---|---|
| `hasSum_riesz` | Variation/Bernstein | formula of M. Riesz for the derivative, for functions of type `π` bounded on `ℝ` |
| `norm_deriv_le` | Variation/Bernstein | Bernstein's inequality with the sharp constant, type `π` |
| `sq_deriv_add_sq_le` | Variation/Bernstein | Duffin–Schaeffer: `f'² + π² f² ≤ π² ‖f‖_∞²` for real `f` of type `π` |
| `harnack_ball` | Harnack | Harnack's inequality on a disc for the real part of a holomorphic function |
| `harnack_upperHalfPlane` | Harnack | the same on the upper half-plane |
| `exists_eq_mul_of_simple_zeros` | Quotient | division of entire functions by a function with simple zeros |
| `finite_realZeros_inter_Icc` | Zeros | an entire function has finitely many real zeros in a bounded interval |
| `conj_apply_conj_of_real` | Zeros | an entire function that is real on `ℝ` commutes with the conjugation |
| `orderLE_one_of_isExpTypeLE` | Zeros | exponential type implies order at most one |
| `hadamard_eq` | Zeros | Hadamard's factorization for functions of exponential type |
| `hadamard_hasProd` | Zeros | its product over the zeros, with multiplicities |
| `integral_line_eq_zero` (p) | PowerFormula | the integral of a holomorphic `O(1/\|z\|²)` function along a horizontal line is `0` |
| `integral_boundary_eq_zero` (p) | PowerFormula | the same for the boundary values on `ℝ` |
| `hasDerivAt_paleyWienerFunction` (p) | Variation/Bernstein | derivative of a Paley–Wiener integral |
| `hasDerivAt_integral_mul_abs_one_add_rpow` (p) | Variation | derivative in `ε` of `∫ w \|1 + εr\|^p` |
| `tendsto_eLpNorm_comp_mul_sub` | Convex | dilations are continuous in `L^p` |
| `exists_schwartzMap_eq_mul_comp` | ConvexAux | a function of temperate growth times a dilated Schwartz function is Schwartz |
| `setIntegral_norm_inner_sq_le` (p) | Prolate | `∫ \|⟪K x, v⟫\|²` bounded by the Hilbert–Schmidt norm of the kernel `⟪K x, K y⟫` |
| `moment_of_even` (p) | Prolate | closed form of `∫∫ (u-v)^m (u+v)^n` over `[-1,1]²` |
| `abs_sin_sub_sinSum_le` (p) | Prolate | Taylor bound for `sin` of every order on `ℝ` |
| `abs_sinc_sub_le` (p) | Prolate | the same for `sinc` |
| `cos_sin_taylor` (p) | SmallPNumerics | alternating Taylor bounds for `cos` and `sin` |
| `expNeg_taylor` (p) | SmallPNumerics | alternating Taylor bounds for `exp(-x)` |
| `integral_pow_mul_hornerEval` (p) | SmallPNumerics | exact integrals of polynomials given by lists of coefficients |
| `tendsto_prod_cos` | GapsAux | Euler's product for `cos πu` |
| `integral_one_sub_sq_rpow` (p) | LargeP | `∫_{-1}^1 (1-u²)^q` with the Gamma function |
| `Gamma_add_half_sq_le` (p) | LargeP | `Γ(s+1/2)² ≤ s Γ(s)²` |
| `sum_order_mul_log_le` (p) | SmallP | Jensen's inequality with multiplicities |
| `analyticOrderNatAt_neg_of_even` (p) | SmallP | the zeros `±z` of an even function have the same order |
| `hasProd_ofReal` (p) | GammaFun | a real product converges in `ℂ` iff it converges in `ℝ` |
| `weightedProd_logDeriv_strictAntiOn` | Dense | products `∏ \|1 - x/s_i\|^{α_i} e^{α_i x/s_i}` are strictly log-concave between their zeros |
| `integral_le_rpow_mul_rpow` | GapsAux | Hölder's inequality from a pointwise bound by a geometric mean |
| `setIntegral_compl_Ioo_le` | DenseAux | tail of an integral with power decay |
| `exists_beta_integral` | SeparatedAux | the Beta integral on an interval |
| `inner_toLp_toLp` | DeBrangesBasis | the inner product of two classes in `L²` as an integral |
