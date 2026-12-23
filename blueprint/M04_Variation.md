# M04 — Orthogonality relations  (`Variation.lean`)
Paper: Section 3.1. Depends on: M01, M02.

**Lemma 3.1** (`integral_mul_rational_eq_zero`). *Changed proof* (E10: in the paper the factor `p` is missing and `εr` is not small outside `E_j`). `r = r₁/r₂` is bounded for `|x| ≥ R` (degrees), so `g = φr` satisfies `|g| ≤ C|φ|` there and `g ∈ L^p`; `g` has type `≤ π` (`|φ r| ≤ C|φ|` for `|z| ≥ R`). So `ψ_ε = φ + εg ∈ PW^p`, `ψ_ε(0) = 1` (`g(0) = 0`, since `r₂(0) ≠ 0`). `N(ε) = ∫|φ + εg|^p` has a minimum at `ε = 0`.
Elementary (`abs_one_add_rpow_sub_one_le`): for `p > 0` there is `C_p` with `||1 + u|^p - 1| ≤ C_p(|u| + |u|^p)` for real `u`, and `≤ C_p|u|` if `p ≤ 1`. (For `|u| ≤ 1/2` mean value theorem; for `|u| ≥ 1/2`, `|1+u|^p ≤ (3|u|)^p`; if `p ≤ 1`, `|u|^p ≤ 2^{1-p}|u|` there.)
`φ`, `r` are real on `ℝ` (Lemma 2.3). For a.e. `x` (`φ(x) ≠ 0`, `r₂(x) ≠ 0`), with `|ε| ≤ 1`: `|(|φ + εg|^p - |φ|^p)/ε| ≤ C_p(|φ|^p|r| + |g|^p)`; for `p ≤ 1` the second term is not needed; integrable by hypothesis and because `g ∈ L^p`. The quotient tends to `p|φ|^p r`. Dominated convergence: `N'(0) = p∫|φ|^p r`, and `N'(0) = 0` at a minimum.

**Lemma 3.2, zeros are real.** Suppose `φ(a + bi) = 0`, `b ≠ 0`. `φ` is real on `ℝ`, so `φ(a - bi) = 0`. `Q(z) = (z-a)² + b²` divides `φ` (`dslope` twice). `x² ≤ 2(x-a)² + 2a² ≤ K Q(x)`, `K = 2 + 2a²/b²`. `ψ = φ - (1/K) z²φ/Q` is in `PW^p`, `ψ(0) = 1`, and `ψ(x) = φ(x)(1 - x²/(KQ(x)))`, factor in `[0, 1]`, and `< 1` for `x ≠ 0`. So `∫|ψ|^p < ∫|φ|^p`.

**Lemma 3.2, multiplicities.** Let `t` be a zero of order `n ≥ 2`; `t ≠ 0`. *If `np > 1`*: Lemma 3.1 with `r = z²/(z-t)²`: `|φ|^p r = O(|x-t|^{np-2})` near `t`, integrable, and `|φ|^p r ≥ 0` is not a.e. zero, contradiction with integral 0. This covers (b), `p < 1/2` and `n > 1/p`; and (a) for `p > 1/2`, and for `p = 1/2`, `n ≥ 3`.
*The case `p = 1/2`, `n = 2`* (E1: the gain is `cε² log(1/ε)`, not `cε log(1/ε)`). For `0 < ε < min(1, |t|)/2`, `φ_ε(z) = φ(z) (1 - z/(t-ε))(1 - z/(t+ε))/(1 - z/t)²` is in `PW^p`, value 1 at 0. With `x = t + ξ`: `|φ_ε(x)| = |φ(x)| |1 - ε²/ξ²| λ_ε`, `λ_ε = (1 - ε²/t²)^{-1}`, `λ_ε^{1/2} ≤ 1 + Cε²`. Let `N = ∫|φ|^{1/2}`.
 * `|ξ| ≤ ε`: `|φ(t+ξ)| ≤ Aξ²`, so `|φ_ε|^{1/2} ≤ C ε` and the integral is `≤ Cε²`.
 * `|ξ| ≥ ε`: `|1 - ε²/ξ²|^{1/2} ≤ 1 - ε²/(2ξ²)`. For `ε ≤ |ξ| ≤ ρ` (`ρ` fixed, `|φ(t+ξ)|^{1/2} ≥ c|ξ|` there) the gain is at least `∫_{ε≤|ξ|≤ρ} c|ξ| ε²/(2ξ²)dξ = cε² log(ρ/ε)`.
 So `∫|φ_ε|^{1/2} ≤ (1 + Cε²)(N - cε² log(ρ/ε)) + Cε² < N` for small `ε`. Contradiction.
`IsExtremal.deriv_ne_zero` for complex `z`: zeros are real; `deriv = 0` at a zero means order `≥ 2`.

**Lemma 3.3.** (a) `r = x/(x - t)`; (b) `r = x²/((x-t)(x-s))`. `φ(z)/(z-t)` is entire (`dslope`). Integrable: near `t`, `|φ|^p/|x-t| ≤ C|x-t|^{p-1}`, `p > 0`; away from `t, s` the factor `r` is bounded.

**`sq_deriv_add_sq_le`** (*replaces* the quotation of [12] in Lemma 3.4, and gives Bernstein's inequality (7.7) and the Riesz formula (7.6) used in M13).
*Step 1, a Fourier series.* Fix `0 < θ < π`. `H(λ) = (iλ sin θ - π cos θ)e^{iλθ/π}` on `[-π, π]` is continuous with `H(±π) = -π`. Its Fourier coefficients are `c_n = (1/2π)∫H(λ)e^{-iλn}dλ = -π(-1)^n sin²θ/(θ - πn)²` (integrate by parts, or differentiate `∫e^{iλa}dλ = 2 sin(πa)/a` in `a = θ/π - n`). They are summable, so `H(λ) = Σc_n e^{iλn}` on `[-π, π]` (`AddCircle.hasSum_fourier_series_apply_of_summable`; put `H` on the circle with `AddCircle.liftIco`, `AddCircle.liftIco_continuous`). At `λ = π`: `Σ|c_n| = π`.
*Step 2.* For `f ∈ PW²`, `f(x) = ∫_{-π}^{π}ψ(λ)e^{iλx}dλ`, `ψ ∈ L² ⊂ L¹`: `f'(x) sin θ - π f(x) cos θ = Σ c_n f(x + n - θ/π)`. So `|f'(x) sin θ - πf(x) cos θ| ≤ πM` if `|f| ≤ M` on `ℝ`.
*Step 3.* For bounded `f` of type `≤ π` let `f_δ(z) = f((1-δ)z) sinc(πδz)`: type `≤ π`, in `L²`, `|f_δ| ≤ M` on `ℝ`, `f_δ → f`, `f_δ' → f'` at each point as `δ → 0`. So Step 2's inequality holds for `f`.
*Step 4.* `f` real on `ℝ`, so `f'(x)` is real too: choose `θ` with `(sin θ, cos θ)` proportional to `±(f'(x), -πf(x))` (if `f'(x) = 0` the claim is `|f| ≤ M`). `f'² + π²f² ≤ π²M²`.
Keep as separate lemmas: `norm_deriv_le` (`|f'| ≤ πM`, `θ = π/2`, no reality needed) and `hasSum_riesz` (Step 2 for `θ = π/2`, for all bounded `f`: (7.6), by Step 3 and dominated convergence of the series; the points here are `x + n - 1/2`: replace `n` by `n + 1`).

**Lemma 3.4.** `M = |f(ξ)|`; changing signs, `f(ξ) = M > 0`, and by symmetry `x = ξ + u`, `0 ≤ u ≤ 1/2`. For `M' > M` let `ϑ(s) = arccos(f(s)/M')`: differentiable, `|ϑ'| = |f'|/√(M'² - f²) ≤ π` by the inequality. So `ϑ(ξ+u) ≤ arccos(M/M') + πu`, which is `≤ π` for `M'` near `M`; `cos` decreases on `[0,π]`: `f(ξ+u) ≥ M' cos(arccos(M/M') + πu)`. Let `M' → M`.

## Implementation notes
* The analytic part (Bernstein, Riesz, Duffin–Schaeffer, Lemma 3.4) is in `PointEvaluation/Variation/Bernstein.lean`
  (file-length limit); it does not use M01 or M02. `abs_one_add_rpow_sub_one_le` stays in `Variation.lean`, moved
  above Lemma 3.1. Neither the AnalysisToolkit nor the other libraries had the sharp constant.
* Step 1: the Fourier coefficients are computed with an explicit antiderivative of `(αλ + β) e^{iaλ}`.
  `Σ|c_n| = π` is the value of the series at `λ = π`.
* `sinc` of a complex argument is `dslope Complex.sin 0`.
* Lemma 3.1 does not use that `φ` or `r` are real on `ℝ` beyond `g = φ r` a.e.:
  `|φ + εg|^p = |φ|^p |1 + εr|^p`. So Lemma 2.3 is used only in Lemma 3.2 (zeros are real).
* The fact "`φ r = g` entire, `deg r₁ ≤ deg r₂` implies `g ∈ PW^p`" is one private lemma, used in 3.1, in
  3.2 (real zeros) and in the case `p = 1/2`.
* Lemma 3.2, `p = 1/2`, `n = 2`: `φ_ε = λ(φ - ε² h)` with `h = φ/(z - t)²`, `λ = t²/(t² - ε²)`, which gives
  membership in `PW^p` at once; `λ^{1/2} ≤ λ ≤ 1 + 2ε²/t²`. The integral comparison is a lemma on a weight
  `w` with `c ≤ w ≤ W` near `t`.
* Lemma 3.4: `arccos(M/M') + πu ≤ π` holds for every `M' > M`, so no restriction to `M'` near `M`.

Final names after the quality pass:
* Growth of polynomials: Mathlib's `Polynomial.isBigO_cobounded_of_degree_le` (in `exists_norm_eval_le`);
  the private `tendsto_eval_div_pow` is gone.
* `ae_apply_ne_zero` (an entire `f` with `f 0 ≠ 0` is a.e. nonzero on `ℝ`) is public in `Variation.lean`.
* Long proofs are split: `hasDerivAt_integral_mul_abs_one_add_rpow` (Lemma 3.1), `sqrt_abs_sq_sub_sq_le`,
  `integral_indicator_inv_abs_sub`, `exists_forall_abs_sub_le_mem_Icc`, `exists_pos_le_log`,
  `IsExtremal.normPow_half_le` (Lemma 3.2); in `Bernstein.lean`, `hasDerivAt_paleyWienerFunction` and
  `mul_cos_le_of_sq_deriv_add_sq_le`.
