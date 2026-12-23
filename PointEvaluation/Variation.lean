/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Zeros
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Orthogonality relations and simple consequences (Section 3.1)
-/

public section

open MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ g f : ℂ → ℂ}

/-- **Lemma 3.1.** Let `r = r₁/r₂` be a real rational function with `deg r₁ ≤ deg r₂`, `r(0) = 0`,
such that `φ r` is an entire function (called `g` here) and `|φ|^p r` is integrable. Then
`∫ |φ|^p r = 0`. -/
theorem IsExtremal.integral_mul_rational_eq_zero (hp : 0 < p) (hφ : IsExtremal p φ) {r₁ r₂ : ℝ[X]}
    (hdeg : r₁.natDegree ≤ r₂.natDegree) (h1 : r₁.eval 0 = 0) (h2 : r₂.eval 0 ≠ 0)
    (hg : Differentiable ℂ g)
    (hgr : ∀ z, g z * (r₂.map (algebraMap ℝ ℂ)).eval z = φ z * (r₁.map (algebraMap ℝ ℂ)).eval z)
    (hint : Integrable fun x : ℝ ↦ ‖φ x‖ ^ p * (r₁.eval x / r₂.eval x)) :
    ∫ x : ℝ, ‖φ x‖ ^ p * (r₁.eval x / r₂.eval x) = 0 := by
  sorry

/-- **Lemma 3.2**, first part: the zeros of a solution of (1.6) are real. -/
theorem IsExtremal.im_eq_zero_of_apply_eq_zero (hp : 0 < p) (hφ : IsExtremal p φ) {z : ℂ}
    (hz : φ z = 0) : z.im = 0 := by
  sorry

/-- **Lemma 3.2** (a): if `p ≥ 1/2`, the zeros are simple. -/
theorem IsExtremal.deriv_ne_zero (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) {z : ℂ} (hz : φ z = 0) :
    deriv φ z ≠ 0 := by
  sorry

/-- **Lemma 3.2** (b): if `p < 1/2`, the zeros have multiplicity at most `1/p`. -/
theorem IsExtremal.analyticOrderNatAt_le (hp : 0 < p) (hp2 : p < 1 / 2) (hφ : IsExtremal p φ)
    (z : ℂ) : (analyticOrderNatAt φ z : ℝ) ≤ 1 / p := by
  sorry

/-- **Lemma 3.3** (a). -/
theorem IsExtremal.integral_mul_div_sub_eq_zero (hp : 0 < p) (hφ : IsExtremal p φ) {t : ℝ}
    (ht : φ t = 0) :
    Integrable (fun x : ℝ ↦ ‖φ x‖ ^ p * (x / (x - t))) ∧
      ∫ x : ℝ, ‖φ x‖ ^ p * (x / (x - t)) = 0 := by
  sorry

/-- **Lemma 3.3** (b). -/
theorem IsExtremal.integral_mul_sq_div_eq_zero (hp : 0 < p) (hφ : IsExtremal p φ) {t s : ℝ}
    (ht : φ t = 0) (hs : φ s = 0) (hts : t ≠ s) :
    Integrable (fun x : ℝ ↦ ‖φ x‖ ^ p * (x ^ 2 / ((x - t) * (x - s)))) ∧
      ∫ x : ℝ, ‖φ x‖ ^ p * (x ^ 2 / ((x - t) * (x - s))) = 0 := by
  sorry

/-- The elementary inequalities for `|1 + u|^p - 1` that dominate the difference quotients of
`ε ↦ ∫ |φ + ε g|^p`. -/
theorem abs_one_add_rpow_sub_one_le (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ (∀ u : ℝ, |(|1 + u| ^ p - 1)| ≤ C * (|u| + |u| ^ p)) ∧
      (p ≤ 1 → ∀ u : ℝ, |(|1 + u| ^ p - 1)| ≤ C * |u|) := by
  sorry

/-- Bernstein's inequality (7.7), with the sharp constant. -/
theorem norm_deriv_le (hf : Differentiable ℂ f) (ht : AnalysisToolkit.IsExpTypeLE Real.pi f)
    {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) : ‖deriv f x‖ ≤ Real.pi * M := by
  sorry

/-- The formula (7.6) of M. Riesz. -/
theorem hasSum_riesz (hf : Differentiable ℂ f) (ht : AnalysisToolkit.IsExpTypeLE Real.pi f)
    {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) :
    HasSum (fun n : ℤ ↦ ((4 / Real.pi * (-1) ^ n / (2 * n + 1) ^ 2 : ℝ) : ℂ) *
      f ((x + n + 1 / 2 : ℝ) : ℂ)) (deriv f x) := by
  sorry

/-- The inequality of Duffin and Schaeffer: `f'² + π² f² ≤ π² M²` on `ℝ`, for `f` of exponential
type at most `π`, real on `ℝ` and bounded there by `M`. -/
theorem sq_deriv_add_sq_le (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE Real.pi f) (hr : ∀ x : ℝ, (f x).im = 0) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) :
    ‖deriv f x‖ ^ 2 + Real.pi ^ 2 * ‖f x‖ ^ 2 ≤ Real.pi ^ 2 * M ^ 2 := by
  sorry

/-- **Lemma 3.4** (Hörmander): near a point `ξ` where `|f|` takes its maximum,
`|f(x)| ≥ ‖f‖_∞ cos π(x - ξ)`. -/
theorem norm_mul_cos_le_norm (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE Real.pi f) (hr : ∀ x : ℝ, (f x).im = 0) {ξ : ℝ}
    (hξ : ∀ x : ℝ, ‖f x‖ ≤ ‖f ξ‖) {x : ℝ} (hx : |x - ξ| ≤ 1 / 2) :
    ‖f ξ‖ * Real.cos (Real.pi * (x - ξ)) ≤ ‖f x‖ := by
  sorry

end PointEval
