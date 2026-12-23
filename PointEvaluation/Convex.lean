/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Variation

/-!
# Consequences of convexity (Section 3.2)
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal SchwartzMap FourierTransform

namespace PointEval

variable {p q : ℝ} {φ ψ f : ℂ → ℂ}

/-- For `1 ≤ p < ∞` the solution of (1.6) is unique. -/
theorem IsExtremal.unique (hp : 1 ≤ p) (hφ : IsExtremal p φ) (hψ : IsExtremal p ψ) : φ = ψ := by
  sorry

/-- For `1 ≤ p < ∞` the solution of (1.6) is even. -/
theorem IsExtremal.even (hp : 1 ≤ p) (hφ : IsExtremal p φ) (z : ℂ) : φ (-z) = φ z := by
  sorry

/-- **Lemma 3.5.** For `1 ≤ p < ∞`, (1.6) has a unique solution, and it is `∏ (1 - z²/t_n²)` for a
strictly increasing sequence of positive numbers `t_n`, whose terms are the positive zeros. -/
theorem existsUnique_isExtremal (hp : 1 ≤ p) : ∃! φ, IsExtremal p φ := by
  sorry

/-- **Lemma 3.5**, the form of the solution. (The zeros `t_1, t_2, …` are `t 0, t 1, …`.) -/
theorem IsExtremal.exists_zeros (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    ∃ t : ℕ → ℝ, StrictMono t ∧ 0 < t 0 ∧ Tendsto t atTop atTop ∧
      (∀ z : ℂ, φ z = 0 ↔ ∃ n, z = t n ∨ z = -t n) ∧
      ∀ z : ℂ, HasProd (fun n ↦ 1 - z ^ 2 / (t n : ℂ) ^ 2) (φ z) := by
  sorry

/-- **Theorem 3.6.** For `1 ≤ p < ∞`, a function `φ ∈ PW^p`, not zero, is the extremal function if
and only if `f(0) = ∫ f Φ` for every `f ∈ PW^p`. -/
theorem isExtremal_iff_forall_integral_mul_dualFun (hp : 1 ≤ p) (hφ : φ ∈ PW p) (h0 : φ ≠ 0) :
    IsExtremal p φ ↔ ∀ f ∈ PW p, ∫ x : ℝ, f x * dualFun p φ x = f 0 := by
  sorry

/-- The function `f Φ` of Theorem 3.6 is integrable. -/
theorem integrable_mul_dualFun (hp : 1 ≤ p) (hφ : φ ∈ PW p) (hf : f ∈ PW p) :
    Integrable fun x : ℝ ↦ f x * dualFun p φ x := by
  sorry

/-- **Corollary 3.7.** For `1 ≤ p < ∞`, `∫ x² |φ_p(x)|^p dx = ∞`. -/
theorem IsExtremal.lintegral_sq_mul_eq_top (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2 * ‖φ x‖ ^ p) = ∞ := by
  sorry

/-- **Corollary 3.8.** The unique extremal function for `p = 2` is `sinc πz`: here on `ℝ`.
(`C_2 = 1` is `pointConst_two`.) -/
theorem isExtremal_two_iff : IsExtremal 2 φ ↔
    Differentiable ℂ φ ∧ ∀ x : ℝ, φ x = (Real.sinc (Real.pi * x) : ℂ) := by
  sorry

/-- **Corollary 3.9.** For `1 ≤ p < ∞`, `φ` is the extremal function if and only if `Φ̂ = 1` on
`(-π, π)` in the sense of distributions: `∫ Φ f = f(0)` for the Schwartz functions `f` with Fourier
transform supported in a compact subset of the open band. (`𝓕` is Mathlib's Fourier transform: the
band `|ξ| < π` of the paper is `|ξ| < 1/2`.) -/
theorem isExtremal_iff_forall_schwartz (hp : 1 ≤ p) (hφ : φ ∈ PW p) (h0 : φ ≠ 0) :
    IsExtremal p φ ↔ ∀ f : 𝓢(ℝ, ℂ), tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Ioo (-(1 / 2)) (1 / 2) →
      ∫ x : ℝ, f x * dualFun p φ x = f 0 := by
  sorry

/-- **Theorem 3.10.** For `1 ≤ p < ∞` and `φ ∈ PW^p` with `φ(0) = 1`: if the functional
`f ↦ f(0) - (Φ * f)(0)` has norm at most `D` on `PW^p`, then `C_p^{1/p} ≤ 1/‖φ‖_p + D`. -/
theorem pointConst_rpow_le_of_dual (hp : 1 ≤ p) (hφ : φ ∈ PW p) (h0 : φ 0 = 1) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ f ∈ PW p, ‖f 0 - ∫ x : ℝ, dualFun p φ x * f (-x)‖ ≤ D * normPow p f ^ (1 / p)) :
    normPow p φ ^ (-(1 / p)) ≤ pointConst p ^ (1 / p) ∧
      pointConst p ^ (1 / p) ≤ normPow p φ ^ (-(1 / p)) + D := by
  sorry

/-- **Theorem 3.10** for `1 < p < ∞`, as in the paper: `D = ‖φ₂ - Φ * φ₂‖_q`, `φ₂ = sinc π·`. -/
theorem pointConst_rpow_le_eLpNorm (hp : 1 < p) (hpq : p.HolderConjugate q) (hφ : φ ∈ PW p)
    (h0 : φ 0 = 1) :
    ENNReal.ofReal (pointConst p ^ (1 / p)) ≤ ENNReal.ofReal (normPow p φ ^ (-(1 / p))) +
      eLpNorm (fun x : ℝ ↦ (Real.sinc (Real.pi * x) : ℂ) -
        ∫ y : ℝ, dualFun p φ y * (Real.sinc (Real.pi * (x - y)) : ℂ)) (ENNReal.ofReal q) := by
  sorry

end PointEval
