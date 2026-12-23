/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Variation
public import AnalysisToolkit.PaleyWiener.Spectrum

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

/-- **Lemma 3.5**, first part: for `1 ≤ p < ∞`, (1.6) has a unique solution. -/
theorem existsUnique_isExtremal (hp : 1 ≤ p) : ∃! φ, IsExtremal p φ := by
  sorry

/-- **Lemma 3.5**, the form of the solution: it is `∏ (1 - z²/t_n²)` for a strictly increasing
sequence of positive numbers `t_n`, whose terms are the positive zeros. (The zeros `t_1, t_2, …`
are `t 0, t 1, …`.) -/
theorem IsExtremal.exists_zeros (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    ∃ t : ℕ → ℝ, IsZeroSeq φ t ∧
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

/-- Dilations are continuous in `L^p(ℝ)`, `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_comp_mul_sub (hp : 1 ≤ p) {w : ℝ → ℂ} (hw : MemLp w (ENNReal.ofReal p)) :
    Tendsto (fun a : ℝ ↦ eLpNorm (fun x ↦ w (a * x) - w x) (ENNReal.ofReal p)) (𝓝 1) (𝓝 0) := by
  sorry

/-- Approximation of a function of `PW^p` by functions of `PW^p` whose restrictions to `ℝ` are
Schwartz functions with spectrum in a compact subset of the open band. -/
theorem exists_schwartz_approx (hp : 1 ≤ p) (hf : f ∈ PW p) :
    ∃ (F : ℕ → ℂ → ℂ) (s : ℕ → 𝓢(ℝ, ℂ)), (∀ n, F n ∈ PW p) ∧ (∀ n (x : ℝ), F n x = s n x) ∧
      (∀ n, tsupport (𝓕 (s n : ℝ → ℂ)) ⊆ Ioo (-(1 / 2)) (1 / 2)) ∧ (∀ n, F n 0 = f 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun x : ℝ ↦ F n x - f x) (ENNReal.ofReal p)) atTop (𝓝 0) := by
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
`f ↦ f(0) - (Φ * f)(0)` has norm at most `D` on `PW^p`, then `C_p^{1/p} ≤ 1/‖φ‖_p + D`.
The lower bound of (3.11) is the first inequality. -/
theorem pointConst_rpow_le_of_dual (hp : 1 ≤ p) (hφ : φ ∈ PW p) (h0 : φ 0 = 1) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ f ∈ PW p, ‖f 0 - ∫ x : ℝ, dualFun p φ x * f (-x)‖ ≤ D * normPow p f ^ (1 / p)) :
    normPow p φ ^ (-(1 / p)) ≤ pointConst p ^ (1 / p) ∧
      pointConst p ^ (1 / p) ≤ normPow p φ ^ (-(1 / p)) + D := by
  sorry

/-- **Theorem 3.10** for `1 < p < ∞`, as in the paper: `D = ‖φ₂ - Φ * φ₂‖_q`, `φ₂ = sinc π·`.
The lower bound of (3.11) is in `pointConst_rpow_le_of_dual`. -/
theorem pointConst_rpow_le_eLpNorm (hp : 1 < p) (hpq : p.HolderConjugate q) (hφ : φ ∈ PW p)
    (h0 : φ 0 = 1) :
    ENNReal.ofReal (pointConst p ^ (1 / p)) ≤ ENNReal.ofReal (normPow p φ ^ (-(1 / p))) +
      eLpNorm (fun x : ℝ ↦ (Real.sinc (Real.pi * x) : ℂ) -
        ∫ y : ℝ, dualFun p φ y * (Real.sinc (Real.pi * (x - y)) : ℂ)) (ENNReal.ofReal q) := by
  sorry

end PointEval
