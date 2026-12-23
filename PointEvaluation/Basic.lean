/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Defs
public import AnalysisToolkit.PaleyWiener.Lattice
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# The constant `C_p` and the extremal problem

Basic facts on `C_p`: (1.1), (1.6), the power trick (Lemma 2.1), existence of extremal functions,
the type of an extremal function is exactly `π`, extremal functions are real on `ℝ` (Lemma 2.3),
the reproducing formula (1.2), `C_2 = 1`, and `C_4 ≤ 2 - 1/12` (Theorem 2.2).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p q : ℝ} {f φ : ℂ → ℂ}

/-- The functions of `PW^p` have integrable `|f|^p` on `ℝ`. -/
theorem integrable_norm_rpow_of_mem_PW (hp : 0 < p) (hf : f ∈ PW p) :
    Integrable fun x : ℝ ↦ ‖f x‖ ^ p := by
  sorry

/-- (1.1) at the origin, with the constant `C_p`. -/
theorem norm_rpow_le_pointConst_mul (hp : 0 < p) (hf : f ∈ PW p) :
    ‖f 0‖ ^ p ≤ pointConst p * normPow p f := by
  sorry

/-- (1.1) at every real point. -/
theorem norm_rpow_ofReal_le_pointConst_mul (hp : 0 < p) (hf : f ∈ PW p) (x : ℝ) :
    ‖f x‖ ^ p ≤ pointConst p * normPow p f := by
  sorry

/-- `C_p` is the smallest constant in (1.1). -/
theorem pointConst_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ f ∈ PW p, ‖f 0‖ ^ p ≤ C * normPow p f) :
    pointConst p ≤ C := by
  sorry

theorem pointConst_pos (hp : 0 < p) : 0 < pointConst p := by
  sorry

/-- The integral of `|f|^p` is positive if `f ∈ PW^p` is not zero at the origin. -/
theorem normPow_pos (hp : 0 < p) (hf : f ∈ PW p) (h0 : f 0 ≠ 0) : 0 < normPow p f := by
  sorry

/-- The extremal problem (1.6) has a solution, for every `0 < p < ∞`. -/
theorem exists_isExtremal (hp : 0 < p) : ∃ φ, IsExtremal p φ := by
  sorry

/-- (1.6): `1 / C_p` is the value of the extremal problem. -/
theorem IsExtremal.pointConst_eq (hp : 0 < p) (hφ : IsExtremal p φ) :
    pointConst p = (normPow p φ)⁻¹ := by
  sorry

/-- (1.6): a function of `PW^p` with value `1` at the origin and norm at most `1 / C_p` is a solution. -/
theorem isExtremal_of_normPow_le (hp : 0 < p) (hφ : φ ∈ PW p) (h0 : φ 0 = 1)
    (h : normPow p φ ≤ (pointConst p)⁻¹) : IsExtremal p φ := by
  sorry

/-- An extremal function is bounded by its value at the origin. -/
theorem IsExtremal.norm_ofReal_le_one (hp : 0 < p) (hφ : IsExtremal p φ) (x : ℝ) :
    ‖φ x‖ ≤ 1 := by
  sorry

/-- `C_p` increases with `p`. -/
theorem pointConst_mono (hp : 0 < p) (hpq : p ≤ q) : pointConst p ≤ pointConst q := by
  sorry

/-- **Lemma 2.1** (the power trick): `C_{kp} / (kp) ≤ C_p / p`. -/
theorem pointConst_nat_mul_le (hp : 0 < p) {k : ℕ} (hk : 0 < k) :
    pointConst (k * p) / (k * p) ≤ pointConst p / p := by
  sorry

/-- An extremal function has exponential type exactly `π`. -/
theorem IsExtremal.not_isExpTypeLE (hp : 0 < p) (hφ : IsExtremal p φ) {τ : ℝ} (hτ : τ < Real.pi) :
    ¬ AnalysisToolkit.IsExpTypeLE τ φ := by
  sorry

/-- **Lemma 2.3.** The solutions of (1.6) are real on the real line. -/
theorem IsExtremal.im_ofReal_eq_zero (hp : 0 < p) (hφ : IsExtremal p φ) (x : ℝ) :
    (φ x).im = 0 := by
  sorry

/-- The function `z ↦ φ(-z)` is a solution of (1.6) if `φ` is. -/
theorem IsExtremal.comp_neg (hp : 0 < p) (hφ : IsExtremal p φ) : IsExtremal p fun z ↦ φ (-z) := by
  sorry

/-- (1.2): the reproducing formula at the origin in `PW^2`. -/
theorem integral_mul_sinc (hf : f ∈ PW 2) :
    ∫ x : ℝ, f x * (Real.sinc (Real.pi * x) : ℂ) = f 0 := by
  sorry

/-- `C_2 = 1`. -/
theorem pointConst_two : pointConst 2 = 1 := by
  sorry

/-- (2.1): `|f(0)|² = 2 ∫ |f(x)|² sinc 2πx dx` for `f ∈ PW^4`. -/
theorem two_mul_integral_normSq_mul_sinc (hf : f ∈ PW 4) :
    2 * ∫ x : ℝ, ‖f x‖ ^ 2 * Real.sinc (2 * Real.pi * x) = ‖f 0‖ ^ 2 := by
  sorry

/-- **Theorem 2.2.** `C_4 ≤ 2 - 1/12`. -/
theorem pointConst_four_le : pointConst 4 ≤ 2 - 1 / 12 := by
  sorry

end PointEval
