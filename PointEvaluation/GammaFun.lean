/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# The functions `g_α(z) = Γ(α)² / (Γ(α - z) Γ(α + z))` (Section 7.1)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {α x p : ℝ}

/-- The function `g_α` of (7.1). At the poles of the denominator the value is `0`. -/
noncomputable def gammaFun (α : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma α ^ 2 / (Complex.Gamma (α - z) * Complex.Gamma (α + z))

/-- (7.1): the product representation of `g_α`. -/
theorem hasProd_gammaFun (hα : 0 < α) (z : ℂ) :
    HasProd (fun n : ℕ ↦ 1 - z ^ 2 / ((n : ℂ) + α) ^ 2) (gammaFun α z) := by
  sorry

/-- `g_α` is in `PW^p` for `(2α - 1) p > 1`. -/
theorem gammaFun_mem_PW (hp : 0 < p) (hα : 1 < (2 * α - 1) * p) : gammaFun α ∈ PW p := by
  sorry

/-- **Lemma 7.1 (a).** -/
theorem norm_gammaFun_le_left (hα : 0 < α) (h0 : 0 ≤ x) (hx : x ≤ α) :
    ‖gammaFun α x‖ ≤
      (1 - x / α) ^ (-(α - 1 / 2 - x)) * (1 + x / α) ^ (-(α - 1 / 2 + x)) := by
  sorry

/-- **Lemma 7.1 (b).** -/
theorem norm_gammaFun_le_of_le (hα : 1 / 2 ≤ α) (hx : α ≤ x) :
    ‖gammaFun α x‖ ≤ α ^ (2 * α - 1) *
      ((1 - α + x) ^ (1 / 2 - α + x) / (α + x) ^ (α - 1 / 2 + x)) *
        |Real.sin (Real.pi * (α - x))| := by
  sorry

/-- **Lemma 7.1 (c).** -/
theorem norm_gammaFun_le_cos (hα : 1 / 2 ≤ α) (h0 : 0 ≤ x) (hx : x ≤ α) :
    ‖gammaFun α x‖ ≤ Real.cos (Real.pi * x / (2 * α)) := by
  sorry

end PointEval
