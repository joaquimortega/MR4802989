/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.GammaFun
public import PointEvaluation.Convex

/-!
# The constant `C_p` as `p → ∞` (Section 7.2, Theorem 1.2)
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

/-- **Theorem 1.2.** `-A log p/√p ≤ C_p - √(πp/2) ≤ -B log p/√p` for large `p`. -/
theorem exists_pointConst_sub_sqrt_bounds :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ p : ℝ in atTop,
      -(A * (Real.log p / √p)) ≤ pointConst p - √(Real.pi * p / 2) ∧
        pointConst p - √(Real.pi * p / 2) ≤ -(B * (Real.log p / √p)) := by
  sorry

end PointEval
