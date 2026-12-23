/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.PowerFormula
public import PointEvaluation.Gaps

/-!
# The upper bound of `C_p` for `2 ≤ p ≤ 4` (Section 6, Theorem 1.1)
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-- The number of the points `t 0 < t 1 < …` in `(0, x]`. -/
noncomputable def level (t : ℕ → ℝ) (x : ℝ) : ℕ := {n | t n ≤ x}.ncard

/-- The function `K` of (6.1) for the sequence `t`; `K_+ = max(K, 0)`. -/
noncomputable def kernelK (p : ℝ) (t : ℕ → ℝ) (x : ℝ) : ℝ :=
  Real.sin (p / 2 * Real.pi * (x - level t x)) / (Real.pi * x)

/-- **Corollary 6.1.** `C_p ≤ 2 ∫_0^∞ K_+²` for `1 ≤ p < ∞`. -/
theorem IsExtremal.pointConst_le_integral_kernelK (hp : 1 ≤ p) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) :
    pointConst p ≤ 2 * ∫ x in Ioi (0 : ℝ), max (kernelK p t x) 0 ^ 2 := by
  sorry

/-- **Example 6.2.** For `p = 2`, `K = (-1)^n sinc πx` on `(t_n, t_{n+1})`. -/
theorem kernelK_two {x : ℝ} (hx : x ≠ 0) (t : ℕ → ℝ) :
    kernelK 2 t x = (-1) ^ level t x * Real.sinc (Real.pi * x) := by
  sorry

/-- **Example 6.2.** For `p = 2` and `t_n = n`, `K = K_+ = |sinc πx|` on `(0, ∞)`. -/
theorem kernelK_two_natCast {x : ℝ} (hx : 0 < x) :
    kernelK 2 (fun n ↦ (n : ℝ) + 1) x = |Real.sinc (Real.pi * x)| := by
  sorry

/-- **Example 6.3.** For `p = 4`, `K = 2 sinc 2πx` for every sequence `t`. -/
theorem kernelK_four {x : ℝ} (hx : x ≠ 0) (t : ℕ → ℝ) :
    kernelK 4 t x = 2 * Real.sinc (2 * Real.pi * x) := by
  sorry

/-- The combinatorial part of Section 6 (Lemma 6.4 and the choice of the sets `I_k`): for every
sequence with `t_1 ≥ 2/π` and gaps at least `2/3`. -/
theorem integral_kernelK_le (hp : p ∈ Ioc (2 : ℝ) 4)
    (h0 : 2 / Real.pi ≤ t 0) (h1 : ∀ n, 2 / 3 ≤ t (n + 1) - t n) :
    ∫ x in Ioi (0 : ℝ), max (kernelK p t x) 0 ^ 2 ≤
      (∫ x in Ioc (0 : ℝ) (2 / p), Real.sin (p / 2 * Real.pi * x) ^ 2 / (Real.pi * x) ^ 2) +
        ∫ x in Ioi (1 : ℝ), Real.sin (p / 2 * Real.pi * (x - 1)) ^ 2 / (Real.pi * x) ^ 2 := by
  sorry

/-- **Theorem 1.1.** The upper bound of `C_p` for `2 ≤ p ≤ 4`. -/
theorem pointConst_le_of_mem_Icc (hp : p ∈ Icc (2 : ℝ) 4) :
    pointConst p ≤ p / 2 * (1 - 2 * (p - 2) * ∫ x in Ioi (1 : ℝ),
      Real.sinc (Real.pi * x) ^ 2 * ((4 * x + p - 2) / (2 * x + p - 2) ^ 2)) := by
  sorry

/-- `C_p < p/2` for every `p > 2` (after Theorem 1.1 in the paper). -/
theorem pointConst_lt_half (hp : 2 < p) : pointConst p < p / 2 := by
  sorry

end PointEval
