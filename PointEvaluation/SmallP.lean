/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.GammaFun
public import PointEvaluation.PowerFormula
public import PointEvaluation.Variation

/-!
# The constant `C_p` as `p → 0` (Section 7.3, Theorem 1.3)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p q r : ℝ} {f : ℂ → ℂ}

/-- **Lemma 7.2 (a).** If `|f| ≤ |f(0)| ≠ 0` on `ℝ`, there are at most `2er` zeros in `(0, r]`, with
multiplicities; that is, `t_n ≥ n/(2e)`. -/
theorem zeroCount_le_of_norm_le (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE Real.pi f) (h0 : f 0 ≠ 0) (hM : ∀ x : ℝ, ‖f x‖ ≤ ‖f 0‖)
    (hr : 0 < r) : (zeroCount f (Ioc 0 r) : ℝ) ≤ 2 * Real.exp 1 * r := by
  sorry

/-- **Lemma 7.2 (b).** If moreover `f` is even, `t_n ≥ n/e`. -/
theorem zeroCount_le_of_even (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE Real.pi f) (h0 : f 0 ≠ 0) (hM : ∀ x : ℝ, ‖f x‖ ≤ ‖f 0‖)
    (he : ∀ z, f (-z) = f z) (hr : 0 < r) :
    (zeroCount f (Ioc 0 r) : ℝ) ≤ Real.exp 1 * r := by
  sorry

/-- **Lemma 7.3.** `C_p ≤ (25/18) p` for every `0 < p < ∞`. -/
theorem pointConst_le_mul (hp : 0 < p) : pointConst p ≤ 25 / 18 * p := by
  sorry

/-- The number `c₀` of Theorem 1.3, as the supremum (7.18). -/
noncomputable def smallPConst : ℝ := ⨆ k : ℕ, 2 * ((k : ℝ) + 1) * pointConst (1 / ((k : ℝ) + 1))

theorem smallPConst_pos : 0 < smallPConst := by
  sorry

/-- **Theorem 1.3 (a).** `(2/p) C_p → c₀` as `p → 0+`. -/
theorem tendsto_two_div_mul_pointConst :
    Tendsto (fun p : ℝ ↦ 2 / p * pointConst p) (𝓝[>] 0) (𝓝 smallPConst) := by
  sorry

/-- The constant `C_{p,e}` for the even functions. -/
noncomputable def evenPointConst (p : ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ f ∈ PW p, (∀ z, f (-z) = f z) → ‖f 0‖ ^ p ≤ C * normPow p f}

/-- **Corollary 7.4.** `(2/p) C_{p,e} → c₀` as `p → 0+`. -/
theorem tendsto_two_div_mul_evenPointConst :
    Tendsto (fun p : ℝ ↦ 2 / p * evenPointConst p) (𝓝[>] 0) (𝓝 smallPConst) := by
  sorry

/-- **Theorem 7.5.** -/
theorem smallPConst_le {q' : ℝ} (hq : q.HolderConjugate q') :
    smallPConst ≤ 2 ^ q / q *
      ((∫ x in (0 : ℝ)..(1 / 2), Real.sinc (Real.pi * x) ^ q') +
        2 ^ (q' - 1) / (Real.pi ^ q' * (q' - 1))) ^ (q - 1) := by
  sorry

/-- **Theorem 7.6.** -/
theorem inv_smallPConst_le {γ : ℝ} (hγ : 1 / 2 < γ) :
    smallPConst⁻¹ ≤ γ *
      ((∫ x in Ioo (0 : ℝ) 1, ((1 - x) ^ (γ * (1 - x)) * (1 + x) ^ (γ * (1 + x)))⁻¹) +
        ∫ x in Ioi (1 : ℝ), ((x - 1) ^ (γ * (1 - x)) * (1 + x) ^ (γ * (1 + x)))⁻¹) := by
  sorry

/-- **Theorem 1.3 (b)**, with fewer digits. The paper gives the interval `[1.1393830, 1.1481785]`,
computed in floating point arithmetic. -/
theorem smallPConst_mem_Icc : smallPConst ∈ Icc (1.13 : ℝ) 1.149 := by
  sorry

end PointEval
