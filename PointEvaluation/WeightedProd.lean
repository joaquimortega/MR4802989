/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weighted products with real zeros

The products `Ψ` of Lemma 4.2: convergence, logarithmic derivative, monotonicity of the logarithmic
derivative, a Lipschitz bound for it when the points are separated, and the removal of one factor.

A point `s i` with exponent `α i = 0` has the factor `1`, so it is as if the point were absent:
the hypotheses concern only the points with `α i ≠ 0`.
-/

@[expose] public section

open Set Filter Topology

namespace PointEval

/-- The function `Ψ` of Lemma 4.2, for real numbers `s i` with exponents `α i`. -/
noncomputable def weightedProd {ι : Type*} (a : ℝ) (s α : ι → ℝ) (x : ℝ) : ℝ :=
  Real.exp (a * x) * ∏' i, if |s i| ≤ 1 then |x - s i| ^ α i
    else |1 - x / s i| ^ α i * Real.exp (α i * x / s i)

/-- The factor of `weightedProd` that belongs to the point `σ` with exponent `β`. -/
noncomputable def wpFactor (σ β x : ℝ) : ℝ :=
  if |σ| ≤ 1 then |x - σ| ^ β else |1 - x / σ| ^ β * Real.exp (β * x / σ)

/-- The logarithm of `wpFactor`. -/
noncomputable def wpLog (σ β x : ℝ) : ℝ :=
  β * if |σ| ≤ 1 then Real.log (x - σ) else Real.log (1 - x / σ) + x / σ

/-- The derivative of `wpLog`. -/
noncomputable def wpDeriv (σ β x : ℝ) : ℝ :=
  β * (1 / (x - σ) + if |σ| ≤ 1 then 0 else 1 / σ)

/-- The logarithmic derivative of `weightedProd`, as a series. -/
noncomputable def wpLogDeriv {ι : Type*} (a : ℝ) (s α : ι → ℝ) (x : ℝ) : ℝ :=
  a + ∑' i, wpDeriv (s i) (α i) x

section Factor

variable {σ β x : ℝ}

/-- Every factor of the product is nonnegative. -/
lemma wpFactor_nonneg (σ β x : ℝ) : 0 ≤ wpFactor σ β x := by
  unfold wpFactor
  split_ifs <;> positivity

/-- A point with exponent `0` contributes the factor `1`. -/
lemma wpFactor_exponent_zero (σ x : ℝ) : wpFactor σ 0 x = 1 := by
  simp [wpFactor]

/-- A factor with nonzero exponent vanishes at its point. -/
lemma wpFactor_self (hβ : β ≠ 0) : wpFactor σ β σ = 0 := by
  unfold wpFactor
  split_ifs with h
  · rw [sub_self, abs_zero, Real.zero_rpow hβ]
  · have hσ : σ ≠ 0 := fun h0 ↦ h (by simp [h0])
    rw [div_self hσ, sub_self, abs_zero, Real.zero_rpow hβ, zero_mul]

/-- Where it does not vanish, a factor is the exponential of its logarithm. -/
lemma wpFactor_eq_exp (h : σ = x → β = 0) : wpFactor σ β x = Real.exp (wpLog σ β x) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · simp [wpFactor, wpLog]
  have hx : x - σ ≠ 0 := sub_ne_zero.2 fun e ↦ hβ (h e.symm)
  unfold wpFactor wpLog
  split_ifs with h1
  · rw [Real.rpow_def_of_pos (abs_pos.2 hx), Real.log_abs, mul_comm]
  · have hσ : σ ≠ 0 := fun h0 ↦ h1 (by simp [h0])
    have h2 : 1 - x / σ ≠ 0 := by
      rw [one_sub_div hσ]
      exact div_ne_zero (fun e ↦ hx (by linarith)) hσ
    rw [Real.rpow_def_of_pos (abs_pos.2 h2), Real.log_abs, ← Real.exp_add]
    ring_nf

/-- The derivative of the logarithm of a factor, away from its point. -/
lemma hasDerivAt_wpLog (h : σ = x → β = 0) : HasDerivAt (wpLog σ β) (wpDeriv σ β x) x := by
  rcases eq_or_ne β 0 with rfl | hβ
  · have e : wpLog σ 0 = fun _ ↦ 0 := by
      funext y
      simp [wpLog]
    rw [e, wpDeriv, zero_mul]
    exact hasDerivAt_const _ _
  have hx : x - σ ≠ 0 := sub_ne_zero.2 fun e ↦ hβ (h e.symm)
  unfold wpDeriv
  by_cases h1 : |σ| ≤ 1
  · have e : wpLog σ β = fun y ↦ β * Real.log (y - σ) := by
      funext y
      simp [wpLog, h1]
    rw [e, ite_eq_left h1, add_zero]
    exact (((hasDerivAt_id x).sub_const σ).log hx).const_mul β
  · have e : wpLog σ β = fun y ↦ β * (Real.log (1 - y / σ) + y / σ) := by
      funext y
      simp [wpLog, h1]
    have hσ : σ ≠ 0 := fun h0 ↦ h1 (by simp [h0])
    have h2 : 1 - x / σ ≠ 0 := by
      rw [one_sub_div hσ]
      exact div_ne_zero (fun e ↦ hx (by linarith)) hσ
    have h3 : HasDerivAt (fun y ↦ y / σ) (1 / σ) x := (hasDerivAt_id x).div_const σ
    rw [e, ite_eq_right h1]
    refine (((h3.const_sub 1).log h2).add h3).const_mul β |>.congr_deriv ?_
    have h4 : σ - x ≠ 0 := fun e ↦ hx (by linarith)
    congr 2
    rw [one_sub_div hσ]
    field_simp
    ring

/-- For `|x| ≤ R` and a point far from the origin, the logarithm of the factor is
`O(R² |β| / (1 + σ²))`. -/
lemma abs_wpLog_le {R : ℝ} (hx : |x| ≤ R) (hσ : 2 * R + 2 ≤ |σ|) :
    |wpLog σ β x| ≤ 4 * R ^ 2 * (|β| / (1 + σ ^ 2)) := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have h1 : ¬ |σ| ≤ 1 := by linarith
  have hσ0 : 0 < |σ| := by linarith
  have hq : |x / σ| ≤ 1 / 2 := by
    rw [abs_div, div_le_iff₀ hσ0]
    linarith
  have h2 := Real.abs_log_sub_add_sum_range_le (x := x / σ) (hq.trans_lt (by norm_num)) 1
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_add, pow_one,
    div_one, Nat.reduceAdd, sq_abs] at h2
  have h3 : (x / σ) ^ 2 / (1 - |x / σ|) ≤ 2 * (x / σ) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (x / σ)]
  have h4 : (x / σ) ^ 2 ≤ 2 * R ^ 2 / (1 + σ ^ 2) := by
    have hσ1 : 1 ≤ σ ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have hxR : x ^ 2 ≤ R ^ 2 := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
    rw [div_pow, div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [mul_le_mul hxR (show 1 + σ ^ 2 ≤ 2 * σ ^ 2 by linarith) (by positivity)
      (sq_nonneg R)]
  rw [wpLog, ite_eq_right h1, abs_mul, add_comm]
  calc |β| * |x / σ + Real.log (1 - x / σ)| ≤ |β| * (2 * (2 * R ^ 2 / (1 + σ ^ 2))) :=
        mul_le_mul_of_nonneg_left (h2.trans (h3.trans (by gcongr))) (abs_nonneg _)
    _ = 4 * R ^ 2 * (|β| / (1 + σ ^ 2)) := by ring

/-- For `|y| ≤ R` and a point far from the origin, the derivative of the logarithm of the
factor is `O(R |β| / (1 + σ²))`. -/
lemma abs_wpDeriv_le {R y : ℝ} (hy : |y| ≤ R) (hσ : 2 * R + 2 ≤ |σ|) :
    |wpDeriv σ β y| ≤ 4 * R * (|β| / (1 + σ ^ 2)) := by
  have hR : 0 ≤ R := (abs_nonneg y).trans hy
  have h1 : ¬ |σ| ≤ 1 := by linarith
  have hσ0 : σ ≠ 0 := fun h0 ↦ h1 (by simp [h0])
  have h2 : |σ| / 2 ≤ |y - σ| := by
    have := abs_sub_abs_le_abs_sub σ y
    rw [abs_sub_comm] at this
    linarith
  have hy0 : y - σ ≠ 0 := by
    have : 0 < |y - σ| := lt_of_lt_of_le (by positivity) h2
    exact abs_pos.1 this
  have e : 1 / (y - σ) + 1 / σ = y / ((y - σ) * σ) := by
    field_simp
    ring
  have hσ1 : 1 ≤ σ ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have h3 : |y / ((y - σ) * σ)| ≤ 4 * R / (1 + σ ^ 2) := by
    rw [abs_div, abs_mul, div_le_div_iff₀ (mul_pos (abs_pos.2 hy0) (abs_pos.2 hσ0))
      (by positivity)]
    have h4 : σ ^ 2 / 2 ≤ |y - σ| * |σ| := by
      rw [← sq_abs]
      nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg σ)]
    nlinarith [mul_le_mul hy (show 1 + σ ^ 2 ≤ 2 * σ ^ 2 by linarith) (by positivity) hR,
      mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * R by positivity)]
  rw [wpDeriv, ite_eq_right h1, abs_mul, e]
  calc |β| * |y / ((y - σ) * σ)| ≤ |β| * (4 * R / (1 + σ ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ = 4 * R * (|β| / (1 + σ ^ 2)) := by ring

/-- A factor is the `β`-th power of the factor with exponent `1`, times `c e^{dx}`; the constants
`c`, `d` only depend on the point and the exponent. -/
lemma wpFactor_eq_rpow_mul (hσ : σ ≠ 0) (β x : ℝ) :
    wpFactor σ β x = (|1 - x / σ| * Real.exp (x / σ)) ^ β *
      ((if |σ| ≤ 1 then |σ| ^ β else 1) * Real.exp ((if |σ| ≤ 1 then -β / σ else 0) * x)) := by
  have habs : |x - σ| = |σ| * |1 - x / σ| := by
    rw [← abs_mul, mul_sub, mul_one, mul_div_cancel₀ _ hσ, abs_sub_comm]
  have hpow : (|1 - x / σ| * Real.exp (x / σ)) ^ β
      = |1 - x / σ| ^ β * Real.exp (β * x / σ) := by
    rw [Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  rw [wpFactor, hpow]
  split_ifs with h
  · have he : Real.exp (β * x / σ) * Real.exp (-β / σ * x) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]
      ring_nf
    rw [habs, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    linear_combination (-|1 - x / σ| ^ β * |σ| ^ β) * he
  · rw [zero_mul, Real.exp_zero, mul_one, mul_one]

/-- Lowering an exponent by `1` divides the factor by `|x - σ|`, up to a factor `c e^{dx}` that
does not depend on the exponent. -/
lemma wpFactor_sub_one (hσ : σ ≠ 0) (hx : x ≠ σ) (β : ℝ) :
    wpFactor σ (β - 1) x = wpFactor σ β x / |x - σ| *
      ((if |σ| ≤ 1 then 1 else |σ|) * Real.exp ((if |σ| ≤ 1 then 0 else -1 / σ) * x)) := by
  have habs : |x - σ| = |σ| * |1 - x / σ| := by
    rw [← abs_mul, mul_sub, mul_one, mul_div_cancel₀ _ hσ, abs_sub_comm]
  unfold wpFactor
  split_ifs with h
  · rw [zero_mul, Real.exp_zero, mul_one, mul_one,
      Real.rpow_sub_one (abs_ne_zero.2 (sub_ne_zero.2 hx))]
  · have h1 : |1 - x / σ| ≠ 0 := fun e ↦ by
      rw [e, mul_zero, abs_eq_zero, sub_eq_zero] at habs
      exact hx habs
    rw [Real.rpow_sub_one h1, habs, show (β - 1) * x / σ = β * x / σ + -1 / σ * x by ring,
      Real.exp_add]
    have : |σ| ≠ 0 := abs_ne_zero.2 hσ
    field_simp

end Factor

variable {ι : Type*} {s α : ι → ℝ} {a x : ℝ}

/-- `weightedProd` as the product of the factors `wpFactor`. -/
lemma weightedProd_eq_tprod (a : ℝ) (s α : ι → ℝ) (x : ℝ) :
    weightedProd a s α x = Real.exp (a * x) * ∏' i, wpFactor (s i) (α i) x := rfl

/-- Reflecting the points and `a` reflects the product. -/
lemma weightedProd_neg (a : ℝ) (s α : ι → ℝ) (x : ℝ) :
    weightedProd (-a) (fun i ↦ -s i) α (-x) = weightedProd a s α x := by
  unfold weightedProd
  rw [neg_mul_neg]
  congr 1
  refine tprod_congr fun i ↦ ?_
  rw [abs_neg, neg_sub_neg, abs_sub_comm, neg_div_neg_eq, mul_neg, neg_div_neg_eq]

/-- The convergence condition on the exponents also holds for their absolute values. -/
private lemma summable_abs_div (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) :
    Summable fun i ↦ |α i| / (1 + s i ^ 2) := by
  refine hsum.abs.congr fun i ↦ ?_
  rw [abs_div, abs_of_pos (show 0 < 1 + s i ^ 2 by positivity)]

/-- The series of the logarithms of the factors converges at every point. -/
lemma summable_wpLog (hfin : ∀ R : ℝ, {i | |s i| ≤ R}.Finite)
    (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) (x : ℝ) :
    Summable fun i ↦ wpLog (s i) (α i) x := by
  refine Summable.of_norm_bounded_eventually
    ((summable_abs_div hsum).mul_left (4 * |x| ^ 2)) ?_
  refine (hfin (2 * |x| + 2)).subset fun i hi ↦ ?_
  by_contra h
  exact hi (abs_wpLog_le le_rfl (not_le.1 h).le)

/-- The product of the factors converges at every point. -/
lemma multipliable_wpFactor (hfin : ∀ R : ℝ, {i | |s i| ≤ R}.Finite)
    (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) (x : ℝ) :
    Multipliable fun i ↦ wpFactor (s i) (α i) x := by
  by_cases h : ∃ i, s i = x ∧ α i ≠ 0
  · obtain ⟨i, hi, h0⟩ := h
    exact (hasProd_zero_of_exists_eq_zero ⟨i, by rw [← hi, wpFactor_self h0]⟩).multipliable
  · push Not at h
    exact ((summable_wpLog hfin hsum x).hasSum.rexp.congr_fun fun i ↦
      wpFactor_eq_exp (h i)).multipliable

/-- Off the points, the product is the exponential of the series of logarithms. -/
lemma weightedProd_eq_exp (hfin : ∀ R : ℝ, {i | |s i| ≤ R}.Finite)
    (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) (a : ℝ) (hx : ∀ i, s i = x → α i = 0) :
    weightedProd a s α x = Real.exp (a * x + ∑' i, wpLog (s i) (α i) x) := by
  have h := ((summable_wpLog hfin hsum x).hasSum.rexp.congr_fun fun i ↦
    wpFactor_eq_exp (hx i)).tprod_eq
  rw [weightedProd_eq_tprod, h, ← Real.exp_add]

/-- The product is nonnegative. -/
lemma weightedProd_nonneg (a : ℝ) (s α : ι → ℝ) (x : ℝ) : 0 ≤ weightedProd a s α x := by
  rw [weightedProd_eq_tprod]
  exact mul_nonneg (Real.exp_pos _).le (tprod_nonneg fun i ↦ wpFactor_nonneg _ _ _)

/-- The product is positive off the points. -/
lemma weightedProd_pos (hfin : ∀ R : ℝ, {i | |s i| ≤ R}.Finite)
    (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) (a : ℝ) (hx : ∀ i, s i = x → α i = 0) :
    0 < weightedProd a s α x := by
  rw [weightedProd_eq_exp hfin hsum a hx]
  exact Real.exp_pos _

/-- The product vanishes at every point with nonzero exponent. -/
lemma weightedProd_eq_zero (a : ℝ) (i : ι) (hi : α i ≠ 0) :
    weightedProd a s α (s i) = 0 := by
  rw [weightedProd_eq_tprod, tprod_of_exists_eq_zero ⟨i, wpFactor_self hi⟩, mul_zero]

/-- The derivative of `weightedProd` off the points, with the convergence of the series. -/
lemma hasDerivAt_weightedProd (hfin : ∀ R : ℝ, {i | |s i| ≤ R}.Finite)
    (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) (a : ℝ) (hx : ∀ i, s i = x → α i = 0) :
    (Summable fun i ↦ wpDeriv (s i) (α i) x) ∧
      HasDerivAt (weightedProd a s α) (weightedProd a s α x * wpLogDeriv a s α x) x := by
  set R := |x| + 1
  have hR0 : 0 ≤ R := by positivity
  have hF : {i | |s i| ≤ 2 * R + 2}.Finite := hfin _
  set P : Set ℝ := s '' {i | |s i| ≤ 2 * R + 2 ∧ α i ≠ 0}
  have hP : P.Finite := by
    refine Set.Finite.image s (hF.subset ?_)
    intro i hi
    exact hi.1
  have hxP : x ∈ Pᶜ := by
    rintro ⟨i, hi, e⟩
    exact hi.2 (hx i e)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hP.isClosed.isOpen_compl x hxP
  set δ := min (r / 2) 1
  have hδ0 : 0 < δ := lt_min (by positivity) one_pos
  have hyR : ∀ y ∈ Metric.ball x δ, |y| ≤ R := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have h1 : δ ≤ 1 := min_le_right _ _
    have := abs_sub_abs_le_abs_sub y x
    linarith
  have hsep : ∀ y ∈ Metric.ball x δ, ∀ i, |s i| ≤ 2 * R + 2 → α i ≠ 0 → δ ≤ |y - s i| := by
    intro y hy i hi h0
    have h1 : r ≤ |s i - x| := by
      by_contra h
      exact hball (by rwa [Metric.mem_ball, Real.dist_eq, ← not_le]) ⟨i, ⟨hi, h0⟩, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hy
    have h2 : δ ≤ r / 2 := min_le_left _ _
    have h3 := abs_sub_le (s i) y x
    rw [abs_sub_comm y x, abs_sub_comm (s i) y] at h3
    linarith
  have hz : ∀ y ∈ Metric.ball x δ, ∀ i, s i = y → α i = 0 := by
    intro y hy i hi
    by_contra h0
    have h1 := hsep y hy i (by rw [hi]; linarith [hyR y hy]) h0
    rw [hi, sub_self, abs_zero] at h1
    linarith
  set u : ι → ℝ := fun i ↦ (if |s i| ≤ 2 * R + 2 then |α i| * (1 / δ + 1) else 0) +
    4 * R * (|α i| / (1 + s i ^ 2)) with hu_def
  have hu : Summable u := by
    refine Summable.add ?_ ((summable_abs_div hsum).mul_left _)
    exact summable_of_ne_finset_zero (s := hF.toFinset) fun i hi ↦
      ite_eq_right fun h ↦ hi (hF.mem_toFinset.2 h)
  have hbound : ∀ i, ∀ y ∈ Metric.ball x δ, ‖wpDeriv (s i) (α i) y‖ ≤ u i := by
    intro i y hy
    have h4 : 0 ≤ 4 * R * (|α i| / (1 + s i ^ 2)) := by positivity
    rw [Real.norm_eq_abs]
    simp only [hu_def]
    split_ifs with h
    · rcases eq_or_ne (α i) 0 with h0 | h0
      · simp [wpDeriv, h0]
      refine le_add_of_le_of_nonneg ?_ h4
      rw [wpDeriv, abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
      · rw [abs_div, abs_one]
        exact one_div_le_one_div_of_le hδ0 (hsep y hy i h h0)
      · split_ifs with h1
        · simp
        · rw [abs_div, abs_one, div_le_one (by linarith)]
          linarith
    · rw [zero_add]
      exact abs_wpDeriv_le (hyR y hy) (not_le.1 h).le
  have hxm : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ0
  refine ⟨Summable.of_norm_bounded hu fun i ↦ hbound i x hxm, ?_⟩
  have h1 := hasDerivAt_tsum_of_isPreconnected (g := fun i y ↦ wpLog (s i) (α i) y)
    (g' := fun i y ↦ wpDeriv (s i) (α i) y) hu Metric.isOpen_ball
    (convex_ball x δ).isPreconnected (fun i y hy ↦ hasDerivAt_wpLog (hz y hy i)) hbound hxm
    (summable_wpLog hfin hsum x) hxm
  have h2 := (((hasDerivAt_id x).const_mul a).add h1).exp
  have h3 : weightedProd a s α =ᶠ[𝓝 x]
      fun y ↦ Real.exp (a * y + ∑' i, wpLog (s i) (α i) y) := by
    filter_upwards [Metric.ball_mem_nhds x hδ0] with y hy
    exact weightedProd_eq_exp hfin hsum a (hz y hy)
  refine (h2.congr_of_eventuallyEq h3).congr_deriv ?_
  rw [weightedProd_eq_exp hfin hsum a hx, wpLogDeriv, mul_one]
  rfl

/-- Off the points, the logarithmic derivative of the product is `wpLogDeriv`. -/
lemma logDeriv_weightedProd (hfin : ∀ R : ℝ, {i | |s i| ≤ R}.Finite)
    (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) (a : ℝ) (hx : ∀ i, s i = x → α i = 0) :
    logDeriv (weightedProd a s α) x = wpLogDeriv a s α x := by
  rw [logDeriv_apply, (hasDerivAt_weightedProd hfin hsum a hx).2.deriv,
    mul_div_cancel_left₀ _ (weightedProd_pos hfin hsum a hx).ne']

/-! ### Monotonicity of the logarithmic derivative -/

/-- On an interval without its point, a term of the logarithmic derivative decreases,
strictly if the exponent is not `0`. -/
private lemma wpDeriv_sub_nonneg {σ β l r x y : ℝ} (hβ : 0 ≤ β) (hσ : β ≠ 0 → σ ∉ Ioo l r)
    (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (hxy : x < y) :
    wpDeriv σ β y ≤ wpDeriv σ β x ∧ (β ≠ 0 → wpDeriv σ β y < wpDeriv σ β x) := by
  rcases eq_or_ne β 0 with h0 | h0
  · simp [wpDeriv, h0]
  have h : 1 / (y - σ) < 1 / (x - σ) := by
    have h1 := hσ h0
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at h1
    rcases h1 with h1 | h1
    · exact one_div_lt_one_div_of_lt (by linarith [hx.1]) (by linarith)
    · exact one_div_lt_one_div_of_neg_of_lt (by linarith [hy.2]) (by linarith)
  have h' : wpDeriv σ β y < wpDeriv σ β x :=
    mul_lt_mul_of_pos_left (by gcongr 1) (lt_of_le_of_ne hβ h0.symm)
  exact ⟨h'.le, fun _ ↦ h'⟩

/-- The logarithmic derivative is antitone on an interval without points. -/
lemma antitoneOn_wpLogDeriv (hfin : ∀ R : ℝ, {i | |s i| ≤ R}.Finite)
    (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) (hα : ∀ i, 0 ≤ α i) (a : ℝ) {l r : ℝ}
    (h : ∀ i, α i ≠ 0 → s i ∉ Ioo l r) : AntitoneOn (wpLogDeriv a s α) (Ioo l r) := by
  have hz : ∀ z ∈ Ioo l r, ∀ i, s i = z → α i = 0 := fun z hz i e ↦
    by_contra fun h0 ↦ h i h0 (e ▸ hz)
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  exact add_le_add le_rfl (Summable.tsum_le_tsum
    (fun i ↦ (wpDeriv_sub_nonneg (hα i) (h i) hx hy hlt).1)
    (hasDerivAt_weightedProd hfin hsum a (hz y hy)).1
    (hasDerivAt_weightedProd hfin hsum a (hz x hx)).1)

/-- It is strictly antitone if some exponent is not `0`. -/
lemma strictAntiOn_wpLogDeriv (hfin : ∀ R : ℝ, {i | |s i| ≤ R}.Finite)
    (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) (hα : ∀ i, 0 ≤ α i) (a : ℝ) {l r : ℝ}
    (h : ∀ i, α i ≠ 0 → s i ∉ Ioo l r) (hne : ∃ i, α i ≠ 0) :
    StrictAntiOn (wpLogDeriv a s α) (Ioo l r) := by
  have hz : ∀ z ∈ Ioo l r, ∀ i, s i = z → α i = 0 := fun z hz i e ↦
    by_contra fun h0 ↦ h i h0 (e ▸ hz)
  intro x hx y hy hxy
  obtain ⟨j, hj⟩ := hne
  exact add_lt_add_right (Summable.tsum_lt_tsum (i := j)
    (fun i ↦ (wpDeriv_sub_nonneg (hα i) (h i) hx hy hxy).1)
    ((wpDeriv_sub_nonneg (hα j) (h j) hx hy hxy).2 hj)
    (hasDerivAt_weightedProd hfin hsum a (hz y hy)).1
    (hasDerivAt_weightedProd hfin hsum a (hz x hx)).1) a

/-! ### The Lipschitz bound for separated points -/

/-- The constant of the bound of `∑ α i / (x - s i) ^ 2` for `δ`-separated points at distance at
least `ρ` from `x`, with exponents at most `A`. -/
noncomputable def wpConst (δ A ρ : ℝ) : ℝ := 2 * A * ∑' k : ℕ, 1 / (ρ + δ * k) ^ 2

/-- The series `∑ (ρ + δk)⁻²` converges. -/
lemma summable_one_div_add_mul_sq {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    Summable fun k : ℕ ↦ 1 / (ρ + δ * k) ^ 2 := by
  set m := min ρ δ
  have : 0 < m := lt_min hρ hδ
  have h : Summable fun k : ℕ ↦ 1 / (m ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) h
  rw [one_div_mul_one_div, ← mul_pow]
  refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
  push_cast
  rw [mul_add, mul_one, add_comm]
  exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (Nat.cast_nonneg _))

/-- The Lipschitz constant is nonnegative. -/
lemma wpConst_nonneg {δ A ρ : ℝ} (hA : 0 ≤ A) : 0 ≤ wpConst δ A ρ :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)

/-- For separated points at distance at least `ρ` from `x`, the finite sums of
`α i / (x - s i)²` are bounded by `wpConst`. -/
lemma sum_div_sq_le {δ A ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hαA : ∀ i, α i ≤ A) (hs : ∀ i j, i ≠ j → δ ≤ |s i - s j|)
    (hx : ∀ i, α i ≠ 0 → ρ ≤ |x - s i|) (F : Finset ι) :
    ∑ i ∈ F, α i / (x - s i) ^ 2 ≤ wpConst δ A ρ := by
  classical
  set G := F.filter fun i ↦ α i ≠ 0
  have hFG : ∑ i ∈ F, α i / (x - s i) ^ 2 = ∑ i ∈ G, α i / (x - s i) ^ 2 := by
    refine (Finset.sum_filter_of_ne (p := fun i ↦ α i ≠ 0) fun i _ h h0 ↦ h ?_).symm
    rw [h0, zero_div]
  set e : ι → Bool × ℕ := fun i ↦ (decide (s i < x), ⌊(|x - s i| - ρ) / δ⌋₊)
  have hk : ∀ i ∈ G, ρ + δ * (e i).2 ≤ |x - s i| ∧ |x - s i| < ρ + δ * (e i).2 + δ := by
    intro i hi
    have h1 := hx i (Finset.mem_filter.1 hi).2
    have h2 : 0 ≤ (|x - s i| - ρ) / δ := div_nonneg (by linarith) hδ.le
    have h3 := Nat.floor_le h2
    have h4 := Nat.lt_floor_add_one ((|x - s i| - ρ) / δ)
    rw [le_div_iff₀ hδ] at h3
    rw [div_lt_iff₀ hδ] at h4
    simp only [e]
    constructor <;> linarith
  have hinj : Set.InjOn e G := by
    intro i hi j hj hij
    by_contra h
    have h1 := hk i hi
    have h2 := hk j hj
    rw [← hij] at h2
    have h3 : (s i < x) ↔ (s j < x) := decide_eq_decide.1 (congrArg Prod.fst hij)
    have h4 : |s i - s j| < δ := by
      rw [abs_lt]
      by_cases hc : s i < x
      · rw [abs_of_pos (sub_pos.2 hc)] at h1
        rw [abs_of_pos (sub_pos.2 (h3.1 hc))] at h2
        constructor <;> linarith
      · rw [abs_of_nonpos (sub_nonpos.2 (not_lt.1 hc))] at h1
        rw [abs_of_nonpos (sub_nonpos.2 (not_lt.1 (mt h3.2 hc)))] at h2
        constructor <;> linarith
    exact h4.not_ge (hs i j h)
  set w : Bool × ℕ → ℝ := fun q ↦ A * (1 / (ρ + δ * q.2) ^ 2)
  have hw0 : ∀ q, 0 ≤ w q := fun q ↦ mul_nonneg hA (by positivity)
  have hsumw := summable_one_div_add_mul_sq hδ hρ
  have hle : ∀ i ∈ G, α i / (x - s i) ^ 2 ≤ w (e i) := by
    intro i hi
    simp only [w]
    rw [mul_one_div, ← sq_abs (x - s i)]
    exact div_le_div₀ hA (hαA i) (by positivity)
      (pow_le_pow_left₀ (by positivity) (hk i hi).1 2)
  have hsub : G.image e ⊆ Finset.univ ×ˢ (G.image fun i ↦ (e i).2) := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hi⟩
  calc ∑ i ∈ F, α i / (x - s i) ^ 2 = ∑ i ∈ G, α i / (x - s i) ^ 2 := hFG
    _ ≤ ∑ i ∈ G, w (e i) := Finset.sum_le_sum hle
    _ = ∑ q ∈ G.image e, w q := (Finset.sum_image hinj).symm
    _ ≤ ∑ q ∈ Finset.univ ×ˢ (G.image fun i ↦ (e i).2), w q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ hw0 q
    _ = 2 * A * ∑ k ∈ G.image fun i ↦ (e i).2, 1 / (ρ + δ * k) ^ 2 := by
        rw [Finset.sum_product]
        simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_bool, ← Finset.mul_sum]
        rw [nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
    _ ≤ wpConst δ A ρ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hsumw.sum_le_tsum _ fun _ _ ↦ by positivity

/-- The logarithmic derivative is Lipschitz on an interval at distance at least `ρ` from the
points, with a constant that depends only on the separation, the bound of the exponents and `ρ`. -/
lemma abs_wpLogDeriv_sub_le (hfin : ∀ R : ℝ, {i | |s i| ≤ R}.Finite)
    (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) (a : ℝ) {δ A ρ l r x y : ℝ} (hδ : 0 < δ)
    (hρ : 0 < ρ) (hA : 0 ≤ A) (hα : ∀ i, 0 ≤ α i) (hαA : ∀ i, α i ≤ A)
    (hs : ∀ i j, i ≠ j → δ ≤ |s i - s j|)
    (hfar : ∀ i, α i ≠ 0 → s i ≤ l - ρ ∨ r + ρ ≤ s i) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    |wpLogDeriv a s α x - wpLogDeriv a s α y| ≤ wpConst δ A ρ * |x - y| := by
  have hdist : ∀ z ∈ Icc l r, ∀ i, α i ≠ 0 → ρ ≤ |z - s i| := by
    intro z hz i h0
    rcases hfar i h0 with h | h
    · rw [le_abs]
      exact Or.inl (by linarith [hz.1])
    · rw [le_abs]
      exact Or.inr (by linarith [hz.2])
  have hz : ∀ z ∈ Icc l r, ∀ i, s i = z → α i = 0 := fun z hz i e ↦ by
    by_contra h0
    have := hdist z hz i h0
    rw [e, sub_self, abs_zero] at this
    linarith
  have hgx := (hasDerivAt_weightedProd hfin hsum a (hz x hx)).1
  have hgy := (hasDerivAt_weightedProd hfin hsum a (hz y hy)).1
  have hterm : ∀ i, |wpDeriv (s i) (α i) x - wpDeriv (s i) (α i) y| ≤
      |x - y| / 2 * (α i / (x - s i) ^ 2 + α i / (y - s i) ^ 2) := by
    intro i
    rcases eq_or_ne (α i) 0 with h0 | h0
    · simp [wpDeriv, h0]
    have h1 : x - s i ≠ 0 := abs_pos.1 (hρ.trans_le (hdist x hx i h0))
    have h2 : y - s i ≠ 0 := abs_pos.1 (hρ.trans_le (hdist y hy i h0))
    have e : wpDeriv (s i) (α i) x - wpDeriv (s i) (α i) y
        = α i * (y - x) * ((x - s i)⁻¹ * (y - s i)⁻¹) := by
      unfold wpDeriv
      generalize (if |s i| ≤ 1 then (0 : ℝ) else 1 / s i) = c
      field_simp
      ring
    have h3 : |(x - s i)⁻¹ * (y - s i)⁻¹| ≤ (((x - s i)⁻¹) ^ 2 + ((y - s i)⁻¹) ^ 2) / 2 := by
      rw [abs_mul, ← sq_abs ((x - s i)⁻¹), ← sq_abs ((y - s i)⁻¹)]
      nlinarith [sq_nonneg (|(x - s i)⁻¹| - |(y - s i)⁻¹|)]
    rw [e, abs_mul, abs_mul, abs_of_nonneg (hα i), abs_sub_comm y x]
    refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (hα i) (abs_nonneg _))).trans_eq ?_
    rw [inv_pow, inv_pow]
    ring
  have hbound : ∀ F : Finset ι, ∑ i ∈ F, |wpDeriv (s i) (α i) x - wpDeriv (s i) (α i) y|
      ≤ wpConst δ A ρ * |x - y| := by
    intro F
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 := sum_div_sq_le hδ hρ hA hαA hs (hdist x hx) F
    have h2 := sum_div_sq_le hδ hρ hA hαA hs (hdist y hy) F
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans_eq ?_
    ring
  have hd := hgx.sub hgy
  have habs : Summable fun i ↦ |wpDeriv (s i) (α i) x - wpDeriv (s i) (α i) y| := hd.abs
  rw [wpLogDeriv, wpLogDeriv, add_sub_add_left_eq_sub, ← hgx.tsum_sub hgy]
  refine (norm_tsum_le_tsum_norm (f := fun i ↦ wpDeriv (s i) (α i) x - wpDeriv (s i) (α i) y)
    habs).trans ?_
  exact habs.tsum_le_of_sum_le hbound

/-! ### Removal of one factor -/

/-- Setting one exponent to `0` keeps the convergence condition. -/
lemma summable_update [DecidableEq ι] (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) (i : ι) :
    Summable fun j ↦ Function.update α i 0 j / (1 + s j ^ 2) := by
  refine Summable.of_norm_bounded (summable_abs_div hsum) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 1 + s j ^ 2 by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Function.update_apply]
  split_ifs <;> simp

/-- One factor of the product can be taken out. -/
lemma exists_weightedProd_eq_mul [DecidableEq ι] (hfin : ∀ R : ℝ, {i | |s i| ≤ R}.Finite)
    (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) (a : ℝ) (i : ι) :
    ∃ κ b : ℝ, 0 < κ ∧ ∀ x, weightedProd a s α x =
      κ * |x - s i| ^ α i * weightedProd b s (Function.update α i 0) x := by
  set κ : ℝ := if |s i| ≤ 1 then 1 else (|s i| ^ α i)⁻¹ with hκ
  set c : ℝ := if |s i| ≤ 1 then 0 else α i / s i with hc
  have hs0 : ¬ |s i| ≤ 1 → 0 < |s i| := fun h ↦ by linarith [not_le.1 h]
  refine ⟨κ, a + c, ?_, fun x ↦ ?_⟩
  · rw [hκ]
    split_ifs with h
    · exact one_pos
    · exact inv_pos.2 (Real.rpow_pos_of_pos (hs0 h) _)
  have hfac : wpFactor (s i) (α i) x = κ * |x - s i| ^ α i * Real.exp (c * x) := by
    rw [wpFactor, hκ, hc]
    split_ifs with h
    · rw [zero_mul, Real.exp_zero, one_mul, mul_one]
    · have h0 : s i ≠ 0 := abs_pos.1 (hs0 h)
      rw [one_sub_div h0, abs_div, abs_sub_comm, Real.div_rpow (abs_nonneg _) (abs_nonneg _)]
      ring_nf
  have h1 : ∏' j, wpFactor (s j) (α j) x
      = wpFactor (s i) (α i) x * ∏' j, wpFactor (s j) (Function.update α i 0 j) x := by
    have hupd : Function.update (fun j ↦ wpFactor (s j) (α j) x) i 1
        = fun j ↦ wpFactor (s j) (Function.update α i 0 j) x := by
      funext j
      rcases eq_or_ne j i with rfl | h
      · rw [Function.update_self, Function.update_self, wpFactor_exponent_zero]
      · rw [Function.update_of_ne h, Function.update_of_ne h]
    have h2 : Multipliable (Function.update (fun j ↦ wpFactor (s j) (α j) x) i 1) := by
      rw [hupd]
      exact multipliable_wpFactor hfin (summable_update hsum i) x
    rw [h2.tprod_eq_mul_tprod_ite' i]
    refine congrArg (wpFactor (s i) (α i) x * ·) (tprod_congr fun j ↦ ?_)
    rcases eq_or_ne j i with rfl | h
    · rw [ite_eq_left rfl, Function.update_self, wpFactor_exponent_zero]
    · rw [ite_eq_right h, Function.update_of_ne h]
  rw [weightedProd_eq_tprod, weightedProd_eq_tprod, h1, hfac, add_mul, Real.exp_add]
  ring

end PointEval
