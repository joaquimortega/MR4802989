/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Zeros
public import Mathlib.Analysis.Polynomial.Basic
public import PointEvaluation.Variation.Bernstein

/-!
# Orthogonality relations and simple consequences (Section 3.1)

The inequalities for bounded functions of exponential type, including Lemma 3.4, are in
`PointEvaluation.Variation.Bernstein`.
-/

public section

open MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ g f : ℂ → ℂ}

/-- The elementary inequalities for `|1 + u|^p - 1` that dominate the difference quotients of
`ε ↦ ∫ |φ + ε g|^p`. -/
theorem abs_one_add_rpow_sub_one_le (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ (∀ u : ℝ, |(|1 + u| ^ p - 1)| ≤ C * (|u| + |u| ^ p)) ∧
      (p ≤ 1 → ∀ u : ℝ, |(|1 + u| ^ p - 1)| ≤ C * |u|) := by
  set K : ℝ := p * max ((1 / 2 : ℝ) ^ (p - 1)) ((3 / 2 : ℝ) ^ (p - 1)) with hK
  set D : ℝ := (3 : ℝ) ^ p + (2 : ℝ) ^ p with hD
  have hK0 : 0 < K := mul_pos hp (lt_max_of_lt_left (by positivity))
  have hD0 : 0 < D := by positivity
  have small : ∀ u : ℝ, |u| ≤ 1 / 2 → |(|1 + u| ^ p - 1)| ≤ K * |u| := by
    intro u hu
    have hu' := abs_le.mp hu
    have key := (convex_Icc (1 / 2 : ℝ) (3 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ t ^ p) (f' := fun t ↦ p * t ^ (p - 1)) (C := K)
      (x := 1) (y := 1 + u)
      (fun t ht ↦ (Real.hasDerivAt_rpow_const
        (Or.inl (by linarith [ht.1] : t ≠ 0))).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 < t := by linarith [ht.1]
        rw [Real.norm_of_nonneg (by positivity), hK]
        gcongr
        rcases le_total 0 (p - 1) with h | h
        · exact le_max_of_le_right (Real.rpow_le_rpow ht0.le ht.2 h)
        · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos (by norm_num) ht.1 h))
      ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 + u)]
    simpa using key
  have big : ∀ u : ℝ, 1 / 2 ≤ |u| → |(|1 + u| ^ p - 1)| ≤ D * |u| ^ p := by
    intro u hu
    have h1 : |1 + u| ^ p ≤ (3 : ℝ) ^ p * |u| ^ p := by
      rw [← Real.mul_rpow (by norm_num) (abs_nonneg u)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
      have := abs_add_le 1 u
      rw [abs_one] at this
      linarith
    have h2 : 1 ≤ (2 : ℝ) ^ p * |u| ^ p := by
      rw [← Real.mul_rpow (by norm_num) (abs_nonneg u)]
      exact Real.one_le_rpow (by linarith) hp.le
    have h3 : 0 ≤ |1 + u| ^ p := by positivity
    rw [abs_le, hD]
    constructor <;> nlinarith
  have hE : 0 ≤ D * (1 / 2 : ℝ) ^ (p - 1) := by positivity
  refine ⟨K + D + D * (1 / 2 : ℝ) ^ (p - 1), by positivity, fun u ↦ ?_, fun hp1 u ↦ ?_⟩
  · have hu0 := abs_nonneg u
    have hup : 0 ≤ |u| ^ p := by positivity
    rcases le_total |u| (1 / 2) with h | h
    · exact (small u h).trans (mul_le_mul (by linarith) (by linarith) hu0 (by positivity))
    · exact (big u h).trans (mul_le_mul (by linarith) (by linarith) hup (by positivity))
  · have hu0 := abs_nonneg u
    rcases le_total |u| (1 / 2) with h | h
    · exact (small u h).trans (mul_le_mul_of_nonneg_right (by linarith) hu0)
    · have hu : 0 < |u| := by linarith
      have h4 : |u| ^ p ≤ (1 / 2 : ℝ) ^ (p - 1) * |u| := by
        have : |u| ^ p = |u| ^ (p - 1) * |u| := by
          rw [← Real.rpow_add_one hu.ne', sub_add_cancel]
        rw [this]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by norm_num) h (by linarith)) hu0
      calc |(|1 + u| ^ p - 1)| ≤ D * |u| ^ p := big u h
        _ ≤ D * ((1 / 2 : ℝ) ^ (p - 1) * |u|) := by gcongr
        _ = D * (1 / 2 : ℝ) ^ (p - 1) * |u| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hu0

/-! ### Variations of an extremal function -/

/-- If `deg q₁ ≤ deg q₂`, then `q₂` has no zero and `|q₁| ≤ C |q₂|` outside a large disc. -/
private lemma exists_norm_eval_le {q₁ q₂ : ℂ[X]} (h : q₁.natDegree ≤ q₂.natDegree)
    (h2 : q₂ ≠ 0) : ∃ R C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      q₂.eval z ≠ 0 ∧ ‖q₁.eval z‖ ≤ C * ‖q₂.eval z‖ := by
  have hdeg : q₁.degree ≤ q₂.degree :=
    degree_le_natDegree.trans ((Nat.cast_le.2 h).trans_eq (degree_eq_natDegree h2).symm)
  obtain ⟨C, hC0, hC⟩ := (isBigO_cobounded_of_degree_le hdeg).exists_pos
  have h0 : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, q₂.eval z ≠ 0 :=
    (finite_setOfPred_isRoot h2).isBounded.compl
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp (h0.and hC.bound)
  exact ⟨R, C, hC0.le, fun z hz ↦ hR (x := z) hz⟩

/-- A function `g = φ r`, with `r` a rational function bounded at infinity, is in `PW^p` if `φ`
is. -/
private lemma mem_PW_of_mul_eq (hφ : φ ∈ PW p) (hg : Differentiable ℂ g) {r₁ r₂ : ℝ[X]}
    (hdeg : r₁.natDegree ≤ r₂.natDegree) (h2 : r₂ ≠ 0)
    (hgr : ∀ z, g z * (r₂.map (algebraMap ℝ ℂ)).eval z =
      φ z * (r₁.map (algebraMap ℝ ℂ)).eval z) : g ∈ PW p := by
  obtain ⟨-, hφt, hφL⟩ := hφ
  obtain ⟨R, C, hC0, hC⟩ := exists_norm_eval_le
    (q₁ := r₁.map (algebraMap ℝ ℂ)) (q₂ := r₂.map (algebraMap ℝ ℂ))
    (by simpa only [natDegree_map] using hdeg) ((Polynomial.map_ne_zero_iff
      (algebraMap ℝ ℂ).injective).mpr h2)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hbound : ∀ z : ℂ, ‖g z‖ ≤
      C * ‖φ z‖ + (Metric.closedBall (0 : ℂ) R).indicator (fun _ ↦ max B 0) z := by
    intro z
    have hC' : 0 ≤ C * ‖φ z‖ := mul_nonneg hC0 (norm_nonneg _)
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
    · rw [indicator_of_mem hz]
      exact (hB z hz).trans ((le_max_left _ _).trans (le_add_of_nonneg_left hC'))
    · rw [indicator_of_notMem hz, add_zero]
      have hz' : R ≤ ‖z‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
        exact hz.le
      obtain ⟨h3, h4⟩ := hC z hz'
      have h5 := congrArg (‖·‖) (hgr z)
      simp only [norm_mul] at h5
      refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr h3)
      rw [h5]
      calc _ ≤ ‖φ z‖ * (C * ‖(r₂.map (algebraMap ℝ ℂ)).eval z‖) :=
            mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
        _ = _ := by ring
  refine ⟨hg, fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨A, hA⟩ := hφt ε hε
    refine ⟨C * A + max B 0, fun z ↦ (hbound z).trans ?_⟩
    have he : 1 ≤ Real.exp ((Real.pi + ε) * ‖z‖) := by
      refine Real.one_le_exp (mul_nonneg ?_ (norm_nonneg _))
      have := Real.pi_pos
      linarith
    have hi : (Metric.closedBall (0 : ℂ) R).indicator (fun _ ↦ max B 0) z ≤ max B 0 :=
      indicator_le_self' (fun _ _ ↦ le_max_right _ _) z
    have h1 : max B 0 ≤ max B 0 * Real.exp ((Real.pi + ε) * ‖z‖) :=
      le_mul_of_one_le_right (le_max_right _ _) he
    have h2 := mul_le_mul_of_nonneg_left (hA z) hC0
    rw [add_mul, mul_assoc]
    linarith
  · have h1 : MemLp (fun x : ℝ ↦ C * ‖φ x‖ +
        (Icc (-R) R).indicator (fun _ ↦ max B 0) x) (ENNReal.ofReal p) :=
      (hφL.norm.const_mul C).add (memLp_indicator_const _ measurableSet_Icc.nullMeasurableSet _
        (Or.inr (measure_Icc_lt_top (μ := volume)).ne))
    refine h1.mono (hg.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    refine le_trans ?_ (le_abs_self _)
    refine (hbound x).trans (add_le_add le_rfl (le_of_eq ?_))
    have hiff : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) R ↔ x ∈ Icc (-R) R := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_le,
        mem_Icc]
    by_cases h : x ∈ Icc (-R) R
    · rw [indicator_of_mem (hiff.2 h), indicator_of_mem h]
    · rw [indicator_of_notMem (mt hiff.1 h), indicator_of_notMem h]

/-- A real polynomial takes real values on the real line. -/
private lemma eval_map_ofReal (r : ℝ[X]) (x : ℝ) :
    (r.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((r.eval x : ℝ) : ℂ) :=
  eval_map_apply (algebraMap ℝ ℂ) x

/-- An entire function which does not vanish at `0` is nonzero a.e. on the real line. -/
lemma ae_apply_ne_zero (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) : ∀ᵐ x : ℝ, f x ≠ 0 := by
  have hc : (realZeros f).Countable := by
    have h : realZeros f = ⋃ n : ℕ, realZeros f ∩ Icc (-(n : ℝ)) n := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, exists_and_left, iff_self_and]
      intro _
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact ⟨n, abs_le.mp hn⟩
    rw [h]
    exact countable_iUnion fun n ↦ (finite_realZeros_inter_Icc hf h0 _ _).countable
  exact measure_eq_zero_iff_ae_notMem.mp (hc.measure_zero volume)

/-- The derivative at `ε = 0` of `∫ w |1 + ε r|^p` is `p ∫ w r`, for a weight `w ≥ 0`. -/
private lemma hasDerivAt_integral_mul_abs_one_add_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hp : 0 < p) {w r : α → ℝ} (hw : ∀ x, 0 ≤ w x) (hwi : Integrable w μ)
    (hwr : Integrable (fun x ↦ w x * r x) μ) (hwrp : Integrable (fun x ↦ w x * |r x| ^ p) μ)
    (hN : ∀ t : ℝ, Integrable (fun x ↦ w x * |1 + t * r x| ^ p) μ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, w x * |1 + t * r x| ^ p ∂μ) (∫ x, w x * (p * r x) ∂μ) 0 := by
  obtain ⟨C, hC0, hC, hC1⟩ := abs_one_add_rpow_sub_one_le hp
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have key : Tendsto (fun t : ℝ ↦ ∫ x, t⁻¹ * (w x * |1 + t * r x| ^ p - w x) ∂μ)
      (𝓝[≠] 0) (𝓝 (∫ x, w x * (p * r x) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ C * (‖w x * r x‖ + w x * |r x| ^ p)) (.of_forall fun t ↦ ?_)
      ?_ ((hwr.norm.add hwrp).const_mul C) (.of_forall fun x ↦ ?_)
    · exact (((hN t).sub hwi).const_mul _).aestronglyMeasurable
    · have ht1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ 1 := by
        refine nhdsWithin_le_nhds ?_
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
        simpa using ht
      have ht0 : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
      filter_upwards [ht1, ht0] with t ht1 ht0
      refine .of_forall fun x ↦ ?_
      have ht' : 0 < |t| := abs_pos.mpr ht0
      have hdiff : |(|1 + t * r x| ^ p - 1)| ≤ |t| * (C * (|r x| + |r x| ^ p)) := by
        have hrp : 0 ≤ |r x| ^ p := by positivity
        rcases le_total p 1 with hp1 | hp1
        · refine (hC1 hp1 _).trans ?_
          rw [abs_mul, mul_left_comm]
          gcongr
          exact le_add_of_nonneg_right hrp
        · refine (hC _).trans ?_
          rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_left_comm |t|]
          have htp : |t| ^ p ≤ |t| := by
            simpa using Real.rpow_le_rpow_of_exponent_ge ht' ht1 hp1
          gcongr
          rw [mul_add]
          gcongr
      rw [show w x * |1 + t * r x| ^ p - w x = w x * (|1 + t * r x| ^ p - 1) by ring, norm_mul,
        norm_mul, norm_inv, Real.norm_of_nonneg (hw x), Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, inv_mul_le_iff₀ ht']
      calc w x * |(|1 + t * r x| ^ p - 1)|
          ≤ w x * (|t| * (C * (|r x| + |r x| ^ p))) := mul_le_mul_of_nonneg_left hdiff (hw x)
        _ = |t| * (C * (w x * |r x| + w x * |r x| ^ p)) := by ring
        _ = _ := by rw [abs_mul (w x), abs_of_nonneg (hw x)]
    · have hd : HasDerivAt (fun t : ℝ ↦ |1 + t * r x| ^ p) (p * r x) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t * r x) (r x) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (r x)).const_add 1
        have h2 := h1.rpow_const (p := p) (Or.inl (by simp))
        simp only [zero_mul, add_zero, Real.one_rpow, mul_one] at h2
        rw [mul_comm]
        refine h2.congr_of_eventuallyEq ?_
        have h3 : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t * r x :=
          h1.continuousAt.eventually_const_lt (by simp)
        filter_upwards [h3] with t ht
        rw [abs_of_pos ht]
      have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd).const_mul (w x)
      refine h.congr fun t ↦ ?_
      simp only [zero_add, zero_mul, add_zero, abs_one, Real.one_rpow, smul_eq_mul]
      ring
  refine key.congr fun t ↦ ?_
  have h0 : ∫ x, w x * |1 + 0 * r x| ^ p ∂μ = ∫ x, w x ∂μ := by simp
  rw [zero_add, h0, smul_eq_mul, integral_const_mul, integral_sub (hN t) hwi]

/-- **Lemma 3.1.** Let `r = r₁/r₂` be a real rational function with `deg r₁ ≤ deg r₂`, `r(0) = 0`,
such that `φ r` is an entire function (called `g` here) and `|φ|^p r` is integrable. Then
`∫ |φ|^p r = 0`. -/
theorem IsExtremal.integral_mul_rational_eq_zero (hp : 0 < p) (hφ : IsExtremal p φ) {r₁ r₂ : ℝ[X]}
    (hdeg : r₁.natDegree ≤ r₂.natDegree) (h1 : r₁.eval 0 = 0) (h2 : r₂.eval 0 ≠ 0)
    (hg : Differentiable ℂ g)
    (hgr : ∀ z, g z * (r₂.map (algebraMap ℝ ℂ)).eval z = φ z * (r₁.map (algebraMap ℝ ℂ)).eval z)
    (hint : Integrable fun x : ℝ ↦ ‖φ x‖ ^ p * (r₁.eval x / r₂.eval x)) :
    ∫ x : ℝ, ‖φ x‖ ^ p * (r₁.eval x / r₂.eval x) = 0 := by
  have hr₂ : r₂ ≠ 0 := fun h ↦ h2 (by simp [h])
  have hgPW : g ∈ PW p := mem_PW_of_mul_eq hφ.1 hg hdeg hr₂ hgr
  have hg0 : g 0 = 0 := by
    have h := hgr 0
    rw [← Complex.ofReal_zero, eval_map_ofReal, eval_map_ofReal, h1, Complex.ofReal_zero,
      mul_zero, mul_eq_zero] at h
    exact h.resolve_right (by exact_mod_cast h2)
  set r : ℝ → ℝ := fun x ↦ r₁.eval x / r₂.eval x with hrdef
  have hae : ∀ᵐ x : ℝ, g x = φ x * (r x : ℂ) := by
    have h : ∀ᵐ x : ℝ, r₂.eval x ≠ 0 :=
      measure_eq_zero_iff_ae_notMem.mp
        ((finite_setOfPred_isRoot hr₂).countable.measure_zero volume)
    filter_upwards [h] with x hx
    have hx' : ((r₂.eval x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
    have h' := hgr x
    rw [eval_map_ofReal, eval_map_ofReal] at h'
    rw [hrdef]
    push_cast
    rw [mul_div_assoc', eq_div_iff hx']
    exact h'
  have hnorm : ∀ᵐ x : ℝ, ∀ ε : ℝ,
      ‖φ x + (ε : ℂ) * g x‖ ^ p = ‖φ x‖ ^ p * |1 + ε * r x| ^ p := by
    filter_upwards [hae] with x hx ε
    have e : φ x + (ε : ℂ) * g x = φ x * ((1 + ε * r x : ℝ) : ℂ) := by
      rw [hx]; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.mul_rpow (norm_nonneg _) (abs_nonneg _)]
  have hψ : ∀ ε : ℝ, φ + (ε : ℂ) • g ∈ PW p := fun ε ↦
    (PW p).add_mem hφ.1 ((PW p).smul_mem _ hgPW)
  set N : ℝ → ℝ := fun ε ↦ ∫ x : ℝ, ‖φ x‖ ^ p * |1 + ε * r x| ^ p with hN
  have hNψ : ∀ ε : ℝ, normPow p (φ + (ε : ℂ) • g) = N ε := fun ε ↦
    integral_congr_ae (hnorm.mono fun x hx ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact hx ε)
  have hNint : ∀ ε : ℝ, Integrable fun x : ℝ ↦ ‖φ x‖ ^ p * |1 + ε * r x| ^ p := fun ε ↦
    (integrable_norm_rpow_of_mem_PW hp (hψ ε)).congr (hnorm.mono fun x hx ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact hx ε)
  have hN0 : N 0 = normPow p φ := by simp [hN, normPow]
  have hmin : IsLocalMin N 0 := Filter.Eventually.of_forall fun ε ↦ by
    rw [hN0, ← hNψ]
    exact hφ.2.2 _ (hψ ε) (by simp [hφ.2.1, hg0])
  have hgr' : Integrable fun x : ℝ ↦ ‖φ x‖ ^ p * |r x| ^ p := by
    refine (integrable_norm_rpow_of_mem_PW hp hgPW).congr (hae.mono fun x hx ↦ ?_)
    simp only [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [Real.mul_rpow (norm_nonneg _) (abs_nonneg _)]
  have hder : HasDerivAt N (∫ x : ℝ, ‖φ x‖ ^ p * (p * r x)) 0 :=
    hasDerivAt_integral_mul_abs_one_add_rpow hp (fun _ ↦ by positivity)
      (integrable_norm_rpow_of_mem_PW hp hφ.1) hint hgr' hNint
  have h := hmin.hasDerivAt_eq_zero hder
  have e : (fun x : ℝ ↦ ‖φ x‖ ^ p * (p * r x)) = fun x : ℝ ↦ p * (‖φ x‖ ^ p * r x) := by
    funext x; ring
  rw [e, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hp.ne'

/-- The difference quotient of an entire function is entire. -/
private lemma differentiable_dslope_of (hf : Differentiable ℂ f) (a : ℂ) :
    Differentiable ℂ (dslope f a) := by
  rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem]
  exact hf.differentiableOn

/-- Division by a zero: `f(z) = (z - a) f[a, z]` if `f(a) = 0`. -/
private lemma eq_sub_mul_dslope {a : ℂ} (ha : f a = 0) (z : ℂ) :
    f z = (z - a) * dslope f a z := by
  have h := sub_smul_dslope f a z
  rw [ha, sub_zero, smul_eq_mul] at h
  exact h.symm

/-- An entire function with a zero of order at least `n` at `a` is `(z - a)^n` times an entire
function. -/
private lemma exists_eq_pow_mul (hf : Differentiable ℂ f) (a : ℂ) :
    ∀ n : ℕ, (n : ℕ∞) ≤ analyticOrderAt f a →
      ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, f z = (z - a) ^ n * h z := by
  intro n
  induction n with
  | zero => exact fun _ ↦ ⟨f, hf, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨h, hh, he⟩ := ih (le_trans (by exact_mod_cast n.le_succ) hn)
    have hfe : f = (fun z ↦ z - a) ^ n * h := funext he
    have ha : h a = 0 := by
      by_contra h0
      have hm : AnalyticAt ℂ ((fun z : ℂ ↦ z - a) ^ n) a := by fun_prop
      rw [hfe, analyticOrderAt_mul hm (hh.analyticAt a),
        analyticOrderAt_centeredMonomial,
        (hh.analyticAt a).analyticOrderAt_eq_zero.mpr h0, add_zero] at hn
      exact absurd (by exact_mod_cast hn : n + 1 ≤ n) (by omega)
    refine ⟨dslope h a, differentiable_dslope_of hh a, fun z ↦ ?_⟩
    rw [he z, eq_sub_mul_dslope ha z, pow_succ]
    ring

/-- The factorization `f(z) = (z - a)^n h(z)`, with `n` the order of `f` at `a` and `h(a) ≠ 0`. -/
private lemma exists_eq_pow_order_mul (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (a : ℂ) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ h a ≠ 0 ∧
      ∀ z, f z = (z - a) ^ analyticOrderNatAt f a * h z := by
  have han : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
  have htop : analyticOrderAt f a ≠ ⊤ := by
    refine han.analyticOrderAt_ne_top_of_isPreconnected (x := 0) isPreconnected_univ
      (mem_univ _) (mem_univ _) ?_
    rw [(hf.analyticAt 0).analyticOrderAt_eq_zero.mpr h0]
    exact ENat.zero_ne_top
  have hcast := Nat.cast_analyticOrderNatAt htop
  obtain ⟨h, hh, he⟩ := exists_eq_pow_mul hf a (analyticOrderNatAt f a) hcast.le
  refine ⟨h, hh, fun ha ↦ ?_, he⟩
  set n := analyticOrderNatAt f a
  have hfe : f = (fun z ↦ z - a) ^ n * h := funext he
  have hm : AnalyticAt ℂ ((fun z : ℂ ↦ z - a) ^ n) a := by fun_prop
  have h1 : analyticOrderAt h a ≠ 0 := by
    rw [Ne, (hh.analyticAt a).analyticOrderAt_eq_zero, not_not]
    exact ha
  have h2 : analyticOrderAt f a = n + analyticOrderAt h a := by
    conv_lhs => rw [hfe]
    rw [analyticOrderAt_mul hm (hh.analyticAt a), analyticOrderAt_centeredMonomial]
  rw [← hcast] at h2
  have h3 : analyticOrderAt h a = 0 := by
    have h4 : ((n : ℕ∞)) + 0 = n + analyticOrderAt h a := by rw [add_zero]; exact h2
    exact ((WithTop.add_left_cancel (ENat.natCast_ne_top n)) h4).symm
  exact h1 h3

/-- The powers `|x - t|^s`, `s > -1`, are integrable near `t`. -/
private lemma integrable_indicator_abs_sub_rpow {s : ℝ} (hs : -1 < s) (t : ℝ) {d : ℝ}
    (hd : 0 ≤ d) : Integrable ((Ioo (t - d) (t + d)).indicator fun x ↦ |x - t| ^ s) := by
  have h1 : IntervalIntegrable (fun y : ℝ ↦ |y| ^ s) volume 0 d := by
    refine (intervalIntegral.intervalIntegrable_rpow' hs (a := 0) (b := d)).congr
      fun y hy ↦ ?_
    rw [uIoc_of_le hd] at hy
    simp only [abs_of_pos hy.1]
  have h2 : IntervalIntegrable (fun y : ℝ ↦ |y| ^ s) volume (-d) 0 := by
    have := ((IntervalIntegrable.iff_comp_neg (f := fun y : ℝ ↦ |y| ^ s) (a := 0) (b := d)).mp
      h1).symm
    simpa only [abs_neg, neg_zero] using this
  have h3 := (h2.trans h1).comp_sub_right t
  rw [integrable_indicator_iff measurableSet_Ioo]
  have h4 := h3.1
  rw [neg_add_eq_sub, add_comm d t] at h4
  exact h4.mono_set Ioo_subset_Ioc_self

/-- If `f = (z - t)^n h`, then `|f(x)| ≤ L |x - t|^n` near `t`. -/
private lemma exists_norm_le_mul_pow {h : ℂ → ℂ} (hh : Differentiable ℂ h) {t : ℝ} {n : ℕ}
    (he : ∀ z, f z = (z - t) ^ n * h z) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, |x - t| ≤ 1 → ‖f x‖ ≤ L * |x - t| ^ n := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (t : ℂ) 1).exists_bound_of_continuousOn
    hh.continuous.continuousOn
  refine ⟨max L 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hm : (x : ℂ) ∈ Metric.closedBall (t : ℂ) 1 := by
    rwa [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  rw [he, norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    mul_comm]
  exact mul_le_mul_of_nonneg_right ((hL _ hm).trans (le_max_left _ _)) (by positivity)

/-- **Lemma 3.2**, first part: the zeros of a solution of (1.6) are real. -/
theorem IsExtremal.im_eq_zero_of_apply_eq_zero (hp : 0 < p) (hφ : IsExtremal p φ) {z : ℂ}
    (hz : φ z = 0) : z.im = 0 := by
  have hφd : Differentiable ℂ φ := hφ.1.1
  have hr : ∀ x : ℝ, (φ x).im = 0 := hφ.im_ofReal_eq_zero hp
  by_contra hb
  set a := z.re
  set b := z.im
  have hzc : φ (starRingEnd ℂ z) = 0 := by
    have h := conj_apply_conj_of_real hφd hr z
    rwa [hz, map_eq_zero] at h
  have hne : starRingEnd ℂ z ≠ z := fun h ↦ hb (Complex.conj_eq_iff_im.mp h)
  set h : ℂ → ℂ := dslope (dslope φ z) (starRingEnd ℂ z) with hh
  have hhd : Differentiable ℂ h := differentiable_dslope_of (differentiable_dslope_of hφd _) _
  have h1 : dslope φ z (starRingEnd ℂ z) = 0 := by
    rw [dslope_of_ne _ hne, slope_def_field, hzc, hz, sub_zero, zero_div]
  have hfac : ∀ w : ℂ, φ w = (((w - a) ^ 2 + (b : ℂ) ^ 2)) * h w := by
    intro w
    rw [eq_sub_mul_dslope hz w, eq_sub_mul_dslope h1 w, ← hh, ← mul_assoc]
    congr 1
    have e1 : z = a + b * Complex.I := (Complex.re_add_im z).symm
    have e2 : starRingEnd ℂ z = a - b * Complex.I := by
      conv_lhs => rw [e1]
      simp [sub_eq_add_neg]
    rw [e2]
    conv_lhs => rw [e1]
    linear_combination (-(b : ℂ) ^ 2) * Complex.I_sq
  set r₁ : ℝ[X] := X ^ 2 with hr₁
  set r₂ : ℝ[X] := (X - C a) ^ 2 + C (b ^ 2) with hr₂
  have hb2 : 0 < b ^ 2 := by positivity
  have hQ : ∀ x : ℝ, 0 < (x - a) ^ 2 + b ^ 2 := fun x ↦ by
    have := sq_nonneg (x - a)
    linarith
  have hr₂0 : r₂ ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0
    simp only [hr₂, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_zero] at this
    exact (hQ 0).ne' this
  set g : ℂ → ℂ := fun w ↦ w ^ 2 * h w with hg
  have hgPW : g ∈ PW p := by
    refine mem_PW_of_mul_eq hφ.1 (by fun_prop) (r₁ := r₁) (r₂ := r₂) ?_ hr₂0 fun w ↦ ?_
    · have e : r₂.natDegree = 2 := by
        rw [hr₂, natDegree_add_C, natDegree_pow, natDegree_X_sub_C]
      rw [e, hr₁, natDegree_X_pow]
    · simp only [hg, hr₁, hr₂, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, map_X,
        map_C, eval_add, eval_pow, eval_sub, eval_X, eval_C, Complex.coe_algebraMap, hfac w]
      push_cast
      ring
  set K : ℝ := 2 + 2 * a ^ 2 / b ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set ψ : ℂ → ℂ := φ - ((K⁻¹ : ℝ) : ℂ) • g with hψ
  have hψPW : ψ ∈ PW p := (PW p).sub_mem hφ.1 ((PW p).smul_mem _ hgPW)
  have hψ0 : ψ 0 = 1 := by simp [hψ, hg, hφ.2.1]
  set d : ℝ → ℝ := fun x ↦ 1 - x ^ 2 / (K * ((x - a) ^ 2 + b ^ 2)) with hd
  have hd0 : ∀ x, 0 ≤ d x := fun x ↦ by
    have h2 : x ^ 2 ≤ K * ((x - a) ^ 2 + b ^ 2) := by
      have e : K * ((x - a) ^ 2 + b ^ 2) =
          2 * (x - a) ^ 2 + 2 * a ^ 2 + (2 * b ^ 2 + 2 * a ^ 2 / b ^ 2 * (x - a) ^ 2) := by
        rw [hK]; field_simp; ring
      have h3 : 0 ≤ 2 * b ^ 2 + 2 * a ^ 2 / b ^ 2 * (x - a) ^ 2 := by positivity
      nlinarith [sq_nonneg (x - 2 * a)]
    simp only [hd, sub_nonneg]
    rwa [div_le_one (mul_pos hK0 (hQ x))]
  have hd1 : ∀ x, d x ≤ 1 := fun x ↦ by
    have : 0 ≤ x ^ 2 / (K * ((x - a) ^ 2 + b ^ 2)) :=
      div_nonneg (sq_nonneg _) (mul_pos hK0 (hQ x)).le
    simp only [hd]; linarith
  have hψx : ∀ x : ℝ, ‖ψ x‖ ^ p = ‖φ x‖ ^ p * d x ^ p := by
    intro x
    have e : ψ x = φ x * (d x : ℂ) := by
      have hQc : ((x : ℂ) - a) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (hQ x).ne'
      have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
      simp only [hψ, hg, hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hfac x]
      push_cast
      field_simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 x),
      Real.mul_rpow (norm_nonneg _) (hd0 x)]
  have hle : ∀ x : ℝ, ‖ψ x‖ ^ p ≤ ‖φ x‖ ^ p := fun x ↦ by
    rw [hψx]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one (hd0 x) (hd1 x) hp.le)
  have hiφ := integrable_norm_rpow_of_mem_PW hp hφ.1
  have hiψ := integrable_norm_rpow_of_mem_PW hp hψPW
  have hmin := hφ.2.2 ψ hψPW hψ0
  have h0 : ∫ x : ℝ, (‖φ x‖ ^ p - ‖ψ x‖ ^ p) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun x ↦ sub_nonneg.mpr (hle x))
    rw [integral_sub hiφ hiψ]
    exact sub_nonpos.mpr hmin
  rw [integral_eq_zero_iff_of_nonneg (f := fun x : ℝ ↦ ‖φ x‖ ^ p - ‖ψ x‖ ^ p)
    (fun x ↦ sub_nonneg.mpr (hle x)) (hiφ.sub hiψ)] at h0
  have hae := ae_apply_ne_zero hφd (by rw [hφ.2.1]; exact one_ne_zero)
  obtain ⟨x, hx0, hx1, hx2⟩ := (h0.and (hae.and (volume.ae_ne 0))).exists
  have hdx : d x < 1 := by
    have : 0 < x ^ 2 / (K * ((x - a) ^ 2 + b ^ 2)) :=
      div_pos (by positivity) (mul_pos hK0 (hQ x))
    simp only [hd]; linarith
  have h2 : ‖ψ x‖ ^ p < ‖φ x‖ ^ p := by
    rw [hψx]
    exact mul_lt_of_lt_one_right (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx1) _)
      (Real.rpow_lt_one (hd0 x) hdx hp)
  simp only [Pi.zero_apply] at hx0
  linarith

/-- A zero `t` of order `n` of an extremal function satisfies `n p ≤ 1`, if `n ≥ 2`. -/
private lemma IsExtremal.false_of_one_lt_mul (hp : 0 < p) (hφ : IsExtremal p φ) {t : ℝ}
    (ht : t ≠ 0) {n : ℕ} (hn : 2 ≤ n) (hnp : 1 < n * p) {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (he : ∀ z, φ z = (z - t) ^ n * h z) : False := by
  have hφd : Differentiable ℂ φ := hφ.1.1
  set r₁ : ℝ[X] := X ^ 2 with hr₁
  set r₂ : ℝ[X] := (X - C t) ^ 2 with hr₂
  have hr : ∀ x : ℝ, r₁.eval x / r₂.eval x = x ^ 2 / (x - t) ^ 2 := by simp [hr₁, hr₂]
  obtain ⟨L, hL0, hL⟩ := exists_norm_le_mul_pow hh he
  have hs : -1 < n * p - 2 := by linarith
  have hint : Integrable fun x : ℝ ↦ ‖φ x‖ ^ p * (r₁.eval x / r₂.eval x) := by
    simp_rw [hr]
    have hdom := ((integrable_norm_rpow_of_mem_PW hp hφ.1).add
      ((integrable_indicator_abs_sub_rpow hs t zero_le_one).const_mul (L ^ p))).const_mul
        ((1 + |t|) ^ 2)
    have hc := continuous_norm_rpow hp hφ.1
    refine hdom.mono' (hc.measurable.mul (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hφp : 0 ≤ ‖φ x‖ ^ p := by positivity
    have hLp : 0 ≤ L ^ p := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hφp (by positivity)), Pi.add_apply]
    have hind : 0 ≤ (Ioo (t - 1) (t + 1)).indicator (fun x ↦ |x - t| ^ (n * p - 2)) x :=
      indicator_nonneg (fun _ _ ↦ by positivity) x
    rcases lt_or_ge |x - t| 1 with hx | hx
    · have hm : x ∈ Ioo (t - 1) (t + 1) := by
        have := abs_lt.mp hx
        constructor <;> linarith
      rw [indicator_of_mem hm]
      rcases eq_or_ne x t with rfl | hxt
      · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
          mul_zero]
        positivity
      have hξ : 0 < |x - t| := abs_pos.mpr (sub_ne_zero.mpr hxt)
      have h1 : ‖φ x‖ ^ p ≤ L ^ p * |x - t| ^ (n * p) := by
        refine (Real.rpow_le_rpow (norm_nonneg _) (hL x hx.le) hp.le).trans_eq ?_
        rw [Real.mul_rpow hL0 (by positivity), ← Real.rpow_natCast_mul hξ.le]
      have h2 : |x - t| ^ (n * p) = |x - t| ^ (n * p - 2) * (x - t) ^ 2 := by
        rw [← sq_abs (x - t), ← Real.rpow_natCast |x - t| 2, ← Real.rpow_add hξ]
        norm_num
      have h3 : x ^ 2 ≤ (1 + |t|) ^ 2 := by
        refine sq_le_sq.mpr ?_
        rw [abs_of_nonneg (by positivity : 0 ≤ 1 + |t|)]
        have := abs_sub_abs_le_abs_sub x t
        linarith
      have hξ2 : 0 < (x - t) ^ 2 := by
        have := sub_ne_zero.mpr hxt
        positivity
      have h4 : ‖φ x‖ ^ p * (x ^ 2 / (x - t) ^ 2) ≤
          (1 + |t|) ^ 2 * (L ^ p * |x - t| ^ (n * p - 2)) := by
        rw [mul_div_assoc', div_le_iff₀ hξ2]
        calc ‖φ x‖ ^ p * x ^ 2
            ≤ (L ^ p * |x - t| ^ (n * p)) * (1 + |t|) ^ 2 := by gcongr
          _ = _ := by rw [h2]; ring
      refine h4.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hφp) (by positivity))
    · have h1 : x ^ 2 / (x - t) ^ 2 ≤ (1 + |t|) ^ 2 := by
        have hξ : 0 < |x - t| := one_pos.trans_le hx
        rw [← sq_abs x, ← sq_abs (x - t), ← div_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [div_le_iff₀ hξ]
        have h2 := abs_sub_abs_le_abs_sub x t
        have h3 := mul_le_mul_of_nonneg_left hx (abs_nonneg t)
        nlinarith
      rw [mul_comm ((1 + |t|) ^ 2)]
      exact mul_le_mul (le_add_of_nonneg_right (mul_nonneg hLp hind)) h1 (by positivity)
        (add_nonneg hφp (mul_nonneg hLp hind))
  have hg : Differentiable ℂ fun z ↦ z ^ 2 * (z - t) ^ (n - 2) * h z := by fun_prop
  have h0 := hφ.integral_mul_rational_eq_zero hp (r₁ := r₁) (r₂ := r₂)
    (by rw [hr₁, hr₂, natDegree_pow, natDegree_pow, natDegree_X, natDegree_X_sub_C])
    (by simp [hr₁]) (by simp [hr₂, ht]) hg (fun z ↦ by
      have e : (z - (t : ℂ)) ^ n = (z - t) ^ (n - 2) * (z - t) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      simp only [hr₁, hr₂, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, eval_pow,
        eval_sub, eval_X, eval_C, Complex.coe_algebraMap, he z, e]
      ring) hint
  simp_rw [hr] at h0 hint
  rw [integral_eq_zero_iff_of_nonneg (fun x ↦ by positivity) hint] at h0
  have hne := ae_apply_ne_zero hφd (by rw [hφ.2.1]; exact one_ne_zero)
  obtain ⟨x, hx0, hx1, hx2, hx3⟩ := (h0.and (hne.and ((volume.ae_ne 0).and
    (volume.ae_ne t)))).exists
  have h1 : 0 < ‖φ x‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx1) _
  have h2 : 0 < x ^ 2 := by positivity
  have h3 : 0 < (x - t) ^ 2 := by
    have := sub_ne_zero.mpr hx3
    positivity
  exact (mul_pos h1 (div_pos h2 h3)).ne' hx0

/-- `√(ξ² - ε²) ≤ |ξ| - ε² / (2|ξ|)` for `ε ≤ |ξ|`. -/
private lemma sqrt_abs_sq_sub_sq_le {ξ ε : ℝ} (hε : 0 < ε) (h : ε ≤ |ξ|) :
    √|ξ ^ 2 - ε ^ 2| ≤ |ξ| - ε ^ 2 / (2 * |ξ|) := by
  have hξ : 0 < |ξ| := hε.trans_le h
  have hsq : ε ^ 2 ≤ |ξ| ^ 2 := pow_le_pow_left₀ hε.le h 2
  have h2 : ε ^ 2 / (2 * |ξ|) ≤ |ξ| := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  rw [← sq_abs ξ, abs_of_nonneg (by linarith)]
  have e : (|ξ| - ε ^ 2 / (2 * |ξ|)) ^ 2 = |ξ| ^ 2 - ε ^ 2 + (ε ^ 2 / (2 * |ξ|)) ^ 2 := by
    field_simp
    ring
  rw [e]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- `k / |x - t|` on the two intervals at distance between `ε` and `ρ` from `t` is integrable, and
its integral over each of them is `k log (ρ / ε)`. -/
private lemma integral_indicator_inv_abs_sub (k t : ℝ) {ε ρ : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ) :
    (Integrable ((Icc (t - ρ) (t - ε)).indicator fun x ↦ k * (t - x)⁻¹) ∧
      ∫ x, (Icc (t - ρ) (t - ε)).indicator (fun x ↦ k * (t - x)⁻¹) x = k * Real.log (ρ / ε)) ∧
    (Integrable ((Icc (t + ε) (t + ρ)).indicator fun x ↦ k * (x - t)⁻¹) ∧
      ∫ x, (Icc (t + ε) (t + ρ)).indicator (fun x ↦ k * (x - t)⁻¹) x = k * Real.log (ρ / ε)) := by
  have hinv : ∫ y in ε..ρ, y⁻¹ = Real.log (ρ / ε) := integral_inv_of_pos hε (hε.trans_le hερ)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [integrable_indicator_iff measurableSet_Icc]
    refine ContinuousOn.integrableOn_Icc (continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).inv₀ fun x hx ↦ ?_))
    exact (by simp only [id_eq]; linarith [hx.2] : 0 < t - id x).ne'
  · rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun y ↦ y⁻¹), sub_sub_cancel, sub_sub_cancel,
      hinv]
  · rw [integrable_indicator_iff measurableSet_Icc]
    refine ContinuousOn.integrableOn_Icc (continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).inv₀ fun x hx ↦ ?_))
    exact (by simp only [id_eq]; linarith [hx.1] : 0 < id x - t).ne'
  · rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun y ↦ y⁻¹), add_sub_cancel_left,
      add_sub_cancel_left, hinv]

/-- The loss in `∫ w |x - t|` when `|x - t|` is replaced by `√|(x - t)² - ε²|`. -/
private lemma integral_mul_sqrt_abs_sq_sub_le {w : ℝ → ℝ} (hw0 : ∀ x, 0 ≤ w x) {t ε ρ c W : ℝ}
    (hε0 : 0 < ε) (hερ : ε ≤ ρ) (hW0 : 0 ≤ W)
    (hcw : ∀ x : ℝ, |x - t| ≤ ρ → c ≤ w x) (hwW : ∀ x : ℝ, |x - t| ≤ ρ → w x ≤ W)
    (hNint : Integrable fun x : ℝ ↦ w x * |x - t|)
    (hvint : Integrable fun x : ℝ ↦ w x * √|(x - t) ^ 2 - ε ^ 2|) :
    ∫ x, w x * √|(x - t) ^ 2 - ε ^ 2| ≤
      (∫ x, w x * |x - t|) + ε ^ 2 * (2 * W - c * Real.log (ρ / ε)) := by
  set v : ℝ → ℝ := fun x ↦ w x * √|(x - t) ^ 2 - ε ^ 2|
  set G₁ : ℝ → ℝ := (Ioo (t - ε) (t + ε)).indicator fun _ ↦ W * ε with hG₁
  set G₂ : ℝ → ℝ := (Icc (t - ρ) (t - ε)).indicator (fun x ↦ c * ε ^ 2 / 2 * (t - x)⁻¹) with hG₂
  set G₃ : ℝ → ℝ := (Icc (t + ε) (t + ρ)).indicator (fun x ↦ c * ε ^ 2 / 2 * (x - t)⁻¹) with hG₃
  obtain ⟨⟨hi₂, hI₂⟩, hi₃, hI₃⟩ := integral_indicator_inv_abs_sub (c * ε ^ 2 / 2) t hε0 hερ
  have hi₁ : Integrable G₁ := by
    rw [hG₁, integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const measure_Ioo_lt_top.ne
  have hI₁ : ∫ x, G₁ x = 2 * W * ε ^ 2 := by
    rw [hG₁, integral_indicator measurableSet_Ioo, setIntegral_const,
      Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring
  have hpt : ∀ x, v x ≤ w x * |x - t| + G₁ x - G₂ x - G₃ x := by
    intro x
    rcases lt_or_ge |x - t| ε with hx | hx
    · have hx' := abs_lt.mp hx
      have m1 : x ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
      have m2 : x ∉ Icc (t - ρ) (t - ε) := fun h ↦ by linarith [h.2]
      have m3 : x ∉ Icc (t + ε) (t + ρ) := fun h ↦ by linarith [h.1]
      simp only [hG₁, hG₂, hG₃, indicator_of_mem m1, indicator_of_notMem m2,
        indicator_of_notMem m3, sub_zero]
      have h1 : √|(x - t) ^ 2 - ε ^ 2| ≤ ε := by
        rw [Real.sqrt_le_iff]
        refine ⟨hε0.le, abs_le.mpr ⟨?_, ?_⟩⟩
        · nlinarith [sq_nonneg (x - t)]
        · have := sq_lt_sq' hx'.1 hx'.2
          nlinarith [sq_nonneg ε]
      calc v x ≤ W * ε := mul_le_mul (hwW x (hx.le.trans hερ)) h1 (Real.sqrt_nonneg _) hW0
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (hw0 x) (abs_nonneg _))
    · have hξ : 0 < |x - t| := hε0.trans_le hx
      have m1 : x ∉ Ioo (t - ε) (t + ε) := fun h ↦ by
        have : |x - t| < ε := abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
        linarith
      have h1 : √|(x - t) ^ 2 - ε ^ 2| ≤ |x - t| - ε ^ 2 / (2 * |x - t|) := by
        rw [← sq_abs (x - t)]
        simpa only [abs_abs] using sqrt_abs_sq_sub_sq_le hε0 (show ε ≤ |(|x - t|)| by
          rwa [abs_abs])
      have h3 : v x ≤ w x * |x - t| - w x * (ε ^ 2 / (2 * |x - t|)) := by
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left h1 (hw0 x)
      have h4 : |x - t| ≤ ρ → c * ε ^ 2 / 2 * |x - t|⁻¹ ≤ w x * (ε ^ 2 / (2 * |x - t|)) := by
        intro hxρ
        have e : c * ε ^ 2 / 2 * |x - t|⁻¹ = c * (ε ^ 2 / (2 * |x - t|)) := by
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right (hcw x hxρ) (by positivity)
      have h5 : G₂ x + G₃ x ≤ w x * (ε ^ 2 / (2 * |x - t|)) := by
        have hpos : 0 ≤ w x * (ε ^ 2 / (2 * |x - t|)) := mul_nonneg (hw0 x) (by positivity)
        by_cases m2 : x ∈ Icc (t - ρ) (t - ε)
        · have m3 : x ∉ Icc (t + ε) (t + ρ) := fun h ↦ by linarith [h.1, m2.2]
          have e : |x - t| = t - x := by
            rw [abs_of_nonpos (by linarith [m2.2]), neg_sub]
          have h7 := h4 (by rw [e]; linarith [m2.1])
          rw [hG₂, hG₃, indicator_of_mem m2, indicator_of_notMem m3, add_zero]
          rw [e] at h7 ⊢
          exact h7
        · by_cases m3 : x ∈ Icc (t + ε) (t + ρ)
          · have e : |x - t| = x - t := abs_of_nonneg (by linarith [m3.1])
            have h7 := h4 (by rw [e]; linarith [m3.2])
            rw [hG₂, hG₃, indicator_of_notMem m2, indicator_of_mem m3, zero_add]
            rw [e] at h7 ⊢
            exact h7
          · rw [hG₂, hG₃, indicator_of_notMem m2, indicator_of_notMem m3, add_zero]
            exact hpos
      have h6 : G₁ x = 0 := indicator_of_notMem m1 _
      linarith
  have h1 := integral_mono hvint (((hNint.add hi₁).sub hi₂).sub hi₃) hpt
  have h2 : ∫ x, (((fun x ↦ w x * |x - t|) + G₁ - G₂ - G₃) x) =
      (∫ x, w x * |x - t|) + 2 * W * ε ^ 2 - c * ε ^ 2 / 2 * Real.log (ρ / ε) -
        c * ε ^ 2 / 2 * Real.log (ρ / ε) := by
    rw [integral_sub' ((hNint.add hi₁).sub hi₂) hi₃, integral_sub' (hNint.add hi₁) hi₂,
      integral_add' hNint hi₁, hI₁, hI₂, hI₃]
  rw [h2] at h1
  exact h1.trans_eq (by ring)

/-- A positive continuous function is between half and twice its value near a point. -/
private lemma exists_forall_abs_sub_le_mem_Icc {w : ℝ → ℝ} (hw : Continuous w) {t : ℝ}
    (ht : 0 < w t) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : ℝ, |x - t| ≤ ρ → w x ∈ Icc (w t / 2) (2 * w t) := by
  have h1 : ∀ᶠ x : ℝ in 𝓝 t, w x ∈ Icc (w t / 2) (2 * w t) :=
    hw.continuousAt.eventually_mem (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp h1
  exact ⟨δ / 2, by positivity, fun x hx ↦ hδ' (by rw [Real.dist_eq]; linarith)⟩

/-- There are arbitrarily small `ε` with `log (ρ / ε)` large. -/
private lemma exists_pos_le_log {ρ d M : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (hM : 0 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ ∧ ε ≤ d ∧ M ≤ Real.log (ρ / ε) := by
  set ε := min (ρ * Real.exp (-M)) d
  have hε0 : 0 < ε := lt_min (mul_pos hρ (Real.exp_pos _)) hd
  have hεM : ε ≤ ρ * Real.exp (-M) := min_le_left _ _
  refine ⟨ε, hε0, hεM.trans (mul_le_of_le_one_right hρ.le ?_), min_le_right _ _, ?_⟩
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hM)
  rw [Real.le_log_iff_exp_le (div_pos hρ hε0), le_div_iff₀ hε0]
  have h1 := mul_le_mul_of_nonneg_left hεM (Real.exp_pos M).le
  rwa [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1

/-- The competitor of the case `p = 1/2`: the double zero `t` of `φ = (z - t)² h` is replaced by
the two zeros `t ± ε`, and the result is normalized at `0`. -/
private lemma IsExtremal.normPow_half_le (hφ : IsExtremal (1 / 2) φ) {t ε : ℝ} (ht : t ≠ 0)
    (hε : ε ^ 2 < t ^ 2) {h : ℂ → ℂ} (hhPW : h ∈ PW (1 / 2))
    (he : ∀ z, φ z = (z - t) ^ 2 * h z) :
    Integrable (fun x : ℝ ↦ ‖h x‖ ^ (1 / 2 : ℝ) * √|(x - t) ^ 2 - ε ^ 2|) ∧
      normPow (1 / 2) φ ≤ √(t ^ 2 / (t ^ 2 - ε ^ 2)) *
        ∫ x : ℝ, ‖h x‖ ^ (1 / 2 : ℝ) * √|(x - t) ^ 2 - ε ^ 2| := by
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hden : 0 < t ^ 2 - ε ^ 2 := sub_pos.2 hε
  set lam : ℝ := t ^ 2 / (t ^ 2 - ε ^ 2) with hlam
  have hlam0 : 0 < lam := div_pos (by positivity) hden
  set ψ : ℂ → ℂ := (lam : ℂ) • (φ - ((ε ^ 2 : ℝ) : ℂ) • h) with hψ
  have hψPW : ψ ∈ PW (1 / 2) :=
    (PW _).smul_mem _ ((PW _).sub_mem hφ.1 ((PW _).smul_mem _ hhPW))
  have hψ0 : ψ 0 = 1 := by
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have hdc : (t : ℂ) ^ 2 - (ε : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden.ne'
    have h0 : h 0 = 1 / (t : ℂ) ^ 2 := by
      have h' := he 0
      rw [hφ.2.1, zero_sub, neg_sq] at h'
      rw [eq_div_iff (pow_ne_zero _ htc), mul_comm, ← h']
    simp only [hψ, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hφ.2.1, h0, hlam]
    push_cast
    field_simp
  have hsqrt : ∀ y : ℝ, y ^ (1 / 2 : ℝ) = √y := fun y ↦ (Real.sqrt_eq_rpow y).symm
  have hψv : ∀ x : ℝ, ‖ψ x‖ ^ (1 / 2 : ℝ) =
      √lam * (‖h x‖ ^ (1 / 2 : ℝ) * √|(x - t) ^ 2 - ε ^ 2|) := by
    intro x
    have e : ψ x = (lam : ℂ) * ((((x - t) ^ 2 - ε ^ 2 : ℝ) : ℂ) * h x) := by
      simp only [hψ, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, he]
      push_cast
      ring
    rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hlam0.le, Real.norm_eq_abs, Real.mul_rpow hlam0.le (by positivity),
      Real.mul_rpow (abs_nonneg _) (norm_nonneg _), hsqrt lam, hsqrt |_|]
    ring
  constructor
  · have h1 := (integrable_norm_rpow_of_mem_PW hp hψPW).const_mul (√lam)⁻¹
    refine h1.congr (.of_forall fun x ↦ ?_)
    have : √lam ≠ 0 := (Real.sqrt_pos.mpr hlam0).ne'
    simp only [hψv]
    field_simp
  · refine (hφ.2.2 ψ hψPW hψ0).trans_eq ?_
    rw [normPow, ← integral_const_mul]
    exact integral_congr_ae (.of_forall hψv)

/-- A solution for `p = 1/2` has no double zero. -/
private lemma IsExtremal.false_of_half (hφ : IsExtremal (1 / 2) φ) {t : ℝ} (ht : t ≠ 0)
    {h : ℂ → ℂ} (hh : Differentiable ℂ h) (hht : h t ≠ 0)
    (he : ∀ z, φ z = (z - t) ^ 2 * h z) : False := by
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hhPW : h ∈ PW (1 / 2) := by
    refine mem_PW_of_mul_eq hφ.1 hh (r₁ := 1) (r₂ := (X - C t) ^ 2) (by simp)
      (pow_ne_zero _ (X_sub_C_ne_zero t)) fun z ↦ ?_
    simp only [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, eval_pow, eval_sub, eval_X,
      eval_C, Complex.coe_algebraMap, Polynomial.map_one, eval_one, he z]
    ring
  set w : ℝ → ℝ := fun x ↦ ‖h x‖ ^ (1 / 2 : ℝ)
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ by positivity
  -- bounds for `w` near `t`
  have hwc : Continuous w := continuous_norm_rpow hp hhPW
  have hwt : 0 < w t := Real.rpow_pos_of_pos (norm_pos_iff.mpr hht) _
  obtain ⟨ρ, hρ0, hρ⟩ := exists_forall_abs_sub_le_mem_Icc hwc hwt
  set c := w t / 2
  set W := 2 * w t
  have hc0 : 0 < c := half_pos hwt
  have hW0 : 0 ≤ W := by positivity
  have hcw : ∀ x : ℝ, |x - t| ≤ ρ → c ≤ w x := fun x hx ↦ (hρ x hx).1
  have hwW : ∀ x : ℝ, |x - t| ≤ ρ → w x ≤ W := fun x hx ↦ (hρ x hx).2
  -- the norm of `φ`
  have hφw : ∀ x : ℝ, ‖φ x‖ ^ (1 / 2 : ℝ) = w x * |x - t| := by
    intro x
    rw [he, norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.sqrt_eq_rpow (|x - t| ^ 2),
      Real.sqrt_sq (abs_nonneg _), mul_comm]
  set N := normPow (1 / 2) φ
  have hN0 : 0 ≤ N := normPow_nonneg _ _
  have hNint : Integrable fun x : ℝ ↦ w x * |x - t| :=
    (integrable_norm_rpow_of_mem_PW hp hφ.1).congr (Filter.Eventually.of_forall hφw)
  have hNw : N = ∫ x : ℝ, w x * |x - t| := integral_congr_ae (Filter.Eventually.of_forall hφw)
  -- the choice of `ε`
  set K : ℝ := 2 / t ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set M : ℝ := (2 * W + K * N + 1) / c with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨ε, hε0, hερ, hεt, hlog⟩ :=
    exists_pos_le_log hρ0 (half_pos (abs_pos.mpr ht)) hM0
  have hεt2 : ε ^ 2 ≤ t ^ 2 / 4 := by
    have := pow_le_pow_left₀ hε0.le hεt 2
    rw [div_pow, sq_abs] at this
    linarith
  have ht2 : 0 < t ^ 2 := by positivity
  have hden : 0 < t ^ 2 - ε ^ 2 := by linarith
  set lam : ℝ := t ^ 2 / (t ^ 2 - ε ^ 2) with hlam
  have hlam1 : 1 ≤ lam := by
    rw [hlam, le_div_iff₀ hden]
    nlinarith
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam1
  have hlamK : lam ≤ 1 + K * ε ^ 2 := by
    have e : 1 + K * ε ^ 2 = (t ^ 2 + 2 * ε ^ 2) / t ^ 2 := by
      rw [hK]; field_simp
    rw [e, hlam, div_le_div_iff₀ hden ht2]
    have := mul_le_mul_of_nonneg_left hεt2 (sq_nonneg ε)
    nlinarith
  -- the comparison
  obtain ⟨hvint, hmin⟩ := hφ.normPow_half_le (ε := ε) ht (by linarith) hhPW he
  set v : ℝ → ℝ := fun x ↦ w x * √|(x - t) ^ 2 - ε ^ 2|
  change N ≤ √lam * ∫ x, v x at hmin
  have hle : ∫ x, v x ≤ N + ε ^ 2 * (2 * W - c * Real.log (ρ / ε)) := by
    rw [hNw]
    exact integral_mul_sqrt_abs_sq_sub_le hw0 hε0 hερ hW0 hcw hwW hNint hvint
  have hv0 : 0 ≤ ∫ x, v x := integral_nonneg fun x ↦ mul_nonneg (hw0 x) (Real.sqrt_nonneg _)
  set B := 2 * W - c * Real.log (ρ / ε) with hB
  have hBM : B ≤ -(K * N) - 1 := by
    have h1 := mul_le_mul_of_nonneg_left hlog hc0.le
    have h2 : c * M = 2 * W + K * N + 1 := by rw [hM]; field_simp
    rw [hB]; linarith
  have hsl : √lam ≤ lam := by
    rw [Real.sqrt_le_iff]
    exact ⟨hlam0, le_self_pow₀ hlam1 two_ne_zero⟩
  have hfin : N ≤ (1 + K * ε ^ 2) * (N + ε ^ 2 * B) :=
    hmin.trans (mul_le_mul (hsl.trans hlamK) hle hv0 (by positivity))
  have hB0 : B ≤ 0 := by
    have := mul_nonneg hK0 hN0
    linarith
  have h1 : K * ε ^ 2 * (ε ^ 2 * B) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hB0)
  have h2 : ε ^ 2 * (K * N + B) ≤ ε ^ 2 * (-1) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h3 : 0 < ε ^ 2 := by positivity
  nlinarith

/-- **Lemma 3.2** (a): if `p ≥ 1/2`, the zeros are simple. -/
theorem IsExtremal.deriv_ne_zero (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) {z : ℂ} (hz : φ z = 0) :
    deriv φ z ≠ 0 := by
  have hp0 : 0 < p := by linarith
  have hφd : Differentiable ℂ φ := hφ.1.1
  have h0 : φ 0 ≠ 0 := by rw [hφ.2.1]; exact one_ne_zero
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, z = t :=
    ⟨z.re, Complex.ext rfl (by simp [hφ.im_eq_zero_of_apply_eq_zero hp0 hz])⟩
  have ht : t ≠ 0 := fun h ↦ h0 (by simpa [h] using hz)
  intro hd
  obtain ⟨h, hh, hht, he⟩ := exists_eq_pow_order_mul hφd h0 t
  set n := analyticOrderNatAt φ t
  have hn0 : n ≠ 0 := fun h0n ↦ by
    have := he t
    rw [h0n, pow_zero, one_mul, hz] at this
    exact hht this.symm
  have hn1 : n ≠ 1 := fun h1n ↦ by
    have e : φ = fun z ↦ (z - t) * h z := funext fun z ↦ by rw [he z, h1n, pow_one]
    have h2 : HasDerivAt φ (h t) t := by
      rw [e]
      have := ((hasDerivAt_id (t : ℂ)).sub_const (t : ℂ)).mul (hh t).hasDerivAt
      simp only [id_eq, one_mul, sub_self, zero_mul, add_zero] at this
      exact this
    exact hht (h2.deriv.symm.trans hd)
  have hn2 : 2 ≤ n := by omega
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  rcases lt_or_ge 1 (n * p) with hnp | hnp
  · exact hφ.false_of_one_lt_mul hp0 ht hn2 hnp hh he
  · have hp2 : p = 1 / 2 := by nlinarith
    have hn3 : (n : ℝ) ≤ 2 := by nlinarith
    have hn4 : n = 2 := le_antisymm (by exact_mod_cast hn3) hn2
    subst hp2
    exact hφ.false_of_half ht hh hht (hn4 ▸ he)

/-- **Lemma 3.2** (b): if `p < 1/2`, the zeros have multiplicity at most `1/p`. -/
theorem IsExtremal.analyticOrderNatAt_le (hp : 0 < p) (hp2 : p < 1 / 2) (hφ : IsExtremal p φ)
    (z : ℂ) : (analyticOrderNatAt φ z : ℝ) ≤ 1 / p := by
  have hφd : Differentiable ℂ φ := hφ.1.1
  have h0 : φ 0 ≠ 0 := by rw [hφ.2.1]; exact one_ne_zero
  obtain ⟨h, hh, hht, he⟩ := exists_eq_pow_order_mul hφd h0 z
  set n := analyticOrderNatAt φ z with hn
  rw [le_div_iff₀ hp]
  by_contra hnp
  rw [not_le] at hnp
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < n := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    exact_mod_cast this.le
  have hz : φ z = 0 := by rw [he z, sub_self, zero_pow (by omega), zero_mul]
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, z = t :=
    ⟨z.re, Complex.ext rfl (by simp [hφ.im_eq_zero_of_apply_eq_zero hp hz])⟩
  have ht : t ≠ 0 := fun h ↦ h0 (by simpa [h] using hz)
  exact hφ.false_of_one_lt_mul hp ht hn2 hnp hh he

/-- `|f(x)|^p / |x - t|` is integrable near a zero `t` of the entire function `f`. -/
private lemma integrable_indicator_div (hp : 0 < p) (hf : Differentiable ℂ f) {t : ℝ}
    (ht : f t = 0) {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1) :
    Integrable ((Ioo (t - d) (t + d)).indicator fun x : ℝ ↦ ‖f x‖ ^ p / |x - t|) := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_le_mul_pow (f := f) (differentiable_dslope_of hf t)
    (t := t) (n := 1) fun z ↦ by rw [pow_one]; exact eq_sub_mul_dslope ht z
  have hdom := (integrable_indicator_abs_sub_rpow (s := p - 1) (by linarith) t hd0).const_mul
    (L ^ p)
  have hc : Continuous fun x : ℝ ↦ ‖f x‖ ^ p :=
    (hf.continuous.comp Complex.continuous_ofReal).norm.rpow_const fun _ ↦ Or.inr hp.le
  refine hdom.mono' (((hc.measurable.div (by fun_prop)).indicator
    measurableSet_Ioo).aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Ioo (t - d) (t + d)
  · rw [indicator_of_mem hx, indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
    have hx1 : |x - t| ≤ 1 := (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans hd
    rcases eq_or_ne x t with rfl | hxt
    · rw [sub_self, abs_zero, div_zero]
      positivity
    have hξ : 0 < |x - t| := abs_pos.mpr (sub_ne_zero.mpr hxt)
    have h1 := Real.rpow_le_rpow (norm_nonneg _) (hL x hx1) hp.le
    rw [pow_one, Real.mul_rpow hL0 hξ.le] at h1
    rw [Real.rpow_sub_one hξ.ne', mul_div_assoc']
    exact div_le_div_of_nonneg_right h1 hξ.le
  · simp [indicator_of_notMem hx]

/-- Bounds for `|x / (x - t)|`, away from `t` and near `t`. -/
private lemma abs_div_sub_le {t d x : ℝ} (hd0 : 0 < d) (hd : d ≤ 1) (hx : x ≠ t) :
    (d ≤ |x - t| → |x / (x - t)| ≤ 1 + |t| / d) ∧
      (|x - t| < d → |x / (x - t)| ≤ (1 + |t| / d) / |x - t|) := by
  have hξ : 0 < |x - t| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have htd : |t| ≤ |t| / d := le_div_self (abs_nonneg _) hd0 hd
  have h1 := abs_sub_abs_le_abs_sub x t
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [abs_div, div_le_iff₀ hξ]
    have h2 : |t| ≤ |t| / d * |x - t| := by
      conv_lhs => rw [← div_mul_cancel₀ |t| hd0.ne']
      exact mul_le_mul_of_nonneg_left h (by positivity)
    nlinarith
  · rw [abs_div]
    exact div_le_div_of_nonneg_right (by linarith) hξ.le

/-- **Lemma 3.3** (a). -/
theorem IsExtremal.integral_mul_div_sub_eq_zero (hp : 0 < p) (hφ : IsExtremal p φ) {t : ℝ}
    (ht : φ t = 0) :
    Integrable (fun x : ℝ ↦ ‖φ x‖ ^ p * (x / (x - t))) ∧
      ∫ x : ℝ, ‖φ x‖ ^ p * (x / (x - t)) = 0 := by
  have hφd : Differentiable ℂ φ := hφ.1.1
  have ht0 : t ≠ 0 := fun h ↦ by
    rw [h, Complex.ofReal_zero, hφ.2.1] at ht
    exact one_ne_zero ht
  set r₁ : ℝ[X] := X with hr₁
  set r₂ : ℝ[X] := X - C t with hr₂
  have hr : ∀ x : ℝ, r₁.eval x / r₂.eval x = x / (x - t) := by simp [hr₁, hr₂]
  have hc := continuous_norm_rpow hp hφ.1
  have hint : Integrable fun x : ℝ ↦ ‖φ x‖ ^ p * (x / (x - t)) := by
    have hdom := ((integrable_norm_rpow_of_mem_PW hp hφ.1).add
      (integrable_indicator_div hp hφd ht zero_le_one le_rfl)).const_mul (1 + |t|)
    refine hdom.mono' (hc.measurable.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [volume.ae_ne t] with x hx
    have hφp : 0 ≤ ‖φ x‖ ^ p := by positivity
    have h := abs_div_sub_le (d := 1) one_pos le_rfl hx
    rw [div_one] at h
    have hind : 0 ≤ (Ioo (t - 1) (t + 1)).indicator (fun x : ℝ ↦ ‖φ x‖ ^ p / |x - t|) x :=
      indicator_nonneg (fun _ _ ↦ by positivity) x
    rw [norm_mul, Real.norm_of_nonneg hφp, Real.norm_eq_abs, Pi.add_apply]
    rcases lt_or_ge |x - t| 1 with hx1 | hx1
    · have hm : x ∈ Ioo (t - 1) (t + 1) := by
        have := abs_lt.mp hx1
        constructor <;> linarith
      rw [indicator_of_mem hm]
      refine (mul_le_mul_of_nonneg_left (h.2 hx1) hφp).trans ?_
      rw [mul_div_assoc', mul_comm, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hφp) (by positivity)
    · refine (mul_le_mul_of_nonneg_left (h.1 hx1) hφp).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hind) (by positivity)
  refine ⟨hint, ?_⟩
  have hg : Differentiable ℂ fun z ↦ z * dslope φ t z :=
    differentiable_id.mul (differentiable_dslope_of hφd _)
  have h := hφ.integral_mul_rational_eq_zero hp (r₁ := r₁) (r₂ := r₂)
    (by rw [hr₁, hr₂, natDegree_X, natDegree_X_sub_C]) (by simp [hr₁]) (by simp [hr₂, ht0]) hg
    (fun z ↦ by
      simp only [hr₁, hr₂, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C,
        Complex.coe_algebraMap]
      rw [eq_sub_mul_dslope ht z]
      ring) (by simpa only [hr] using hint)
  simpa only [hr] using h

/-- **Lemma 3.3** (b). -/
theorem IsExtremal.integral_mul_sq_div_eq_zero (hp : 0 < p) (hφ : IsExtremal p φ) {t s : ℝ}
    (ht : φ t = 0) (hs : φ s = 0) (hts : t ≠ s) :
    Integrable (fun x : ℝ ↦ ‖φ x‖ ^ p * (x ^ 2 / ((x - t) * (x - s)))) ∧
      ∫ x : ℝ, ‖φ x‖ ^ p * (x ^ 2 / ((x - t) * (x - s))) = 0 := by
  have hφd : Differentiable ℂ φ := hφ.1.1
  have h00 : ∀ u : ℝ, φ u = 0 → u ≠ 0 := fun u hu h ↦ by
    rw [h, Complex.ofReal_zero, hφ.2.1] at hu
    exact one_ne_zero hu
  have ht0 := h00 t ht
  have hs0 := h00 s hs
  set r₁ : ℝ[X] := X ^ 2 with hr₁
  set r₂ : ℝ[X] := (X - C t) * (X - C s) with hr₂
  have hr : ∀ x : ℝ, r₁.eval x / r₂.eval x = x ^ 2 / ((x - t) * (x - s)) := by simp [hr₁, hr₂]
  have hc := continuous_norm_rpow hp hφ.1
  set d : ℝ := min 1 (|t - s| / 2)
  have hd0 : 0 < d := lt_min one_pos (half_pos (abs_pos.mpr (sub_ne_zero.mpr hts)))
  have hd1 : d ≤ 1 := min_le_left _ _
  have hds : d ≤ |t - s| / 2 := min_le_right _ _
  set A := 1 + |t| / d with hA
  set B := 1 + |s| / d with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hint : Integrable fun x : ℝ ↦ ‖φ x‖ ^ p * (x ^ 2 / ((x - t) * (x - s))) := by
    have hdom := (((integrable_norm_rpow_of_mem_PW hp hφ.1).add
      (integrable_indicator_div hp hφd ht hd0.le hd1)).add
      (integrable_indicator_div hp hφd hs hd0.le hd1)).const_mul (A * B)
    refine hdom.mono' (hc.measurable.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [volume.ae_ne t, volume.ae_ne s] with x hxt hxs
    have hφp : 0 ≤ ‖φ x‖ ^ p := by positivity
    have h1 := abs_div_sub_le hd0 hd1 hxt
    have h2 := abs_div_sub_le hd0 hd1 hxs
    rw [← hA] at h1
    rw [← hB] at h2
    set It := (Ioo (t - d) (t + d)).indicator (fun x : ℝ ↦ ‖φ x‖ ^ p / |x - t|) x with hIt
    set Is := (Ioo (s - d) (s + d)).indicator (fun x : ℝ ↦ ‖φ x‖ ^ p / |x - s|) x with hIs
    have hIt0 : 0 ≤ It := indicator_nonneg (fun _ _ ↦ by positivity) x
    have hIs0 : 0 ≤ Is := indicator_nonneg (fun _ _ ↦ by positivity) x
    have e : x ^ 2 / ((x - t) * (x - s)) = x / (x - t) * (x / (x - s)) := by
      rw [div_mul_div_comm, sq]
    rw [norm_mul, Real.norm_of_nonneg hφp, Real.norm_eq_abs, e, abs_mul]
    simp only [Pi.add_apply, ← hIt, ← hIs]
    have hmem : ∀ u : ℝ, |x - u| < d → x ∈ Ioo (u - d) (u + d) := fun u hu ↦ by
      have := abs_lt.mp hu
      constructor <;> linarith
    have hsep : |x - t| < d → d ≤ |x - s| := fun h ↦ by
      have h3 := abs_sub_le t x s
      rw [abs_sub_comm t x] at h3
      linarith
    have key : ∀ I : ℝ, 0 ≤ I → I ≤ ‖φ x‖ ^ p + It + Is →
        ‖φ x‖ ^ p * (|x / (x - t)| * |x / (x - s)|) ≤ A * B * I →
        ‖φ x‖ ^ p * (|x / (x - t)| * |x / (x - s)|) ≤ A * B * (‖φ x‖ ^ p + It + Is) :=
      fun I _ hI h ↦ h.trans (mul_le_mul_of_nonneg_left hI (mul_nonneg hA0 hB0))
    rcases lt_or_ge |x - t| d with hxt1 | hxt1
    · refine key It hIt0 (by linarith) ?_
      rw [hIt, indicator_of_mem (hmem t hxt1)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (h1.2 hxt1) (h2.1 (hsep hxt1))
        (abs_nonneg _) (by positivity)) hφp).trans_eq ?_
      ring
    rcases lt_or_ge |x - s| d with hxs1 | hxs1
    · refine key Is hIs0 (by linarith) ?_
      rw [hIs, indicator_of_mem (hmem s hxs1)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (h1.1 hxt1) (h2.2 hxs1)
        (abs_nonneg _) hA0) hφp).trans_eq ?_
      ring
    · refine key (‖φ x‖ ^ p) hφp (by linarith) ?_
      rw [mul_comm (A * B)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h1.1 hxt1) (h2.1 hxs1) (abs_nonneg _) hA0) hφp
  refine ⟨hint, ?_⟩
  have h1 : dslope φ t s = 0 := by
    have hne : (s : ℂ) ≠ t := by exact_mod_cast hts.symm
    rw [dslope_of_ne _ hne, slope_def_field, hs, ht, sub_zero, zero_div]
  have hg : Differentiable ℂ fun z ↦ z ^ 2 * dslope (dslope φ t) s z :=
    (differentiable_id.pow 2).mul (differentiable_dslope_of (differentiable_dslope_of hφd _) _)
  have h := hφ.integral_mul_rational_eq_zero hp (r₁ := r₁) (r₂ := r₂)
    (by rw [hr₁, hr₂, natDegree_X_pow, natDegree_mul (X_sub_C_ne_zero t) (X_sub_C_ne_zero s),
      natDegree_X_sub_C, natDegree_X_sub_C]) (by simp [hr₁]) (by simp [hr₂, ht0, hs0]) hg
    (fun z ↦ by
      simp only [hr₁, hr₂, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sub, map_X,
        map_C, eval_pow, eval_mul, eval_sub, eval_X, eval_C, Complex.coe_algebraMap]
      rw [eq_sub_mul_dslope ht z, eq_sub_mul_dslope h1 z]
      ring) (by simpa only [hr] using hint)
  simpa only [hr] using h

end PointEval
