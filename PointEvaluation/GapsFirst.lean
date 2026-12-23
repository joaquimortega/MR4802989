/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.GapsCommon
public import PointEvaluation.Prolate
public import PointEvaluation.Convex

/-!
# The first zero of the extremal function (Theorem 1.5 (a))

The bound `t_1 ≥ 2/π` for `2 < p ≤ 4`, and the zeros for `p = 2`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-- The integral of `1 / (|x| |x - a|³)` outside `[-a/2, 3a/2]`. -/
private lemma integral_compl_cube {a : ℝ} (ha0 : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ (|x| * |x - a| ^ 3)⁻¹) (Icc (a / 2 - a) (a / 2 + a))ᶜ ∧
      ∫ x in (Icc (a / 2 - a) (a / 2 + a))ᶜ, (|x| * |x - a| ^ 3)⁻¹ =
        (a ^ 3)⁻¹ * (2 * Real.log 3 - 8 / 9) := by
  obtain ⟨hcube, hcubev⟩ := integral_Ioi_one_div_cube
  set w : ℝ → ℝ := fun x ↦ (|x| * |x - a| ^ 3)⁻¹ with hw
  have hwm : Measurable w := by rw [hw]; fun_prop
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ by positivity
  have hsum : ∀ y ∈ Ioi (1 : ℝ), w (a / 2 + a * y) + w (a / 2 - a * y) =
      (a ^ 4)⁻¹ * ((2 * y ^ 2 + 1 / 2) / (y ^ 2 - 1 / 4) ^ 3) := by
    intro y (hy : 1 < y)
    have h1 : 0 < y - 1 / 2 := by linarith
    have h2 : 0 < y + 1 / 2 := by linarith
    have e1 : |a / 2 + a * y| = a * (y + 1 / 2) := by
      rw [abs_of_pos] <;> [ring; positivity]
    have e2 : |a / 2 + a * y - a| = a * (y - 1 / 2) := by
      rw [show a / 2 + a * y - a = a * (y - 1 / 2) by ring, abs_of_pos (mul_pos ha0 h1)]
    have e3 : |a / 2 - a * y| = a * (y - 1 / 2) := by
      rw [show a / 2 - a * y = -(a * (y - 1 / 2)) by ring, abs_neg,
        abs_of_pos (mul_pos ha0 h1)]
    have e4 : |a / 2 - a * y - a| = a * (y + 1 / 2) := by
      rw [show a / 2 - a * y - a = -(a * (y + 1 / 2)) by ring, abs_neg,
        abs_of_pos (mul_pos ha0 h2)]
    have e5 : y ^ 2 - 1 / 4 = (y - 1 / 2) * (y + 1 / 2) := by ring
    have e6 : 2 * y ^ 2 + 1 / 2 = (y - 1 / 2) ^ 2 + (y + 1 / 2) ^ 2 := by ring
    simp only [hw]
    rw [e1, e2, e3, e4, e5, e6]
    have := h1.ne'
    have := h2.ne'
    have := ha0.ne'
    generalize y - 1 / 2 = u at *
    generalize y + 1 / 2 = v at *
    field_simp
    ring
  have hsumi : IntegrableOn (fun y ↦ w (a / 2 + a * y) + w (a / 2 - a * y)) (Ioi 1) :=
    IntegrableOn.congr_fun (hcube.const_mul (a ^ 4)⁻¹) (fun y hy ↦ (hsum y hy).symm)
      measurableSet_Ioi
  have i1 : IntegrableOn (fun y ↦ w (a / 2 + a * y)) (Ioi 1) := by
    refine hsumi.mono' (hwm.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hw0 _)]
    exact le_add_of_nonneg_right (hw0 _)
  have i2 : IntegrableOn (fun y ↦ w (a / 2 - a * y)) (Ioi 1) := by
    refine hsumi.mono' (hwm.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hw0 _)]
    exact le_add_of_nonneg_left (hw0 _)
  obtain ⟨h3, h4⟩ := integral_compl_Icc ha0 i1 i2
  refine ⟨h3, h4.trans ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hsum, integral_const_mul, hcubev]
  have := ha0.ne'
  field_simp

/-- Hölder's inequality for `∫_0^1 (1 - u)^(p-1) w(u) du`, `2 < p ≤ 4`. -/
private lemma holder_w {p : ℝ} (hp : 2 < p) (hp4 : p ≤ 4) :
    (∫ u in (0 : ℝ)..(1 / 2), (1 - u) ^ (p - 1) * (2 * u ^ 2 / (1 + u))) +
        ∫ u in (1 / 2 : ℝ)..1, (1 - u) ^ (p - 1) * u ≤
      (4 * Real.log (3 / 2) - 3 / 2) ^ ((4 - p) / 2) *
        (16 * Real.log (3 / 2) - 6203 / 960) ^ (1 - (4 - p) / 2) := by
  obtain ⟨-, hB0, -, -, -⟩ := numbers_one_five_a
  set A₁ := 4 * Real.log (3 / 2) - 3 / 2 with hA₁
  set B₁ := 16 * Real.log (3 / 2) - 6203 / 960 with hB₁
  have hA₁0 : 0 < A₁ := by
    have h1 := Real.log_three_gt_d9
    have h2 := Real.log_two_lt_d9
    rw [hA₁, Real.log_div (by norm_num) (by norm_num)]
    linarith
  set θ := (4 - p) / 2 with hθ
  set w₀ : ℝ → ℝ := fun u ↦ (1 - u) ^ (p - 1) * (2 * u ^ 2 / (1 + u))
  set w₁ : ℝ → ℝ := fun u ↦ (1 - u) ^ (p - 1) * u
  change (∫ u in (0 : ℝ)..(1 / 2), w₀ u) + ∫ u in (1 / 2 : ℝ)..1, w₁ u ≤
    A₁ ^ θ * B₁ ^ (1 - θ)
  set w : ℝ → ℝ := fun u ↦ if u ≤ 1 / 2 then 2 * u ^ 2 / (1 + u) else u with hw
  have hsplit : ∀ m : ℝ → ℝ, Continuous m →
      IntervalIntegrable (fun u ↦ m u * w u) volume 0 1 ∧
      ∫ u in (0 : ℝ)..1, m u * w u =
        (∫ u in (0 : ℝ)..(1 / 2), m u * (2 * u ^ 2 / (1 + u))) +
          ∫ u in (1 / 2 : ℝ)..1, m u * u := by
    intro m hm
    have e1 : EqOn (fun u ↦ m u * (2 * u ^ 2 / (1 + u))) (fun u ↦ m u * w u)
        (uIoc 0 (1 / 2)) := by
      intro u hu
      rw [uIoc_of_le (by norm_num)] at hu
      simp only [hw, ite_eq_left hu.2]
    have e2 : EqOn (fun u ↦ m u * u) (fun u ↦ m u * w u) (uIoc (1 / 2) 1) := by
      intro u hu
      rw [uIoc_of_le (by norm_num)] at hu
      simp only [hw, ite_eq_right (not_le.2 hu.1)]
    have c1 : IntervalIntegrable (fun u ↦ m u * (2 * u ^ 2 / (1 + u))) volume 0 (1 / 2) := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.mul hm.continuousOn
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ ?_))
      rw [uIcc_of_le (by norm_num)] at hu
      have := hu.1
      positivity
    have c2 : IntervalIntegrable (fun u ↦ m u * u) volume (1 / 2) 1 :=
      (hm.mul continuous_id).intervalIntegrable _ _
    have d1 := c1.congr e1
    have d2 := c2.congr e2
    refine ⟨d1.trans d2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals d1 d2,
      intervalIntegral.integral_congr_uIoo (fun u hu ↦ (e1 (Ioo_subset_Ioc_self hu)).symm),
      intervalIntegral.integral_congr_uIoo (fun u hu ↦ (e2 (Ioo_subset_Ioc_self hu)).symm)]
  obtain ⟨w01, w02, w03, w04⟩ := integrals_w
  obtain ⟨j1, k1⟩ := hsplit (fun u ↦ 1 - u) (by fun_prop)
  obtain ⟨j3, k3⟩ := hsplit (fun u ↦ (1 - u) ^ 3) (by fun_prop)
  obtain ⟨jp, kp⟩ := hsplit (fun u ↦ (1 - u) ^ (p - 1))
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith))
  rw [w01, w02] at k1
  rw [w03, w04] at k3
  rw [show (∫ u in (0 : ℝ)..(1 / 2), w₀ u) + ∫ u in (1 / 2 : ℝ)..1, w₁ u =
    ∫ u in (0 : ℝ)..1, (1 - u) ^ (p - 1) * w u from kp.symm,
    intervalIntegral.integral_of_le zero_le_one]
  have hw0 : ∀ u ∈ Ioc (0 : ℝ) 1, 0 ≤ w u ∧ 0 ≤ 1 - u := by
    intro u hu
    have h0 := hu.1
    refine ⟨?_, sub_nonneg.2 hu.2⟩
    simp only [hw]
    split_ifs
    · positivity
    · exact h0.le
  have hae : ∀ {P : ℝ → Prop}, (∀ u ∈ Ioc (0 : ℝ) 1, P u) →
      ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1), P u := fun h ↦
    (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall h)
  refine integral_le_rpow_mul_rpow (F := fun u ↦ (1 - u) * w u)
    (G := fun u ↦ (1 - u) ^ 3 * w u) (by rw [hθ]; linarith) (by rw [hθ]; linarith) hA₁0 hB0
    (hae fun u hu ↦ mul_nonneg (Real.rpow_nonneg (hw0 u hu).2 _) (hw0 u hu).1)
    (hae fun u hu ↦ mul_nonneg (hw0 u hu).2 (hw0 u hu).1)
    (hae fun u hu ↦ mul_nonneg (pow_nonneg (hw0 u hu).2 _) (hw0 u hu).1)
    (hae fun u hu ↦ le_of_eq ?_) j1.1 j3.1 ?_ ?_
  · obtain ⟨hwu, h1u⟩ := hw0 u hu
    have hθ' : 1 - θ ≠ 0 := by
      rw [hθ]
      intro h'
      linarith
    rcases eq_or_lt_of_le h1u with h | h
    · rw [← h, Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_mul, zero_pow three_ne_zero,
        zero_mul (w u), Real.zero_rpow hθ', mul_zero]
    rcases eq_or_lt_of_le hwu with h' | h'
    · rw [← h', mul_zero, mul_zero, mul_zero, Real.zero_rpow hθ', mul_zero]
    have e1 : (1 - u) ^ (p - 1) = (1 - u) ^ θ * ((1 - u) ^ 3) ^ (1 - θ) := by
      rw [← Real.rpow_natCast_mul h.le, ← Real.rpow_add h]
      congr 1
      rw [hθ]
      push_cast
      ring
    have e2 : w u = w u ^ θ * w u ^ (1 - θ) := by
      rw [← Real.rpow_add h', add_sub_cancel, Real.rpow_one]
    rw [Real.mul_rpow h.le hwu, Real.mul_rpow (pow_nonneg h.le _) hwu, e1]
    conv_lhs => rw [e2]
    ring
  · rw [← intervalIntegral.integral_of_le zero_le_one, k1, hA₁]
    linarith
  · rw [← intervalIntegral.integral_of_le zero_le_one, k3, hB₁]
    linarith

/-- The upper bound of `∫_{ℝ∖J} Ψ` in the proof of Theorem 1.5 (a). -/
private lemma setIntegral_le_one_five (hp : 2 < p) (hp4 : p ≤ 4) (hφ : IsExtremal p φ) {a M : ℝ}
    (ha0 : 0 < a) {ψ : ℂ → ℂ} (hψv : ∀ x : ℝ, x ≠ a → ‖ψ x‖ = ‖φ x‖ / |x - a|)
    (hM0 : 0 < M) (hMb : ∀ x : ℝ, ‖ψ x‖ ≤ M)
    (hΨi : Integrable fun x : ℝ ↦ ‖φ x‖ ^ p * (|x| / |x - a|))
    (hΨo : ∫ x in (Icc 0 a)ᶜ, ‖φ x‖ ^ p * (|x| / |x - a|) =
      ∫ x in Icc 0 a, ‖φ x‖ ^ p * (|x| / |x - a|)) :
    ∫ x in (Icc (a / 2 - a) (a / 2 + a))ᶜ, ‖φ x‖ ^ p * (|x| / |x - a|) ≤
      M ^ p * (a ^ (p + 1) * ((4 * Real.log (3 / 2) - 3 / 2) ^ ((4 - p) / 2) *
        (16 * Real.log (3 / 2) - 6203 / 960) ^ (1 - (4 - p) / 2))) := by
  have hp0 : 0 < p := two_pos.trans hp
  set Ψ : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ p * (|x| / |x - a|) with hΨ
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x ↦ mul_nonneg (by positivity) (by positivity)
  set E : Set ℝ := (Icc (a / 2 - a) (a / 2 + a))ᶜ with hE
  set X := (4 * Real.log (3 / 2) - 3 / 2) ^ ((4 - p) / 2) *
    (16 * Real.log (3 / 2) - 6203 / 960) ^ (1 - (4 - p) / 2)
  have h1 : ∫ x in E, Ψ x ≤ (∫ x in (0 : ℝ)..a, Ψ x) - ∫ x in (0 : ℝ)..(a / 2), Ψ (-x) := by
    have h2 := integral_add_compl (measurableSet_Icc (a := a / 2 - a) (b := a / 2 + a)) hΨi
    have h3 := integral_add_compl (measurableSet_Icc (a := (0 : ℝ)) (b := a)) hΨi
    rw [← hE, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)] at h2
    rw [hΨo, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha0.le] at h3
    have hi : ∀ u v : ℝ, IntervalIntegrable Ψ volume u v := fun _ _ ↦ hΨi.intervalIntegrable
    have t1 := intervalIntegral.integral_add_adjacent_intervals (hi (a / 2 - a) 0)
      (hi 0 (a / 2 + a))
    have t2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a (a / 2 + a))
    have t3 : 0 ≤ ∫ x in a..(a / 2 + a), Ψ x :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ hΨ0 x
    have t4 : ∫ x in (0 : ℝ)..(a / 2), Ψ (-x) = ∫ x in (a / 2 - a)..0, Ψ x := by
      rw [intervalIntegral.integral_comp_neg, neg_zero, show a / 2 - a = -(a / 2) by ring]
    linarith
  set w₀ : ℝ → ℝ := fun u ↦ (1 - u) ^ (p - 1) * (2 * u ^ 2 / (1 + u)) with hw₀
  set w₁ : ℝ → ℝ := fun u ↦ (1 - u) ^ (p - 1) * u with hw₁
  have hnorm : ∀ u : ℝ, u ∈ Ico (0 : ℝ) 1 →
      ‖φ (a * u : ℝ)‖ ^ p = ‖ψ (a * u : ℝ)‖ ^ p * (a ^ p * (1 - u) ^ p) := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.2 hu.2
    have hne : a * u ≠ a := by
      intro h
      exact hu.2.ne (mul_left_cancel₀ ha0.ne' (h.trans (mul_one a).symm))
    have e : |a * u - a| = a * (1 - u) := by
      rw [show a * u - a = -(a * (1 - u)) by ring, abs_neg, abs_of_pos (mul_pos ha0 h1u)]
    rw [← Real.mul_rpow ha0.le h1u.le, ← Real.mul_rpow (norm_nonneg _) (mul_pos ha0 h1u).le,
      hψv _ hne, e, div_mul_cancel₀ _ (mul_pos ha0 h1u).ne']
  have hpw : ∀ u : ℝ, 0 ≤ u → u < 1 → Ψ (a * u) =
      ‖ψ (a * u : ℝ)‖ ^ p * (a ^ p * ((1 - u) ^ (p - 1) * u)) := by
    intro u hu0 hu1
    have h1u : 0 < 1 - u := sub_pos.2 hu1
    have e : |a * u| / |a * u - a| = u / (1 - u) := by
      rw [show a * u - a = -(a * (1 - u)) by ring, abs_neg, abs_of_pos (mul_pos ha0 h1u),
        abs_of_nonneg (mul_nonneg ha0.le hu0), mul_div_mul_left _ _ ha0.ne']
    simp only [hΨ]
    rw [e, hnorm u ⟨hu0, hu1⟩, Real.rpow_sub_one h1u.ne']
    ring
  have hneg : ∀ u : ℝ, 0 ≤ u → u < 1 → Ψ (-(a * u)) =
      ‖ψ (a * u : ℝ)‖ ^ p * (a ^ p * ((1 - u) ^ p * (u / (1 + u)))) := by
    intro u hu0 hu1
    have e : |-(a * u)| / |-(a * u) - a| = u / (1 + u) := by
      rw [show -(a * u) - a = -(a * (1 + u)) by ring, abs_neg, abs_neg,
        abs_of_pos (mul_pos ha0 (by positivity : (0 : ℝ) < 1 + u)),
        abs_of_nonneg (mul_nonneg ha0.le hu0), mul_div_mul_left _ _ ha0.ne']
    have e' : ‖φ (-(a * u) : ℝ)‖ = ‖φ (a * u : ℝ)‖ := by
      rw [Complex.ofReal_neg, hφ.even (by linarith)]
    simp only [hΨ]
    rw [e, e', hnorm u ⟨hu0, hu1⟩]
    ring
  have hψp : ∀ x : ℝ, ‖ψ x‖ ^ p ≤ M ^ p := fun x ↦
    Real.rpow_le_rpow (norm_nonneg _) (hMb x) hp0.le
  have hb0 : ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      Ψ (a * u) - Ψ (-(a * u)) ≤ M ^ p * a ^ p * w₀ u := by
    intro u hu
    have hu1 : u < 1 := hu.2.trans_lt (by norm_num)
    have h1u : 0 < 1 - u := sub_pos.2 hu1
    have h1u' : 0 < 1 + u := by linarith [hu.1]
    have e : Ψ (a * u) - Ψ (-(a * u)) = ‖ψ (a * u : ℝ)‖ ^ p * (a ^ p * w₀ u) := by
      rw [hpw u hu.1 hu1, hneg u hu.1 hu1, hw₀]
      simp only
      rw [show (1 - u) ^ p = (1 - u) ^ (p - 1) * (1 - u) by
        rw [← Real.rpow_add_one h1u.ne', sub_add_cancel]]
      field_simp
      ring
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_right (hψp _) (mul_nonneg (by positivity) ?_)
    exact mul_nonneg (Real.rpow_nonneg h1u.le _) (div_nonneg (by positivity) h1u'.le)
  have hb1 : ∀ u ∈ Ioo (1 / 2 : ℝ) 1, Ψ (a * u) ≤ M ^ p * a ^ p * w₁ u := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans (by norm_num) hu.1.le
    rw [hpw u hu0 hu.2, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hψp _) (mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg (sub_nonneg.2 hu.2.le) _) hu0))
  -- the change of variables `x = a u`
  have hΨa : Integrable fun u ↦ Ψ (a * u) := hΨi.comp_mul_left' ha0.ne'
  have hΨn : Integrable fun u ↦ Ψ (-(a * u)) := hΨi.comp_neg.comp_mul_left' ha0.ne'
  have s1 : ∫ x in (0 : ℝ)..a, Ψ x = a * ∫ u in (0 : ℝ)..1, Ψ (a * u) := by
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) Ψ a
    rw [smul_eq_mul, mul_zero, mul_one] at h
    exact h.symm
  have s2 : ∫ x in (0 : ℝ)..(a / 2), Ψ (-x) = a * ∫ u in (0 : ℝ)..(1 / 2), Ψ (-(a * u)) := by
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1 / 2)
      (fun x ↦ Ψ (-x)) a
    rw [smul_eq_mul, mul_zero, mul_one_div] at h
    exact h.symm
  have hw₀c : IntervalIntegrable w₀ volume 0 (1 / 2) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mul
      (Continuous.continuousOn ((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr (by linarith))) (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun u hu ↦ ?_))
    rw [uIcc_of_le (by norm_num)] at hu
    have := hu.1
    positivity
  have hw₁c : Continuous w₁ :=
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)).mul
      continuous_id
  have i0 : (∫ u in (0 : ℝ)..(1 / 2), Ψ (a * u)) - ∫ u in (0 : ℝ)..(1 / 2), Ψ (-(a * u)) ≤
      M ^ p * a ^ p * ∫ u in (0 : ℝ)..(1 / 2), w₀ u := by
    rw [← intervalIntegral.integral_sub hΨa.intervalIntegrable hΨn.intervalIntegrable,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num)
      (hΨa.intervalIntegrable.sub hΨn.intervalIntegrable) (hw₀c.const_mul _) hb0
  have i1 : ∫ u in (1 / 2 : ℝ)..1, Ψ (a * u) ≤ M ^ p * a ^ p * ∫ u in (1 / 2 : ℝ)..1, w₁ u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hΨa.intervalIntegrable
      ((hw₁c.intervalIntegrable _ _).const_mul _) hb1
  -- Hölder's inequality for `∫ (1 - u)^(p-1) w(u) du`
  have hHold : (∫ u in (0 : ℝ)..(1 / 2), w₀ u) + ∫ u in (1 / 2 : ℝ)..1, w₁ u ≤ X :=
    holder_w hp hp4
  have s3 := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1 / 2) (c := 1)
    (hΨa.intervalIntegrable) (hΨa.intervalIntegrable)
  rw [s1, s2, ← s3] at h1
  refine h1.trans ?_
  have h5 : (∫ u in (0 : ℝ)..(1 / 2), Ψ (a * u)) + (∫ u in (1 / 2 : ℝ)..1, Ψ (a * u)) -
      ∫ u in (0 : ℝ)..(1 / 2), Ψ (-(a * u)) ≤ M ^ p * a ^ p * X := by
    have := mul_le_mul_of_nonneg_left hHold (show 0 ≤ M ^ p * a ^ p by positivity)
    rw [mul_add] at this
    linarith
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left h5 ha0.le).trans_eq ?_
  rw [Real.rpow_add_one ha0.ne']
  ring

/-- The algebra of the constants in the proof of Theorem 1.5 (a). -/
private lemma rpow_le_mul_sqrt {p a : ℝ} (hp : 2 < p) (hp4 : p ≤ 4) (ha0 : 0 < a) :
    (a ^ (p + 1) * ((4 * Real.log (3 / 2) - 3 / 2) ^ ((4 - p) / 2) *
          (16 * Real.log (3 / 2) - 6203 / 960) ^ (1 - (4 - p) / 2))) ^ (2 / p) *
        ((3 * a ^ 2 / 4) ^ (-((4 - p) / (p - 2))) *
          ((a ^ 3)⁻¹ * (2 * Real.log 3 - 8 / 9))) ^ (1 - 2 / p) ≤
      a * √((2 * Real.log 3 - 8 / 9) * (16 * Real.log (3 / 2) - 6203 / 960)) := by
  have : 0 < p := two_pos.trans hp
  have hp2 : 0 < p - 2 := sub_pos.2 hp
  obtain ⟨hA0, hB0, hC0, hAB, -⟩ := numbers_one_five_a
  set c₀ : ℝ := (3 * a ^ 2 / 4) ^ (-((4 - p) / (p - 2))) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set C₃ := 2 * Real.log 3 - 8 / 9
  set A₁ := 4 * Real.log (3 / 2) - 3 / 2 with hA₁
  set B₁ := 16 * Real.log (3 / 2) - 6203 / 960
  have hA₁0 : 0 < A₁ := by
    have h1 := Real.log_three_gt_d9
    have h2 := Real.log_two_lt_d9
    rw [hA₁, Real.log_div (by norm_num) (by norm_num)]
    linarith
  set θ := (4 - p) / 2 with hθ
  set X := A₁ ^ θ * B₁ ^ (1 - θ) with hX
  have hX0 : 0 < X := by positivity
  have hAX : a ^ (p + 1) * X * (c₀ * ((a ^ 3)⁻¹ * C₃)) ^ ((p - 2) / 2) =
      a ^ (p / 2) * ((16 / 3 * Real.log (3 / 2) - 2) ^ θ * (C₃ * B₁) ^ (1 - θ)) := by
    have eA : 16 / 3 * Real.log (3 / 2) - 2 = 4 * A₁ / 3 := by rw [hA₁]; ring
    rw [eA]
    refine Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by
      have : 0 < 4 * A₁ / 3 := by positivity
      positivity)) ?_
    have e1 : Real.log c₀ = -((4 - p) / (p - 2)) *
        (Real.log 3 + 2 * Real.log a - Real.log 4) := by
      rw [hc₀, Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
    have e2 : Real.log (4 * A₁ / 3) = Real.log 4 + Real.log A₁ - Real.log 3 := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) hA₁0.ne']
    have n1 : a ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
    have n2 : c₀ * ((a ^ 3)⁻¹ * C₃) ≠ 0 :=
      (mul_pos hc₀0 (mul_pos (inv_pos.2 (pow_pos ha0 3)) hC0)).ne'
    have n3 : 0 < 4 * A₁ / 3 := by positivity
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (lt_of_le_of_ne (by positivity)
        n2.symm) _).ne', Real.log_mul n1 hX0.ne', Real.log_rpow ha0,
      Real.log_rpow (lt_of_le_of_ne (by positivity) n2.symm), Real.log_mul hc₀0.ne'
        (by positivity), Real.log_mul (by positivity) hC0.ne', Real.log_inv, Real.log_pow, e1,
      hX, Real.log_mul (by positivity) (by positivity), Real.log_rpow hA₁0, Real.log_rpow hB0,
      Real.log_mul (by positivity) (by positivity), Real.log_rpow ha0,
      Real.log_mul (by positivity) (by positivity), Real.log_rpow n3,
      Real.log_rpow (mul_pos hC0 hB0), Real.log_mul hC0.ne' hB0.ne', e2, hθ]
    have := hp2.ne'
    push_cast
    field_simp
    ring
  have hpow : (a ^ (p + 1) * X) ^ (2 / p) * (c₀ * ((a ^ 3)⁻¹ * C₃)) ^ (1 - 2 / p) =
      (a ^ (p + 1) * X * (c₀ * ((a ^ 3)⁻¹ * C₃)) ^ ((p - 2) / 2)) ^ (2 / p) := by
    have hK : 0 ≤ c₀ * ((a ^ 3)⁻¹ * C₃) :=
      (mul_pos hc₀0 (mul_pos (inv_pos.2 (pow_pos ha0 3)) hC0)).le
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hK _), ← Real.rpow_mul hK,
      show (p - 2) / 2 * (2 / p) = 1 - 2 / p by field_simp]
  set A := 16 / 3 * Real.log (3 / 2) - 2
  set S := √(C₃ * B₁) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 (mul_pos hC0 hB0)
  have hgeo : A ^ θ * (C₃ * B₁) ^ (1 - θ) ≤ S ^ (p / 2) := by
    have e : C₃ * B₁ = S ^ (2 : ℝ) := by
      rw [Real.rpow_two, hS, Real.sq_sqrt (mul_pos hC0 hB0).le]
    have h1 := Real.rpow_le_rpow hA0.le hAB (show 0 ≤ θ by rw [hθ]; linarith)
    refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (mul_pos hC0 hB0).le _)).trans_eq ?_
    rw [e, ← Real.rpow_mul hS0.le, ← Real.rpow_add hS0]
    congr 1
    rw [hθ]
    ring
  have hfin : (a ^ (p / 2) * (A ^ θ * (C₃ * B₁) ^ (1 - θ))) ^ (2 / p) ≤ a * S := by
    have h1 := Real.rpow_le_rpow (mul_nonneg (by positivity) (mul_nonneg
      (Real.rpow_nonneg hA0.le _) (Real.rpow_nonneg (mul_pos hC0 hB0).le _)))
      (mul_le_mul_of_nonneg_left hgeo (Real.rpow_nonneg ha0.le (p / 2)))
      (show 0 ≤ 2 / p by positivity)
    refine h1.trans_eq ?_
    rw [← Real.mul_rpow ha0.le hS0.le, ← Real.rpow_mul (mul_pos ha0 hS0).le,
      show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one]
  rw [hpow, hAX]
  exact hfin

/-- **Theorem 1.5 (a)** for `2 < p ≤ 4`. -/
theorem two_div_pi_le_of_two_lt (hp : 2 < p) (hp4 : p ≤ 4) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) : 2 / Real.pi ≤ t 0 := by
  have hp0 : 0 < p := two_pos.trans hp
  have hp2 : 0 < p - 2 := sub_pos.2 hp
  set a := t 0
  have ha0 : 0 < a := seq_pos ht 0
  have hφa : φ a = 0 := apply_seq ht 0
  by_contra! hlt
  -- the function `ψ = φ / (x - a)`
  set ψ := dslope φ (a : ℂ) with hψ
  have hψm : ψ ∈ PW p := AnalysisToolkit.dslope_mem_paleyWienerLp hφ.1 hφa
  have hψv : ∀ x : ℝ, x ≠ a → ‖ψ x‖ = ‖φ x‖ / |x - a| := by
    intro x hx
    have h : (x : ℂ) ≠ a := by exact_mod_cast hx
    rw [hψ, dslope_of_ne _ h, slope_def_field, hφa, sub_zero, norm_div, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  have hψ2 : ψ ∈ PW 2 := by
    refine mem_PW_two_of_le hψm.1 hψm.2.1 (C := 2) (R := 2 * a) fun x hx ↦ ?_
    have h1 : |x| / 2 ≤ |x - a| := by
      have := abs_sub_abs_le_abs_sub x a
      rw [abs_of_pos ha0] at this
      linarith
    have hxa : x ≠ a := by
      rintro rfl
      rw [abs_of_pos ha0] at hx
      linarith
    have hq : 0 < |x - a| := abs_pos.2 (sub_ne_zero.2 hxa)
    rw [hψv x hxa, div_mul_eq_mul_div, div_le_iff₀ hq]
    have := mul_le_mul_of_nonneg_right (hφ.norm_ofReal_le_one hp0 x) (abs_nonneg x)
    linarith
  obtain ⟨M, hM0, hMb, hM2⟩ : ∃ M : ℝ, 0 < M ∧ (∀ x : ℝ, ‖ψ x‖ ≤ M) ∧
      M ^ 2 ≤ ∫ x : ℝ, ‖ψ x‖ ^ 2 := by
    refine exists_bound hψ2 (x₀ := 0) ?_
    have h := hψv 0 ha0.ne
    rw [Complex.ofReal_zero, hφ.2.1, norm_one, zero_sub, abs_neg, abs_of_pos ha0] at h
    rw [Complex.ofReal_zero]
    exact norm_pos_iff.1 (h ▸ one_div_pos.2 ha0)
  -- the orthogonality relation
  set Ψ : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ p * (|x| / |x - a|) with hΨ
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x ↦ mul_nonneg (by positivity) (by positivity)
  obtain ⟨hgi, hg0⟩ := hφ.integral_mul_div_sub_eq_zero hp0 hφa
  set g : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ p * (x / (x - a)) with hg
  have habs : ∀ x, Ψ x = |g x| := fun x ↦ by
    simp only [hΨ, hg, abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (φ x)) p)]
  have hΨi : Integrable Ψ := by
    rw [funext habs]
    exact hgi.abs
  have hΨo : ∫ x in (Icc 0 a)ᶜ, Ψ x = ∫ x in Icc 0 a, Ψ x := by
    have hin : ∀ x ∈ Icc 0 a, g x = -Ψ x := by
      intro x hx
      have : g x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (div_nonpos_of_nonneg_of_nonpos hx.1 (sub_nonpos.2 hx.2))
      rw [habs, abs_of_nonpos this, neg_neg]
    have hout : ∀ x ∈ (Icc 0 a)ᶜ, g x = Ψ x := by
      intro x hx
      have h : 0 ≤ x / (x - a) := by
        rcases not_and_or.1 hx with h | h
        · exact div_nonneg_of_nonpos (by linarith [not_le.1 h]) (by linarith [not_le.1 h])
        · exact div_nonneg (by linarith [not_le.1 h]) (by linarith [not_le.1 h])
      have : 0 ≤ g x := mul_nonneg (by positivity) h
      rw [habs, abs_of_nonneg this]
    have h := integral_add_compl (measurableSet_Icc (a := (0 : ℝ)) (b := a)) hgi
    rw [hg0, setIntegral_congr_fun measurableSet_Icc hin,
      setIntegral_congr_fun measurableSet_Icc.compl hout, integral_neg] at h
    linarith
  -- the lower bound, by Hölder's inequality
  set E : Set ℝ := (Icc (a / 2 - a) (a / 2 + a))ᶜ with hE
  set c₀ : ℝ := (3 * a ^ 2 / 4) ^ (-((4 - p) / (p - 2)))
  set H : ℝ → ℝ := fun x ↦ c₀ * (|x| * |x - a| ^ 3)⁻¹ with hH
  have hc₀0 : 0 < c₀ := by positivity
  have h4p : 0 ≤ (4 - p) / (p - 2) := div_nonneg (sub_nonneg.2 hp4) hp2.le
  set C₃ := 2 * Real.log 3 - 8 / 9 with hC₃
  obtain ⟨-, hB0, hC0, hAB, hsq⟩ := numbers_one_five_a
  rw [← hC₃] at hC0 hAB hsq
  obtain ⟨hHi, hHv⟩ : IntegrableOn (fun x : ℝ ↦ (|x| * |x - a| ^ 3)⁻¹) E ∧
      ∫ x in E, (|x| * |x - a| ^ 3)⁻¹ = (a ^ 3)⁻¹ * C₃ := integral_compl_cube ha0
  -- the upper bound of `∫_{E} Ψ`
  set A₁ := 4 * Real.log (3 / 2) - 3 / 2 with hA₁
  set B₁ := 16 * Real.log (3 / 2) - 6203 / 960 with hB₁
  have hA₁0 : 0 < A₁ := by rw [hA₁]; linarith
  set θ := (4 - p) / 2
  set X := A₁ ^ θ * B₁ ^ (1 - θ)
  have : 0 < X := by positivity
  have hup : ∫ x in E, Ψ x ≤ M ^ p * (a ^ (p + 1) * X) :=
    setIntegral_le_one_five hp hp4 hφ ha0 hψv hM0 hMb hΨi hΨo
  -- the conclusion
  have hmain := one_sub_le_rpow (ψ := ψ) (p := p) (Λ := 0.8813) (M := M) (E := E) (Ψ := Ψ)
    (H := H) (T := a ^ (p + 1) * X) (K := c₀ * ((a ^ 3)⁻¹ * C₃)) hp hM0 (by positivity)
    (mul_pos hc₀0 (mul_pos (inv_pos.2 (pow_pos ha0 3)) hC0)) hΨ0
    (fun x ↦ mul_nonneg hc₀0.le (by positivity)) hΨi.integrableOn (hHi.const_mul c₀) ?_ ?_ hup
    (by rw [hH, integral_const_mul, hHv])
  · have h := hmain.trans (rpow_le_mul_sqrt hp hp4 ha0)
    rw [← hC₃, ← hB₁] at h
    have h1 : a * √(C₃ * B₁) ≤ 2 / Real.pi * 0.186 :=
      mul_le_mul hlt.le hsq (Real.sqrt_nonneg _) (by positivity)
    have h2 : 2 / Real.pi * 0.186 < 0.1187 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_d6]
    linarith
  · have hint : Integrable fun x : ℝ ↦ ‖ψ x‖ ^ 2 := by
      have h := integrable_norm_rpow_of_mem_PW two_pos hψ2
      simpa only [Real.rpow_two] using h
    have h := integral_add_compl (measurableSet_Icc (a := a / 2 - a) (b := a / 2 + a)) hint
    rw [← hE] at h
    have hconc := concentration_two_div_pi hψ2 hlt.le (a / 2)
    have := mul_le_mul_of_nonneg_left hM2 (show (0 : ℝ) ≤ 1 - 0.8813 by norm_num)
    linarith
  · have hne : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc.compl]
    filter_upwards [hne] with x hx0 hxE
    have hxa : x ≠ a := by
      rintro rfl
      exact hxE ⟨by linarith, by linarith⟩
    have hx' : 0 < |x| := abs_pos.2 hx0
    have hxa' : 0 < |x - a| := abs_pos.2 (sub_ne_zero.2 hxa)
    have hqle : 3 * a ^ 2 / 4 ≤ |x| * |x - a| := by
      have h1 : a ≤ |x - a / 2| := by
        rcases not_and_or.1 hxE with h | h
        · exact (by linarith [not_le.1 h] : a ≤ -(x - a / 2)).trans (neg_le_abs _)
        · exact (by linarith [not_le.1 h] : a ≤ x - a / 2).trans (le_abs_self _)
      have h2 : a ^ 2 ≤ (x - a / 2) ^ 2 := by
        rw [← sq_abs (x - a / 2)]
        exact pow_le_pow_left₀ ha0.le h1 2
      have h3 : x * (x - a) = (x - a / 2) ^ 2 - a ^ 2 / 4 := by ring
      rw [← abs_mul, h3]
      exact (by linarith : 3 * a ^ 2 / 4 ≤ (x - a / 2) ^ 2 - a ^ 2 / 4).trans (le_abs_self _)
    set v := |x - a| ^ (p - 1) * |x| with hv
    have hv0 : 0 < v := by positivity
    have hΨv : Ψ x = ‖ψ x‖ ^ p * v := by
      have e : ‖φ x‖ = ‖ψ x‖ * |x - a| := by rw [hψv x hxa, div_mul_cancel₀ _ hxa'.ne']
      simp only [hΨ, hv]
      rw [e, Real.mul_rpow (norm_nonneg _) hxa'.le, Real.rpow_sub_one hxa'.ne']
      ring
    have h1 : ‖ψ x‖ ^ 2 = Ψ x ^ (2 / p) * (v ^ (-(2 / (p - 2)))) ^ (1 - 2 / p) := by
      rw [hΨv, Real.mul_rpow (by positivity) hv0.le, ← Real.rpow_mul (norm_nonneg _),
        mul_div_cancel₀ _ hp0.ne', Real.rpow_two, mul_assoc, ← Real.rpow_mul hv0.le,
        ← Real.rpow_add hv0,
        show 2 / p + -(2 / (p - 2)) * (1 - 2 / p) = 0 by
          have := hp2.ne'
          field_simp; ring,
        Real.rpow_zero, mul_one]
    have h2 : v ^ (-(2 / (p - 2))) ≤ H x := by
      have e1 : v ^ (-(2 / (p - 2))) =
          (|x| * |x - a|) ^ (-((4 - p) / (p - 2))) * (|x| * |x - a| ^ 3)⁻¹ := by
        have := hp2.ne'
        have e2 : (|x| * |x - a| ^ 3)⁻¹ = |x| ^ (-1 : ℝ) * |x - a| ^ (-3 : ℝ) := by
          rw [mul_inv, Real.rpow_neg_one, Real.rpow_neg hxa'.le]
          norm_cast
        rw [e2, hv, Real.mul_rpow (by positivity) hx'.le, ← Real.rpow_mul hxa'.le,
          Real.mul_rpow hx'.le hxa'.le, mul_mul_mul_comm, ← Real.rpow_add hx',
          ← Real.rpow_add hxa', mul_comm]
        congr 2
        · field_simp
          ring
        · field_simp
          ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) hqle
        (neg_nonpos.2 h4p)) (by positivity)
    rw [h1]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2
      (sub_nonneg.2 ((div_le_one hp0).2 hp.le))) (Real.rpow_nonneg (hΨ0 _) _)

/-- For `p = 2` the positive zeros of the extremal function are positive integers. -/
theorem exists_nat_of_apply_eq_zero (hφ : IsExtremal 2 φ) {x : ℝ} (hx0 : 0 < x)
    (hx : φ x = 0) : ∃ m : ℕ, 0 < m ∧ x = m := by
  have h := (isExtremal_two_iff.1 hφ).2 x
  rw [hx] at h
  have h' : Real.sinc (Real.pi * x) = 0 := by exact_mod_cast h.symm
  have hπ := Real.pi_pos
  rw [Real.sinc_of_ne_zero (mul_pos hπ hx0).ne', div_eq_zero_iff,
    or_iff_left (mul_pos hπ hx0).ne', Real.sin_eq_zero_iff] at h'
  obtain ⟨k, hk⟩ := h'
  have hkx : (k : ℝ) = x := mul_right_cancel₀ hπ.ne' (hk.trans (mul_comm _ _))
  have hk0 : 0 < k := by exact_mod_cast hkx ▸ hx0
  refine ⟨k.toNat, by omega, ?_⟩
  rw [← hkx]
  exact_mod_cast (Int.toNat_of_nonneg hk0.le).symm

end PointEval
