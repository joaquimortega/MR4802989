/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Calculus lemmas for Section 5

Hölder's inequality in the form used there, the integrals over the complement of an interval, the
elementary integrals of Theorem 5.1, Lemma 5.2 and Theorem 1.5, and the product formula for the
cosine; also a few elementary facts used more than once in that section.
-/

public section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PointEval

/-- Hölder's inequality: if `h ≤ F^θ G^(1-θ)`, then `∫ h ≤ (∫ F)^θ (∫ G)^(1-θ)`. -/
theorem integral_le_rpow_mul_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h F G : α → ℝ} {θ A B : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hA : 0 < A) (hB : 0 < B)
    (hh : ∀ᵐ x ∂μ, 0 ≤ h x) (hF : ∀ᵐ x ∂μ, 0 ≤ F x) (hG : ∀ᵐ x ∂μ, 0 ≤ G x)
    (hle : ∀ᵐ x ∂μ, h x ≤ F x ^ θ * G x ^ (1 - θ)) (hFi : Integrable F μ)
    (hGi : Integrable G μ) (hFA : ∫ x, F x ∂μ ≤ A) (hGB : ∫ x, G x ∂μ ≤ B) :
    ∫ x, h x ∂μ ≤ A ^ θ * B ^ (1 - θ) := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
  set K := A ^ θ * B ^ (1 - θ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hi : Integrable (fun x ↦ K * (θ * (F x / A) + (1 - θ) * (G x / B))) μ :=
    (((hFi.div_const A).const_mul θ).add ((hGi.div_const B).const_mul (1 - θ))).const_mul K
  refine (integral_mono_of_nonneg hh hi ?_).trans ?_
  · filter_upwards [hF, hG, hle] with x hFx hGx hx
    refine hx.trans ?_
    have e : F x ^ θ * G x ^ (1 - θ) = K * ((F x / A) ^ θ * (G x / B) ^ (1 - θ)) := by
      rw [hK, div_rpow hFx hA.le, div_rpow hGx hB.le]
      have h1 : A ^ θ ≠ 0 := (rpow_pos_of_pos hA _).ne'
      have h2 : B ^ (1 - θ) ≠ 0 := (rpow_pos_of_pos hB _).ne'
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (geom_mean_le_arith_mean2_weighted hθ0 h1θ
      (div_nonneg hFx hA.le) (div_nonneg hGx hB.le) (by ring)) hK0
  · rw [integral_const_mul, integral_add ((hFi.div_const A).const_mul θ)
      ((hGi.div_const B).const_mul (1 - θ)), integral_const_mul, integral_const_mul,
      integral_div, integral_div]
    have h1 : (∫ x, F x ∂μ) / A ≤ 1 := (div_le_one hA).2 hFA
    have h2 : (∫ x, G x ∂μ) / B ≤ 1 := (div_le_one hB).2 hGB
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hθ0)
      (mul_le_mul_of_nonneg_left h2 h1θ)) hK0).trans (le_of_eq ?_)
    ring

/-- The integral over the complement of an interval, in the variable `x = c ± d y`, `y > 1`. -/
theorem integral_compl_Icc {g : ℝ → ℝ} {c d : ℝ} (hd : 0 < d)
    (h1 : IntegrableOn (fun y ↦ g (c + d * y)) (Ioi 1))
    (h2 : IntegrableOn (fun y ↦ g (c - d * y)) (Ioi 1)) :
    IntegrableOn g (Icc (c - d) (c + d))ᶜ ∧
      ∫ x in (Icc (c - d) (c + d))ᶜ, g x =
        d * ∫ y in Ioi (1 : ℝ), (g (c + d * y) + g (c - d * y)) := by
  have d1 : ∀ y ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun y ↦ c + d * y) d (Ioi 1) y := fun y _ ↦ by
    simpa using (((hasDerivAt_id y).const_mul d).const_add c).hasDerivWithinAt
  have d2 : ∀ y ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun y ↦ c - d * y) (-d) (Ioi 1) y := fun y _ ↦ by
    simpa using (((hasDerivAt_id y).const_mul d).const_sub c).hasDerivWithinAt
  have i1 : InjOn (fun y ↦ c + d * y) (Ioi 1) := fun x _ y _ h ↦
    mul_left_cancel₀ hd.ne' (add_left_cancel h)
  have i2 : InjOn (fun y ↦ c - d * y) (Ioi 1) := fun x _ y _ h ↦
    mul_left_cancel₀ hd.ne' (sub_right_injective h)
  have m1 : (fun y ↦ c + d * y) '' Ioi 1 = Ioi (c + d) := by
    rw [← image_image (c + ·) (d * ·), image_mul_left_Ioi hd, image_const_add_Ioi, mul_one]
  have m2 : (fun y ↦ c - d * y) '' Ioi 1 = Iio (c - d) := by
    rw [← image_image (c - ·) (d * ·), image_mul_left_Ioi hd, image_const_sub_Ioi, mul_one]
  have j1 : IntegrableOn g (Ioi (c + d)) := by
    rw [← m1,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi d1 i1]
    simp only [abs_of_pos hd, smul_eq_mul]
    exact h1.const_mul d
  have j2 : IntegrableOn g (Iio (c - d)) := by
    rw [← m2,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi d2 i2]
    simp only [abs_neg, abs_of_pos hd, smul_eq_mul]
    exact h2.const_mul d
  have e : (Icc (c - d) (c + d))ᶜ = Iio (c - d) ∪ Ioi (c + d) := by
    ext x
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
  have hdis : Disjoint (Iio (c - d)) (Ioi (c + d)) :=
    Set.disjoint_left.2 fun x (hx : x < c - d) (hx' : c + d < x) ↦ by linarith
  refine ⟨e ▸ j2.union j1, ?_⟩
  rw [e, setIntegral_union hdis measurableSet_Ioi j2 j1, ← m1, ← m2,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d1 i1,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d2 i2, integral_add h1 h2]
  simp only [abs_neg, abs_of_pos hd, smul_eq_mul, integral_const_mul]
  ring

/-- `1 / (y - c)` tends to zero at infinity. -/
private lemma tendsto_inv_sub_atTop (c : ℝ) : Tendsto (fun y : ℝ ↦ (y - c)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-c) tendsto_id)

/-- The logarithm in the primitives of the two rational integrals tends to zero at infinity. -/
private lemma tendsto_log_div_atTop :
    Tendsto (fun y : ℝ ↦ log ((y - 1 / 2) / (y + 1 / 2))) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ ↦ 1 - (y - -(1 / 2))⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_sub_atTop _)
  rw [sub_zero] at h
  have h' : Tendsto (fun y : ℝ ↦ (y - 1 / 2) / (y + 1 / 2)) atTop (𝓝 1) := by
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have : y + 1 / 2 ≠ 0 := by positivity
    rw [sub_neg_eq_add]
    field_simp
    ring
  simpa using h'.log one_ne_zero

/-- `∫_1^∞ (a + b y²)/(y² - 1/4)² dy`. -/
theorem integral_Ioi_one_div_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntegrableOn (fun y : ℝ ↦ (a + b * y ^ 2) / (y ^ 2 - 1 / 4) ^ 2) (Ioi 1) ∧
      ∫ y in Ioi (1 : ℝ), (a + b * y ^ 2) / (y ^ 2 - 1 / 4) ^ 2 =
        a * (8 / 3 - 2 * log 3) + b * (2 / 3 + log 3 / 2) := by
  set F : ℝ → ℝ := fun y ↦ a * (-(y - 1 / 2)⁻¹ - (y - -(1 / 2))⁻¹ -
      2 * log ((y - 1 / 2) / (y + 1 / 2))) +
    b * ((-(y - 1 / 2)⁻¹ - (y - -(1 / 2))⁻¹ + 2 * log ((y - 1 / 2) / (y + 1 / 2))) / 4) with hF
  have hd : ∀ y ∈ Ici (1 : ℝ),
      HasDerivAt F ((a + b * y ^ 2) / (y ^ 2 - 1 / 4) ^ 2) y := by
    intro y (hy : 1 ≤ y)
    have h1 : y - 1 / 2 ≠ 0 := by intro h; linarith
    have h2 : y - -(1 / 2) ≠ 0 := by intro h; linarith
    have h3 : y + 1 / 2 ≠ 0 := by intro h; linarith
    have h4 : y ^ 2 - 1 / 4 ≠ 0 := by
      have : (1 : ℝ) ≤ y ^ 2 := one_le_pow₀ hy
      intro h; linarith
    have e1 : HasDerivAt (fun y : ℝ ↦ (y - 1 / 2)⁻¹) (-1 / (y - 1 / 2) ^ 2) y :=
      ((hasDerivAt_id y).sub_const (1 / 2)).inv h1
    have e2 : HasDerivAt (fun y : ℝ ↦ (y - -(1 / 2))⁻¹) (-1 / (y - -(1 / 2)) ^ 2) y :=
      ((hasDerivAt_id y).sub_const (-(1 / 2))).inv h2
    have e3 := (((hasDerivAt_id y).sub_const (1 / 2)).div
      ((hasDerivAt_id y).add_const (1 / 2)) h3).log (div_ne_zero h1 h3)
    have := (((e1.neg.sub e2).sub (e3.const_mul 2)).const_mul a).add
      ((((e1.neg.sub e2).add (e3.const_mul 2)).div_const 4).const_mul b)
    refine this.congr_deriv ?_
    simp only [id, Pi.div_apply]
    have h5 : y * 2 - 1 ≠ 0 := by intro h; linarith
    have h6 : y * 2 + 1 ≠ 0 := by intro h; linarith
    have h7 : y ^ 2 * 4 - 1 ≠ 0 := by intro h; exact h4 (by linarith)
    rw [sub_neg_eq_add]
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 (a * (-0 - 0 - 2 * 0) + b * ((-0 - 0 + 2 * 0) / 4))) :=
    ((((tendsto_inv_sub_atTop _).neg.sub (tendsto_inv_sub_atTop _)).sub
      (tendsto_log_div_atTop.const_mul 2)).const_mul a).add
      (((((tendsto_inv_sub_atTop _).neg.sub (tendsto_inv_sub_atTop _)).add
        (tendsto_log_div_atTop.const_mul 2)).div_const 4).const_mul b)
  have hpos : ∀ y ∈ Ioi (1 : ℝ), 0 ≤ (a + b * y ^ 2) / (y ^ 2 - 1 / 4) ^ 2 := fun y _ ↦
    div_nonneg (add_nonneg ha (mul_nonneg hb (sq_nonneg _))) (sq_nonneg _)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim]
  have e : log ((1 - 1 / 2) / (1 + 1 / 2) : ℝ) = -log 3 := by
    rw [← log_inv]; norm_num
  simp only [hF, e]
  norm_num
  ring

/-- `∫_1^∞ (2y² + 1/2)/(y² - 1/4)³ dy = 2 log 3 - 8/9`. -/
theorem integral_Ioi_one_div_cube :
    IntegrableOn (fun y : ℝ ↦ (2 * y ^ 2 + 1 / 2) / (y ^ 2 - 1 / 4) ^ 3) (Ioi 1) ∧
      ∫ y in Ioi (1 : ℝ), (2 * y ^ 2 + 1 / 2) / (y ^ 2 - 1 / 4) ^ 3 = 2 * log 3 - 8 / 9 := by
  set F : ℝ → ℝ := fun y ↦ -((y - 1 / 2)⁻¹ ^ 2) / 2 + (y - -(1 / 2))⁻¹ ^ 2 / 2 +
    (y - 1 / 2)⁻¹ + (y - -(1 / 2))⁻¹ + 2 * log ((y - 1 / 2) / (y + 1 / 2)) with hF
  have hd : ∀ y ∈ Ici (1 : ℝ),
      HasDerivAt F ((2 * y ^ 2 + 1 / 2) / (y ^ 2 - 1 / 4) ^ 3) y := by
    intro y (hy : 1 ≤ y)
    have h1 : y - 1 / 2 ≠ 0 := by intro h; linarith
    have h2 : y - -(1 / 2) ≠ 0 := by intro h; linarith
    have h3 : y + 1 / 2 ≠ 0 := by intro h; linarith
    have e1 : HasDerivAt (fun y : ℝ ↦ (y - 1 / 2)⁻¹) (-1 / (y - 1 / 2) ^ 2) y :=
      ((hasDerivAt_id y).sub_const (1 / 2)).inv h1
    have e2 : HasDerivAt (fun y : ℝ ↦ (y - -(1 / 2))⁻¹) (-1 / (y - -(1 / 2)) ^ 2) y :=
      ((hasDerivAt_id y).sub_const (-(1 / 2))).inv h2
    have e3 := (((hasDerivAt_id y).sub_const (1 / 2)).div
      ((hasDerivAt_id y).add_const (1 / 2)) h3).log (div_ne_zero h1 h3)
    have := ((((e1.pow 2).neg.div_const 2).add ((e2.pow 2).div_const 2)).add e1).add e2 |>.add
      (e3.const_mul 2)
    refine this.congr_deriv ?_
    simp only [id, Pi.div_apply]
    have e4 : y ^ 2 - 1 / 4 = (y - 1 / 2) * (y - 1 / 2 + 1) := by ring
    have e5 : y + 1 / 2 = y - 1 / 2 + 1 := by ring
    have e6 : y - -(1 / 2) = y - 1 / 2 + 1 := by ring
    have e7 : 2 * y ^ 2 + 1 / 2 = 2 * (y - 1 / 2) ^ 2 + 2 * (y - 1 / 2) + 1 := by ring
    rw [e4, e5, e6, e7]
    have h5 : y - 1 / 2 + 1 ≠ 0 := e6 ▸ h2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    generalize y - 1 / 2 = w at h1 h5 ⊢
    have : 1 + w ≠ 0 := add_comm w 1 ▸ h5
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 (-(0 ^ 2) / 2 + 0 ^ 2 / 2 + 0 + 0 + 2 * 0)) :=
    (((((tendsto_inv_sub_atTop _).pow 2).neg.div_const 2).add
      (((tendsto_inv_sub_atTop _).pow 2).div_const 2)).add (tendsto_inv_sub_atTop _)).add
      (tendsto_inv_sub_atTop _) |>.add (tendsto_log_div_atTop.const_mul 2)
  have hpos : ∀ y ∈ Ioi (1 : ℝ), 0 ≤ (2 * y ^ 2 + 1 / 2) / (y ^ 2 - 1 / 4) ^ 3 := by
    intro y (hy : 1 < y)
    have : (1 : ℝ) ≤ y ^ 2 := one_le_pow₀ hy.le
    exact div_nonneg (by positivity) (pow_nonneg (by linarith) _)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim]
  have e : log ((1 - 1 / 2) / (1 + 1 / 2) : ℝ) = -log 3 := by
    rw [← log_inv]; norm_num
  simp only [hF, e]
  norm_num
  ring

/-- The inequality (5.7): `1/4 - s² ≤ (1 - β s)/(√(4 - β²) + 2)`. -/
theorem quarter_sub_sq_le {β : ℝ} (hβ : β ^ 2 ≤ 4) (s : ℝ) :
    1 / 4 - s ^ 2 ≤ 1 / (√(4 - β ^ 2) + 2) * (1 - β * s) := by
  set r := √(4 - β ^ 2)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hr2 : r ^ 2 = 4 - β ^ 2 := sq_sqrt (by linarith)
  have h2 : 0 < r + 2 := by linarith
  rw [one_div_mul_eq_div, le_div_iff₀ h2]
  have key : 0 ≤ 4 * (r + 2) * (1 - β * s - (1 / 4 - s ^ 2) * (r + 2)) := by
    have : 4 * (r + 2) * (1 - β * s - (1 / 4 - s ^ 2) * (r + 2)) =
        (2 * (r + 2) * s - β) ^ 2 := by linear_combination (-1 : ℝ) * hr2
    rw [this]
    exact sq_nonneg _
  have := nonneg_of_mul_nonneg_right key (by positivity)
  linarith

/-- `min 1 a + min 1 b ≥ min 1 (2 √(a b))`, in the form used in Lemma 5.2. -/
theorem add_sub_le_mul_two_sub_min {a b c d W R : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (haW : a ≤ W) (hbW : b ≤ W) (h : R ^ 2 * (a * b) ≤ c * d) :
    a + b - c - d ≤ W * (2 - min 1 (2 * R)) := by
  set x := c / a with hx
  set y := d / b with hy
  have hx0 : 0 ≤ x := div_nonneg hc ha.le
  have hy0 : 0 ≤ y := div_nonneg hd hb.le
  have hxy : R ^ 2 ≤ x * y := by
    rw [hx, hy, div_mul_div_comm, le_div_iff₀ (mul_pos ha hb)]
    exact h
  have hmin : min 1 (2 * R) ≤ min 1 x + min 1 y := by
    rcases le_total 1 x with h1 | h1
    · rw [min_eq_left h1]
      linarith [min_le_left 1 (2 * R), le_min zero_le_one hy0]
    rcases le_total 1 y with h2 | h2
    · rw [min_eq_left h2]
      linarith [min_le_left 1 (2 * R), le_min zero_le_one hx0]
    rw [min_eq_right h1, min_eq_right h2]
    refine (min_le_right _ _).trans ?_
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 2 * R)]
  have e1 : a - c ≤ a * (1 - min 1 x) := by
    have : a * min 1 x ≤ c := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le).trans_eq ?_
      rw [hx]; field_simp
    linarith
  have e2 : b - d ≤ b * (1 - min 1 y) := by
    have : b * min 1 y ≤ d := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le).trans_eq ?_
      rw [hy]; field_simp
    linarith
  have e3 : a * (1 - min 1 x) ≤ W * (1 - min 1 x) :=
    mul_le_mul_of_nonneg_right haW (sub_nonneg.2 (min_le_left _ _))
  have e4 : b * (1 - min 1 y) ≤ W * (1 - min 1 y) :=
    mul_le_mul_of_nonneg_right hbW (sub_nonneg.2 (min_le_left _ _))
  have e5 : W * (2 - min 1 x - min 1 y) ≤ W * (2 - min 1 (2 * R)) :=
    mul_le_mul_of_nonneg_left (by linarith) (ha.le.trans haW)
  linarith

/-! ### The product formula for the cosine -/

/-- Euler's sine product at `1/2 + u` is the one at `1/2` times the cosine product at `u`. -/
private lemma prod_euler_shift (u : ℝ) (N : ℕ) :
    π * (1 / 2 + u) * (∏ j ∈ Finset.range N, (1 - (1 / 2 + u) ^ 2 / ((j : ℝ) + 1) ^ 2)) =
      (π * (1 / 2) * ∏ j ∈ Finset.range N, (1 - (1 / 2 : ℝ) ^ 2 / ((j : ℝ) + 1) ^ 2)) *
        ((∏ j ∈ Finset.range N, (1 - u ^ 2 / ((j : ℝ) + 1 / 2) ^ 2)) *
          (((N : ℝ) + 1 / 2 + u) / (N + 1 / 2))) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, CharP.cast_eq_zero, zero_add,
      one_mul]
    ring
  | succ N ih =>
    have : (N : ℝ) + 1 ≠ 0 := by positivity
    have : (N : ℝ) + 1 / 2 ≠ 0 := by positivity
    have : (N : ℝ) + 1 + 1 / 2 ≠ 0 := by positivity
    have : (N : ℝ) * 2 + 1 ≠ 0 := by positivity
    have : (N : ℝ) * 2 + 3 ≠ 0 := by positivity
    simp only [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc (π * (1 / 2 + u)), ih]
    field_simp
    ring

/-- `cos πu = ∏ (1 - u²/(j + 1/2)²)`. -/
theorem tendsto_prod_cos (u : ℝ) :
    Tendsto (fun N ↦ ∏ j ∈ Finset.range N, (1 - u ^ 2 / ((j : ℝ) + 1 / 2) ^ 2)) atTop
      (𝓝 (cos (π * u))) := by
  have h1 := Real.tendsto_euler_sin_prod (1 / 2 + u)
  have h2 := Real.tendsto_euler_sin_prod (1 / 2)
  have e1 : sin (π * (1 / 2 + u)) = cos (π * u) := by
    rw [show π * (1 / 2 + u) = π * u + π / 2 by ring, sin_add_pi_div_two]
  have e2 : sin (π * (1 / 2)) = 1 := by rw [mul_one_div, sin_pi_div_two]
  rw [e1] at h1
  rw [e2] at h2
  have h3 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1 / 2 + u) / (N + 1 / 2)) atTop (𝓝 1) := by
    have h : Tendsto (fun N : ℕ ↦ 1 + u * ((N : ℝ) + 1 / 2)⁻¹) atTop (𝓝 (1 + u * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 / 2 : ℝ) tendsto_natCast_atTop_atTop)))
    rw [mul_zero, add_zero] at h
    refine h.congr fun N ↦ ?_
    have : (N : ℝ) + 1 / 2 ≠ 0 := by positivity
    field_simp
  have h4 := h1.div (h2.mul h3) (by norm_num)
  rw [mul_one, div_one] at h4
  refine h4.congr' ?_
  filter_upwards [h2.eventually_ne one_ne_zero, h3.eventually_ne one_ne_zero] with N hA hN
  rw [Pi.div_apply, prod_euler_shift u N, div_eq_iff (mul_ne_zero hA hN)]
  ring

/-- `∫_0^1 (1 - u) w(u) du` and `∫_0^1 (1 - u)³ w(u) du` of the proof of Theorem 1.5 (a). -/
theorem integrals_w :
    (∫ u in (0 : ℝ)..(1 / 2), (1 - u) * (2 * u ^ 2 / (1 + u))) = 4 * Real.log (3 / 2) - 19 / 12 ∧
    (∫ u in (1 / 2 : ℝ)..1, (1 - u) * u) = 1 / 12 ∧
    (∫ u in (0 : ℝ)..(1 / 2), (1 - u) ^ 3 * (2 * u ^ 2 / (1 + u))) =
      16 * Real.log (3 / 2) - 1553 / 240 ∧
    (∫ u in (1 / 2 : ℝ)..1, (1 - u) ^ 3 * u) = 3 / 320 := by
  have hu : ∀ u ∈ uIcc (0 : ℝ) (1 / 2), 1 + u ≠ 0 := by
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    have := hu.1
    positivity
  have e0 : Real.log (1 + 1 / 2) - Real.log (1 + 0) = Real.log (3 / 2) := by
    rw [add_zero, Real.log_one, sub_zero]
    norm_num
  have hlog : ∀ u ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun u ↦ Real.log (1 + u)) (1 + u)⁻¹ u := by
    intro u h
    simpa using ((hasDerivAt_id u).const_add 1).log (hu u h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ -(2 * u ^ 3) / 3 + 2 * u ^ 2 - 4 * u + 4 * Real.log (1 + u))]
    · linear_combination (4 : ℝ) * e0
    · intro u h
      have := ((((((hasDerivAt_pow 3 u).const_mul 2).neg.div_const 3).add
        ((hasDerivAt_pow 2 u).const_mul 2)).sub ((hasDerivAt_id u).const_mul 4)).add
        ((hlog u h).const_mul 4))
      refine this.congr_deriv ?_
      have := hu u h
      field_simp
      push_cast
      ring
    · exact (ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop)
        (ContinuousOn.div (by fun_prop) (by fun_prop) hu)))
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ u ^ 2 / 2 - u ^ 3 / 3)]
    · norm_num
    · intro u _
      refine (((hasDerivAt_pow 2 u).div_const 2).sub
        ((hasDerivAt_pow 3 u).div_const 3)).congr_deriv ?_
      push_cast
      ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ -(2 * u ^ 5) / 5 + 2 * u ^ 4 - 14 * u ^ 3 / 3 + 8 * u ^ 2 - 16 * u +
        16 * Real.log (1 + u))]
    · linear_combination (16 : ℝ) * e0
    · intro u h
      have := (((((((hasDerivAt_pow 5 u).const_mul 2).neg.div_const 5).add
        ((hasDerivAt_pow 4 u).const_mul 2)).sub
        (((hasDerivAt_pow 3 u).const_mul 14).div_const 3)).add
        ((hasDerivAt_pow 2 u).const_mul 8)).sub ((hasDerivAt_id u).const_mul 16)).add
        ((hlog u h).const_mul 16)
      refine this.congr_deriv ?_
      have := hu u h
      field_simp
      push_cast
      ring
    · exact (ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop)
        (ContinuousOn.div (by fun_prop) (by fun_prop) hu)))
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ u ^ 2 / 2 - u ^ 3 + 3 * u ^ 4 / 4 - u ^ 5 / 5)]
    · norm_num
    · intro u _
      refine (((((hasDerivAt_pow 2 u).div_const 2).sub (hasDerivAt_pow 3 u)).add
        (((hasDerivAt_pow 4 u).const_mul 3).div_const 4)).sub
        ((hasDerivAt_pow 5 u).div_const 5)).congr_deriv ?_
      push_cast
      ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The numbers of the proof of Theorem 1.5 (a): `A ≤ √(C B₁)` and `√(C B₁) ≤ 0.186`. -/
theorem numbers_one_five_a :
    0 < 16 / 3 * Real.log (3 / 2) - 2 ∧
    0 < 16 * Real.log (3 / 2) - 6203 / 960 ∧
    0 < 2 * Real.log 3 - 8 / 9 ∧
    16 / 3 * Real.log (3 / 2) - 2 ≤
      √((2 * Real.log 3 - 8 / 9) * (16 * Real.log (3 / 2) - 6203 / 960)) ∧
    √((2 * Real.log 3 - 8 / 9) * (16 * Real.log (3 / 2) - 6203 / 960)) ≤ 0.186 := by
  have h1 := Real.log_three_gt_d9
  have h2 := Real.log_three_lt_d9
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  have hl : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hl1 : 0.405465 < Real.log (3 / 2) := by linarith
  have : Real.log (3 / 2) < 0.405466 := by linarith
  have hB1 : 0.02597 ≤ 16 * Real.log (3 / 2) - 6203 / 960 := by linarith
  have hB2 : 16 * Real.log (3 / 2) - 6203 / 960 ≤ 0.026 := by linarith
  have hC1 : 1.308 ≤ 2 * Real.log 3 - 8 / 9 := by linarith
  have hC2 : 2 * Real.log 3 - 8 / 9 ≤ 1.3084 := by linarith
  have hA1 : 0 ≤ 16 / 3 * Real.log (3 / 2) - 2 := by linarith
  have hA2 : 16 / 3 * Real.log (3 / 2) - 2 ≤ 0.163 := by linarith
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · refine (Real.le_sqrt hA1 (mul_nonneg (by linarith) (by linarith))).2 ?_
    refine (pow_le_pow_left₀ hA1 hA2 2).trans (le_trans (by norm_num)
      (mul_le_mul hC1 hB1 (by norm_num) (by linarith)))
  · rw [Real.sqrt_le_left (by norm_num)]
    exact (mul_le_mul hC2 hB2 (by linarith) (by norm_num)).trans (by norm_num)

/-- `∫_0^y (1/4 - x²)(1 + 2x)/(3 - 2x) dx`. -/
theorem integral_weight_ratio {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..y, (1 / 4 - x ^ 2) * ((1 + 2 * x) / (3 - 2 * x)) =
      y ^ 3 / 3 + y ^ 2 + 11 / 4 * y + 4 * (Real.log (3 - 2 * y) - Real.log 3) := by
  have hne : ∀ x ∈ uIcc (0 : ℝ) y, 3 - 2 * x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le h0] at hx
    intro h'
    linarith [hx.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ x ^ 3 / 3 + x ^ 2 + 11 / 4 * x + 4 * Real.log (3 - 2 * x))]
  · simp only [mul_zero, sub_zero]
    ring
  · intro x hx
    have := ((((hasDerivAt_pow 3 x).div_const 3).add (hasDerivAt_pow 2 x)).add
      ((hasDerivAt_id x).const_mul (11 / 4))).add
      (((((hasDerivAt_id x).const_mul 2).const_sub 3).log (hne x hx)).const_mul 4)
    refine this.congr_deriv ?_
    have h3 := hne x hx
    obtain ⟨w, rfl⟩ : ∃ w, x = (3 - w) / 2 := ⟨3 - 2 * x, by ring⟩
    have e : 3 - 2 * ((3 - w) / 2) = w := by ring
    rw [e] at h3
    simp only [id, e]
    push_cast
    field_simp
    ring
  · exact ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) hne))

/-! ### Elementary facts used several times in Section 5 -/

/-- `∫_u^v (1/4 - x²) dx`. -/
theorem integral_quarter_sub_sq (u v : ℝ) :
    ∫ x in u..v, (1 / 4 - x ^ 2) = (v / 4 - v ^ 3 / 3) - (u / 4 - u ^ 3 / 3) := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_pow 2), intervalIntegral.integral_const,
    integral_pow, smul_eq_mul]
  push_cast
  ring

/-- If `∫ g = 0`, `g ≤ 0` on `s` and `g ≥ 0` outside `s`, then `|g|` has the same integral over `s`
and over its complement. -/
theorem setIntegral_compl_abs_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    {s : Set α} (hs : MeasurableSet s) (hg : Integrable g μ) (h0 : ∫ x, g x ∂μ = 0)
    (hin : ∀ x ∈ s, g x ≤ 0) (hout : ∀ x ∈ sᶜ, 0 ≤ g x) :
    ∫ x in sᶜ, |g x| ∂μ = ∫ x in s, |g x| ∂μ := by
  have h := integral_add_compl hs hg
  rw [setIntegral_congr_fun hs.compl fun x hx ↦ (abs_of_nonneg (hout x hx)).symm,
    setIntegral_congr_fun hs (g := fun x ↦ -|g x|) fun x hx ↦
      show g x = -|g x| by rw [abs_of_nonpos (hin x hx), neg_neg], integral_neg, h0] at h
  linarith

/-- The pointwise interpolation behind the lower bounds of Section 5: with `Ψ = y^p v` and
`v^(-2/(p-2)) ≤ H`, one has `y² ≤ Ψ^(2/p) H^(1-2/p)`. -/
theorem sq_le_rpow_mul_rpow {p y v H : ℝ} (hp : 2 < p) (hy : 0 ≤ y) (hv : 0 < v)
    (h : v ^ (-(2 / (p - 2))) ≤ H) : y ^ 2 ≤ (y ^ p * v) ^ (2 / p) * H ^ (1 - 2 / p) := by
  have hp0 : 0 < p := two_pos.trans hp
  have hp2 : p - 2 ≠ 0 := (sub_pos.2 hp).ne'
  have e : y ^ 2 = (y ^ p * v) ^ (2 / p) * (v ^ (-(2 / (p - 2)))) ^ (1 - 2 / p) := by
    rw [mul_rpow (by positivity) hv.le, ← rpow_mul hy, mul_div_cancel₀ _ hp0.ne', rpow_two,
      mul_assoc, ← rpow_mul hv.le, ← rpow_add hv,
      show 2 / p + -(2 / (p - 2)) * (1 - 2 / p) = 0 by field_simp; ring, rpow_zero, mul_one]
  refine e.le.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h ?_) (by positivity))
  exact sub_nonneg.2 ((div_le_one hp0).2 hp.le)

/-- Outside `[μ - δ, μ + δ]` the polynomial `(x - μ)² - δ²/4` is at least `3δ²/4`. -/
theorem three_mul_sq_div_four_le_abs {x μ δ : ℝ} (hδ : 0 ≤ δ) (hx : x ∉ Icc (μ - δ) (μ + δ)) :
    3 * δ ^ 2 / 4 ≤ |(x - μ) ^ 2 - δ ^ 2 / 4| := by
  have h1 : δ ≤ |x - μ| := by
    rcases not_and_or.1 hx with h | h
    · exact (by linarith [not_le.1 h] : δ ≤ -(x - μ)).trans (neg_le_abs _)
    · exact (by linarith [not_le.1 h] : δ ≤ x - μ).trans (le_abs_self _)
  have h2 : δ ^ 2 ≤ (x - μ) ^ 2 := by
    rw [← sq_abs (x - μ)]
    exact pow_le_pow_left₀ hδ h1 2
  exact (by linarith : 3 * δ ^ 2 / 4 ≤ (x - μ) ^ 2 - δ ^ 2 / 4).trans (le_abs_self _)

end PointEval
