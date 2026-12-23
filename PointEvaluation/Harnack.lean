/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.MeanValue

/-!
# Harnack's inequality for the real part of a holomorphic function

A nonnegative harmonic function that is the real part of a holomorphic function, on a disc and on
the upper half-plane, and the mean value property of the real part on a circle.
-/

public section

open Metric Set Filter Topology
open scoped ComplexConjugate

namespace PointEval

variable {G L : ℂ → ℂ} {c z z₁ : ℂ} {R : ℝ}

/-- Harnack's inequality on a disc when the real part at the center is positive. -/
private lemma harnack_ball_of_pos (hG : DifferentiableOn ℂ G (ball c R))
    (h0 : ∀ w ∈ ball c R, 0 ≤ (G w).re) (hc : 0 < (G c).re) (hz : z ∈ ball c R) :
    (G z).re ≤ (G c).re * ((R + ‖z - c‖) / (R - ‖z - c‖)) ∧
      (G c).re * ((R - ‖z - c‖) / (R + ‖z - c‖)) ≤ (G z).re := by
  set a := G c with ha
  have hR : 0 < R := pos_of_mem_ball hz
  have hd : ‖z - c‖ < R := mem_ball_iff_norm.1 hz
  have hden : ∀ w ∈ ball c R, G w + conj a ≠ 0 := by
    intro w hw h
    have := congrArg Complex.re h
    rw [Complex.add_re, Complex.conj_re, Complex.zero_re] at this
    linarith [h0 w hw]
  set h : ℂ → ℂ := fun w ↦ (G w - a) / (G w + conj a) with hh
  have hhd : DifferentiableOn ℂ h (ball c R) :=
    (hG.sub_const a).div (hG.add_const _) hden
  have hhc : h c = 0 := by simp [hh, ← ha]
  have hmaps : MapsTo h (ball c R) (closedBall (h c) 1) := by
    intro w hw
    rw [hhc, mem_closedBall_zero_iff, hh, norm_div, div_le_one (norm_pos_iff.2 (hden w hw))]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.conj_re,
      Complex.conj_im]
    nlinarith [mul_nonneg (h0 w hw) hc.le]
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hhd hmaps hz
  rw [hhc, dist_zero_right, dist_eq_norm, one_div_mul_eq_div] at hsch
  set s := ‖z - c‖ / R with hs
  have hs1 : s < 1 := (div_lt_one hR).2 hd
  have hs0 : 0 ≤ s := by positivity
  set r := ‖h z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := hsch.trans_lt hs1
  have h1h : (1 : ℂ) - h z ≠ 0 := by
    intro e
    have : r = 1 := by rw [hr, ← sub_eq_zero.1 e, norm_one]
    linarith
  have hGz : G z = a.re * ((1 + h z) / (1 - h z)) + a.im * Complex.I := by
    have e : h z * (G z + conj a) = G z - a := div_mul_cancel₀ _ (hden z hz)
    have e2 : G z * (1 - h z) = a + h z * conj a := by linear_combination -e
    have ea : a = a.re + a.im * Complex.I := (Complex.re_add_im a).symm
    have eb : conj a = a.re - a.im * Complex.I := by
      apply Complex.ext <;> simp
    refine mul_right_cancel₀ h1h ?_
    rw [e2, add_mul, mul_assoc, div_mul_cancel₀ _ h1h, eb]
    linear_combination ea
  have hre : (G z).re = a.re * ((1 - r ^ 2) / ‖1 - h z‖ ^ 2) := by
    rw [hGz, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero, Complex.div_re, hr, Complex.sq_norm, Complex.sq_norm, ← add_div,
      Complex.normSq_apply (h z)]
    congr 2
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    ring
  have hlo : 1 - r ≤ ‖1 - h z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (h z)
    rwa [norm_one, ← hr] at this
  have hhi : ‖1 - h z‖ ≤ 1 + r := by
    have := norm_sub_le (1 : ℂ) (h z)
    rwa [norm_one, ← hr] at this
  have : 0 < ‖1 - h z‖ := norm_pos_iff.2 h1h
  have e1 : (R + ‖z - c‖) / (R - ‖z - c‖) = (1 + s) / (1 - s) := by
    rw [hs]
    field_simp
  have e2 : (R - ‖z - c‖) / (R + ‖z - c‖) = (1 - s) / (1 + s) := by
    rw [hs]
    field_simp
  have hrr : 0 ≤ 1 - r ^ 2 := by nlinarith
  rw [e1, e2, hre]
  refine ⟨mul_le_mul_of_nonneg_left ?_ hc.le, mul_le_mul_of_nonneg_left ?_ hc.le⟩
  · calc (1 - r ^ 2) / ‖1 - h z‖ ^ 2 ≤ (1 - r ^ 2) / (1 - r) ^ 2 := by
          gcongr
      _ = (1 + r) / (1 - r) := by
          have : (1 : ℝ) - r ≠ 0 := by linarith
          field_simp
          ring
      _ ≤ (1 + s) / (1 - s) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
  · calc (1 - s) / (1 + s) ≤ (1 - r) / (1 + r) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
      _ = (1 - r ^ 2) / (1 + r) ^ 2 := by
          have : (1 : ℝ) + r ≠ 0 := by linarith
          field_simp
          ring
      _ ≤ (1 - r ^ 2) / ‖1 - h z‖ ^ 2 := by gcongr

/-- **Harnack's inequality** on a disc, for the real part of a holomorphic function. -/
theorem harnack_ball (hG : DifferentiableOn ℂ G (ball c R)) (h0 : ∀ w ∈ ball c R, 0 ≤ (G w).re)
    (hz : z ∈ ball c R) :
    (G z).re ≤ (G c).re * ((R + ‖z - c‖) / (R - ‖z - c‖)) ∧
      (G c).re * ((R - ‖z - c‖) / (R + ‖z - c‖)) ≤ (G z).re := by
  have hc : c ∈ ball c R := mem_ball_self (pos_of_mem_ball hz)
  have key : ∀ ε : ℝ, 0 < ε →
      (G z).re + ε ≤ ((G c).re + ε) * ((R + ‖z - c‖) / (R - ‖z - c‖)) ∧
        ((G c).re + ε) * ((R - ‖z - c‖) / (R + ‖z - c‖)) ≤ (G z).re + ε := by
    intro ε hε
    have := harnack_ball_of_pos (G := fun w ↦ G w + ε) (hG.add_const _)
      (fun w hw ↦ by simpa using add_nonneg (h0 w hw) hε.le)
      (by simpa using add_pos_of_nonneg_of_pos (h0 c hc) hε) hz
    simpa using this
  have hlim : ∀ x y : ℝ, Tendsto (fun ε : ℝ ↦ (x + ε) * y) (𝓝[>] 0) (𝓝 (x * y)) := by
    intro x y
    have : Tendsto (fun ε : ℝ ↦ (x + ε) * y) (𝓝 0) (𝓝 ((x + 0) * y)) :=
      (tendsto_const_nhds.add tendsto_id).mul_const y
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim1 : ∀ x : ℝ, Tendsto (fun ε : ℝ ↦ x + ε) (𝓝[>] 0) (𝓝 x) := fun x ↦ by
    simpa using hlim x 1
  refine ⟨le_of_tendsto_of_tendsto (hlim1 _) (hlim _ _) ?_,
    le_of_tendsto_of_tendsto (hlim _ _) (hlim1 _) ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε using (key ε hε).1
  · filter_upwards [self_mem_nhdsWithin] with ε hε using (key ε hε).2

/-- If `Re L ≤ M` on a disc of radius `R` and `Re L ≥ 0` at a point at distance `R / 4` from the
center, then `M - Re L ≤ 5 M` on the circle of radius `R / 2`. -/
theorem sub_re_le_five_mul (hR : 0 < R) (hL : DifferentiableOn ℂ L (ball c R)) {M : ℝ}
    (hle : ∀ w ∈ ball c R, (L w).re ≤ M) (hz₁ : ‖z₁ - c‖ = R / 4) (h1 : 0 ≤ (L z₁).re)
    (hz : ‖z - c‖ = R / 2) : M - (L z).re ≤ 5 * M := by
  set G : ℂ → ℂ := fun w ↦ (M : ℂ) - L w with hG
  have hGd : DifferentiableOn ℂ G (ball c R) := (differentiableOn_const _).sub hL
  have hGre : ∀ w, (G w).re = M - (L w).re := fun w ↦ by
    simp only [hG, Complex.sub_re, Complex.ofReal_re]
  have hG0 : ∀ w ∈ ball c R, 0 ≤ (G w).re := fun w hw ↦ by
    rw [hGre]
    exact sub_nonneg.2 (hle w hw)
  have hz₁m : z₁ ∈ ball c R := by
    rw [mem_ball_iff_norm, hz₁]
    linarith
  have hzm : z ∈ ball c R := by
    rw [mem_ball_iff_norm, hz]
    linarith
  have hc : (G c).re ≤ 5 / 3 * M := by
    have h := (harnack_ball hGd hG0 hz₁m).2
    have e : (R - R / 4) / (R + R / 4) = 3 / 5 := by field_simp; ring
    rw [hz₁, e, hGre z₁] at h
    linarith
  have h := (harnack_ball hGd hG0 hzm).1
  have e : (R + R / 2) / (R - R / 2) = 3 := by field_simp; ring
  rw [hz, e, hGre z] at h
  linarith

/-- The mean value property of the real part of a holomorphic function, on a circle inside the
disc where it is holomorphic. -/
theorem intervalIntegral_re_circleMap {r : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hL : DifferentiableOn ℂ L (ball c R)) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, (L (circleMap c r θ)).re = 2 * Real.pi * (L c).re := by
  have hr' : |r| = r := abs_of_nonneg hr
  have hd : DiffContOnCl ℂ L (ball c |r|) := by
    refine DifferentiableOn.diffContOnCl (hL.mono ?_)
    rw [hr']
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball hrR)
  have hcont : Continuous fun θ ↦ L (circleMap c r θ) :=
    hL.continuousOn.comp_continuous (continuous_circleMap _ _) fun θ ↦
      closedBall_subset_ball hrR (circleMap_mem_closedBall c hr θ)
  have h := hd.circleAverage
  rw [Real.circleAverage_def, inv_smul_eq_iff₀ Real.two_pi_pos.ne'] at h
  have h' := Complex.reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
    (hcont.intervalIntegrable 0 (2 * Real.pi))
  simp only [Complex.reCLM_apply] at h'
  rw [h', h, Complex.smul_re, smul_eq_mul]

/-- The Cayley transform of the unit disc onto the upper half-plane that maps `0` to `z₁`. -/
private noncomputable def cayley (z₁ w : ℂ) : ℂ := (z₁ - w * conj z₁) / (1 - w)

/-- `1 - w ≠ 0` in the unit disc. -/
private lemma one_sub_ne_zero_of_mem {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 := by
  rw [mem_ball_zero_iff] at hw
  refine sub_ne_zero.2 fun h ↦ ?_
  rw [← h, norm_one] at hw
  exact lt_irrefl _ hw

/-- The Cayley transform is holomorphic in the unit disc. -/
private lemma differentiableOn_cayley (z₁ : ℂ) : DifferentiableOn ℂ (cayley z₁) (ball 0 1) :=
  DifferentiableOn.div (by fun_prop) (by fun_prop) fun _ hw ↦ one_sub_ne_zero_of_mem hw

/-- The Cayley transform maps the unit disc into the upper half-plane. -/
private lemma cayley_im_pos (hz₁ : 0 < z₁.im) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < (cayley z₁ w).im := by
  have h1 := one_sub_ne_zero_of_mem hw
  have hn : Complex.normSq w < 1 := by
    rw [← Complex.sq_norm]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw) two_ne_zero
  have e : (cayley z₁ w).im = z₁.im * (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
    rw [cayley, Complex.div_im, ← sub_div]
    congr 1
    simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
    ring
  rw [e]
  exact div_pos (mul_pos hz₁ (by linarith)) (Complex.normSq_pos.2 h1)

/-- `|z - conj w|² - |z - w|² = 4 Im z Im w`. -/
private lemma sq_norm_sub_conj (z z₁ : ℂ) :
    ‖z - conj z₁‖ ^ 2 - ‖z - z₁‖ ^ 2 = 4 * z.im * z₁.im := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- A point of the upper half-plane is not the conjugate of another one. -/
private lemma sub_conj_ne_zero (hz₁ : 0 < z₁.im) (hz : 0 < z.im) : z - conj z₁ ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
  linarith

/-- A point of the upper half-plane is closer to `z₁` than to `conj z₁`. -/
private lemma norm_cayley_inv_lt (hz₁ : 0 < z₁.im) (hz : 0 < z.im) :
    ‖z - z₁‖ < ‖z - conj z₁‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have := sq_norm_sub_conj z z₁
  nlinarith [mul_pos hz hz₁]

/-- The inverse Cayley transform maps the upper half-plane into the unit disc. -/
private lemma cayley_inv_mem (hz₁ : 0 < z₁.im) (hz : 0 < z.im) :
    (z - z₁) / (z - conj z₁) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_div,
    div_lt_one (norm_pos_iff.2 (sub_conj_ne_zero hz₁ hz))]
  exact norm_cayley_inv_lt hz₁ hz

/-- The inverse Cayley transform is a right inverse of the Cayley transform. -/
private lemma cayley_cayley_inv (hz₁ : 0 < z₁.im) (hz : 0 < z.im) :
    cayley z₁ ((z - z₁) / (z - conj z₁)) = z := by
  have h1 := sub_conj_ne_zero hz₁ hz
  have h2 := one_sub_ne_zero_of_mem (cayley_inv_mem hz₁ hz)
  rw [cayley, div_eq_iff h2]
  field_simp
  ring

/-- **Harnack's inequality** on the upper half-plane, for the real part of a holomorphic
function. -/
theorem harnack_upperHalfPlane (hG : DifferentiableOn ℂ G {z | 0 < z.im})
    (h0 : ∀ w : ℂ, 0 < w.im → 0 ≤ (G w).re) (hz : 0 < z.im) (hz₁ : 0 < z₁.im) :
    (G z).re ≤ (G z₁).re *
      ((‖z - conj z₁‖ + ‖z - z₁‖) ^ 2 / (4 * z.im * z₁.im)) := by
  have hw := cayley_inv_mem hz₁ hz
  have h := (harnack_ball (G := fun w ↦ G (cayley z₁ w)) (c := 0) (R := 1)
    (hG.comp (differentiableOn_cayley _) fun w hw ↦ cayley_im_pos hz₁ hw)
    (fun w hw ↦ h0 _ (cayley_im_pos hz₁ hw)) hw).1
  have h00 : cayley z₁ 0 = z₁ := by simp [cayley]
  rw [cayley_cayley_inv hz₁ hz, h00, sub_zero, norm_div] at h
  refine h.trans_eq (congrArg _ ?_)
  have hA : 0 < ‖z - conj z₁‖ := norm_pos_iff.2 (sub_conj_ne_zero hz₁ hz)
  have hBA := norm_cayley_inv_lt hz₁ hz
  rw [← sq_norm_sub_conj]
  set A := ‖z - conj z₁‖
  set B := ‖z - z₁‖
  have hB : 0 ≤ B := norm_nonneg _
  have h1 : A - B ≠ 0 := by linarith
  have h2 : A ^ 2 - B ^ 2 ≠ 0 := by
    have : A ^ 2 - B ^ 2 = (A - B) * (A + B) := by ring
    rw [this]
    exact mul_ne_zero h1 (by linarith)
  field_simp
  ring

end PointEval
