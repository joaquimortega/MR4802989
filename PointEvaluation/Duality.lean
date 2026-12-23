/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.DualityAux
public import PointEvaluation.Dense
public import PointEvaluation.Harnack
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Traces of duality for `1/2 ≤ p < 1`, and the size of an extremal function (Section 8.1)
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ComplexConjugate

namespace PointEval

open Duality

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-- **Lemma 8.2.** For a set `Λ` with separation constant at least `δ`,
`∑_{λ ∈ Λ} |f'(λ)|^p ≤ C ‖f‖_p^p` for `f ∈ PW^p`, with `C = C(p, δ)`. -/
theorem exists_tsum_norm_deriv_rpow_le (hp : 0 < p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : Set ℝ, IsSeparated δ Λ → ∀ f ∈ PW p,
      Summable (fun a : Λ ↦ ‖deriv f (a : ℝ)‖ ^ p) ∧
        ∑' a : Λ, ‖deriv f (a : ℝ)‖ ^ p ≤ C * normPow p f := by
  set C := (8 / δ) ^ p * (64 * Real.exp (p * |Real.pi| * (δ / 2)) / (Real.pi * δ)) with hC
  have hC0 : 0 < C := by
    have := Real.pi_pos
    positivity
  refine ⟨C, hC0, fun Λ hΛ f hf ↦ ?_⟩
  have h := hf.2.1.tsum_enorm_deriv_rpow_le_lintegral hf.1 hp hδ hΛ
  have hint : ∫⁻ x : ℝ, ‖f x‖ₑ ^ p = ENNReal.ofReal (normPow p f) := by
    rw [normPow, ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow_of_mem_PW hp hf)
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have hn : 0 ≤ normPow p f := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [hint, ← hC, ← ENNReal.ofReal_mul hC0.le] at h
  have e : ∀ a : Λ, ‖deriv f (a : ℝ)‖ₑ ^ p = ENNReal.ofReal (‖deriv f (a : ℝ)‖ ^ p) := fun a ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  simp only [e] at h
  have h0 : ∀ a : Λ, 0 ≤ ‖deriv f (a : ℝ)‖ ^ p := fun a ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hs : Summable fun a : Λ ↦ ‖deriv f (a : ℝ)‖ ^ p := by
    have := ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
    simpa only [ENNReal.toReal_ofReal (h0 _)] using this
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0.le hn)).1 h

/-! ### The growth of an extremal function off the real axis -/

/-- `|φ|` is symmetric with respect to the real axis. -/
private lemma norm_apply_conj (hp : 0 < p) (hφ : IsExtremal p φ) (z : ℂ) :
    ‖φ (conj z)‖ = ‖φ z‖ := by
  have h := conj_apply_conj_of_real hφ.1.1 (hφ.im_ofReal_eq_zero hp) z
  rw [← h, RCLike.norm_conj]

/-- An extremal function has no zeros off the real axis. -/
private lemma ne_zero_of_im_ne_zero (hp : 0 < p) (hφ : IsExtremal p φ) {z : ℂ} (hz : z.im ≠ 0) :
    φ z ≠ 0 :=
  fun h ↦ hz (hφ.im_eq_zero_of_apply_eq_zero hp h)

/-- The harmonic function `π Im z - log |φ(z)|` is not bounded below by a positive multiple of
`Im z` on the upper half-plane, since the type of `φ` is `π`. -/
private lemma exists_im_pos_lt (hp : 0 < p) (hφ : IsExtremal p φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : ℂ, 0 < z.im ∧ Real.pi * z.im - Real.log ‖φ z‖ < δ * z.im := by
  by_contra! h
  set τ := max (Real.pi - δ) 0
  have hτπ : τ < Real.pi := max_lt (by linarith) Real.pi_pos
  have hup : ∀ z : ℂ, 0 < z.im → ‖φ z‖ ≤ Real.exp (τ * z.im) := by
    intro z hz
    have h0 : 0 < ‖φ z‖ := norm_pos_iff.2 (ne_zero_of_im_ne_zero hp hφ hz.ne')
    rw [← Real.log_le_iff_le_exp h0]
    have h1 := h z hz
    have h2 : (Real.pi - δ) * z.im ≤ τ * z.im :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hz.le
    linarith
  refine hφ.not_isExpTypeLE hp hτπ (AnalysisToolkit.isExpTypeLE_of_norm_le_im
    (le_max_right _ _) (C := 1) fun z ↦ ?_)
  rw [one_mul]
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · rw [abs_of_neg hz, ← norm_apply_conj hp hφ]
    simpa using hup (conj z) (by simpa using hz)
  · have e : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz)
    rw [hz, abs_zero, mul_zero, Real.exp_zero, e]
    exact hφ.norm_ofReal_le_one hp _
  · rw [abs_of_pos hz]
    exact hup z hz

/-- An extremal function grows like `e^{π|Im z|}` off the real axis. -/
theorem IsExtremal.le_log_norm_of_mul_norm_le (hp : 0 < p) (hφ : IsExtremal p φ) {θ ε : ℝ}
    (hθ : 0 < θ) (hε : 0 < ε) : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → θ * ‖z‖ ≤ |z.im| →
      (Real.pi - ε) * |z.im| ≤ Real.log ‖φ z‖ := by
  obtain ⟨L, hL, hLφ⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    ((convex_halfSpace_im_gt 0).isSimplyConnected ⟨Complex.I, by simp⟩)
    (isOpen_lt continuous_const Complex.continuous_im) hφ.1.1.differentiableOn
    (by rintro ⟨w, hw, h0⟩; exact ne_zero_of_im_ne_zero hp hφ (ne_of_gt hw) h0)
  set G : ℂ → ℂ := fun z ↦ -(Real.pi * Complex.I * z) - L z with hG
  have hGd : DifferentiableOn ℂ G {z | 0 < z.im} :=
    (Differentiable.differentiableOn (by fun_prop)).sub hL
  have hGre : ∀ z : ℂ, 0 < z.im → (G z).re = Real.pi * z.im - Real.log ‖φ z‖ := by
    intro z hz
    rw [← show Complex.exp (L z) = φ z from hLφ hz, Complex.norm_exp, Real.log_exp]
    simp [hG, Complex.mul_re, Complex.mul_im]
  have hG0 : ∀ z : ℂ, 0 < z.im → 0 ≤ (G z).re := by
    intro z hz
    rw [hGre z hz, sub_nonneg,
      Real.log_le_iff_le_exp (norm_pos_iff.2 (ne_zero_of_im_ne_zero hp hφ hz.ne'))]
    simpa [abs_of_pos hz] using hφ.norm_le_exp_abs_im hp z
  set δ := ε * θ ^ 2 / 4 with hδ
  obtain ⟨z₁, hz₁, h1⟩ := exists_im_pos_lt hp hφ (δ := δ) (by positivity)
  refine ⟨max ‖z₁‖ 1, fun z hR hθz ↦ ?_⟩
  wlog hz : 0 < z.im generalizing z with H
  · have hz0 : z.im ≠ 0 := by
      intro h
      rw [h, abs_zero] at hθz
      have : 0 < θ * ‖z‖ := mul_pos hθ (by linarith [le_max_right ‖z₁‖ 1])
      linarith
    have := H (conj z) (by simpa using hR) (by simpa using hθz)
      (by simpa using lt_of_le_of_ne (not_lt.1 hz) hz0)
    simpa [norm_apply_conj hp hφ] using this
  rw [abs_of_pos hz] at hθz ⊢
  have hz1 : ‖z₁‖ ≤ ‖z‖ := (le_max_left _ _).trans hR
  have hzpos : 0 < ‖z‖ := by linarith [le_max_right ‖z₁‖ 1]
  have hH := harnack_upperHalfPlane hGd hG0 hz hz₁
  have hA : ‖z - conj z₁‖ ≤ 2 * ‖z‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [RCLike.norm_conj]
    linarith
  have hB : ‖z - z₁‖ ≤ 2 * ‖z‖ := (norm_sub_le _ _).trans (by linarith)
  have hAB : (‖z - conj z₁‖ + ‖z - z₁‖) ^ 2 ≤ (4 * ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have key : (G z).re ≤ ε * z.im := by
    refine hH.trans ?_
    rw [hGre z₁ hz₁]
    refine (mul_le_mul h1.le (div_le_div_of_nonneg_right hAB (by positivity))
      (by positivity) (mul_nonneg (by positivity) hz₁.le)).trans ?_
    have e : δ * z₁.im * ((4 * ‖z‖) ^ 2 / (4 * z.im * z₁.im))
        = ε * (θ * ‖z‖) ^ 2 / z.im := by
      rw [hδ]
      field_simp
    rw [e, div_le_iff₀ hz]
    have := pow_le_pow_left₀ (by positivity) hθz 2
    nlinarith [mul_le_mul_of_nonneg_left this hε.le]
  rw [hGre z hz] at key
  linarith

/-! ### The zeros are not lacunary -/

/-- No holomorphic `L` on a disc centred at a real point `x₀` satisfies `Re L ≤ π |Im z|` on the
disc, `Re L x₀ ≤ 0` and `Re L ≥ (π - 1/2) |Im z|` at the points of the half disc that are away from
the real axis. -/
private lemma false_of_re_le {L : ℂ → ℂ} {x₀ ρ : ℝ} (hρ0 : 0 < ρ)
    (hL : DifferentiableOn ℂ L (ball (x₀ : ℂ) ρ))
    (hup : ∀ w ∈ ball (x₀ : ℂ) ρ, (L w).re ≤ Real.pi * |w.im|) (h0 : (L x₀).re ≤ 0)
    (hlow : ∀ w : ℂ, ‖w - x₀‖ ≤ ρ / 2 → ρ / 2 * Real.sin (1 / 40) ≤ |w.im| →
      (Real.pi - 1 / 2) * |w.im| ≤ (L w).re) : False := by
  have hsin1 : Real.sin (1 / 40) ≤ 1 / 40 := Real.sin_le (by norm_num)
  have hpi3 := Real.pi_gt_three
  have hle : ∀ w ∈ ball (x₀ : ℂ) ρ, (L w).re ≤ Real.pi * ρ := by
    intro w hw
    refine (hup w hw).trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
    have h1 := Complex.abs_im_le_norm (w - x₀)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
    exact h1.trans (mem_ball_iff_norm.1 hw).le
  -- the point above the center
  set z₀ : ℂ := x₀ + (ρ / 4 : ℝ) * Complex.I with hz₀
  have hz₀n : ‖z₀ - x₀‖ = ρ / 4 := by
    rw [hz₀, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hz₀L : 0 ≤ (L z₀).re := by
    have hz₀im : |z₀.im| = ρ / 4 := by
      have : z₀.im = ρ / 4 := by simp [hz₀]
      rw [this, abs_of_nonneg (by positivity)]
    have h := hlow z₀ (by rw [hz₀n]; linarith) (by
      rw [hz₀im]
      have := mul_le_mul_of_nonneg_left hsin1 (by positivity : (0 : ℝ) ≤ ρ / 2)
      linarith)
    exact le_trans (mul_nonneg (by linarith) (abs_nonneg _)) h
  set w : ℝ → ℂ := fun x ↦ circleMap (x₀ : ℂ) (ρ / 2) x with hw
  have hwn : ∀ x, ‖w x - x₀‖ = ρ / 2 := fun x ↦ by
    rw [hw, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by positivity)]
  have hwm : ∀ x, w x ∈ ball (x₀ : ℂ) ρ := fun x ↦ by
    rw [mem_ball_iff_norm, hwn]
    linarith
  have hwim : ∀ x, |(w x).im| = ρ / 2 * |Real.sin x| := fun x ↦ by
    have : (w x).im = ρ / 2 * Real.sin x := by
      simp [hw, circleMap, Complex.exp_ofReal_mul_I_im]
    rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ρ / 2)]
  have hLc : Continuous fun x ↦ (L (w x)).re :=
    Complex.continuous_re.comp (hL.continuousOn.comp_continuous (continuous_circleMap _ _) hwm)
  set u : ℝ → ℝ := fun x ↦ Real.pi * (ρ / 2 * |Real.sin x|) - (L (w x)).re with hu
  have hsc : Continuous fun x ↦ Real.pi * (ρ / 2 * |Real.sin x|) :=
    continuous_const.mul (continuous_const.mul Real.continuous_sin.abs)
  have huc : Continuous u := hsc.sub hLc
  -- the mean value property
  have hmean : ∫ x in (0 : ℝ)..2 * Real.pi, (L (w x)).re = 2 * Real.pi * (L x₀).re :=
    intervalIntegral_re_circleMap (by positivity) (by linarith) hL
  have hlo : 2 * Real.pi * ρ ≤ ∫ x in (0 : ℝ)..2 * Real.pi, u x := by
    rw [hu, intervalIntegral.integral_sub (hsc.intervalIntegrable _ _)
      (hLc.intervalIntegrable _ _), hmean, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_abs_sin]
    have := mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le h0
    linarith
  have hhi : ∫ x in (0 : ℝ)..2 * Real.pi, u x
      ≤ 4 * (1 / 40) * (5 * Real.pi * ρ) + 2 * Real.pi * (ρ / 4) := by
    refine integral_le_of_sin huc (by norm_num) (by norm_num) (by positivity)
      (fun x ↦ ?_) fun x hx ↦ ?_
    · have h := sub_re_le_five_mul hρ0 hL hle hz₀n hz₀L (hwn x)
      have h1 : Real.pi * (ρ / 2 * |Real.sin x|) ≤ Real.pi * (ρ / 2) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
          (Real.abs_sin_le_one x)) Real.pi_pos.le
      have := mul_pos Real.pi_pos hρ0
      simp only [hu]
      linarith
    · have h := hlow (w x) (hwn x).le (by
        rw [hwim]
        exact mul_le_mul_of_nonneg_left hx (by positivity))
      rw [hwim] at h
      have h1 : ρ / 2 * |Real.sin x| ≤ ρ / 2 :=
        mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one x)
      simp only [hu]
      linarith
  have := mul_pos Real.pi_pos hρ0
  linarith

/-- Step 1 of the gap estimate: for `R` large, `log |φ| ≥ (π - 1/2) |Im z|` on the part of the disc
of radius `κR/4` around `R (1 + κ/2)` that is away from the real axis. -/
private lemma exists_le_log_norm_near (hp : 0 < p) (hφ : IsExtremal p φ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ w : ℂ,
      ‖w - (R * (1 + κ / 2) : ℝ)‖ ≤ κ * R / 2 / 2 →
      κ * R / 2 / 2 * Real.sin (1 / 40) ≤ |w.im| →
      (Real.pi - 1 / 2) * |w.im| ≤ Real.log ‖φ w‖ := by
  have hsin : 0 < Real.sin (1 / 40) :=
    Real.sin_pos_of_pos_of_le_one (by norm_num) (by norm_num)
  set θ := Real.sin (1 / 40) * κ / (4 * (1 + κ)) with hθ
  obtain ⟨R₁, hR₁⟩ := hφ.le_log_norm_of_mul_norm_le hp (θ := θ) (ε := 1 / 2)
    (by positivity) (by norm_num)
  refine ⟨max R₁ 1, lt_max_of_lt_right one_pos, fun R hR w hw him ↦ ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hR)
  have hRR : R₁ ≤ R := (le_max_left _ _).trans hR
  have hκR := mul_pos hκ hR0
  set x₀ := R * (1 + κ / 2) with hx₀
  have hx0 : 0 < x₀ := by positivity
  have hnx : ‖(x₀ : ℂ)‖ = x₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hwl : x₀ - κ * R / 2 / 2 ≤ ‖w‖ := by
    have := norm_sub_norm_le (x₀ : ℂ) w
    rw [norm_sub_rev, hnx] at this
    linarith
  have hwu : ‖w‖ ≤ x₀ + κ * R / 2 / 2 := by
    have := norm_le_norm_add_norm_sub' w (x₀ : ℂ)
    rw [hnx] at this
    linarith
  refine hR₁ w ?_ ?_
  · have : x₀ - κ * R / 2 / 2 = R + 1 / 4 * (κ * R) := by rw [hx₀]; ring
    linarith
  · have h1 : ‖w‖ ≤ (1 + κ) * R := by
      have : x₀ + κ * R / 2 / 2 = (1 + κ) * R - 1 / 4 * (κ * R) := by rw [hx₀]; ring
      linarith
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq_of_le ?_ him)
    rw [hθ]
    field_simp
    ring

/-- Step 2 of the gap estimate: for every `κ > 0` and `R` large there is a zero in
`(R, (1 + κ) R)`. -/
private lemma exists_zero_pos (hp : 0 < p) (hφ : IsExtremal p φ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∃ s ∈ Ioo R ((1 + κ) * R), φ s = 0 := by
  obtain ⟨R₀, hR₀, hnear⟩ := exists_le_log_norm_near hp hφ hκ
  refine ⟨R₀, hR₀, fun R hR ↦ ?_⟩
  by_contra! hno
  have hR0 : 0 < R := hR₀.trans_le hR
  set x₀ := R * (1 + κ / 2) with hx₀
  set ρ := κ * R / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hne : ∀ w ∈ ball (x₀ : ℂ) ρ, φ w ≠ 0 := by
    intro w hw h0
    have him := hφ.im_eq_zero_of_apply_eq_zero hp h0
    have e : w = (w.re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [mem_ball_iff_norm, e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_lt] at hw
    refine hno w.re ⟨?_, ?_⟩ (by rwa [← e])
    · have : x₀ - ρ = R := by rw [hx₀, hρ]; ring
      linarith [hw.1]
    · have : x₀ + ρ = (1 + κ) * R := by rw [hx₀, hρ]; ring
      linarith [hw.2]
  obtain ⟨L, hL, hLφ⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    ((convex_ball (x₀ : ℂ) ρ).isSimplyConnected (nonempty_ball.2 hρ0)) isOpen_ball
    hφ.1.1.differentiableOn (by rintro ⟨w, hw, h0⟩; exact hne w hw h0)
  have hlog : ∀ w ∈ ball (x₀ : ℂ) ρ, Real.log ‖φ w‖ = (L w).re := fun w hw ↦ by
    rw [← show Complex.exp (L w) = φ w from hLφ hw, Complex.norm_exp, Real.log_exp]
  have hx₀m : (x₀ : ℂ) ∈ ball (x₀ : ℂ) ρ := mem_ball_self hρ0
  refine false_of_re_le hρ0 hL (fun w hw ↦ ?_) ?_ fun w hw him ↦ ?_
  · rw [← hlog w hw, Real.log_le_iff_le_exp (norm_pos_iff.2 (hne w hw))]
    exact hφ.norm_le_exp_abs_im hp w
  · rw [← hlog _ hx₀m]
    exact Real.log_nonpos (norm_nonneg _) (hφ.norm_ofReal_le_one hp x₀)
  · rw [← hlog w (by rw [mem_ball_iff_norm]; linarith)]
    exact hnear R hR w hw him

/-- The zeros of an extremal function are not lacunary: for every `κ > 0` and `R` large there is a
zero in `(R, (1 + κ) R)` and one in `(-(1 + κ) R, -R)`. -/
theorem IsExtremal.exists_zero_mem_Ioo (hp : 0 < p) (hφ : IsExtremal p φ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      (∃ s ∈ Ioo R ((1 + κ) * R), φ s = 0) ∧ ∃ s ∈ Ioo R ((1 + κ) * R), φ (-s : ℝ) = 0 := by
  obtain ⟨R₁, hR₁, h1⟩ := exists_zero_pos hp hφ hκ
  obtain ⟨R₂, -, h2⟩ := exists_zero_pos hp hφ.comp_neg hκ
  refine ⟨max R₁ R₂, lt_max_of_lt_left hR₁, fun R hR ↦
    ⟨h1 R ((le_max_left _ _).trans hR), ?_⟩⟩
  obtain ⟨s, hs, h0⟩ := h2 R ((le_max_right _ _).trans hR)
  exact ⟨s, hs, by rwa [Complex.ofReal_neg]⟩

/-! ### Lower bounds for an extremal function on the real line -/

/-- The positive zeros of an extremal function, in increasing order. -/
private lemma exists_positive_zeros (hp : 0 < p) (hφ : IsExtremal p φ) :
    ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧ (∀ n, 0 < t n) ∧ (∀ n, φ (t n) = 0) ∧
      ∀ n (s : ℝ), φ s = 0 → t n < s → t (n + 1) ≤ s := by
  set S : Set ℝ := {s | 0 < s ∧ φ s = 0}
  have h0 : φ 0 ≠ 0 := by simp [hφ.2.1]
  have hfin : ∀ b, (S ∩ Iic b).Finite := fun b ↦
    (finite_realZeros_inter_Icc hφ.1.1 h0 0 b).subset fun s hs ↦ ⟨hs.1.2, hs.1.1.le, hs.2⟩
  have hunb : ∀ x, (S ∩ Ioi x).Nonempty := by
    intro x
    obtain ⟨R₀, hR₀, h⟩ := hφ.exists_zero_mem_Ioo hp one_pos
    obtain ⟨s, hs, hs0⟩ := (h (max R₀ x) (le_max_left _ _)).1
    have h1 : max R₀ x < s := hs.1
    exact ⟨s, ⟨hR₀.trans ((le_max_left _ _).trans_lt h1), hs0⟩, (le_max_right _ _).trans_lt h1⟩
  have hleast : ∀ x, ∃ y, IsLeast (S ∩ Ioi x) y := by
    intro x
    obtain ⟨y, hy⟩ := hunb x
    have hf : (S ∩ Ioi x ∩ Iic y).Finite := (hfin y).subset fun s hs ↦ ⟨hs.1.1, hs.2⟩
    obtain ⟨m, hm, hmin⟩ := hf.isCompact.exists_isLeast ⟨y, hy, le_rfl⟩
    refine ⟨m, hm.1, fun s hs ↦ ?_⟩
    rcases le_total s y with h | h
    · exact hmin ⟨hs, h⟩
    · exact hm.2.trans h
  choose next hnext using hleast
  set t : ℕ → ℝ := fun n ↦ Nat.rec (next 0) (fun _ x ↦ next x) n
  have hmem : ∀ n, t n ∈ S := by
    intro n
    cases n
    · exact (hnext 0).1.1
    · exact (hnext _).1.1
  have hmono : StrictMono t := strictMono_nat_of_lt_succ fun n ↦ (hnext (t n)).1.2
  refine ⟨t, hmono, ?_, fun n ↦ (hmem n).1, fun n ↦ (hmem n).2, fun n s hs hlt ↦
    (hnext (t n)).2 ⟨⟨(hmem n).1.trans hlt, hs⟩, hlt⟩⟩
  refine tendsto_atTop_atTop_of_monotone hmono.monotone fun b ↦ ?_
  by_contra! h
  refine (infinite_range_of_injective hmono.injective) ((hfin b).subset ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨hmem n, (h n).le⟩

/-- The lower bound between two maxima: for consecutive zeros `a < b < c`, the minimum of
`|φ / ((x - a) (x - b) (x - c))|` between two points is at one of them, so lower bounds for the two
quotients by two zeros at these points give a lower bound for `|φ|` in between. -/
private lemma le_norm_of_consecutive_zeros (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ)
    {a b c l r δ : ℝ} (hδ : 0 ≤ δ) (hδab : δ ≤ b - a) (hδbc : δ ≤ c - b) (hab : a < b)
    (hbc : b < c) (haz : φ a = 0) (hbz : φ b = 0) (hcz : φ c = 0) (hla : l < a) (hcr : c < r)
    (hZ : ∀ s : ℝ, φ s = 0 → l < s → s < r → s = a ∨ s = b ∨ s = c) {ξ₁ ξ₂ m₁ m₂ x : ℝ}
    (hξ1 : ξ₁ ∈ Icc a b) (hξ2 : ξ₂ ∈ Icc b c) (hm₁0 : 0 ≤ m₁) (hm₂0 : 0 ≤ m₂)
    (hm1 : m₁ ≤ ‖dslope (dslope φ a) b ξ₁‖) (hm2 : m₂ ≤ ‖dslope (dslope φ b) c ξ₂‖)
    (hx : x ∈ Icc ξ₁ ξ₂) :
    δ ^ 2 / 4 * (min m₁ m₂ / (c - a)) * infDist x (realZeros φ) ≤ ‖φ x‖ := by
  have habC : (a : ℂ) ≠ b := by exact_mod_cast hab.ne
  have hbcC : (b : ℂ) ≠ c := by exact_mod_cast hbc.ne
  set ψ₁ := dslope (dslope φ a) b with hψ₁
  set ψ₂ := dslope (dslope φ b) c
  set χ := dslope ψ₁ c
  have hψ₁d : Differentiable ℂ ψ₁ := differentiable_dslope (differentiable_dslope hφ.1.1 _) _
  have hψ₂d : Differentiable ℂ ψ₂ := differentiable_dslope (differentiable_dslope hφ.1.1 _) _
  have hχd : Differentiable ℂ χ := differentiable_dslope hψ₁d _
  have hχt : AnalysisToolkit.IsExpTypeLE Real.pi χ :=
    ((((hφ.1.2.1.dslope hφ.1.1 _).dslope (differentiable_dslope hφ.1.1 _) _)).dslope hψ₁d _)
  have h1 := eq_mul_dslope_dslope φ habC haz hbz
  have h2 := eq_mul_dslope_dslope φ hbcC hbz hcz
  have hψ₁c : ψ₁ c = 0 := by
    have h := h1 c
    rw [hcz] at h
    refine (mul_eq_zero.1 h.symm).resolve_left (mul_ne_zero ?_ ?_)
    · exact sub_ne_zero.2 (by exact_mod_cast (hab.trans hbc).ne')
    · exact sub_ne_zero.2 hbcC.symm
  have hψχ : ∀ z, ψ₁ z = (z - c) * χ z := fun z ↦ by
    simpa [hψ₁c] using (sub_smul_dslope ψ₁ (c : ℂ) z).symm
  have hφχ : ∀ z : ℂ, φ z = (z - a) * (z - b) * (z - c) * χ z := fun z ↦ by
    rw [h1 z, ← hψ₁, hψχ z]
    ring
  have hψ₂χ : ψ₂ = fun z ↦ (z - a) * χ z := by
    refine Continuous.ext_on ((Set.toFinite {(b : ℂ), (c : ℂ)}).countable.dense_compl ℂ)
      hψ₂d.continuous ((continuous_id.sub continuous_const).mul hχd.continuous) fun z hz ↦ ?_
    rw [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    have h : (z - b) * (z - c) * ψ₂ z = (z - b) * (z - c) * ((z - a) * χ z) := by
      rw [← h2 z, hφχ z]
      ring
    exact mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.2 hz.1) (sub_ne_zero.2 hz.2)) h
  obtain ⟨hχ0, hχm⟩ := norm_mul_norm_le_sq hp hφ hχd hχt hφχ hZ
  have hsub : Icc ξ₁ ξ₂ ⊆ Ioo l r := fun y hy ↦
    ⟨hla.trans_le (hξ1.1.trans hy.1), (hy.2.trans hξ2.2).trans_lt hcr⟩
  have hca : 0 < c - a := by linarith
  have e1 : m₁ / (c - a) ≤ ‖χ ξ₁‖ := by
    have h := hm1
    rw [hψχ, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    have h' : |ξ₁ - c| ≤ c - a := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hξ1.2])]
      linarith [hξ1.1]
    rw [div_le_iff₀ hca, mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right h' (norm_nonneg _))
  have e2 : m₂ / (c - a) ≤ ‖χ ξ₂‖ := by
    have h : m₂ ≤ ‖ψ₂ ξ₂‖ := hm2
    rw [hψ₂χ] at h
    simp only at h
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    have h' : |ξ₂ - a| ≤ c - a := by
      rw [abs_of_nonneg (by linarith [hξ2.1])]
      linarith [hξ2.2]
    rw [div_le_iff₀ hca, mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right h' (norm_nonneg _))
  have hmin : min m₁ m₂ / (c - a) ≤ ‖χ x‖ := by
    have h := min_le_of_midpoint (h := fun y : ℝ ↦ ‖χ y‖)
      hχd.continuous_comp_ofReal.norm.continuousOn
      (fun y hy ↦ norm_pos_iff.2 (hχ0 y (hsub hy)))
      (fun y z hy hz ↦ hχm y z (hsub hy) (hsub hz)) (x := x) hx
    rw [← min_div_div_right hca.le]
    exact (min_le_min e1 e2).trans h
  have hdist := infDist_mul_le (Z := realZeros φ) (x := x) (show a ∈ realZeros φ from haz) hbz hcz
    hδ hδab hδbc
  have hnorm : ‖φ x‖ = |x - a| * |x - b| * |x - c| * ‖χ x‖ := by
    rw [hφχ x]
    simp only [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have h0 : 0 ≤ min m₁ m₂ / (c - a) := div_nonneg (le_min hm₁0 hm₂0) hca.le
  refine le_trans (le_of_eq ?_) (mul_le_mul hdist hmin h0 (by positivity))
  ring

/-- If `ξ_n → ∞`, every `x ≥ ξ_N` is in some interval `[ξ_n, ξ_{n+1}]` with `n ≥ N`. -/
private lemma exists_mem_Icc_succ {ξ : ℕ → ℝ} (hξ : Tendsto ξ atTop atTop) {N : ℕ} {x : ℝ}
    (hx : ξ N ≤ x) : ∃ n ≥ N, x ∈ Icc (ξ n) (ξ (n + 1)) := by
  have hfind : ∃ k, x < ξ (N + k + 1) := by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hξ.eventually_gt_atTop x)
    exact ⟨M, hM (N + M + 1) (by omega)⟩
  refine ⟨N + Nat.find hfind, by omega, ?_, (Nat.find_spec hfind).le⟩
  rcases Nat.eq_zero_or_pos (Nat.find hfind) with h | h
  · rwa [h]
  have h' := Nat.find_min hfind (m := Nat.find hfind - 1) (by omega)
  have e : N + (Nat.find hfind - 1) + 1 = N + Nat.find hfind := by omega
  rwa [e, not_lt] at h'

/-- The zeros used in the proof of Lemma 8.3, and the passage from the maxima of
`|φ / ((x - t_n) (x - t_{n+1}))|` to a pointwise bound. -/
private lemma exists_zeros_core (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) :
    ∃ (δ : ℝ) (t : ℕ → ℝ) (N : ℕ), 0 < δ ∧ Tendsto t atTop atTop ∧
      (∀ n ≥ N, 1 / 3 < t n ∧ t (n + 2) ≤ 2 * t n ∧ t (n + 1) ≤ 2 * t n ∧ t n < t (n + 1) ∧
        t (n + 1) < t (n + 2) ∧ φ (t n) = 0 ∧ φ (t (n + 1)) = 0) ∧
      (∀ n (s : ℝ), φ s = 0 → t n < s → t (n + 1) ≤ s) ∧
      (∀ s u : ℝ, φ s = 0 → φ u = 0 → s ≠ u → δ ≤ |s - u|) ∧
      ∀ m : ℕ → ℝ, (∀ n ≥ N, 0 ≤ m n) →
        (∀ n ≥ N, ∃ ξ ∈ Icc (t n) (t (n + 1)),
          m n ≤ ‖dslope (dslope φ (t n)) (t (n + 1)) ξ‖) →
        ∃ X : ℝ, ∀ x ≥ X, ∃ n ≥ N, t n ≤ x ∧ x ≤ t (n + 2) ∧
          δ ^ 2 / 4 * (min (m n) (m (n + 1)) / (t (n + 2) - t n)) * infDist x (realZeros φ)
            ≤ ‖φ x‖ := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  obtain ⟨t, hmono, htop, hpos, hzero, hnext⟩ := exists_positive_zeros hp0 hφ
  obtain ⟨δ, hδ, hsep⟩ := hφ.uniformlyDiscrete hp
  have hsep' : ∀ s u : ℝ, φ s = 0 → φ u = 0 → s ≠ u → δ ≤ |s - u| :=
    fun s u hs hu h ↦ hsep hs hu h
  obtain ⟨R₀, -, hR₀⟩ := hφ.exists_zero_mem_Ioo hp0 (κ := 1 / 4) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (htop.eventually_gt_atTop (max R₀ (1 / 3)))
  have hgap : ∀ n ≥ N₀, t (n + 1) ≤ 5 / 4 * t n := by
    intro n hn
    obtain ⟨s, hs, hs0⟩ := (hR₀ (t n) ((le_max_left _ _).trans (hN₀ n hn).le)).1
    exact (hnext n s hs0 hs.1).trans (hs.2.le.trans_eq (by ring))
  have hcons : ∀ n, δ ≤ t (n + 1) - t n := by
    intro n
    have h := hsep' _ _ (hzero (n + 1)) (hzero n) (hmono n.lt_succ_self).ne'
    rwa [abs_of_pos (sub_pos.2 (hmono n.lt_succ_self))] at h
  set N := N₀ + 1
  have hN' : ∀ n ≥ N, 1 / 3 < t n ∧ t (n + 2) ≤ 2 * t n ∧ t (n + 1) ≤ 2 * t n ∧
      t n < t (n + 1) ∧ t (n + 1) < t (n + 2) ∧ φ (t n) = 0 ∧ φ (t (n + 1)) = 0 := by
    intro n hn
    have hn0 : N₀ ≤ n := by omega
    have h1 := hgap n hn0
    have h2 : t (n + 2) ≤ 5 / 4 * t (n + 1) := hgap (n + 1) (by omega)
    have h3 := hpos n
    exact ⟨(le_max_right _ _).trans_lt (hN₀ n hn0), by linarith, by linarith,
      hmono n.lt_succ_self, hmono (n + 1).lt_succ_self, hzero _, hzero _⟩
  refine ⟨δ, t, N, hδ, htop, hN', hnext, hsep', fun m hm0 hm ↦ ?_⟩
  have hex : ∀ n, ∃ ξ : ℝ, N ≤ n → ξ ∈ Icc (t n) (t (n + 1)) ∧
      m n ≤ ‖dslope (dslope φ (t n)) (t (n + 1)) ξ‖ := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨ξ, h⟩ := hm n hn
      exact ⟨ξ, fun _ ↦ h⟩
    · exact ⟨0, fun h ↦ absurd h hn⟩
  choose ξ hξ using hex
  have hξtop : Tendsto ξ atTop atTop :=
    tendsto_atTop_mono' _ ((eventually_ge_atTop N).mono fun n hn ↦ (hξ n hn).1.1) htop
  refine ⟨ξ N, fun x hx ↦ ?_⟩
  obtain ⟨n, hnN, hxξ⟩ := exists_mem_Icc_succ hξtop hx
  have hn1 : N ≤ n + 1 := by omega
  obtain ⟨hξ1, hm1⟩ := hξ n hnN
  obtain ⟨hξ2, hm2⟩ := hξ (n + 1) hn1
  obtain ⟨-, -, -, hab, hbc, haz, hbz⟩ := hN' n hnN
  refine ⟨n, hnN, hξ1.1.trans hxξ.1, hxξ.2.trans hξ2.2, ?_⟩
  -- the neighbouring zeros
  obtain ⟨j, hj⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  refine le_norm_of_consecutive_zeros hp hφ (l := t j) (r := t (n + 3)) hδ.le (hcons n)
    (hcons (n + 1)) hab hbc haz hbz (hzero _) (hmono (by omega)) (hmono (by omega))
    (fun s hs hsl hsr ↦ ?_) hξ1 hξ2 (hm0 n hnN) (hm0 _ hn1) hm1 hm2 hxξ
  have h3 : t n ≤ s := by
    rw [hj]
    exact hnext j s hs hsl
  rcases h3.eq_or_lt with h3 | h3
  · exact Or.inl h3.symm
  have h4 : t (n + 1) ≤ s := hnext n s hs h3
  rcases h4.eq_or_lt with h4 | h4
  · exact Or.inr (Or.inl h4.symm)
  have h5 : t (n + 2) ≤ s := hnext (n + 1) s hs h4
  rcases h5.eq_or_lt with h5 | h5
  · exact Or.inr (Or.inr h5.symm)
  exact absurd hsr (not_lt.2 (hnext (n + 2) s hs h5))

/-- The estimate of Lemma 8.3 on a half-line. -/
private lemma exists_infDist_le_atTop (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) :
    ∃ C X : ℝ, 0 < C ∧ ∀ x ≥ X,
      C * infDist x (realZeros φ) / (1 + |x|) ^ (3 + 3 / p) ≤ ‖φ x‖ := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  obtain ⟨δ, t, N, hδ, -, hN, -, -, hcore⟩ := exists_zeros_core hp hφ
  set E : ℝ := (1 / 2) ^ p / 216 / (4 / p + 1) with hE
  have hE0 : 0 < E := by positivity
  set k := E ^ p⁻¹
  have hk0 : 0 < k := Real.rpow_pos_of_pos hE0 _
  set q : ℝ := 2 * p + 3 with hq
  set m : ℕ → ℝ := fun n ↦ k * t (n + 1) ^ (-(q / p))
  have hm0 : ∀ n ≥ N, 0 ≤ m n := by
    intro n hn
    have h := hN n hn
    have : 0 < t (n + 1) := by linarith [h.1, h.2.2.2.1]
    positivity
  have hmax : ∀ n ≥ N, ∃ ξ ∈ Icc (t n) (t (n + 1)),
      m n ≤ ‖dslope (dslope φ (t n)) (t (n + 1)) ξ‖ := by
    intro n hn
    obtain ⟨h13, -, -, hab, -, haz, hbz⟩ := hN n hn
    have ha0 : 0 < t n := lt_trans (by norm_num) h13
    have hb0 : 0 < t (n + 1) := ha0.trans hab
    obtain ⟨hi, ξ, hξ, h⟩ := exists_setIntegral_psiFun_le hp hφ ha0.le hab haz hbz
    refine ⟨ξ, hξ, rpow_mul_rpow_le hp0 hE0.le hb0 (norm_nonneg _) ?_⟩
    set M := ‖dslope (dslope φ (t n)) (t (n + 1)) ξ‖ ^ p
    have hM : 0 ≤ M := Real.rpow_nonneg (norm_nonneg _) p
    have h1 := (le_setIntegral_psiFun_one hp0 hφ h13 hab hi).trans h
    have h2 : (t (n + 1) - t n) ^ (2 * p - 1) ≤ t (n + 1) ^ (2 * p - 1) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have e : t (n + 1) ^ q = t (n + 1) ^ 2 * t (n + 1) ^ (2 * p - 1) * t (n + 1) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add hb0, ← Real.rpow_add hb0]
      congr 1
      rw [hq]
      ring
    have h3 : (1 / 2) ^ p / 216 / t (n + 1) ^ 2
        ≤ (4 / p + 1) * (M * t (n + 1) ^ 2 * t (n + 1) ^ (2 * p - 1)) :=
      h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
        (mul_nonneg hM (sq_nonneg _))) (by positivity))
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hb0 _), e, hE, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (pow_pos hb0 2)] at h3
    exact h3.trans_eq (by ring)
  obtain ⟨X, hX⟩ := hcore m hm0 hmax
  refine ⟨δ ^ 2 / 4 * k * (2 : ℝ) ^ (-(3 + 3 / p)), max X 0, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨n, hn, hxl, -, h⟩ := hX x ((le_max_left _ _).trans hx)
  have hx0 : 0 ≤ x := (le_max_right _ _).trans hx
  obtain ⟨h13, h2, -, hab, hbc, -, -⟩ := hN n hn
  have ha0 : 0 < t n := lt_trans (by norm_num) h13
  have hb0 : 0 < t (n + 1) := ha0.trans hab
  have hc0 : 0 < t (n + 2) := hb0.trans hbc
  have hca : 0 < t (n + 2) - t n := by linarith
  have hq0 : 0 ≤ q / p := by positivity
  have hmin : k * t (n + 2) ^ (-(q / p)) ≤ min (m n) (m (n + 1)) := by
    refine le_min (mul_le_mul_of_nonneg_left ?_ hk0.le) le_rfl
    exact Real.rpow_le_rpow_of_nonpos hb0 hbc.le (neg_nonpos.2 hq0)
  have hγ : (2 : ℝ) ^ (-(3 + 3 / p)) * ((1 + |x|) ^ (3 + 3 / p))⁻¹
      ≤ t (n + 2) ^ (-(q / p)) / (t (n + 2) - t n) := by
    have e : t (n + 2) ^ (-(3 + 3 / p)) = t (n + 2) ^ (-(q / p)) / t (n + 2) := by
      rw [← Real.rpow_sub_one hc0.ne']
      congr 1
      rw [hq]
      field_simp
      ring
    refine le_trans ?_ (div_le_div_of_nonneg_left (Real.rpow_nonneg hc0.le _) hca
      (by linarith : t (n + 2) - t n ≤ t (n + 2)))
    rw [← e, ← Real.rpow_neg (by positivity), ← Real.mul_rpow zero_le_two (by positivity)]
    refine Real.rpow_le_rpow_of_nonpos hc0 ?_ (neg_nonpos.2 (by positivity))
    rw [abs_of_nonneg hx0]
    linarith
  refine le_trans ?_ h
  have hd : 0 ≤ infDist x (realZeros φ) := infDist_nonneg
  have key : k * ((2 : ℝ) ^ (-(3 + 3 / p)) * ((1 + |x|) ^ (3 + 3 / p))⁻¹)
      ≤ min (m n) (m (n + 1)) / (t (n + 2) - t n) := by
    refine (mul_le_mul_of_nonneg_left hγ hk0.le).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmin hca.le
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left key
    (by positivity : 0 ≤ δ ^ 2 / 4)) hd)
  ring

/-- On a compact interval `|φ|` is at least a multiple of the distance to the zeros. -/
private lemma exists_infDist_le_Icc (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) (X : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (-X) X, C * infDist x (realZeros φ) ≤ ‖φ x‖ := by
  refine isCompact_Icc.induction_on (p := fun s ↦ ∃ C : ℝ, 0 < C ∧
    ∀ x ∈ s, C * infDist x (realZeros φ) ≤ ‖φ x‖) ⟨1, one_pos, by simp⟩
    (fun s u hsu ⟨C, hC, h⟩ ↦ ⟨C, hC, fun x hx ↦ h x (hsu hx)⟩) ?_ ?_
  · rintro s u ⟨C, hC, h⟩ ⟨D, hD, h'⟩
    refine ⟨min C D, lt_min hC hD, fun x hx ↦ ?_⟩
    rcases hx with hx | hx
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) infDist_nonneg).trans (h x hx)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) infDist_nonneg).trans (h' x hx)
  intro x₀ _
  suffices h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in 𝓝 x₀, C * infDist x (realZeros φ) ≤ ‖φ x‖ by
    obtain ⟨C, hC, h⟩ := h
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, C, hC, fun x hx ↦ hx⟩
  by_cases h0 : φ x₀ = 0
  · set g : ℂ → ℂ := dslope φ x₀ with hg
    have hg0 : g x₀ ≠ 0 := by
      rw [hg, dslope_same]
      exact hφ.deriv_ne_zero hp h0
    set c := ‖g x₀‖ / 2
    have hc0 : 0 < c := half_pos (norm_pos_iff.2 hg0)
    have hgc : Continuous fun x : ℝ ↦ ‖g x‖ :=
      (differentiable_dslope hφ.1.1 _).continuous_comp_ofReal.norm
    refine ⟨c, hc0, ?_⟩
    filter_upwards [hgc.continuousAt.eventually_const_lt
      (half_lt_self (norm_pos_iff.2 hg0))] with x hx
    have e : ((x : ℂ) - x₀) * g x = φ x := by
      simpa [hg, h0] using sub_smul_dslope φ (x₀ : ℂ) x
    have hd : infDist x (realZeros φ) ≤ |x - x₀| := by
      rw [← Real.dist_eq]
      exact infDist_le_dist_of_mem h0
    rw [← e, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_comm |x - x₀|]
    exact mul_le_mul hx.le hd infDist_nonneg (norm_nonneg _)
  · set D := infDist x₀ (realZeros φ) + 1
    have hD0 : 0 < D := add_pos_of_nonneg_of_pos infDist_nonneg one_pos
    have hφ0 : 0 < ‖φ x₀‖ := norm_pos_iff.2 h0
    refine ⟨‖φ x₀‖ / 2 / D, by positivity, ?_⟩
    have h1 : ∀ᶠ x : ℝ in 𝓝 x₀, infDist x (realZeros φ) < D :=
      (continuous_infDist_pt _).continuousAt.eventually_lt_const (lt_add_one _)
    have h2 : ∀ᶠ x : ℝ in 𝓝 x₀, ‖φ x₀‖ / 2 < ‖φ x‖ :=
      hφ.1.1.continuous_comp_ofReal.norm.continuousAt.eventually_const_lt (half_lt_self hφ0)
    filter_upwards [h1, h2] with x h1 h2
    refine le_trans ?_ h2.le
    refine (mul_le_mul_of_nonneg_left h1.le (by positivity)).trans_eq ?_
    exact div_mul_cancel₀ _ hD0.ne'

/-- An estimate on the two half-lines gives it on the whole line. -/
private lemma exists_infDist_le_of_atTop (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) {γ : ℝ}
    (hγ : 0 ≤ γ) (h : ∀ ψ : ℂ → ℂ, IsExtremal p ψ → ∃ C X : ℝ, 0 < C ∧ ∀ x ≥ X,
      C * infDist x (realZeros ψ) / (1 + |x|) ^ γ ≤ ‖ψ x‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, C * infDist x (realZeros φ) / (1 + |x|) ^ γ ≤ ‖φ x‖ := by
  obtain ⟨C₁, X₁, hC₁, h₁⟩ := h φ hφ
  obtain ⟨C₂, X₂, hC₂, h₂⟩ := h _ hφ.comp_neg
  obtain ⟨C₃, hC₃, h₃⟩ := exists_infDist_le_Icc hp hφ (max X₁ X₂)
  refine ⟨min (min C₁ C₂) C₃, lt_min (lt_min hC₁ hC₂) hC₃, fun x ↦ ?_⟩
  have hd : 0 ≤ infDist x (realZeros φ) := infDist_nonneg
  have h1 : 1 ≤ (1 + |x|) ^ γ := Real.one_le_rpow (by linarith [abs_nonneg x]) hγ
  have hmono : ∀ C : ℝ, min (min C₁ C₂) C₃ ≤ C →
      min (min C₁ C₂) C₃ * infDist x (realZeros φ) / (1 + |x|) ^ γ
        ≤ C * infDist x (realZeros φ) / (1 + |x|) ^ γ := fun C hC ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hd) (by positivity)
  rcases le_or_gt (max X₁ X₂) x with hx | hx
  · exact (hmono C₁ ((min_le_left _ _).trans (min_le_left _ _))).trans
      (h₁ x ((le_max_left _ _).trans hx))
  rcases le_or_gt (max X₁ X₂) (-x) with hx' | hx'
  · have h := h₂ (-x) ((le_max_right _ _).trans hx')
    rw [infDist_realZeros_comp_neg, neg_neg, abs_neg, Complex.ofReal_neg, neg_neg] at h
    exact (hmono C₂ ((min_le_left _ _).trans (min_le_right _ _))).trans h
  · refine (hmono C₃ (min_le_right _ _)).trans ?_
    exact (div_le_self (mul_nonneg hC₃.le hd) h1).trans (h₃ x ⟨by linarith, hx.le⟩)

/-- **Lemma 8.3.** For `1/2 ≤ p < ∞`, `|φ(x)| ≥ C dist(x, Z(φ)) / (1 + |x|)^γ` on `ℝ`. -/
theorem IsExtremal.exists_infDist_le (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ x : ℝ,
      C * Metric.infDist x (realZeros φ) / (1 + |x|) ^ γ ≤ ‖φ x‖ := by
  have : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hγ : (0 : ℝ) < 3 + 3 / p := by positivity
  obtain ⟨C, hC, h⟩ := exists_infDist_le_of_atTop hp hφ hγ.le
    fun ψ hψ ↦ exists_infDist_le_atTop hp hψ
  exact ⟨C, _, hC, hγ, h⟩

/-! ### The sharper bounds for `1 ≤ p` -/

/-- For `1 ≤ p` the gaps between the zeros are bounded, and the maxima of
`|φ / ((x - t_n) (x - t_{n+1}))|` are controlled by the integral of `Ψ` outside `[t_n, t_{n+1}]`. -/
private lemma exists_zeros_of_one_le (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    ∃ (δ : ℝ) (t : ℕ → ℝ) (N : ℕ) (D : ℝ), 0 < δ ∧ 0 < D ∧ Tendsto t atTop atTop ∧
      (∀ n ≥ N, 1 / 3 < t n ∧ t (n + 2) ≤ 2 * t n ∧ t (n + 1) ≤ 2 * t n ∧ t n < t (n + 1) ∧
        t (n + 1) < t (n + 2) ∧ t (n + 2) - t n ≤ D) ∧
      (∀ n ≥ N, ∀ E : ℝ, 0 ≤ E →
        (∀ (_ : IntegrableOn (psiFun p φ (t n) (t (n + 1))) (Icc (t n) (t (n + 1)))ᶜ),
          E / t (n + 1) ^ 2 ≤ ∫ x in (Icc (t n) (t (n + 1)))ᶜ, psiFun p φ (t n) (t (n + 1)) x) →
        ∃ ξ ∈ Icc (t n) (t (n + 1)),
          (E / D) ^ p⁻¹ * t (n + 1) ^ (-(4 / p)) ≤ ‖dslope (dslope φ (t n)) (t (n + 1)) ξ‖) ∧
      ∀ m : ℕ → ℝ, (∀ n ≥ N, 0 ≤ m n) →
        (∀ n ≥ N, ∃ ξ ∈ Icc (t n) (t (n + 1)),
          m n ≤ ‖dslope (dslope φ (t n)) (t (n + 1)) ξ‖) →
        ∃ X : ℝ, ∀ x ≥ X, ∃ n ≥ N, t n ≤ x ∧ x ≤ t (n + 2) ∧
          δ ^ 2 / 4 * (min (m n) (m (n + 1)) / D) * infDist x (realZeros φ) ≤ ‖φ x‖ := by
  have hp0 : 0 < p := by linarith
  have hp2 : 1 / 2 ≤ p := by linarith
  obtain ⟨δ, t, N, hδ, htop, hN, hnext, -, hcore⟩ := exists_zeros_core hp2 hφ
  obtain ⟨L, hL, hdense⟩ := hφ.uniformlyDense hp
  have hgap : ∀ n, t (n + 1) - t n ≤ δ / 2 + L := by
    intro n
    obtain ⟨s, hs0, hs⟩ := hdense (t n + δ / 2)
    have := hnext n s hs0 (lt_of_lt_of_le (by linarith) hs.1)
    linarith [hs.2]
  set G := δ / 2 + L
  have hG0 : 0 < G := by positivity
  set D := 2 * G + (4 / p + 1) * G ^ (2 * p - 1)
  have : 0 < G ^ (2 * p - 1) := Real.rpow_pos_of_pos hG0 _
  have h4p : 0 < 4 / p + 1 := by positivity
  have hD0 : 0 < D := by positivity
  have hD1 : 2 * G ≤ D := le_add_of_nonneg_right (by positivity)
  have hD2 : (4 / p + 1) * G ^ (2 * p - 1) ≤ D := le_add_of_nonneg_left (by positivity)
  refine ⟨δ, t, N, D, hδ, hD0, htop, fun n hn ↦ ?_, fun n hn E hE h ↦ ?_, fun m hm0 hm ↦ ?_⟩
  · obtain ⟨h13, h2, h1, hab, hbc, -, -⟩ := hN n hn
    have := hgap n
    have : t (n + 2) - t (n + 1) ≤ G := hgap (n + 1)
    exact ⟨h13, h2, h1, hab, hbc, by linarith⟩
  · obtain ⟨h13, -, -, hab, -, haz, hbz⟩ := hN n hn
    have ha0 : 0 < t n := lt_trans (by norm_num) h13
    have hb0 : 0 < t (n + 1) := ha0.trans hab
    obtain ⟨hi, ξ, hξ, h'⟩ := exists_setIntegral_psiFun_le hp2 hφ ha0.le hab haz hbz
    refine ⟨ξ, hξ, rpow_mul_rpow_le hp0 (div_nonneg hE hD0.le) hb0 (norm_nonneg _) ?_⟩
    set M := ‖dslope (dslope φ (t n)) (t (n + 1)) ξ‖ ^ p
    have hM : 0 ≤ M := Real.rpow_nonneg (norm_nonneg _) p
    have h1 := (h hi).trans h'
    have h2 : (t (n + 1) - t n) ^ (2 * p - 1) ≤ G ^ (2 * p - 1) :=
      Real.rpow_le_rpow (by linarith) (hgap n) (by linarith)
    have h3 : E / t (n + 1) ^ 2 ≤ D * (M * t (n + 1) ^ 2) := by
      refine h1.trans ?_
      have h4 : (4 / p + 1) * (t (n + 1) - t n) ^ (2 * p - 1) ≤ D :=
        (mul_le_mul_of_nonneg_left h2 h4p.le).trans hD2
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h4 (mul_nonneg hM (sq_nonneg _)))
      ring
    have e : t (n + 1) ^ (4 : ℝ) = t (n + 1) ^ 2 * t (n + 1) ^ 2 := by
      rw [← pow_add, ← Real.rpow_natCast]
      norm_num
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hb0 _), e, div_le_iff₀ hD0]
    rw [div_le_iff₀ (pow_pos hb0 2)] at h3
    exact h3.trans_eq (by ring)
  · obtain ⟨X, hX⟩ := hcore m hm0 hm
    refine ⟨X, fun x hx ↦ ?_⟩
    obtain ⟨n, hn, hxl, hxr, h⟩ := hX x hx
    refine ⟨n, hn, hxl, hxr, le_trans ?_ h⟩
    obtain ⟨-, -, -, hab, hbc, -, -⟩ := hN n hn
    have hca : t (n + 2) - t n ≤ D := by
      have := hgap n
      have : t (n + 2) - t (n + 1) ≤ G := hgap (n + 1)
      linarith
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (le_min (hm0 n hn) (hm0 _ (by omega))) (by linarith) hca)
      (by positivity)) infDist_nonneg

/-- (8.4) on a half-line. -/
private lemma exists_infDist_le_atTop_of_one_le (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    ∃ C X : ℝ, 0 < C ∧ ∀ x ≥ X,
      C * infDist x (realZeros φ) / (1 + |x|) ^ (4 / p) ≤ ‖φ x‖ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨δ, t, N, D, hδ, hD, -, hN, hmaxi, hcore⟩ := exists_zeros_of_one_le hp hφ
  set E : ℝ := (1 / 2) ^ p / 216
  have hE0 : 0 < E := by positivity
  set k := (E / D) ^ p⁻¹
  have hk0 : 0 < k := Real.rpow_pos_of_pos (div_pos hE0 hD) _
  set m : ℕ → ℝ := fun n ↦ k * t (n + 1) ^ (-(4 / p))
  have hm0 : ∀ n ≥ N, 0 ≤ m n := by
    intro n hn
    have h := hN n hn
    have : 0 < t (n + 1) := by linarith [h.1, h.2.2.2.1]
    positivity
  have hmax : ∀ n ≥ N, ∃ ξ ∈ Icc (t n) (t (n + 1)),
      m n ≤ ‖dslope (dslope φ (t n)) (t (n + 1)) ξ‖ := fun n hn ↦
    hmaxi n hn E hE0.le fun hi ↦
      le_setIntegral_psiFun_one hp0 hφ (hN n hn).1 (hN n hn).2.2.2.1 hi
  obtain ⟨X, hX⟩ := hcore m hm0 hmax
  refine ⟨δ ^ 2 / 4 * (k / D) * (2 : ℝ) ^ (-(4 / p)), max X 0, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨n, hn, hxl, -, h⟩ := hX x ((le_max_left _ _).trans hx)
  have hx0 : 0 ≤ x := (le_max_right _ _).trans hx
  obtain ⟨h13, h2, -, hab, hbc, -⟩ := hN n hn
  have ha0 : 0 < t n := lt_trans (by norm_num) h13
  have hb0 : 0 < t (n + 1) := ha0.trans hab
  have hc0 : 0 < t (n + 2) := hb0.trans hbc
  have h4 : 0 ≤ 4 / p := by positivity
  have hmin : k * t (n + 2) ^ (-(4 / p)) ≤ min (m n) (m (n + 1)) := by
    refine le_min (mul_le_mul_of_nonneg_left ?_ hk0.le) le_rfl
    exact Real.rpow_le_rpow_of_nonpos hb0 hbc.le (neg_nonpos.2 h4)
  have hγ : (2 : ℝ) ^ (-(4 / p)) * ((1 + |x|) ^ (4 / p))⁻¹ ≤ t (n + 2) ^ (-(4 / p)) := by
    rw [← Real.rpow_neg (by positivity), ← Real.mul_rpow zero_le_two (by positivity)]
    refine Real.rpow_le_rpow_of_nonpos hc0 ?_ (neg_nonpos.2 h4)
    rw [abs_of_nonneg hx0]
    linarith
  have key : k * ((2 : ℝ) ^ (-(4 / p)) * ((1 + |x|) ^ (4 / p))⁻¹) ≤ min (m n) (m (n + 1)) :=
    (mul_le_mul_of_nonneg_left hγ hk0.le).trans hmin
  refine le_trans ?_ h
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right key hD.le) (by positivity : 0 ≤ δ ^ 2 / 4))
    (infDist_nonneg (x := x) (s := realZeros φ)))
  ring

/-- (8.4): for `1 ≤ p < ∞` one can take `γ = 4/p`. -/
theorem IsExtremal.exists_infDist_le_of_one_le (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      C * Metric.infDist x (realZeros φ) / (1 + |x|) ^ (4 / p) ≤ ‖φ x‖ := by
  have : 0 < p := by linarith
  exact exists_infDist_le_of_atTop (by linarith) hφ (by positivity)
    fun ψ hψ ↦ exists_infDist_le_atTop_of_one_le hp hψ

/-- `∫_{-R}^{R} x² |φ|^p` is monotone in `R`. -/
private lemma monotone_sqInt (hp : 0 < p) (hφ : IsExtremal p φ) : Monotone (sqInt p φ) :=
  fun _ _ hab ↦ setIntegral_mono_set (continuous_sq_mul hp hφ).integrableOn_Icc
    (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    (.of_forall (Icc_subset_Icc (neg_le_neg hab) hab))

/-- `∫_{-R}^{R} x² |φ|^p → ∞` for `1 ≤ p` (Corollary 3.7). -/
private lemma tendsto_sqInt (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    Tendsto (sqInt p φ) atTop atTop := by
  have hp0 : 0 < p := by linarith
  have hc := continuous_sq_mul hp0 hφ
  have hnn : ∀ x : ℝ, 0 ≤ x ^ 2 * ‖φ x‖ ^ p := fun x ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  refine tendsto_atTop_atTop_of_monotone (monotone_sqInt hp0 hφ) fun B ↦ ?_
  by_contra! h
  have hint : Integrable fun x : ℝ ↦ x ^ 2 * ‖φ x‖ ^ p := by
    refine integrable_of_intervalIntegral_norm_bounded (μ := volume) (l := atTop)
      (a := fun R : ℝ ↦ -R) (b := fun R ↦ R) B (fun _ ↦ hc.integrableOn_Ioc)
      tendsto_neg_atTop_atBot tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    simp only [Real.norm_of_nonneg (hnn _)]
    exact (h R).le
  have htop := hφ.lintegral_sq_mul_eq_top hp
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)] at htop
  exact ENNReal.ofReal_ne_top htop

/-- (8.5) on a half-line. -/
private lemma tendsto_infDist_div_atTop (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    Tendsto (fun x : ℝ ↦ infDist x (realZeros φ) / ‖φ x‖ / (1 + |x|) ^ (4 / p)) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨δ, t, N, D, hδ, hD, -, hN, hmaxi, hcore⟩ := exists_zeros_of_one_le hp hφ
  have hJ0 : ∀ R, 0 ≤ sqInt p φ R := fun R ↦ integral_nonneg fun x ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hJm := monotone_sqInt hp0 hφ
  set m : ℕ → ℝ := fun n ↦ (sqInt p φ (t n / 2) / 4 / D) ^ p⁻¹ * t (n + 1) ^ (-(4 / p))
  have hm0 : ∀ n ≥ N, 0 ≤ m n := by
    intro n hn
    have h := hN n hn
    have : 0 < t (n + 1) := by linarith [h.1, h.2.2.2.1]
    have := hJ0 (t n / 2)
    positivity
  have hmax : ∀ n ≥ N, ∃ ξ ∈ Icc (t n) (t (n + 1)),
      m n ≤ ‖dslope (dslope φ (t n)) (t (n + 1)) ξ‖ := fun n hn ↦
    hmaxi n hn _ (div_nonneg (hJ0 _) (by norm_num)) fun hi ↦
      le_setIntegral_psiFun_two hp0 hφ (lt_trans (by norm_num) (hN n hn).1) (hN n hn).2.2.2.1 hi
  obtain ⟨X, hX⟩ := hcore m hm0 hmax
  set c : ℝ := δ ^ 2 / 4 * (2 : ℝ) ^ (-(4 / p)) / D with hc
  have hc0 : 0 < c := by positivity
  set g : ℝ → ℝ := fun x ↦ (sqInt p φ (x / 4) / 4 / D) ^ p⁻¹
  have hgtop : Tendsto g atTop atTop := by
    refine (tendsto_rpow_atTop (inv_pos.2 hp0)).comp ?_
    refine Tendsto.atTop_div_const hD (Tendsto.atTop_div_const (by norm_num) ?_)
    exact (tendsto_sqInt hp hφ).comp (tendsto_id.atTop_div_const (by norm_num))
  have hbound : ∀ᶠ x in atTop,
      infDist x (realZeros φ) / ‖φ x‖ / (1 + |x|) ^ (4 / p) ≤ (c * g x)⁻¹ := by
    filter_upwards [eventually_ge_atTop X, eventually_ge_atTop 0,
      hgtop.eventually_gt_atTop 0] with x hxX hx0 hgx
    obtain ⟨n, hn, hxl, hxr, h⟩ := hX x hxX
    obtain ⟨h13, h2, -, hab, hbc, -⟩ := hN n hn
    have ha0 : 0 < t n := lt_trans (by norm_num) h13
    have hb0 : 0 < t (n + 1) := ha0.trans hab
    have hc0' : 0 < t (n + 2) := hb0.trans hbc
    have h4 : 0 ≤ 4 / p := by positivity
    have hgn : ∀ j : ℕ, x / 4 ≤ t j / 2 → g x ≤ (sqInt p φ (t j / 2) / 4 / D) ^ p⁻¹ := by
      intro j hj
      refine Real.rpow_le_rpow (div_nonneg (div_nonneg (hJ0 _) (by norm_num)) hD.le) ?_
        (inv_nonneg.2 hp0.le)
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hJm hj) (by norm_num)) hD.le
    have hmin : g x * t (n + 2) ^ (-(4 / p)) ≤ min (m n) (m (n + 1)) := by
      have h1 : x / 4 ≤ t n / 2 := by linarith
      have h1' : x / 4 ≤ t (n + 1) / 2 := by linarith
      refine le_min (mul_le_mul (hgn n h1) ?_ (Real.rpow_nonneg hc0'.le _)
        (hgx.le.trans (hgn n h1))) (mul_le_mul_of_nonneg_right (hgn (n + 1) h1')
          (Real.rpow_nonneg hc0'.le _))
      exact Real.rpow_le_rpow_of_nonpos hb0 hbc.le (neg_nonpos.2 h4)
    have hγ : (2 : ℝ) ^ (-(4 / p)) * ((1 + |x|) ^ (4 / p))⁻¹ ≤ t (n + 2) ^ (-(4 / p)) := by
      rw [← Real.rpow_neg (by positivity), ← Real.mul_rpow zero_le_two (by positivity)]
      refine Real.rpow_le_rpow_of_nonpos hc0' ?_ (neg_nonpos.2 h4)
      rw [abs_of_nonneg hx0]
      linarith
    have key : g x * ((2 : ℝ) ^ (-(4 / p)) * ((1 + |x|) ^ (4 / p))⁻¹) ≤ min (m n) (m (n + 1)) :=
      (mul_le_mul_of_nonneg_left hγ hgx.le).trans hmin
    have main : c * g x * infDist x (realZeros φ) / (1 + |x|) ^ (4 / p) ≤ ‖φ x‖ := by
      refine le_trans ?_ h
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right key hD.le) (by positivity : 0 ≤ δ ^ 2 / 4))
        (infDist_nonneg (x := x) (s := realZeros φ)))
      rw [hc]
      ring
    have hw : 0 < (1 + |x|) ^ (4 / p) := by positivity
    have hcg : 0 < c * g x := mul_pos hc0 hgx
    rcases eq_or_lt_of_le (norm_nonneg (φ x)) with h0 | h0
    · rw [← h0, div_zero, zero_div]
      exact inv_nonneg.2 hcg.le
    rw [div_le_iff₀ hw, div_le_iff₀ h0, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hcg]
    rw [div_le_iff₀ hw] at main
    linarith
  refine squeeze_zero' (.of_forall fun x ↦ ?_) hbound ?_
  · exact div_nonneg (div_nonneg infDist_nonneg (norm_nonneg _)) (Real.rpow_nonneg
      (by positivity) _)
  · exact (hgtop.const_mul_atTop hc0).inv_tendsto_atTop

/-- (8.5): `dist(x, Z(φ)) / |φ(x)| = o((1 + |x|)^{4/p})` as `x → ±∞`, for `1 ≤ p < ∞`. -/
theorem IsExtremal.tendsto_infDist_div (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    Tendsto (fun x : ℝ ↦ Metric.infDist x (realZeros φ) / ‖φ x‖ / (1 + |x|) ^ (4 / p))
      (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  refine ⟨?_, tendsto_infDist_div_atTop hp hφ⟩
  have h := (tendsto_infDist_div_atTop hp hφ.comp_neg).comp tendsto_neg_atBot_atTop
  refine h.congr fun x ↦ ?_
  simp only [Function.comp_apply, infDist_realZeros_comp_neg, neg_neg, abs_neg,
    Complex.ofReal_neg]

/-! ### Theorem 8.1 -/

/-- `|Φ| = |φ|^{p-1} / ‖φ‖_p^p`, also at the zeros. -/
private lemma norm_dualFun (hp : p ∈ Ico (1 / 2 : ℝ) 1) (hφ : IsExtremal p φ) (x : ℝ) :
    ‖dualFun p φ x‖ = ‖φ x‖ ^ (p - 1) / normPow p φ := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have hN : 0 < normPow p φ := normPow_pos hp0 hφ.1 (by simp [hφ.2.1])
  rw [dualFun, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hN.le),
    div_mul_eq_mul_div]
  congr 1
  rcases eq_or_lt_of_le (norm_nonneg (φ x)) with h | h
  · rw [← h, mul_zero, Real.zero_rpow (by linarith [hp.2] : p - 1 ≠ 0)]
  · rw [← Real.rpow_add_one h.ne']
    congr 1
    ring

/-- `|Φ|` is measurable on `ℝ`. -/
private lemma measurable_norm_dualFun (hp : p ∈ Ico (1 / 2 : ℝ) 1) (hφ : IsExtremal p φ) :
    Measurable fun x : ℝ ↦ ‖dualFun p φ x‖ := by
  simp only [norm_dualFun hp hφ]
  exact (hφ.1.1.continuous_comp_ofReal.norm.measurable.pow_const _).div_const _

/-- **Theorem 8.1**, first part: for `1/2 ≤ p < 1`, `Φ` is a tempered distribution, since it is
integrable with a weight `(1 + |x|)^{-N}`. -/
theorem IsExtremal.exists_integrable_dualFun_mul (hp : p ∈ Ico (1 / 2 : ℝ) 1)
    (hφ : IsExtremal p φ) :
    ∃ N : ℕ, Integrable fun x : ℝ ↦ ‖dualFun p φ x‖ * ((1 + |x|) ^ N)⁻¹ := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have hp1 : p - 1 < 0 := by linarith [hp.2]
  obtain ⟨C, γ, hC, -, h⟩ := hφ.exists_infDist_le hp.1
  obtain ⟨δ, hδ, hsep⟩ := hφ.uniformlyDiscrete hp.1
  have hne : (realZeros φ).Nonempty := by
    obtain ⟨t, -, -, -, hz, -⟩ := exists_positive_zeros hp0 hφ
    exact ⟨t 0, hz 0⟩
  have hcl : IsClosed (realZeros φ) := isClosed_realZeros hφ.1.1
  have hN : 0 < normPow p φ := normPow_pos hp0 hφ.1 (by simp [hφ.2.1])
  obtain ⟨M, hM⟩ := exists_nat_ge (γ * (1 - p) + 2)
  refine ⟨M, ?_⟩
  refine ((integrable_infDist_rpow hp0 hp.2 hδ hsep hne hcl).const_mul
    (C ^ (p - 1) / normPow p φ)).mono' ?_ (.of_forall fun x ↦ ?_)
  · exact ((measurable_norm_dualFun hp hφ).mul (by fun_prop)).aestronglyMeasurable
  have hw : 0 < 1 + |x| := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity)), norm_dualFun hp hφ]
  rcases eq_or_lt_of_le (norm_nonneg (φ x)) with h0 | h0
  · rw [← h0, Real.zero_rpow hp1.ne, zero_div, zero_mul]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hC.le _) hN.le)
      (mul_nonneg (Real.rpow_nonneg infDist_nonneg _) (by positivity))
  have hd : 0 < infDist x (realZeros φ) := by
    refine (hcl.notMem_iff_infDist_pos hne).1 fun hx ↦ ?_
    have : φ x = 0 := hx
    rw [this, norm_zero] at h0
    exact lt_irrefl _ h0
  have h1 : ‖φ x‖ ^ (p - 1) ≤ (C * infDist x (realZeros φ) / (1 + |x|) ^ γ) ^ (p - 1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (h x) hp1.le
  have h2 : (C * infDist x (realZeros φ) / (1 + |x|) ^ γ) ^ (p - 1)
      = C ^ (p - 1) * infDist x (realZeros φ) ^ (p - 1) * (1 + |x|) ^ (γ * (1 - p)) := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hC.le hd.le,
      ← Real.rpow_mul hw.le, div_eq_mul_inv, ← Real.rpow_neg hw.le]
    congr 2
    ring
  have h3 : (1 + |x|) ^ (γ * (1 - p)) * ((1 + |x|) ^ M)⁻¹ ≤ ((1 + |x|) ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (1 + |x|) 2, ← Real.rpow_neg hw.le,
      ← Real.rpow_neg hw.le, ← Real.rpow_add hw]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x]) ?_
    push_cast
    linarith
  rw [h2] at h1
  have h4 : 0 ≤ C ^ (p - 1) * infDist x (realZeros φ) ^ (p - 1) := by positivity
  calc ‖φ x‖ ^ (p - 1) / normPow p φ * ((1 + |x|) ^ M)⁻¹
      ≤ C ^ (p - 1) * infDist x (realZeros φ) ^ (p - 1) * (1 + |x|) ^ (γ * (1 - p))
          / normPow p φ * ((1 + |x|) ^ M)⁻¹ := by gcongr
    _ = C ^ (p - 1) * infDist x (realZeros φ) ^ (p - 1) / normPow p φ *
          ((1 + |x|) ^ (γ * (1 - p)) * ((1 + |x|) ^ M)⁻¹) := by ring
    _ ≤ C ^ (p - 1) * infDist x (realZeros φ) ^ (p - 1) / normPow p φ * ((1 + |x|) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left h3 (div_nonneg h4 hN.le)
    _ = _ := by ring

/-- The first variation: for `g ∈ PW^p` with `g(0) = 0`, the real part of `∫ |φ|^{p-2} φ g`
vanishes. -/
private lemma integral_re_eq_zero (hp : 0 < p) (hp1 : p ≤ 1) (hφ : IsExtremal p φ) {g : ℂ → ℂ}
    (hg : g ∈ PW p) (hg0 : g 0 = 0)
    (hint : Integrable fun x : ℝ ↦ ‖g x‖ * ‖φ x‖ ^ (p - 1)) :
    ∫ x : ℝ, ‖φ x‖ ^ (p - 2) * (conj (φ x) * g x).re = 0 := by
  have hae : ∀ᵐ x : ℝ, φ x ≠ 0 :=
    (countable_realZeros hφ.1.1 (by simp [hφ.2.1])).ae_notMem volume
  set F : ℝ → ℝ := fun ε ↦ ∫ x : ℝ, ‖φ x + ε * g x‖ ^ p with hF
  have hmem : ∀ ε : ℝ, φ + (ε : ℂ) • g ∈ PW p := fun ε ↦
    Submodule.add_mem _ hφ.1 (Submodule.smul_mem _ _ hg)
  have hFi : ∀ ε : ℝ, Integrable fun x : ℝ ↦ ‖φ x + ε * g x‖ ^ p := fun ε ↦ by
    simpa using integrable_norm_rpow_of_mem_PW hp (hmem ε)
  have hF0 : F 0 = normPow p φ := by simp [hF, normPow]
  have hmin : IsMinOn F univ 0 := by
    intro ε _
    have h := hφ.2.2 _ (hmem ε) (by simp [hφ.2.1, hg0])
    simp only [mem_ofPred_eq, hF0]
    simpa [normPow, hF] using h
  set F' : ℝ := ∫ x : ℝ, p * ‖φ x‖ ^ (p - 2) * (conj (φ x) * g x).re
  have hder : HasDerivAt F F' 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have e : ∀ ε : ℝ, slope F 0 ε = ∫ x : ℝ, slope (fun ε : ℝ ↦ ‖φ x + ε * g x‖ ^ p) 0 ε := by
      intro ε
      simp only [slope_def_field, hF]
      rw [integral_div, integral_sub (hFi ε) (hFi 0)]
    rw [funext e]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ ‖g x‖ * ‖φ x‖ ^ (p - 1)) (.of_forall fun ε ↦ ?_) ?_ hint ?_
    · simp only [slope_def_field]
      exact (((hFi ε).sub (hFi 0)).div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := hε
      filter_upwards [hae] with x hx
      rw [slope_def_field, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, Real.norm_eq_abs,
        abs_div, div_le_iff₀ (abs_pos.2 hε0)]
      refine (abs_norm_add_rpow_sub_le hp hp1 hx _).trans_eq ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      ring
    · filter_upwards [hae] with x hx
      exact hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_norm_add_rpow hx _ p)
  have h0 := (hmin.isLocalMin univ_mem).hasDerivAt_eq_zero hder
  simp only [F', mul_assoc, integral_const_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left hp.ne'

/-- The product `|f| |φ|^{p-1}` is integrable if `f` is a Schwartz function on `ℝ`. -/
private lemma integrable_norm_mul_rpow_of_schwartz (hp : p ∈ Ico (1 / 2 : ℝ) 1)
    (hφ : IsExtremal p φ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (g : SchwartzMap ℝ ℂ)
    (hg : ∀ x : ℝ, f x = g x) : Integrable fun x : ℝ ↦ ‖f x‖ * ‖φ x‖ ^ (p - 1) := by
  obtain ⟨M, hM⟩ := hφ.exists_integrable_dualFun_mul hp
  set S := 2 ^ M * (Finset.Iic (M, 0)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) g
  have hfS : ∀ x : ℝ, ‖f x‖ ≤ S * ((1 + |x|) ^ M)⁻¹ := by
    intro x
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M, 0)) le_rfl le_rfl g x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, ← hg] at h
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h
  refine (hM.const_mul (S * normPow p φ)).mono' ?_ (.of_forall fun x ↦ ?_)
  · exact (hf.continuous_comp_ofReal.norm.measurable.mul
      (hφ.1.1.continuous_comp_ofReal.norm.measurable.pow_const _)).aestronglyMeasurable
  · have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
    have hN : 0 < normPow p φ := normPow_pos hp0 hφ.1 (by simp [hφ.2.1])
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)),
      norm_dualFun hp hφ]
    refine (mul_le_mul_of_nonneg_right (hfS x) (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
    field_simp

/-- The first variation for complex functions: for `k ∈ PW^p` with `k(0) = 0`, the integral
`∫ |φ|^{p-2} φ k` vanishes. -/
private lemma integral_rpow_mul_eq_zero (hp : 0 < p) (hp1 : p ≤ 1) (hφ : IsExtremal p φ)
    {k : ℂ → ℂ} (hk : k ∈ PW p) (hk0 : k 0 = 0)
    (hki : Integrable fun x : ℝ ↦ ‖k x‖ * ‖φ x‖ ^ (p - 1)) :
    Integrable (fun x : ℝ ↦ ((‖φ x‖ ^ (p - 2) : ℝ) : ℂ) * (φ x * k x)) ∧
      ∫ x : ℝ, ((‖φ x‖ ^ (p - 2) : ℝ) : ℂ) * (φ x * k x) = 0 := by
  have hreal : ∀ x : ℝ, conj (φ x) = φ x := fun x ↦
    Complex.conj_eq_iff_im.2 (hφ.im_ofReal_eq_zero hp x)
  set w : ℝ → ℂ := fun x ↦ ((‖φ x‖ ^ (p - 2) : ℝ) : ℂ) * (φ x * k x) with hw
  have hwn : ∀ x, ‖w x‖ ≤ ‖k x‖ * ‖φ x‖ ^ (p - 1) := by
    intro x
    rw [hw, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases eq_or_lt_of_le (norm_nonneg (φ x)) with h | h
    · rw [← h, zero_mul, mul_zero]
      exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg le_rfl _)
    · have e : ‖φ x‖ ^ (p - 2) * ‖φ x‖ = ‖φ x‖ ^ (p - 1) := by
        rw [← Real.rpow_add_one h.ne']
        congr 1
        ring
      rw [← mul_assoc, e, mul_comm]
  have hwm : Measurable w :=
    (Complex.measurable_ofReal.comp (hφ.1.1.continuous_comp_ofReal.norm.measurable.pow_const _)).mul
      (hφ.1.1.continuous_comp_ofReal.measurable.mul hk.1.continuous_comp_ofReal.measurable)
  have hwi : Integrable w := hki.mono' hwm.aestronglyMeasurable (.of_forall hwn)
  have hre : ∫ x, (w x).re = 0 := by
    refine Eq.trans ?_ (integral_re_eq_zero hp hp1 hφ hk hk0 hki)
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hw, hreal, Complex.re_ofReal_mul]
  have him : ∫ x, (w x).im = 0 := by
    have hIm : Complex.I • k ∈ PW p := Submodule.smul_mem _ _ hk
    have h := integral_re_eq_zero hp hp1 hφ hIm (by simp [hk0]) (by simpa [norm_smul] using hki)
    have e : ∫ x : ℝ, ‖φ x‖ ^ (p - 2) * (conj (φ x) * (Complex.I • k) x).re
        = -∫ x, (w x).im := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [hw, hreal, Pi.smul_apply, smul_eq_mul, mul_left_comm _ Complex.I,
        Complex.I_mul_re, Complex.im_ofReal_mul, mul_neg]
    rw [e, neg_eq_zero] at h
    exact h
  have h1 := integral_re hwi
  have h2 := integral_im hwi
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at h1 h2
  exact ⟨hwi, Complex.ext (h1.symm.trans hre) (h2.symm.trans him)⟩

/-- **Theorem 8.1.** For `1/2 ≤ p < 1`, `f(0) = ∫ f Φ` for every function `f` in `PW²` whose
restriction to `ℝ` is a Schwartz function. -/
theorem IsExtremal.integral_mul_dualFun_of_schwartz (hp : p ∈ Ico (1 / 2 : ℝ) 1)
    (hφ : IsExtremal p φ) {f : ℂ → ℂ} (hf : f ∈ PW 2) (g : SchwartzMap ℝ ℂ)
    (hg : ∀ x : ℝ, f x = g x) : ∫ x : ℝ, f x * dualFun p φ x = f 0 := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have hN : 0 < normPow p φ := normPow_pos hp0 hφ.1 (by simp [hφ.2.1])
  have hfm : f ∈ PW p := by
    refine ⟨hf.1, hf.2.1, ?_⟩
    have e : (fun x : ℝ ↦ f x) = g := funext hg
    rw [e]
    exact SchwartzMap.memLp g (ENNReal.ofReal p) (ENNReal.ofReal_pos.2 hp0).ne'
  have hfi := integrable_norm_mul_rpow_of_schwartz hp hφ hf.1 g hg
  have hφp : ∀ x : ℝ, ‖φ x‖ * ‖φ x‖ ^ (p - 1) = ‖φ x‖ ^ p := by
    intro x
    rcases eq_or_lt_of_le (norm_nonneg (φ x)) with h | h
    · rw [← h, zero_mul, Real.zero_rpow hp0.ne']
    · rw [Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne']
  set k : ℂ → ℂ := f - f 0 • φ with hk
  have hkm : k ∈ PW p := Submodule.sub_mem _ hfm (Submodule.smul_mem _ _ hφ.1)
  have hk0 : k 0 = 0 := by simp [hk, hφ.2.1]
  have hki : Integrable fun x : ℝ ↦ ‖k x‖ * ‖φ x‖ ^ (p - 1) := by
    refine (hfi.add ((integrable_norm_rpow_of_mem_PW hp0 hφ.1).const_mul ‖f 0‖)).mono' ?_
      (.of_forall fun x ↦ ?_)
    · exact (hkm.1.continuous_comp_ofReal.norm.measurable.mul
        (hφ.1.1.continuous_comp_ofReal.norm.measurable.pow_const _)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
      simp only [Pi.add_apply, ← hφp]
      rw [← mul_assoc, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
      rw [← norm_mul]
      exact norm_sub_le _ _
  obtain ⟨hwi, hw0⟩ := integral_rpow_mul_eq_zero hp0 hp.2.le hφ hkm hk0 hki
  set w : ℝ → ℂ := fun x ↦ ((‖φ x‖ ^ (p - 2) : ℝ) : ℂ) * (φ x * k x) with hw
  have hreal : ∀ x : ℝ, conj (φ x) = φ x := fun x ↦
    Complex.conj_eq_iff_im.2 (hφ.im_ofReal_eq_zero hp0 x)
  have hφi := integrable_norm_rpow_of_mem_PW hp0 hφ.1
  have e : ∀ x : ℝ, f x * dualFun p φ x
      = ((normPow p φ : ℂ))⁻¹ * (w x + f 0 * ((‖φ x‖ ^ p : ℝ) : ℂ)) := by
    intro x
    have h2 : ((‖φ x‖ ^ (p - 2) : ℝ) : ℂ) * (φ x * φ x) = ((‖φ x‖ ^ p : ℝ) : ℂ) := by
      have h3 : φ x * φ x = ((‖φ x‖ ^ 2 : ℝ) : ℂ) := by
        nth_rw 1 [← hreal x]
        rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [h3, ← Complex.ofReal_mul]
      congr 1
      rcases eq_or_lt_of_le (norm_nonneg (φ x)) with h | h
      · rw [← h, Real.zero_rpow hp0.ne', zero_pow two_ne_zero, mul_zero]
      · rw [← Real.rpow_natCast, ← Real.rpow_add h]
        congr 1
        push_cast
        ring
    have h4 : f x = k x + f 0 * φ x := by simp [hk]
    rw [dualFun, hw, ← h2, h4, Complex.ofReal_div]
    ring
  have h5 : Integrable fun x : ℝ ↦ f 0 * ((‖φ x‖ ^ p : ℝ) : ℂ) := hφi.ofReal.const_mul _
  simp only [e]
  rw [integral_const_mul, integral_add hwi h5, hw0, zero_add,
    integral_const_mul, integral_complex_ofReal, ← normPow, mul_comm (f 0), inv_mul_cancel_left₀]
  exact Complex.ofReal_ne_zero.2 hN.ne'

end PointEval
