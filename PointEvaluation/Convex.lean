/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.ConvexAux
public import PointEvaluation.Variation

/-!
# Consequences of convexity (Section 3.2)
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal SchwartzMap FourierTransform

namespace PointEval

variable {p q : ℝ} {φ ψ f : ℂ → ℂ}

/-- The midpoint of two extremal functions is extremal, and there is pointwise equality in the
convexity inequality. -/
private lemma midpoint_extremal (hp : 1 ≤ p) (hφ : IsExtremal p φ) (hψ : IsExtremal p ψ) :
    IsExtremal p ((2⁻¹ : ℂ) • (φ + ψ)) ∧ ∀ x : ℝ,
      ‖((2⁻¹ : ℂ) • (φ + ψ)) x‖ ^ p = (‖φ x‖ ^ p + ‖ψ x‖ ^ p) / 2 := by
  have hp0 : 0 < p := one_pos.trans_le hp
  set χ : ℂ → ℂ := (2⁻¹ : ℂ) • (φ + ψ) with hχ
  have hχm : χ ∈ PW p := Submodule.smul_mem _ _ (Submodule.add_mem _ hφ.1 hψ.1)
  have hχ0 : χ 0 = 1 := by
    simp only [hχ, Pi.smul_apply, Pi.add_apply, hφ.2.1, hψ.2.1, smul_eq_mul]
    norm_num
  have hnorm : ∀ z, ‖χ z‖ ≤ (‖φ z‖ + ‖ψ z‖) / 2 := fun z ↦ by
    simp only [hχ, Pi.smul_apply, Pi.add_apply, norm_smul, norm_inv, RCLike.norm_ofNat]
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
  have hle : ∀ x : ℝ, ‖χ x‖ ^ p ≤ (‖φ x‖ ^ p + ‖ψ x‖ ^ p) / 2 := fun x ↦ by
    refine (Real.rpow_le_rpow (norm_nonneg _) (hnorm x) hp0.le).trans ?_
    have h := (convexOn_rpow hp).2 (norm_nonneg (φ x)) (norm_nonneg (ψ x))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    calc ((‖φ x‖ + ‖ψ x‖) / 2) ^ p = (1 / 2 * ‖φ x‖ + 1 / 2 * ‖ψ x‖) ^ p := by ring_nf
      _ ≤ 1 / 2 * ‖φ x‖ ^ p + 1 / 2 * ‖ψ x‖ ^ p := h
      _ = (‖φ x‖ ^ p + ‖ψ x‖ ^ p) / 2 := by ring
  have hi1 := integrable_norm_rpow_of_mem_PW hp0 hφ.1
  have hi2 := integrable_norm_rpow_of_mem_PW hp0 hψ.1
  have hi3 := integrable_norm_rpow_of_mem_PW hp0 hχm
  have hir : Integrable fun x : ℝ ↦ (‖φ x‖ ^ p + ‖ψ x‖ ^ p) / 2 := (hi1.add hi2).div_const 2
  have hN : normPow p ψ = normPow p φ :=
    le_antisymm (hψ.2.2 φ hφ.1 hφ.2.1) (hφ.2.2 ψ hψ.1 hψ.2.1)
  have hir' : ∫ x : ℝ, (‖φ x‖ ^ p + ‖ψ x‖ ^ p) / 2 = normPow p φ := by
    rw [integral_div, integral_add hi1 hi2]
    change (normPow p φ + normPow p ψ) / 2 = _
    rw [hN]
    ring
  have hχle : normPow p χ ≤ normPow p φ := hir' ▸ integral_mono hi3 hir hle
  refine ⟨⟨hχm, hχ0, fun f hf h0 ↦ hχle.trans (hφ.2.2 f hf h0)⟩, fun x ↦ ?_⟩
  have hzero : ∫ y : ℝ, ((‖φ y‖ ^ p + ‖ψ y‖ ^ p) / 2 - ‖χ y‖ ^ p) = 0 := by
    rw [integral_sub hir hi3, hir']
    exact sub_eq_zero.2 (le_antisymm (hφ.2.2 χ hχm hχ0) hχle)
  have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ sub_nonneg.2 (hle y))
    (hir.sub hi3)).1 hzero
  have hc : Continuous fun y : ℝ ↦ (‖φ y‖ ^ p + ‖ψ y‖ ^ p) / 2 - ‖χ y‖ ^ p :=
    (((continuous_norm_rpow hp0 hφ.1).add (continuous_norm_rpow hp0 hψ.1)).div_const 2).sub
      (continuous_norm_rpow hp0 hχm)
  have heq := (hc.ae_eq_iff_eq volume continuous_zero).1 hae
  exact (sub_eq_zero.1 (congrFun heq x)).symm

/-- At a zero of an extremal function `φ`, another function `ψ` with `φ ψ ≥ 0` on `ℝ` also
vanishes. -/
private lemma apply_eq_zero_of_mul_nonneg (hp : 1 ≤ p) (hφ : IsExtremal p φ)
    (hψ : IsExtremal p ψ) (hnn : ∀ x : ℝ, 0 ≤ (φ x).re * (ψ x).re) {z : ℂ} (hz : φ z = 0) :
    ψ z = 0 := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have him := hφ.im_eq_zero_of_apply_eq_zero hp0 hz
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : ℂ) = z := ⟨z.re, Complex.ext (by simp) (by simp [him])⟩
  have hd := hφ.deriv_ne_zero (by linarith) hz
  have hd' : (deriv φ t).re ≠ 0 := fun h ↦ hd <| Complex.ext h
    (by simpa using im_deriv_eq_zero hφ.1.1 (hφ.im_ofReal_eq_zero hp0) t)
  have hu := hasDerivAt_re hφ.1.1 t
  have hu0 : (φ t).re = 0 := by simp [hz]
  have hvc : Continuous fun x : ℝ ↦ (ψ x).re :=
    Complex.continuous_re.comp (continuous_ofReal_comp hψ.1)
  rw [← ofReal_re_apply hp0 hψ t, Complex.ofReal_eq_zero]
  by_contra hv
  refine hd' ?_
  rcases lt_or_gt_of_ne hv with hv | hv
  · have hmax : IsLocalMax (fun x : ℝ ↦ (φ x).re) t := by
      filter_upwards [hvc.continuousAt.eventually_lt_const hv] with x hx
      rw [hu0]
      by_contra h
      exact (hnn x).not_gt (mul_neg_of_pos_of_neg (not_le.1 h) hx)
    exact hmax.hasDerivAt_eq_zero hu
  · have hmin : IsLocalMin (fun x : ℝ ↦ (φ x).re) t := by
      filter_upwards [hvc.continuousAt.eventually_const_lt hv] with x hx
      rw [hu0]
      by_contra h
      exact (hnn x).not_gt (mul_neg_of_neg_of_pos (not_le.1 h) hx)
    exact hmin.hasDerivAt_eq_zero hu

private lemma analyticOrderAt_eq_one_of_extremal (hp : 1 ≤ p) (hφ : IsExtremal p φ) {z : ℂ}
    (hz : φ z = 0) : analyticOrderAt φ z = 1 := by
  have h := (hφ.1.1.analyticAt z).analyticOrderAt_sub_eq_one_of_deriv_ne_zero
    (hφ.deriv_ne_zero (by linarith) hz)
  simpa [hz] using h

/-- For `1 ≤ p < ∞` the solution of (1.6) is unique. -/
theorem IsExtremal.unique (hp : 1 ≤ p) (hφ : IsExtremal p φ) (hψ : IsExtremal p ψ) : φ = ψ := by
  have hp0 : 0 < p := one_pos.trans_le hp
  obtain ⟨hχ, heq⟩ := midpoint_extremal hp hφ hψ
  have hcase : ∀ x : ℝ, 0 ≤ (φ x).re * (ψ x).re ∧ (1 < p → (φ x).re = (ψ x).re) := fun x ↦ by
    refine eq_case hp ?_
    have h := heq x
    simp only [Pi.smul_apply, Pi.add_apply] at h
    rw [← ofReal_re_apply hp0 hφ x, ← ofReal_re_apply hp0 hψ x] at h
    simp only [smul_eq_mul, norm_mul, norm_inv, RCLike.norm_ofNat, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs] at h
    rwa [abs_div, abs_two, div_eq_inv_mul]
  rcases hp.eq_or_lt with - | hp1
  swap
  · refine eq_of_forall_ofReal_eq hφ.1.1 hψ.1.1 fun x ↦ ?_
    rw [← ofReal_re_apply hp0 hφ x, ← ofReal_re_apply hp0 hψ x, (hcase x).2 hp1]
  have h1 : ∀ z, φ z = 0 → ψ z = 0 := fun z ↦
    apply_eq_zero_of_mul_nonneg hp hφ hψ fun x ↦ (hcase x).1
  have h2 : ∀ z, ψ z = 0 → φ z = 0 := fun z ↦
    apply_eq_zero_of_mul_nonneg hp hψ hφ fun x ↦ by rw [mul_comm]; exact (hcase x).1
  have hord : ∀ z, analyticOrderAt φ z = analyticOrderAt ψ z := fun z ↦ by
    by_cases hz : φ z = 0
    · rw [analyticOrderAt_eq_one_of_extremal hp hφ hz,
        analyticOrderAt_eq_one_of_extremal hp hψ (h1 z hz)]
    · rw [(hφ.1.1.analyticAt z).analyticOrderAt_eq_zero.2 hz,
        (hψ.1.1.analyticAt z).analyticOrderAt_eq_zero.2 (mt (h2 z) hz)]
  obtain ⟨a, ha⟩ := exists_eq_mul_exp_mul hφ.1.1 hψ.1.1 hφ.1.2.1 hψ.1.2.1
    (by simp [hφ.2.1]) (by simp [hψ.2.1]) hord
  simp only [hφ.2.1, hψ.2.1, div_one, one_mul] at ha
  have haim : a.im = 0 := by
    have h3 : ∀ᶠ x : ℝ in 𝓝 0, φ x ≠ 0 :=
      (continuous_ofReal_comp hφ.1).continuousAt.eventually_ne (by simp [hφ.2.1])
    have h4 : ∀ᶠ x : ℝ in 𝓝 0, |a.im * x| < Real.pi := by
      have hc : Continuous fun x : ℝ ↦ |a.im * x| := by fun_prop
      exact hc.continuousAt.eventually_lt_const (by simp [Real.pi_pos])
    obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ :=
      (((h3.and h4).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0)).exists
    have h5 : (Complex.exp (a * x)).im = 0 := by
      have h := congrArg Complex.im (ha x)
      rw [hψ.im_ofReal_eq_zero hp0, ← ofReal_re_apply hp0 hφ x, Complex.im_mul_ofReal] at h
      refine (mul_eq_zero.1 h.symm).resolve_right fun h' ↦ hx1 ?_
      rw [← ofReal_re_apply hp0 hφ x, h', Complex.ofReal_zero]
    rw [Complex.exp_im, mul_eq_zero, or_iff_right (Real.exp_pos _).ne', Complex.im_mul_ofReal,
      Real.sin_eq_zero_iff_of_lt_of_lt (neg_lt_of_abs_lt hx2) (lt_of_abs_lt hx2)] at h5
    exact (mul_eq_zero.1 h5).resolve_right hx0
  rcases eq_or_ne a 0 with rfl | ha0
  · funext z
    rw [ha z, zero_mul, Complex.exp_zero, one_mul]
  exfalso
  have hare : a.re ≠ 0 := fun h ↦ ha0 (Complex.ext h haim)
  have hzero : ((2⁻¹ : ℂ) • (φ + ψ)) (Real.pi * Complex.I / a) = 0 := by
    simp only [Pi.smul_apply, Pi.add_apply, ha (Real.pi * Complex.I / a), mul_div_cancel₀ _ ha0,
      Complex.exp_pi_mul_I, neg_one_mul, add_neg_cancel, smul_zero]
  have h := hχ.im_eq_zero_of_apply_eq_zero hp0 hzero
  have e : (a : ℂ) = (a.re : ℂ) := Complex.ext (by simp) (by simp [haim])
  rw [e, mul_div_right_comm, ← Complex.ofReal_div, Complex.im_ofReal_mul, Complex.I_im,
    mul_one] at h
  exact div_ne_zero Real.pi_ne_zero hare h

/-- For `1 ≤ p < ∞` the solution of (1.6) is even. -/
theorem IsExtremal.even (hp : 1 ≤ p) (hφ : IsExtremal p φ) (z : ℂ) : φ (-z) = φ z := by
  have h := IsExtremal.unique hp hφ.comp_neg hφ
  exact congrFun h z

/-- **Lemma 3.5**, first part: for `1 ≤ p < ∞`, (1.6) has a unique solution. -/
theorem existsUnique_isExtremal (hp : 1 ≤ p) : ∃! φ, IsExtremal p φ := by
  obtain ⟨φ, hφ⟩ := exists_isExtremal (one_pos.trans_le hp)
  exact ⟨φ, hφ, fun ψ hψ ↦ hψ.unique hp hφ⟩

/-- The zeros of an extremal function form an infinite set. -/
private lemma infinite_posZeros (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    {t : ℝ | 0 < t ∧ φ t = 0}.Infinite := by
  have hp0 : 0 < p := one_pos.trans_le hp
  intro hfin
  set s := hfin.toFinset
  have hs : ∀ t, t ∈ s ↔ 0 < t ∧ φ t = 0 := fun t ↦ hfin.mem_toFinset
  set F : ℝ → ℂ → ℂ := fun c z ↦ 1 - z ^ 2 / (c : ℂ) ^ 2 with hF
  set P : ℂ → ℂ := ∏ c ∈ s, F c with hP
  have hPz : ∀ z, P z = ∏ c ∈ s, (1 - z ^ 2 / (c : ℂ) ^ 2) := fun z ↦ by
    simp only [hP, Finset.prod_apply, hF]
  have hFd : ∀ c, Differentiable ℂ (F c) := fun c ↦ by
    simp only [hF]; fun_prop
  have hPd : Differentiable ℂ P := by
    rw [hP]
    exact Finset.prod_induction _ (Differentiable ℂ) (fun _ _ ↦ Differentiable.mul)
      (differentiable_const 1) fun c _ ↦ hFd c
  have hPt : AnalysisToolkit.IsExpTypeLE Real.pi P := by
    have h := AnalysisToolkit.IsExpTypeLE.prod s (t := fun _ ↦ 0) (f := F) fun c hc ↦
      isExpTypeLE_one_sub_sq_div ((hs c).1 hc).1.ne'
    rw [Finset.sum_const_zero] at h
    exact h.mono Real.pi_nonneg
  have hP0 : P 0 = 1 := by simp [hPz]
  have hFz : ∀ c ∈ s, ∀ z : ℂ, F c z = 0 ↔ z = c ∨ z = -c := by
    intro c hc z
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ((hs c).1 hc).1.ne'
    simp only [hF]
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq (pow_ne_zero 2 hc0), sq_eq_sq_iff_eq_or_eq_neg]
  have hzeros : ∀ z, φ z = 0 ↔ ∃ c ∈ s, z = c ∨ z = -c := by
    intro z
    constructor
    · intro hz
      have him := hφ.im_eq_zero_of_apply_eq_zero hp0 hz
      obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext (by simp) (by simp [him])⟩
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · refine ⟨-x, (hs _).2 ⟨neg_pos.2 hx, ?_⟩, Or.inr (by simp)⟩
        rw [Complex.ofReal_neg, hφ.even hp, hz]
      · rw [Complex.ofReal_zero, hφ.2.1] at hz
        exact absurd hz one_ne_zero
      · exact ⟨x, (hs _).2 ⟨hx, hz⟩, Or.inl rfl⟩
    · rintro ⟨c, hc, rfl | rfl⟩
      · exact ((hs c).1 hc).2
      · rw [hφ.even hp, ((hs c).1 hc).2]
  have hPzero : ∀ z, P z = 0 ↔ φ z = 0 := fun z ↦ by
    rw [hzeros, hP, Finset.prod_apply, Finset.prod_eq_zero_iff]
    exact exists_congr fun c ↦ and_congr_right fun hc ↦ hFz c hc z
  have hford : ∀ c ∈ s, ∀ z : ℂ, F c z = 0 → analyticOrderAt (F c) z = 1 := by
    intro c hc z hz
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ((hs c).1 hc).1.ne'
    have hd : HasDerivAt (F c) (-(2 * z / (c : ℂ) ^ 2)) z := by
      simpa [hF] using ((hasDerivAt_pow 2 z).div_const ((c : ℂ) ^ 2)).const_sub 1
    have hz0 : z ≠ 0 := by
      rcases (hFz c hc z).1 hz with rfl | rfl
      · exact hc0
      · exact neg_ne_zero.2 hc0
    have h := ((hFd c).analyticAt z).analyticOrderAt_sub_eq_one_of_deriv_ne_zero (by
      rw [hd.deriv]
      exact neg_ne_zero.2 (div_ne_zero (mul_ne_zero two_ne_zero hz0) (pow_ne_zero 2 hc0)))
    simpa [hz] using h
  have hPord : ∀ z, analyticOrderAt P z = analyticOrderAt φ z := by
    intro z
    by_cases hz : φ z = 0
    swap
    · rw [(hPd.analyticAt z).analyticOrderAt_eq_zero.2 (mt (hPzero z).1 hz),
        (hφ.1.1.analyticAt z).analyticOrderAt_eq_zero.2 hz]
    obtain ⟨c, hc, hcz⟩ := (hzeros z).1 hz
    have hFc : F c z = 0 := (hFz c hc z).2 hcz
    set Q : ℂ → ℂ := ∏ d ∈ s.erase c, F d with hQ
    have hQd : Differentiable ℂ Q := by
      rw [hQ]
      exact Finset.prod_induction _ (Differentiable ℂ) (fun _ _ ↦ Differentiable.mul)
        (differentiable_const 1) fun d _ ↦ hFd d
    have hQz : Q z ≠ 0 := by
      rw [hQ, Finset.prod_apply, Finset.prod_ne_zero_iff]
      intro d hd h
      obtain ⟨hdc, hds⟩ := Finset.mem_erase.1 hd
      have hc0 := ((hs c).1 hc).1
      have hd0 := ((hs d).1 hds).1
      have h' := (hFz d hds z).1 h
      have : d ^ 2 = c ^ 2 := by
        have e1 : z ^ 2 = (c : ℂ) ^ 2 := sq_eq_sq_iff_eq_or_eq_neg.2 hcz
        have e2 : z ^ 2 = (d : ℂ) ^ 2 := sq_eq_sq_iff_eq_or_eq_neg.2 h'
        exact_mod_cast e2.symm.trans e1
      exact hdc ((sq_eq_sq₀ hd0.le hc0.le).1 this)
    have e : P = F c * Q := (Finset.mul_prod_erase s F hc).symm
    rw [e, analyticOrderAt_mul ((hFd c).analyticAt z) (hQd.analyticAt z), hford c hc z hFc,
      (hQd.analyticAt z).analyticOrderAt_eq_zero.2 hQz, add_zero,
      analyticOrderAt_eq_one_of_extremal hp hφ hz]
  obtain ⟨a, ha⟩ := exists_eq_mul_exp_mul hPd hφ.1.1 hPt hφ.1.2.1 (by simp [hP0])
    (by simp [hφ.2.1]) hPord
  simp only [hφ.2.1, hP0, div_one, one_mul] at ha
  have ha0 : a = 0 := by
    have h3 : ∀ᶠ x : ℝ in 𝓝 0, P x ≠ 0 :=
      (hPd.continuous.comp Complex.continuous_ofReal).continuousAt.eventually_ne (by simp [hP0])
    have h4 : ∀ᶠ x : ℝ in 𝓝 0, ‖2 * a * x‖ < 2 * Real.pi := by
      have hc : Continuous fun x : ℝ ↦ ‖2 * a * x‖ := by fun_prop
      exact hc.continuousAt.eventually_lt_const (by simp [Real.pi_pos])
    obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ :=
      (((h3.and h4).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0)).exists
    have h5 : Complex.exp (a * x) = Complex.exp (-(a * x)) := by
      have h := hφ.even hp (x : ℂ)
      rw [ha, ha] at h
      have e : P (-x) = P x := by simp only [hPz, neg_sq]
      rw [e, mul_neg] at h
      exact (mul_right_cancel₀ hx1 h).symm
    have h6 : Complex.exp (2 * a * x) = 1 := by
      rw [show 2 * a * x = a * x + a * x by ring, Complex.exp_add]
      nth_rw 2 [h5]
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h6
    have hn0 : n = 0 := by
      rw [hn, norm_mul, Complex.norm_intCast] at hx2
      have e : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
        simp [abs_of_pos Real.pi_pos]
      rw [e] at hx2
      have h7 : |(n : ℝ)| < 1 := by
        by_contra h
        exact hx2.not_ge (le_mul_of_one_le_left (by positivity) (not_lt.1 h))
      have h8 : |n| < 1 := by exact_mod_cast h7
      exact Int.abs_lt_one_iff.1 h8
    rw [hn0, Int.cast_zero, zero_mul] at hn
    have h9 := (mul_eq_zero.1 hn).resolve_right (Complex.ofReal_ne_zero.2 hx0)
    exact (mul_eq_zero.1 h9).resolve_left two_ne_zero
  have hφP : ∀ z, φ z = P z := fun z ↦ by rw [ha, ha0, zero_mul, Complex.exp_zero, one_mul]
  have hbig : ∀ᶠ x : ℝ in atTop, 1 ≤ ‖φ x‖ ^ p := by
    have h : ∀ c ∈ s, ∀ᶠ x : ℝ in atTop, 1 ≤ ‖F c x‖ := by
      intro c hc
      have hc0 := ((hs c).1 hc).1
      filter_upwards [eventually_ge_atTop (2 * c)] with x hx
      have e : F c x = ((1 - x ^ 2 / c ^ 2 : ℝ) : ℂ) := by
        simp only [hF]; push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      have h2 : 2 ≤ x ^ 2 / c ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      exact le_abs.2 (Or.inr (by linarith))
    filter_upwards [(Finset.eventually_all s).2 h] with x hx
    refine Real.one_le_rpow ?_ hp0.le
    rw [hφP, hP, Finset.prod_apply, norm_prod]
    exact Finset.one_le_prod₀ hx
  obtain ⟨M, hM⟩ := eventually_atTop.1 hbig
  have hint : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici M) := by
    refine Integrable.mono' (integrable_norm_rpow_of_mem_PW hp0 hφ.1).integrableOn
      aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [norm_one]
    exact hM x hx
  rw [integrableOn_const_iff] at hint
  simp [Real.volume_Ici] at hint

/-- **Lemma 3.5**, the form of the solution: it is `∏ (1 - z²/t_n²)` for a strictly increasing
sequence of positive numbers `t_n`, whose terms are the positive zeros. (The zeros `t_1, t_2, …`
are `t 0, t 1, …`.) -/
theorem IsExtremal.exists_zeros (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    ∃ t : ℕ → ℝ, IsZeroSeq φ t ∧
      ∀ z : ℂ, HasProd (fun n ↦ 1 - z ^ 2 / (t n : ℂ) ^ 2) (φ z) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have h00 : φ 0 ≠ 0 := by simp [hφ.2.1]
  set S : Set ℝ := {t : ℝ | 0 < t ∧ φ t = 0}
  have hfin : ∀ b, (S ∩ Iic b).Finite := fun b ↦
    (finite_realZeros_inter_Icc hφ.1.1 h00 0 b).subset fun x hx ↦ ⟨hx.1.2, hx.1.1.le, hx.2⟩
  obtain ⟨t, hmono, htop, hrange⟩ :=
    exists_strictMono_range (infinite_posZeros hp hφ) (fun x hx ↦ hx.1) hfin
  have hrange' : range t = S := hrange
  have htS : ∀ n, t n ∈ S := fun n ↦ hrange' ▸ mem_range_self n
  have hz : ∀ z : ℂ, φ z = 0 ↔ ∃ n, z = t n ∨ z = -t n := by
    intro z
    constructor
    · intro hz
      have him := hφ.im_eq_zero_of_apply_eq_zero hp0 hz
      obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext (by simp) (by simp [him])⟩
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · have h : -x ∈ S := ⟨neg_pos.2 hx, by rw [Complex.ofReal_neg, hφ.even hp, hz]⟩
        rw [← hrange'] at h
        obtain ⟨n, hn⟩ := h
        exact ⟨n, Or.inr (by simp [hn])⟩
      · exact absurd (by simpa using hz) h00
      · have h : x ∈ S := ⟨hx, hz⟩
        rw [← hrange'] at h
        obtain ⟨n, hn⟩ := h
        exact ⟨n, Or.inl (by rw [hn])⟩
    · rintro ⟨n, rfl | rfl⟩
      · exact (htS n).2
      · rw [hφ.even hp, (htS n).2]
  refine ⟨t, ⟨hmono, (htS 0).1, htop, hz⟩, fun z ↦ ?_⟩
  exact hasProd_one_sub_sq_div_sq hφ.1.1 hφ.1.2.1 hφ.2.1 (hφ.even hp) hmono (htS 0).1 hz
    (fun n ↦ hφ.deriv_ne_zero (by linarith) (htS n).2) z

/-- The function `f Φ` of Theorem 3.6 is integrable. -/
theorem integrable_mul_dualFun (hp : 1 ≤ p) (hφ : φ ∈ PW p) (hf : f ∈ PW p) :
    Integrable fun x : ℝ ↦ f x * dualFun p φ x := by
  exact integrable_mul_dualFun_of_memLp hp hφ hf.2.2

/-- The reproducing formula of Theorem 3.6 for the functions which are real on `ℝ`. -/
private lemma integral_mul_dualFun_of_real (hp : 1 ≤ p) (hφ : IsExtremal p φ) (hf : f ∈ PW p)
    (hr : ∀ x : ℝ, (f x).im = 0) : ∫ x : ℝ, f x * dualFun p φ x = f 0 := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have h00 : φ 0 ≠ 0 := by simp [hφ.2.1]
  have hN : 0 < normPow p φ := normPow_pos hp0 hφ.1 h00
  have hfr : ∀ x : ℝ, (((f x).re : ℝ) : ℂ) = f x := fun x ↦
    Complex.ext (by simp) (by simp [hr x])
  have hφr := ofReal_re_apply hp0 hφ
  have hf0 : (((f 0).re : ℝ) : ℂ) = f 0 := by simpa using hfr 0
  set u : ℝ → ℝ := fun x ↦ (φ x).re with hu
  set c : ℝ := (f 0).re
  set v : ℝ → ℝ := fun x ↦ (f x).re - c * u x with hv
  have hum : MemLp u (ENNReal.ofReal p) := hφ.1.2.2.re
  have hfm : MemLp (fun x : ℝ ↦ (f x).re) (ENNReal.ofReal p) := hf.2.2.re
  have hvm : MemLp v (ENNReal.ofReal p) := hfm.sub (hum.const_mul c)
  have hu0 : ∀ᵐ x : ℝ, u x ≠ 0 := by
    have hcnt : {x : ℝ | u x = 0}.Countable := by
      have hsub : {x : ℝ | u x = 0} ⊆ ⋃ n : ℕ, realZeros φ ∩ Icc (-n : ℝ) n := by
        intro x hx
        obtain ⟨n, hn⟩ := exists_nat_ge |x|
        refine mem_iUnion.2 ⟨n, ?_, abs_le.1 hn⟩
        change φ x = 0
        rw [← hφr x]
        exact Complex.ofReal_eq_zero.2 hx
      exact (countable_iUnion fun n : ℕ ↦
        (finite_realZeros_inter_Icc hφ.1.1 h00 _ _).countable).mono hsub
    exact hcnt.ae_notMem volume
  have hN' : ∫ x, |u x| ^ p = normPow p φ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hu]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hφr]
  have hmin : ∀ ε : ℝ, ∫ x, |u x| ^ p ≤ ∫ x, |u x + ε * v x| ^ p := by
    intro ε
    set g : ℂ → ℂ := φ + (ε : ℂ) • (f - (c : ℂ) • φ) with hg
    have hgm : g ∈ PW p := Submodule.add_mem _ hφ.1 (Submodule.smul_mem _ _
      (Submodule.sub_mem _ hf (Submodule.smul_mem _ _ hφ.1)))
    have hg0 : g 0 = 1 := by
      simp [hg, hφ.2.1, hf0]
    have h := hφ.2.2 g hgm hg0
    rw [hN']
    refine h.trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
    have e : g x = ((u x + ε * v x : ℝ) : ℂ) := by
      simp only [hg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hv, hu]
      push_cast
      rw [hfr, hφr]
    simp only [e, Complex.norm_real, Real.norm_eq_abs]
  have hz := integral_variation_eq_zero hp hum hvm hu0 hmin
  have hi : ∀ w : ℝ → ℝ, MemLp w (ENNReal.ofReal p) →
      Integrable fun x ↦ |u x| ^ (p - 2) * u x * w x := by
    intro w hw
    refine (integrable_norm_mul_rpow hp hw hum).mono' ?_ (.of_forall fun x ↦ ?_)
    · have h1 := hum.aestronglyMeasurable.aemeasurable
      have h2 := hw.aestronglyMeasurable.aemeasurable
      exact AEMeasurable.aestronglyMeasurable (by fun_prop)
    rw [norm_mul, mul_comm ‖w x‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases eq_or_ne (u x) 0 with h | h
    · rw [h, mul_zero, norm_zero]
      exact Real.rpow_nonneg le_rfl _
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_eq_abs,
      ← Real.rpow_add_one (abs_ne_zero.2 h)]
    exact le_of_eq (by ring_nf)
  have hmain : ∫ x, |u x| ^ (p - 2) * u x * (f x).re = c * normPow p φ := by
    have e : ∀ x, |u x| ^ (p - 2) * u x * v x
        = |u x| ^ (p - 2) * u x * (f x).re - c * |u x| ^ p := fun x ↦ by
      rw [← abs_rpow_sub_two_mul_sq hp0.ne' (u x)]
      simp only [hv]
      ring
    have hip : Integrable fun x ↦ |u x| ^ p := by
      have h := hum.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using h
    simp only [e] at hz
    rw [integral_sub (hi _ hfm) (hip.const_mul c), integral_const_mul, hN'] at hz
    exact sub_eq_zero.1 hz
  have e : ∀ x : ℝ, f x * dualFun p φ x
      = ((|u x| ^ (p - 2) * u x * (f x).re / normPow p φ : ℝ) : ℂ) := fun x ↦ by
    rw [dualFun_eq_of_real hφr, ← hfr x, ← Complex.ofReal_mul]
    congr 1
    simp only [hu, Complex.ofReal_re]
    ring
  simp only [e]
  rw [integral_complex_ofReal, integral_div, hmain, mul_div_cancel_right₀ _ hN.ne', hf0]

/-- **Theorem 3.6.** For `1 ≤ p < ∞`, a function `φ ∈ PW^p`, not zero, is the extremal function if
and only if `f(0) = ∫ f Φ` for every `f ∈ PW^p`. -/
theorem isExtremal_iff_forall_integral_mul_dualFun (hp : 1 ≤ p) (hφ : φ ∈ PW p) (h0 : φ ≠ 0) :
    IsExtremal p φ ↔ ∀ f ∈ PW p, ∫ x : ℝ, f x * dualFun p φ x = f 0 := by
  have hp0 : 0 < p := one_pos.trans_le hp
  constructor
  · intro h f hf
    set g : ℂ → ℂ := fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z)) with hg
    have hgm : g ∈ PW p := AnalysisToolkit.conj_conj_mem_paleyWienerLp hf
    set f₁ : ℂ → ℂ := (2⁻¹ : ℂ) • (f + g) with hf₁
    set f₂ : ℂ → ℂ := (-(Complex.I / 2)) • (f - g) with hf₂
    have h1m : f₁ ∈ PW p := Submodule.smul_mem _ _ (Submodule.add_mem _ hf hgm)
    have h2m : f₂ ∈ PW p := Submodule.smul_mem _ _ (Submodule.sub_mem _ hf hgm)
    have h1r : ∀ x : ℝ, (f₁ x).im = 0 := fun x ↦ by
      simp only [hf₁, hg, Pi.smul_apply, Pi.add_apply, Complex.conj_ofReal, smul_eq_mul,
        Complex.add_conj]
      simp
    have h2r : ∀ x : ℝ, (f₂ x).im = 0 := fun x ↦ by
      simp only [hf₂, hg, Pi.smul_apply, Pi.sub_apply, Complex.conj_ofReal, smul_eq_mul,
        Complex.sub_conj]
      simp
    have e : ∀ z, f z = f₁ z + Complex.I * f₂ z := fun z ↦ by
      simp only [hf₁, hf₂, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination ((f z - g z) / 2) * Complex.I_sq
    have e' : ∀ x : ℝ, f x * dualFun p φ x
        = f₁ x * dualFun p φ x + Complex.I * (f₂ x * dualFun p φ x) := fun x ↦ by
      rw [e x]
      ring
    simp only [e']
    rw [integral_add (integrable_mul_dualFun hp hφ h1m)
      ((integrable_mul_dualFun hp hφ h2m).const_mul _), integral_const_mul,
      integral_mul_dualFun_of_real hp h h1m h1r, integral_mul_dualFun_of_real hp h h2m h2r, ← e]
  · intro h
    have hN : 0 < normPow p φ := normPow_pos_of_ne hp0 hφ h0
    have hφ0 : φ 0 = 1 := by
      have h' := h _ (AnalysisToolkit.conj_conj_mem_paleyWienerLp hφ)
      have e : ∀ x : ℝ, starRingEnd ℂ (φ (starRingEnd ℂ (x : ℂ))) * dualFun p φ x
          = ((‖φ x‖ ^ p / normPow p φ : ℝ) : ℂ) := fun x ↦ by
        have e1 : ‖φ x‖ ^ (p - 2) * ‖φ x‖ ^ 2 = ‖φ x‖ ^ p := by
          rcases eq_or_ne (φ x) 0 with hx | hx
          · simp [hx, Real.zero_rpow hp0.ne']
          rw [← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.2 hx), sub_add_cancel]
        rw [Complex.conj_ofReal, dualFun, mul_left_comm, mul_comm (starRingEnd ℂ _),
          Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, div_mul_eq_mul_div, e1]
      have hN' : ∫ x : ℝ, ‖φ x‖ ^ p = normPow p φ := rfl
      simp only [e] at h'
      rw [integral_complex_ofReal, integral_div, hN', div_self hN.ne',
        Complex.ofReal_one, map_zero] at h'
      have h'' := congrArg (starRingEnd ℂ) h'
      rwa [Complex.conj_conj, map_one, eq_comm] at h''
    refine ⟨hφ, hφ0, fun f hf hf0 ↦ ?_⟩
    have h1 := norm_integral_mul_dualFun_le hp hφ hf.2.2
    rw [h f hf, hf0, norm_one, le_div_iff₀ hN, one_mul] at h1
    change normPow p φ ≤ normPow p f ^ (1 / p) * normPow p φ ^ (1 - 1 / p) at h1
    have e : normPow p φ = normPow p φ ^ (1 / p) * normPow p φ ^ (1 - 1 / p) := by
      rw [← Real.rpow_add hN, add_sub_cancel, Real.rpow_one]
    nth_rw 1 [e] at h1
    have h2 := le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hN _)
    exact (Real.rpow_le_rpow_iff hN.le (normPow_nonneg p f) (one_div_pos.2 hp0)).1 h2

/-- Dilations are continuous in `L^p(ℝ)`, `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_comp_mul_sub (hp : 1 ≤ p) {w : ℝ → ℂ} (hw : MemLp w (ENNReal.ofReal p)) :
    Tendsto (fun a : ℝ ↦ eLpNorm (fun x ↦ w (a * x) - w x) (ENNReal.ofReal p)) (𝓝 1) (𝓝 0) := by
  set P := ENNReal.ofReal p with hP
  have hP1 : 1 ≤ P := by rwa [hP, ENNReal.one_le_ofReal]
  have hPtop : P ≠ ∞ := ENNReal.ofReal_ne_top
  -- the dilation changes the norm by a factor at most `2`
  have hdil : ∀ (g : ℝ → ℂ), AEStronglyMeasurable g volume → ∀ a : ℝ, 1 / 2 ≤ a →
      eLpNorm (fun x ↦ g (a * x)) P volume ≤ 2 * eLpNorm g P volume := by
    intro g hg a ha
    have ha0 : 0 < a := by linarith
    have hm := Real.map_volume_mul_left ha0.ne'
    have hg' : AEStronglyMeasurable g (Measure.map (a * ·) volume) := by
      rw [hm]; exact hg.smul_measure _
    have e := eLpNorm_map_measure (p := P) hg' (measurable_const_mul a).aemeasurable
    rw [show (fun x ↦ g (a * x)) = g ∘ (a * ·) from rfl, ← e, hm,
      eLpNorm_smul_measure_of_ne_top hPtop g _ hg,
      smul_eq_mul]
    refine mul_le_mul_left ?_ _
    have h2 : ENNReal.ofReal |a⁻¹| ≤ 2 := by
      rw [← ENNReal.ofReal_ofNat 2]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_pos (inv_pos.2 ha0)]
      exact inv_le_of_inv_le₀ two_pos (by linarith)
    have h3 : (1 / P).toReal ≤ 1 := by
      refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
      rw [ENNReal.ofReal_one, one_div]
      exact ENNReal.inv_le_one.2 hP1
    calc ENNReal.ofReal |a⁻¹| ^ (1 / P).toReal ≤ 2 ^ (1 / P).toReal :=
          ENNReal.rpow_le_rpow h2 ENNReal.toReal_nonneg
      _ ≤ 2 ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le one_le_two h3
      _ = 2 := ENNReal.rpow_one 2
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε4 : ε / 4 ≠ 0 := (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top).ne'
  obtain ⟨c, hcs, hwc, hcc, hcm⟩ := hw.exists_hasCompactSupport_eLpNorm_sub_le hPtop
    (ENNReal.div_pos hε4 (ENNReal.ofNat_ne_top (n := 2))).ne'
  -- the dilations of a continuous function with compact support
  have hc : Tendsto (fun a : ℝ ↦ eLpNorm (fun x ↦ c (a * x) - c x) P volume) (𝓝 1) (𝓝 0) := by
    obtain ⟨R, hR0, hR⟩ := hcs.isCompact.isBounded.exists_pos_norm_le
    have hzero : ∀ x : ℝ, R < |x| → c x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ (hR x h).not_gt hx
    have huc := hcc.uniformContinuous_of_tendsto_cocompact (x := 0) (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hcs.isCompact.compl_mem_cocompact] with x hx
      exact (image_eq_zero_of_notMem_tsupport hx).symm)
    set K : Set ℝ := Icc (-(2 * R)) (2 * R)
    set V : ℝ≥0∞ := volume K ^ P.toReal⁻¹
    have hVtop : V ≠ ∞ := by
      refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
      simp [K, Real.volume_Icc]
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ V * ENNReal.ofReal d ≤ η := by
      have h : Tendsto (fun d : ℝ ↦ V * ENNReal.ofReal d) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun d : ℝ ↦ ENNReal.ofReal d) (𝓝[>] 0) (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]
          exact ENNReal.tendsto_ofReal (tendsto_id.mono_left nhdsWithin_le_nhds)
        simpa using ENNReal.Tendsto.const_mul h0 (Or.inr hVtop)
      obtain ⟨d, hd1, hd2⟩ := ((h.eventually_lt_const hη).and self_mem_nhdsWithin).exists
      exact ⟨d, hd2, hd1.le⟩
    obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.1 huc d hd0
    have hδ' : 0 < min (1 / 2) (δ / (2 * R + 1)) := lt_min one_half_pos (by positivity)
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hδ'] with a ha
    rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at ha
    have ha1 := abs_lt.1 ha.1
    have hsupp : Function.support (fun x ↦ c (a * x) - c x) ⊆ K := by
      intro x hx
      by_contra h
      have h1 : 2 * R < |x| := by
        by_contra h'
        exact h (abs_le.1 (not_lt.1 h'))
      have h2 : R < |a * x| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < a)]
        nlinarith
      exact hx (by simp only [hzero _ h2, hzero x (by linarith), sub_zero])
    rw [← eLpNorm_restrict_eq_of_support_subset (f := fun x ↦ c (a * x) - c x)
      ((hcc.comp (continuous_const_mul a)).sub hcc).aestronglyMeasurable hsupp]
    refine (eLpNorm_le_of_ae_bound (C := d)
      ((hcc.comp (continuous_const_mul a)).sub hcc).aestronglyMeasurable ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hx' : |x| ≤ 2 * R := abs_le.2 hx
      change ‖c (a * x) - c x‖ ≤ d
      rw [← dist_eq_norm]
      refine (hδ ?_).le
      rw [Real.dist_eq, show a * x - x = (a - 1) * x by ring, abs_mul]
      have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * R + 1)).1 ha.2
      nlinarith [abs_nonneg (a - 1)]
    · rwa [Measure.restrict_apply_univ]
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hc (ε / 4) (pos_iff_ne_zero.2 hε4),
    Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with a h1 ha
  have hdm : AEStronglyMeasurable (fun x ↦ w x - c x) volume :=
    hw.aestronglyMeasurable.sub hcm.aestronglyMeasurable
  have e : (fun x ↦ w (a * x) - w x)
      = (fun x ↦ w (a * x) - c (a * x)) + (fun x ↦ c (a * x) - c x)
        + (fun x ↦ c x - w x) := by
    funext x
    simp only [Pi.add_apply]
    ring
  have h2 : eLpNorm (fun x ↦ c x - w x) P volume ≤ ε / 4 / 2 := by
    change eLpNorm (c - w) P volume ≤ _
    rw [eLpNorm_sub_comm]
    exact hwc
  have h3 : eLpNorm (fun x ↦ w (a * x) - c (a * x)) P volume ≤ ε / 4 :=
    (hdil _ hdm a (le_of_lt ha)).trans ((mul_le_mul_right hwc 2).trans_eq
      (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top))
  rw [e]
  calc _ ≤ eLpNorm (fun x ↦ w (a * x) - c (a * x)) P volume
        + eLpNorm (fun x ↦ c (a * x) - c x) P volume + eLpNorm (fun x ↦ c x - w x) P volume :=
        (eLpNorm_add_le hP1).trans (add_le_add (eLpNorm_add_le hP1) le_rfl)
    _ ≤ ε / 4 + ε / 4 + ε / 4 :=
        add_le_add (add_le_add h3 h1) (h2.trans ENNReal.half_le_self)
    _ ≤ ε / 4 + ε / 4 + ε / 4 + ε / 4 := le_self_add
    _ = 4 * (ε / 4) := by ring
    _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-- Approximation of a function of `PW^p` by functions of `PW^p` whose restrictions to `ℝ` are
Schwartz functions with spectrum in a compact subset of the open band. -/
theorem exists_schwartz_approx (hp : 1 ≤ p) (hf : f ∈ PW p) :
    ∃ (F : ℕ → ℂ → ℂ) (s : ℕ → 𝓢(ℝ, ℂ)), (∀ n, F n ∈ PW p) ∧ (∀ n (x : ℝ), F n x = s n x) ∧
      (∀ n, tsupport (𝓕 (s n : ℝ → ℂ)) ⊆ Ioo (-(1 / 2)) (1 / 2)) ∧ (∀ n, F n 0 = f 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun x : ℝ ↦ F n x - f x) (ENNReal.ofReal p)) atTop (𝓝 0) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  obtain ⟨κ, hκd, hκ, hκ0, σ, hσ⟩ := exists_kernel
  have hκ1 : ∀ x : ℝ, ‖κ x‖ ≤ 1 := fun x ↦ by simpa using hκ x
  have hκt : AnalysisToolkit.IsExpTypeLE Real.pi κ :=
    AnalysisToolkit.isExpTypeLE_of_norm_le_im (C := 1) Real.pi_nonneg fun z ↦ by
      simpa using hκ z
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2) with hε
  have hε0 : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε1 : ∀ n, ε n < 1 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [hε, div_lt_one (by positivity)]
    linarith
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine h.congr fun n ↦ ?_
    simp only [hε, Nat.cast_add, Nat.cast_one]
    ring
  set G : ℕ → ℂ → ℂ := fun n z ↦ f ((1 - ε n : ℝ) * z) with hG
  set F : ℕ → ℂ → ℂ := fun n z ↦ G n z * κ ((ε n / 2 : ℝ) * z) with hF
  have hGm : ∀ n, G n ∈ PW p := fun n ↦ by
    have h := AnalysisToolkit.comp_ofReal_mul_mem_paleyWienerLp hf (a := 1 - ε n)
      (by linarith [hε1 n])
    rw [abs_of_pos (by linarith [hε1 n])] at h
    exact AnalysisToolkit.paleyWienerLp_mono_type
      (mul_le_of_le_one_left Real.pi_nonneg (by linarith [hε0 n])) h
  have hFd : ∀ n, Differentiable ℂ (F n) := fun n ↦
    (hGm n).1.mul (hκd.comp (differentiable_id.const_mul _))
  have hFt : ∀ n, AnalysisToolkit.IsExpTypeLE ((1 - ε n / 2) * Real.pi) (F n) := fun n ↦ by
    have h := (hf.2.1.comp_const_mul ((1 - ε n : ℝ) : ℂ)).mul
      (hκt.comp_const_mul ((ε n / 2 : ℝ) : ℂ))
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [hε1 n]),
      Real.norm_of_nonneg (by linarith [hε0 n])] at h
    rwa [show (1 - ε n) * Real.pi + ε n / 2 * Real.pi = (1 - ε n / 2) * Real.pi by ring] at h
  have hFG : ∀ n (x : ℝ), ‖F n x‖ ≤ ‖G n x‖ := fun n x ↦ by
    simp only [hF, norm_mul]
    rw [← Complex.ofReal_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hκ1 _)
  have hFLp : ∀ n, MemLp (fun x : ℝ ↦ F n x) (ENNReal.ofReal p) := fun n ↦
    (hGm n).2.2.mono ((hFd n).continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (.of_forall (hFG n))
  have hFm : ∀ n, F n ∈ PW p := fun n ↦ ⟨hFd n,
    (hFt n).mono (mul_le_of_le_one_left Real.pi_nonneg (by linarith [hε0 n])), hFLp n⟩
  -- the Schwartz functions
  have hs : ∀ n, ∃ s : 𝓢(ℝ, ℂ), ∀ x : ℝ, F n x = s x := by
    intro n
    set c : ℝ := -(2 * Real.pi)⁻¹ * (ε n / 2) with hc
    have hc0 : c ≠ 0 := mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (by positivity)))
      (by linarith [hε0 n])
    set e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc0)
    refine ⟨SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ G n x)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e σ), fun x ↦ ?_⟩
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_of_mem_PW hp0 (hGm n)),
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, smul_eq_mul]
    simp only [hF]
    rw [← Complex.ofReal_mul, hσ]
    congr 2
    change -(2 * Real.pi)⁻¹ * (ε n / 2 * x) = x * c
    rw [hc]
    ring
  choose s hs using hs
  refine ⟨F, s, hFm, hs, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · have e : (s n : ℝ → ℂ) = fun x : ℝ ↦ F n x := funext fun x ↦ (hs n x).symm
    have h1 : F n ∈ AnalysisToolkit.paleyWienerLp ((1 - ε n / 2) * Real.pi) 1 :=
      ⟨hFd n, hFt n, e ▸ memLp_one_iff_integrable.2 (s n).integrable⟩
    set r : ℝ := (1 - ε n / 2) / 2 with hr
    have h2 : tsupport (𝓕 (s n : ℝ → ℂ)) ⊆ Icc (-r) r := by
      refine closure_minimal (fun ξ hξ ↦ abs_le.1 (le_of_not_gt fun h ↦ hξ ?_)) isClosed_Icc
      rw [e]
      refine AnalysisToolkit.fourier_eq_zero_of_mem_paleyWienerLp_one h1 ?_
      have h3 := mul_lt_mul_of_pos_left h (by positivity : 0 < 2 * Real.pi)
      refine lt_of_eq_of_lt ?_ h3
      rw [hr]
      ring
    have h4 : r < 1 / 2 := by
      rw [hr]
      linarith [hε0 n]
    exact h2.trans (Icc_subset_Ioo (neg_lt_neg h4) h4)
  · simp only [hF, hG, mul_zero, hκ0, mul_one]
  · set P := ENNReal.ofReal p with hP
    have hP1 : 1 ≤ P := by rwa [hP, ENNReal.one_le_ofReal]
    set A : ℕ → ℝ → ℂ := fun n x ↦ (G n x - f x) * κ ((ε n / 2 : ℝ) * x) with hA
    set B : ℕ → ℝ → ℂ := fun n x ↦ f x * (κ ((ε n / 2 : ℝ) * x) - 1) with hB
    have hκc : ∀ n, Continuous fun x : ℝ ↦ κ ((ε n / 2 : ℝ) * x) := fun n ↦
      hκd.continuous.comp (by fun_prop)
    have hfc := continuous_ofReal_comp hf
    have hAm : ∀ n, AEStronglyMeasurable (A n) volume := fun n ↦
      (((continuous_ofReal_comp (hGm n)).sub hfc).mul (hκc n)).aestronglyMeasurable
    have hBm : ∀ n, AEStronglyMeasurable (B n) volume := fun n ↦
      (hfc.mul ((hκc n).sub continuous_const)).aestronglyMeasurable
    have hA0 : Tendsto (fun n ↦ eLpNorm (A n) P volume) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ 1 - ε n) atTop (𝓝 1) := by
        simpa using hεlim.const_sub 1
      have h2 := (tendsto_eLpNorm_comp_mul_sub hp hf.2.2).comp h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
        (fun _ ↦ zero_le) fun n ↦ eLpNorm_mono (hAm n) fun x ↦ ?_
      simp only [hA, hG, norm_mul, ← Complex.ofReal_mul (1 - ε n)]
      rw [← Complex.ofReal_mul (ε n / 2)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hκ1 _)
    have hB2 : ∀ n x, ‖B n x‖ ≤ 2 * ‖f x‖ := fun n x ↦ by
      simp only [hB, norm_mul]
      rw [mul_comm 2, ← Complex.ofReal_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_one]
      linarith [hκ1 (ε n / 2 * x)]
    have hBLp : ∀ n, MemLp (B n) P := fun n ↦
      (hf.2.2.norm.const_mul 2).mono' (hBm n) (.of_forall (hB2 n))
    have hB0 : Tendsto (fun n ↦ eLpNorm (B n) P volume) atTop (𝓝 0) := by
      have hi : Tendsto (fun n ↦ ∫ x, ‖B n x‖ ^ p) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ 2 ^ p * ‖f x‖ ^ p)
          (fun n ↦ (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable (hBm n).norm)
          ((integrable_norm_rpow_of_mem_PW hp0 hf).const_mul _) (fun n ↦ .of_forall fun x ↦ ?_)
          (.of_forall fun x ↦ ?_)
        · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.mul_rpow zero_le_two (norm_nonneg _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hB2 n x) hp0.le
        · have h1 : Tendsto (fun n ↦ ((ε n / 2 : ℝ) : ℂ) * x) atTop (𝓝 0) := by
            have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (hεlim.div_const 2)
            simpa [Function.comp_def] using h.mul_const (x : ℂ)
          have h2 : Tendsto (fun n ↦ B n x) atTop (𝓝 (f x * (1 - 1))) := by
            have h := (hκd.continuous.tendsto 0).comp h1
            rw [hκ0] at h
            exact (h.sub_const 1).const_mul (f x)
          rw [sub_self, mul_zero] at h2
          have h3 := h2.norm.rpow_const (p := p) (Or.inr hp0.le)
          rwa [norm_zero, Real.zero_rpow hp0.ne'] at h3
      rw [integral_zero] at hi
      have h := ENNReal.tendsto_ofReal (hi.rpow_const (p := p⁻¹) (Or.inr (inv_nonneg.2 hp0.le)))
      rw [Real.zero_rpow (inv_ne_zero hp0.ne'), ENNReal.ofReal_zero] at h
      refine h.congr fun n ↦ ?_
      rw [(hBLp n).eLpNorm_eq_integral_rpow_norm (by simpa [hP] using hp0) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp0.le]
    have h := hA0.add hB0
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun n ↦ ?_
    have e : (fun x : ℝ ↦ F n x - f x) = A n + B n := by
      funext x
      simp only [hF, hA, hB, Pi.add_apply]
      ring
    rw [e]
    exact eLpNorm_add_le hP1

/-- The identity `∫ x² sinc² (πεx) u((1 - 2ε) x) |u(x)|^{p-2} u(x) dx = 0` of Corollary 3.7. -/
private lemma integral_sq_sinc_eq_zero (hp : 1 ≤ p) (hφ : IsExtremal p φ) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < 1 / 2) :
    ∫ x : ℝ, x ^ 2 * Real.sinc (Real.pi * ε * x) ^ 2 * (φ ((1 - 2 * ε) * x : ℝ)).re *
      (|(φ x).re| ^ (p - 2) * (φ x).re) = 0 := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have h0 : φ 0 ≠ 0 := by simp [hφ.2.1]
  have hφ0 : φ ≠ 0 := fun h ↦ h0 (by simp [h])
  have hN : 0 < normPow p φ := normPow_pos hp0 hφ.1 h0
  have hφr := ofReal_re_apply hp0 hφ
  have ha : 0 < Real.pi * ε := by positivity
  have hb : (0 : ℝ) < 1 - 2 * ε := by linarith
  have hm := sin_sq_mul_mem hφ.1 ha hb (by ring)
  have h := (isExtremal_iff_forall_integral_mul_dualFun hp hφ.1 hφ0).1 hφ _ hm
  have e : ∀ x : ℝ, Complex.sin ((Real.pi * ε : ℝ) * (x : ℂ)) ^ 2 / ((Real.pi * ε : ℝ) : ℂ) ^ 2
        * φ ((1 - 2 * ε : ℝ) * (x : ℂ)) * dualFun p φ x
      = ((x ^ 2 * Real.sinc (Real.pi * ε * x) ^ 2 * (φ ((1 - 2 * ε) * x : ℝ)).re *
          (|(φ x).re| ^ (p - 2) * (φ x).re) / normPow p φ : ℝ) : ℂ) := by
    intro x
    have hs : x ^ 2 * Real.sinc (Real.pi * ε * x) ^ 2
        = Real.sin (Real.pi * ε * x) ^ 2 / (Real.pi * ε) ^ 2 := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      rw [Real.sinc_of_ne_zero (mul_ne_zero ha.ne' hx)]
      field_simp
    rw [dualFun_eq_of_real hφr, ← Complex.ofReal_mul (1 - 2 * ε), ← hφr ((1 - 2 * ε) * x),
      ← Complex.ofReal_mul (Real.pi * ε), ← Complex.ofReal_sin, hs]
    simp only [Complex.ofReal_re]
    push_cast
    ring
  simp only [e, mul_zero, Complex.sin_zero] at h
  rw [integral_complex_ofReal, integral_div] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
    Complex.ofReal_eq_zero, div_eq_zero_iff] at h
  exact h.resolve_right hN.ne'

/-- **Corollary 3.7.** For `1 ≤ p < ∞`, `∫ x² |φ_p(x)|^p dx = ∞`. -/
theorem IsExtremal.lintegral_sq_mul_eq_top (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2 * ‖φ x‖ ^ p) = ∞ := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hP0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hP1 : 1 ≤ ENNReal.ofReal p := by rwa [ENNReal.one_le_ofReal]
  by_contra htop
  have hφr := ofReal_re_apply hp0 hφ
  set u : ℝ → ℝ := fun x ↦ (φ x).re with hu
  have huc : Continuous u := Complex.continuous_re.comp (continuous_ofReal_comp hφ.1)
  have hun : ∀ x : ℝ, ‖φ x‖ = |u x| := fun x ↦ by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hu, hφr]
  have hsq : Integrable fun x : ℝ ↦ x ^ 2 * |u x| ^ p := by
    have hc : Continuous fun x : ℝ ↦ x ^ 2 * |u x| ^ p :=
      (continuous_pow 2).mul (huc.abs.rpow_const fun _ ↦ Or.inr hp0.le)
    refine ⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (.of_forall fun x ↦ mul_nonneg (sq_nonneg x) (Real.rpow_nonneg (abs_nonneg _) _))).2 ?_⟩
    simp only [← hun]
    exact Ne.lt_top htop
  -- `w = |x|^{2/p} u` and `v = |x|^{2(p-1)/p} |u|^{p-2} u`
  set w : ℝ → ℝ := fun x ↦ |x| ^ (2 / p) * u x with hw
  set v : ℝ → ℝ := fun x ↦ |x| ^ (2 - 2 / p) * (|u x| ^ (p - 2) * u x) with hv
  have h2p : 0 ≤ 2 / p := by positivity
  have hwc : Continuous w :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr h2p).mul huc
  have hvm : AEStronglyMeasurable v volume := by
    have h1 := huc.measurable
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hwn : ∀ x, ‖w x‖ = |x| ^ (2 / p) * |u x| := fun x ↦ by
    rw [hw, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hwp : ∀ x, ‖w x‖ ^ p = x ^ 2 * |u x| ^ p := fun x ↦ by
    rw [hwn, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _),
      ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hp0.ne', Real.rpow_two, sq_abs]
  have hwm : MemLp w (ENNReal.ofReal p) := by
    refine (integrable_norm_rpow_iff hwc.aestronglyMeasurable hP0 ENNReal.ofReal_ne_top).1 ?_
    simp only [ENNReal.toReal_ofReal hp0.le, hwp]
    exact hsq
  have hvw : ∀ x, ‖v x‖ ≤ ‖w x‖ ^ (p - 1) := by
    intro x
    rcases eq_or_ne (u x) 0 with h | h
    · simp only [hv, h, mul_zero, norm_zero]
      exact Real.rpow_nonneg (norm_nonneg _) _
    refine le_of_eq ?_
    rw [hwn, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _),
      ← Real.rpow_mul (abs_nonneg _),
      show 2 / p * (p - 1) = 2 - 2 / p by field_simp]
    simp only [hv, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [← Real.rpow_add_one (abs_ne_zero.2 h)]
    ring_nf
  have hwv : ∀ (g : ℝ → ℝ) (x : ℝ), ‖g x * v x‖ ≤ ‖g x‖ * ‖w x‖ ^ (p - 1) := fun g x ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hvw x) (norm_nonneg _)
  have hint : ∀ g : ℝ → ℝ, MemLp g (ENNReal.ofReal p) → Integrable fun x ↦ g x * v x :=
    fun g hg ↦ (integrable_norm_mul_rpow hp hg hwm).mono'
      (hg.aestronglyMeasurable.mul hvm) (.of_forall (hwv g))
  have hprod : ∀ a x : ℝ, |x| ^ (2 / p) * u (a * x) * v x
      = x ^ 2 * u (a * x) * (|u x| ^ (p - 2) * u x) := by
    intro a x
    have e : |x| ^ (2 / p) * |x| ^ (2 - 2 / p) = x ^ 2 := by
      rw [← Real.rpow_add' (abs_nonneg _) (by rw [add_sub_cancel]; exact two_ne_zero),
        add_sub_cancel, Real.rpow_two, sq_abs]
    rw [← e]
    simp only [hv]
    ring
  -- the dilations
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 4) with hε
  have hε0 : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε4 : ∀ n, ε n ≤ 1 / 4 := fun n ↦
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_add_atTop_iff_nat 3).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine h.congr fun n ↦ ?_
    simp only [hε, Nat.cast_add, Nat.cast_ofNat]
    ring
  set a : ℕ → ℝ := fun n ↦ 1 - 2 * ε n with ha
  have ha0 : ∀ n, 0 < a n := fun n ↦ by
    simp only [ha]
    linarith [hε4 n]
  have halim : Tendsto a atTop (𝓝 1) := by
    simpa using (hεlim.const_mul 2).const_sub 1
  set c : ℕ → ℝ := fun n ↦ a n ^ (-(2 / p)) with hc
  have hclim : Tendsto c atTop (𝓝 1) := by
    simpa using halim.rpow_const (p := -(2 / p)) (Or.inl one_ne_zero)
  set wn : ℕ → ℝ → ℝ := fun n x ↦ |x| ^ (2 / p) * u (a n * x) with hwn'
  have hwne : ∀ n x, wn n x = c n * w (a n * x) := fun n x ↦ by
    simp only [hwn', hc, hw]
    rw [abs_mul, abs_of_pos (ha0 n), Real.mul_rpow (ha0 n).le (abs_nonneg _), ← mul_assoc,
      ← mul_assoc, ← Real.rpow_add (ha0 n), neg_add_cancel, Real.rpow_zero, one_mul]
  have hwa : ∀ n, MemLp (fun x ↦ w (a n * x)) (ENNReal.ofReal p) := fun n ↦ by
    have hm := Real.map_volume_mul_left (ha0 n).ne'
    have h : MemLp w (ENNReal.ofReal p) (Measure.map (a n * ·) volume) := by
      rw [hm]; exact hwm.smul_measure ENNReal.ofReal_ne_top
    exact h.comp_of_map (by fun_prop)
  have hwnm : ∀ n, MemLp (wn n) (ENNReal.ofReal p) := fun n ↦ by
    rw [show wn n = fun x ↦ c n * w (a n * x) from funext (hwne n)]
    exact (hwa n).const_mul _
  have hd : Tendsto (fun n ↦ eLpNorm (fun x ↦ wn n x - w x) (ENNReal.ofReal p)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ w (a n * x) - w x) (ENNReal.ofReal p)) atTop
        (𝓝 0) := by
      have h := tendsto_eLpNorm_comp_mul_sub hp (w := fun x ↦ (w x : ℂ)) hwm.ofReal
      simp only [← Complex.ofReal_sub] at h
      refine (h.comp halim).congr fun n ↦ ?_
      refine eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((hwa n).sub hwm).aestronglyMeasurable) ((hwa n).sub hwm).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      exact Complex.norm_real _
    have h2 : Tendsto (fun n ↦ ‖c n‖ₑ * eLpNorm (fun x ↦ w (a n * x) - w x)
        (ENNReal.ofReal p) + ‖c n - 1‖ₑ * eLpNorm w (ENNReal.ofReal p)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n ↦ ‖c n‖ₑ) atTop (𝓝 ‖(1 : ℝ)‖ₑ) := hclim.eNorm
      have h4 : Tendsto (fun n ↦ ‖c n - 1‖ₑ) atTop (𝓝 ‖(1 : ℝ) - 1‖ₑ) := (hclim.sub_const 1).eNorm
      rw [sub_self, eNorm_zero] at h4
      have h5 := ENNReal.Tendsto.mul h3 (Or.inr ENNReal.zero_ne_top) h1 (Or.inr (by simp))
      have h6 := ENNReal.Tendsto.mul_const (b := eLpNorm w (ENNReal.ofReal p)) h4
        (Or.inr hwm.eLpNorm_ne_top)
      simpa using h5.add h6
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
      fun n ↦ ?_
    have e : (fun x ↦ wn n x - w x)
        = c n • (fun x ↦ w (a n * x) - w x) + (c n - 1) • w := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwne]
      ring
    rw [e, ← eLpNorm_const_smul, ← eLpNorm_const_smul]
    exact eLpNorm_add_le hP1
  -- the limit of the identities
  set σ : ℕ → ℝ → ℝ := fun n x ↦ Real.sinc (Real.pi * ε n * x) ^ 2 with hσ
  have hσ1 : ∀ n x, ‖σ n x‖ ≤ 1 := fun n x ↦ by
    rw [hσ, Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
    exact Real.abs_sinc_le_one _
  have hσc : ∀ n, Continuous (σ n) := fun n ↦
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
  have hσlim : ∀ x, Tendsto (fun n ↦ σ n x) atTop (𝓝 1) := fun x ↦ by
    have h : Tendsto (fun n ↦ Real.pi * ε n * x) atTop (𝓝 0) := by
      simpa using (hεlim.const_mul Real.pi).mul_const x
    have h' := ((Real.continuous_sinc.tendsto 0).comp h).pow 2
    simpa using h'
  have hzero : ∀ n, ∫ x, σ n x * (wn n x * v x) = 0 := fun n ↦ by
    have h := integral_sq_sinc_eq_zero hp hφ (hε0 n) (by linarith [hε4 n])
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans h
    simp only [hσ, hwn', hprod]
    simp only [ha, hu]
    ring
  have hlim1 : Tendsto (fun n ↦ ∫ x, σ n x * ((wn n x - w x) * v x)) atTop (𝓝 0) := by
    have h1 := (tendsto_integral_rpow_of_eLpNorm hp0 (fun n ↦ (hwnm n).sub hwm) hd).mul_const
      ((∫ x, ‖w x‖ ^ p) ^ (1 - 1 / p))
    rw [zero_mul] at h1
    refine squeeze_zero_norm (fun n ↦ ?_) h1
    refine (norm_integral_le_of_norm_le
      (integrable_norm_mul_rpow hp ((hwnm n).sub hwm) hwm) (.of_forall fun x ↦ ?_)).trans
      (integral_norm_mul_rpow_le hp ((hwnm n).sub hwm) hwm)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hσ1 n x)).trans
      (hwv (fun y ↦ wn n y - w y) x)
  have hlim2 : Tendsto (fun n ↦ ∫ x, σ n x * (w x * v x)) atTop (𝓝 (∫ x, w x * v x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖w x * v x‖)
      (fun n ↦ (hσc n).aestronglyMeasurable.mul (hint w hwm).aestronglyMeasurable)
      (hint w hwm).norm (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hσ1 n x)
    · simpa using (hσlim x).mul_const (w x * v x)
  have hsum : ∀ n, ∫ x, σ n x * (wn n x * v x)
      = (∫ x, σ n x * ((wn n x - w x) * v x)) + ∫ x, σ n x * (w x * v x) := by
    intro n
    have hi : ∀ g : ℝ → ℝ, MemLp g (ENNReal.ofReal p) → Integrable fun x ↦ σ n x * (g x * v x) :=
      fun g hg ↦ (hint g hg).bdd_mul (c := 1) (hσc n).aestronglyMeasurable
        (.of_forall (hσ1 n))
    rw [← integral_add (hi (fun x ↦ wn n x - w x) ((hwnm n).sub hwm)) (hi w hwm)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have hlim := hlim1.add hlim2
  simp only [← hsum, hzero, zero_add] at hlim
  have hmain : ∫ x, w x * v x = 0 := (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  have hwve : ∀ x, w x * v x = x ^ 2 * |u x| ^ p := fun x ↦ by
    have h := hprod 1 x
    rw [one_mul] at h
    rw [← abs_rpow_sub_two_mul_sq hp0.ne' (u x), hw]
    simp only [h]
    ring
  simp only [hwve] at hmain
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x ↦ mul_nonneg (sq_nonneg x) (Real.rpow_nonneg (abs_nonneg _) _)) hsq).1 hmain
  have hc' : Continuous fun x : ℝ ↦ x ^ 2 * |u x| ^ p :=
    (continuous_pow 2).mul (huc.abs.rpow_const fun _ ↦ Or.inr hp0.le)
  have heq := (hc'.ae_eq_iff_eq volume continuous_zero).1 hae
  have h1 : ∀ᶠ x : ℝ in 𝓝 0, u x ≠ 0 :=
    huc.continuousAt.eventually_ne (by simp [hu, hφ.2.1])
  obtain ⟨x, hx1, hx0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0)).exists
  exact (mul_pos (sq_pos_of_ne_zero hx0) (Real.rpow_pos_of_pos (abs_pos.2 hx1) p)).ne'
    (congrFun heq x)

/-- **Corollary 3.8.** The unique extremal function for `p = 2` is `sinc πz`: here on `ℝ`.
(`C_2 = 1` is `pointConst_two`.) -/
theorem isExtremal_two_iff : IsExtremal 2 φ ↔
    Differentiable ℂ φ ∧ ∀ x : ℝ, φ x = (Real.sinc (Real.pi * x) : ℂ) := by
  set K : ℂ → ℂ := TauCeti.paleyWienerKernel Real.pi 0 with hK
  have hKx : ∀ x : ℝ, K x = (Real.sinc (Real.pi * x) : ℂ) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have h := TauCeti.paleyWienerKernel_ofReal_self Real.pi 0
      rw [Complex.ofReal_zero] at h
      rw [hK, Complex.ofReal_zero, h, mul_zero, Real.sinc_zero, Complex.ofReal_one]
      exact div_self (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
    · have h : (x : ℂ) ≠ starRingEnd ℂ (0 : ℂ) := by simpa using hx
      rw [hK, TauCeti.paleyWienerKernel_eq _ h,
        Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)]
      simp
  have hKm : K ∈ PW 2 := by
    rw [PW, ENNReal.ofReal_ofNat]
    refine (AnalysisToolkit.mem_paleyWienerLp_two_iff Real.pi_pos.le).2
      ⟨_, TauCeti.memLp_paleyWienerKernel_density Real.pi 0, ?_⟩
    funext z
    exact (TauCeti.paleyWienerKernel_def _ _ _).symm
  have hK0 : K 0 = 1 := by simpa using hKx 0
  have hKn : normPow 2 K = 1 := by
    have h := integral_mul_sinc hKm
    simp only [hKx, hK0, ← Complex.ofReal_mul, integral_complex_ofReal,
      Complex.ofReal_eq_one] at h
    rw [← h]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hKx, Complex.norm_real, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    exact sq _
  have hKe : IsExtremal 2 K :=
    isExtremal_of_normPow_le two_pos hKm hK0 (by rw [hKn, pointConst_two, inv_one])
  constructor
  · intro h
    obtain rfl := h.unique one_le_two hKe
    exact ⟨hKe.1.1, hKx⟩
  · rintro ⟨hd, h⟩
    rwa [eq_of_forall_ofReal_eq hd hKe.1.1 fun x ↦ by rw [h, hKx]]

/-- **Corollary 3.9.** For `1 ≤ p < ∞`, `φ` is the extremal function if and only if `Φ̂ = 1` on
`(-π, π)` in the sense of distributions: `∫ Φ f = f(0)` for the Schwartz functions `f` with Fourier
transform supported in a compact subset of the open band. (`𝓕` is Mathlib's Fourier transform: the
band `|ξ| < π` of the paper is `|ξ| < 1/2`.) -/
theorem isExtremal_iff_forall_schwartz (hp : 1 ≤ p) (hφ : φ ∈ PW p) (h0 : φ ≠ 0) :
    IsExtremal p φ ↔ ∀ f : 𝓢(ℝ, ℂ), tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Ioo (-(1 / 2)) (1 / 2) →
      ∫ x : ℝ, f x * dualFun p φ x = f 0 := by
  rw [isExtremal_iff_forall_integral_mul_dualFun hp hφ h0]
  constructor
  · intro h f hf
    obtain ⟨g, hg, hgf⟩ := exists_mem_PW_of_tsupport (one_pos.trans_le hp) f hf
    have h' := h g hg
    simp only [hgf] at h'
    rw [h', ← Complex.ofReal_zero, hgf]
  · intro h f hf
    obtain ⟨F, s, hF, hs, hsupp, hF0, hlim⟩ := exists_schwartz_approx hp hf
    have h1 := tendsto_integral_mul_dualFun hp hφ (fun n ↦ (hF n).2.2) hf.2.2 hlim
    have h2 : ∀ n, ∫ x : ℝ, F n x * dualFun p φ x = f 0 := fun n ↦ by
      simp only [hs]
      rw [h (s n) (hsupp n), ← hs, Complex.ofReal_zero, hF0]
    simp only [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm

/-- **Theorem 3.10.** For `1 ≤ p < ∞` and `φ ∈ PW^p` with `φ(0) = 1`: if the functional
`f ↦ f(0) - (Φ * f)(0)` has norm at most `D` on `PW^p`, then `C_p^{1/p} ≤ 1/‖φ‖_p + D`.
The lower bound of (3.11) is the first inequality. -/
theorem pointConst_rpow_le_of_dual (hp : 1 ≤ p) (hφ : φ ∈ PW p) (h0 : φ 0 = 1) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ f ∈ PW p, ‖f 0 - ∫ x : ℝ, dualFun p φ x * f (-x)‖ ≤ D * normPow p f ^ (1 / p)) :
    normPow p φ ^ (-(1 / p)) ≤ pointConst p ^ (1 / p) ∧
      pointConst p ^ (1 / p) ≤ normPow p φ ^ (-(1 / p)) + D := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hN : 0 < normPow p φ := normPow_pos hp0 hφ (by simp [h0])
  have hC : 0 ≤ pointConst p := (pointConst_pos hp0).le
  have hroot : ∀ x : ℝ, 0 ≤ x → (x ^ p) ^ (1 / p) = x := fun x hx ↦ by
    rw [one_div, Real.rpow_rpow_inv hx hp0.ne']
  have hNinv : normPow p φ ^ (-(1 / p)) = (normPow p φ)⁻¹ ^ (1 / p) := by
    rw [Real.rpow_neg hN.le, Real.inv_rpow hN.le]
  constructor
  · rw [hNinv]
    refine Real.rpow_le_rpow (inv_nonneg.2 hN.le) ?_ (one_div_pos.2 hp0).le
    have h1 := norm_rpow_le_pointConst_mul hp0 hφ
    rw [h0, norm_one, Real.one_rpow] at h1
    rwa [inv_le_iff_one_le_mul₀ hN]
  set M : ℝ := normPow p φ ^ (-(1 / p)) + D with hM
  have hM0 : 0 ≤ M := add_nonneg (Real.rpow_nonneg hN.le _) hD
  have hmain : pointConst p ≤ M ^ p := by
    refine pointConst_le (Real.rpow_nonneg hM0 _) fun f hf ↦ ?_
    have hnf := normPow_nonneg p f
    have hb : ‖∫ x : ℝ, dualFun p φ x * f (-x)‖
        ≤ normPow p φ ^ (-(1 / p)) * normPow p f ^ (1 / p) := by
      have hm := (reflect_mem hf).2.2
      simp only [← Complex.ofReal_neg] at hm
      have h1 := norm_integral_mul_dualFun_le hp hφ hm
      simp only [Complex.ofReal_neg] at h1
      simp only [mul_comm (dualFun p φ _)]
      refine h1.trans_eq ?_
      have e : ∫ x : ℝ, ‖f (-x : ℂ)‖ ^ p = normPow p f := by
        simp only [← Complex.ofReal_neg]
        exact integral_neg_eq_self (fun y : ℝ ↦ ‖f y‖ ^ p) volume
      rw [e, mul_div_assoc, mul_comm]
      congr 1
      rw [div_eq_iff hN.ne', ← Real.rpow_add_one hN.ne']
      ring_nf
    have h2 : ‖f 0‖ ≤ M * normPow p f ^ (1 / p) := by
      have h3 := norm_add_le (f 0 - ∫ x : ℝ, dualFun p φ x * f (-x))
        (∫ x : ℝ, dualFun p φ x * f (-x))
      rw [sub_add_cancel] at h3
      rw [hM, add_mul, add_comm (_ * _)]
      exact h3.trans (add_le_add (h f hf) hb)
    refine (Real.rpow_le_rpow (norm_nonneg _) h2 hp0.le).trans_eq ?_
    rw [Real.mul_rpow hM0 (Real.rpow_nonneg hnf _), one_div, Real.rpow_inv_rpow hnf hp0.ne']
  refine (Real.rpow_le_rpow hC hmain (one_div_pos.2 hp0).le).trans_eq ?_
  exact hroot M hM0

/-- For `g ∈ PW^p ∩ PW^1`, `∫ (φ₂ - Φ * φ₂)(x) g(-x) dx = g(0) - ∫ Φ(x) g(-x) dx`. -/
private lemma integral_sinc_sub_conv_mul (hp : 1 < p) (hpq : p.HolderConjugate q) (hφ : φ ∈ PW p)
    {g : ℂ → ℂ} (hg2 : g ∈ PW 2) (hg1 : Integrable fun x : ℝ ↦ g x) :
    Integrable (fun x : ℝ ↦ ((Real.sinc (Real.pi * x) : ℂ) -
        ∫ y : ℝ, dualFun p φ y * (Real.sinc (Real.pi * (x - y)) : ℂ)) * g (-x)) ∧
      ∫ x : ℝ, ((Real.sinc (Real.pi * x) : ℂ) -
          ∫ y : ℝ, dualFun p φ y * (Real.sinc (Real.pi * (x - y)) : ℂ)) * g (-x)
        = g 0 - ∫ x : ℝ, dualFun p φ x * g (-x) := by
  set S : ℝ → ℂ := fun x ↦ (Real.sinc (Real.pi * x) : ℂ) with hS
  have hSe : ∀ x, (Real.sinc (Real.pi * x) : ℂ) = S x := fun _ ↦ rfl
  simp only [hSe]
  have hSc : Continuous S :=
    Complex.continuous_ofReal.comp (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
  have hSm : MemLp S (ENNReal.ofReal p) := memLp_sinc_pi hp
  have hSsub : ∀ x : ℝ, MemLp (fun y ↦ S (x - y)) (ENNReal.ofReal p) := fun x ↦
    hSm.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hΦm : MemLp (dualFun p φ) (ENNReal.ofReal q) := by
    rw [hpq.conjugate_eq]
    refine ((memLp_norm_rpow_sub_one hp hφ.2.2).const_mul (normPow p φ)⁻¹).mono'
      (measurable_dualFun hφ).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [← div_eq_inv_mul]
    exact norm_dualFun_le x
  have := hpq.symm.ennrealOfReal
  have hmul : ∀ x : ℝ, Integrable fun y ↦ dualFun p φ y * S (x - y) := fun x ↦
    hΦm.integrable_mul (hSsub x)
  have hgn : Integrable fun x : ℝ ↦ g (-x : ℝ) := hg1.comp_neg
  have hH : Integrable (fun z : ℝ × ℝ ↦ dualFun p φ z.2 * S (z.1 - z.2) * g (-z.1 : ℝ))
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable
        (fun z : ℝ × ℝ ↦ dualFun p φ z.2 * S (z.1 - z.2) * g (-z.1 : ℝ))
        (volume.prod volume) := by
      refine (((measurable_dualFun hφ).comp measurable_snd).mul
        (hSc.measurable.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable.mul ?_
      exact hgn.aestronglyMeasurable.comp_fst
    refine (integrable_prod_iff hm).2 ⟨.of_forall fun x ↦ (hmul x).mul_const (g (-x : ℝ)), ?_⟩
    set C : ℝ := (∫ y, ‖S y‖ ^ p) ^ (1 / p) * (∫ y, ‖dualFun p φ y‖ ^ q) ^ (1 / q)
    have hbound : ∀ x : ℝ, ∫ y, ‖dualFun p φ y * S (x - y)‖ ≤ C := by
      intro x
      have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume) (f := fun y ↦ S (x - y))
        (g := dualFun p φ) hpq (hSsub x) hΦm
      rw [integral_sub_left_eq_self (fun y ↦ ‖S y‖ ^ p) volume x] at h
      simpa only [norm_mul, mul_comm ‖dualFun p φ _‖] using h
    refine (hgn.norm.const_mul C).mono' hm.norm.integral_prod_right' (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [norm_mul _ (g _)]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
  have hgneg : (fun z ↦ g (-z)) ∈ PW 2 := reflect_mem hg2
  have h1 : Integrable fun x : ℝ ↦ S x * g (-x : ℝ) := by
    have := Real.HolderConjugate.two_two.ennrealOfReal
    exact (memLp_sinc_pi one_lt_two).integrable_mul (q := ENNReal.ofReal 2)
      (by simpa only [← Complex.ofReal_neg] using hgneg.2.2)
  have h1v : ∫ x : ℝ, S x * g (-x : ℝ) = g 0 := by
    have h := integral_mul_sinc hgneg
    simp only [neg_zero] at h
    rw [← h]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hS, Complex.ofReal_neg, mul_comm]
  have h2 : Integrable fun x : ℝ ↦ (∫ y, dualFun p φ y * S (x - y)) * g (-x : ℝ) := by
    refine hH.integral_prod_left.congr (.of_forall fun x ↦ ?_)
    exact integral_mul_const (g (-x : ℝ)) fun y ↦ dualFun p φ y * S (x - y)
  have h2v : ∫ x : ℝ, (∫ y, dualFun p φ y * S (x - y)) * g (-x : ℝ)
      = ∫ y : ℝ, dualFun p φ y * g (-y : ℝ) := by
    simp only [← integral_mul_const]
    rw [integral_integral_swap hH]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [mul_assoc]
    rw [integral_const_mul]
    congr 1
    have hm : (fun z ↦ g (-(z + y))) ∈ PW 2 :=
      AnalysisToolkit.comp_add_ofReal_mem_paleyWienerLp hgneg y
    have h := integral_mul_sinc hm
    rw [zero_add] at h
    simp only [Complex.ofReal_neg]
    rw [← h, ← integral_add_right_eq_self (fun x : ℝ ↦ S (x - y) * g (-(x : ℂ))) y]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [hS, add_sub_cancel_right, Complex.ofReal_add, mul_comm]
  simp only [Complex.ofReal_neg] at h1 h1v h2 h2v
  simp only [sub_mul]
  exact ⟨h1.sub h2, by rw [integral_sub h1 h2, h1v, h2v]⟩

/-- **Theorem 3.10** for `1 < p < ∞`, as in the paper: `D = ‖φ₂ - Φ * φ₂‖_q`, `φ₂ = sinc π·`.
The lower bound of (3.11) is in `pointConst_rpow_le_of_dual`. -/
theorem pointConst_rpow_le_eLpNorm (hp : 1 < p) (hpq : p.HolderConjugate q) (hφ : φ ∈ PW p)
    (h0 : φ 0 = 1) :
    ENNReal.ofReal (pointConst p ^ (1 / p)) ≤ ENNReal.ofReal (normPow p φ ^ (-(1 / p))) +
      eLpNorm (fun x : ℝ ↦ (Real.sinc (Real.pi * x) : ℂ) -
        ∫ y : ℝ, dualFun p φ y * (Real.sinc (Real.pi * (x - y)) : ℂ)) (ENNReal.ofReal q) := by
  have hp0 : 0 < p := one_pos.trans hp
  set h : ℝ → ℂ := fun x ↦ (Real.sinc (Real.pi * x) : ℂ) -
    ∫ y : ℝ, dualFun p φ y * (Real.sinc (Real.pi * (x - y)) : ℂ) with hh
  rcases eq_or_ne (eLpNorm h (ENNReal.ofReal q)) ∞ with htop | htop
  · rw [htop, add_top]
    exact le_top
  have hhm : MemLp h (ENNReal.ofReal q) :=
    (memLp_iff_eLpNorm_of_ne_zero (by simpa using hpq.symm.pos)).2 (lt_top_iff_ne_top.2 htop)
  set D : ℝ := (eLpNorm h (ENNReal.ofReal q)).toReal with hD
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hDq : D = (∫ x, ‖h x‖ ^ q) ^ (1 / q) := by
    rw [hD, hhm.eLpNorm_eq_integral_rpow_norm (by simpa using hpq.symm.pos)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpq.symm.pos.le,
      ENNReal.toReal_ofReal (by positivity), one_div]
  have key : ∀ f ∈ PW p,
      ‖f 0 - ∫ x : ℝ, dualFun p φ x * f (-x)‖ ≤ D * normPow p f ^ (1 / p) := by
    intro f hf
    obtain ⟨F, s, hF, hs, -, hF0, hlim⟩ := exists_schwartz_approx hp.le hf
    have hstep : ∀ n, ‖f 0 - ∫ x : ℝ, dualFun p φ x * F n (-x)‖
        ≤ D * normPow p (F n) ^ (1 / p) := by
      intro n
      have hi : Integrable fun x : ℝ ↦ F n x :=
        (s n).integrable.congr (.of_forall fun x ↦ (hs n x).symm)
      have h2 : F n ∈ PW 2 := by
        refine ⟨(hF n).1, (hF n).2.1, ?_⟩
        rw [ENNReal.ofReal_ofNat]
        simp only [hs]
        exact (s n).memLp 2 two_ne_zero
      have e := (integral_sinc_sub_conv_mul hp hpq hφ h2 hi).2
      rw [hF0] at e
      rw [← e]
      have hm := (reflect_mem (hF n)).2.2
      simp only [← Complex.ofReal_neg] at hm
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [norm_mul]
      have h3 := integral_mul_norm_le_Lp_mul_Lq (μ := volume) (f := fun x : ℝ ↦ F n (-x : ℝ))
        (g := h) hpq hm hhm
      have e' : ∫ x : ℝ, ‖F n (-x : ℝ)‖ ^ p = normPow p (F n) :=
        integral_neg_eq_self (fun y : ℝ ↦ ‖F n y‖ ^ p) volume
      rw [e', ← hDq, mul_comm] at h3
      simp only [mul_comm ‖F n _‖] at h3
      simpa only [hh, Complex.ofReal_neg] using h3
    have hfm : MemLp (fun x : ℝ ↦ f (-x : ℝ)) (ENNReal.ofReal p) := by
      simpa only [← Complex.ofReal_neg] using (reflect_mem hf).2.2
    have hFm : ∀ n, MemLp (fun x : ℝ ↦ F n (-x : ℝ)) (ENNReal.ofReal p) := fun n ↦ by
      simpa only [← Complex.ofReal_neg] using (reflect_mem (hF n)).2.2
    have hlim' : Tendsto (fun n ↦ eLpNorm (fun x : ℝ ↦ F n (-x : ℝ) - f (-x : ℝ))
        (ENNReal.ofReal p)) atTop (𝓝 0) := by
      refine hlim.congr fun n ↦ ?_
      exact (eLpNorm_comp_measurePreserving
        (((hF n).2.2.sub hf.2.2).aestronglyMeasurable)
        (Measure.measurePreserving_neg volume)).symm
    have h1 := tendsto_integral_mul_dualFun hp.le hφ hFm hfm hlim'
    have h1' : Tendsto (fun n ↦ ∫ x : ℝ, dualFun p φ x * F n (-x)) atTop
        (𝓝 (∫ x : ℝ, dualFun p φ x * f (-x))) := by
      simpa only [Complex.ofReal_neg, mul_comm] using h1
    have h2 : Tendsto (fun n ↦ normPow p (F n) ^ (1 / p)) atTop (𝓝 (normPow p f ^ (1 / p))) := by
      have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
      have e : ∀ (g : ℂ → ℂ) (hg : MemLp (fun x : ℝ ↦ g x) (ENNReal.ofReal p)),
          ‖hg.toLp _‖ = normPow p g ^ (1 / p) := fun g hg ↦ by
        rw [Lp.norm_toLp, hg.eLpNorm_eq_integral_rpow_norm (by simpa using hp0)
          ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le,
          ENNReal.toReal_ofReal (by positivity), one_div, normPow]
      have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n (x : ℝ) ↦ F n x)
        (fun n ↦ (hF n).2.2) _ hf.2.2).2 hlim
      simpa only [e] using h.norm
    exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub h1').norm) (h2.const_mul D) hstep
  have hmain := (pointConst_rpow_le_of_dual hp.le hφ h0 hD0 key).2
  refine (ENNReal.ofReal_le_ofReal hmain).trans_eq ?_
  rw [ENNReal.ofReal_add (Real.rpow_nonneg (normPow_nonneg p φ) _) hD0, hD,
    ENNReal.ofReal_toReal htop]

end PointEval
