/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Basic
public import TauCeti.Analysis.Complex.DivisorFactorization
public import TauCeti.Analysis.Complex.Hadamard.OrderOne
public import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability

/-!
# Entire functions of exponential type with real zeros

The consequences of Hadamard's factorization theorem that the paper uses.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p t : ℝ} {f g : ℂ → ℂ}

/-! ### Hadamard's factorization in the form used here -/

/-- A function of exponential type has order at most one. -/
private theorem orderLE_one_of_isExpTypeLE (ht : AnalysisToolkit.IsExpTypeLE t f) :
    TauCeti.OrderLE f 1 := by
  refine TauCeti.orderLE_of_forall_exists_norm_le_mul_exp_rpow fun b hb ↦ ?_
  obtain ⟨C, hC0, hC⟩ := ht.exists_pos one_pos
  set a := max (t + 1) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  refine ⟨C * Real.exp (a * a ^ (b - 1)⁻¹), fun z ↦ (hC z).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  have hr0 := norm_nonneg z
  have hb1 : 0 < b - 1 := by linarith
  have h1 : (t + 1) * ‖z‖ ≤ a * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) hr0
  refine h1.trans ?_
  rcases le_or_gt a (‖z‖ ^ (b - 1)) with h | h
  · have h2 : ‖z‖ ^ (b - 1) * ‖z‖ = ‖z‖ ^ b := by
      conv_rhs => rw [show b = b - 1 + 1 by ring]
      rw [Real.rpow_add' hr0 (by linarith), Real.rpow_one]
    have h3 : 0 ≤ a * a ^ (b - 1)⁻¹ := mul_nonneg ha0 (Real.rpow_nonneg ha0 _)
    calc a * ‖z‖ ≤ ‖z‖ ^ (b - 1) * ‖z‖ := mul_le_mul_of_nonneg_right h hr0
      _ ≤ _ := by linarith
  · have h2 : ‖z‖ ≤ a ^ (b - 1)⁻¹ := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hr0 _) h.le (inv_nonneg.2 hb1.le)
      rwa [Real.rpow_rpow_inv hr0 hb1.ne'] at this
    calc a * ‖z‖ ≤ a * a ^ (b - 1)⁻¹ := mul_le_mul_of_nonneg_left h2 ha0
      _ ≤ a * a ^ (b - 1)⁻¹ + ‖z‖ ^ b := le_add_of_nonneg_right (Real.rpow_nonneg hr0 _)

/-- Hadamard's factorization `f(z) = f(0) e^{bz} P(z)`, where `b = f'(0)/f(0)` and `P` is the
canonical product of genus one over the zeros of `f`. -/
private theorem hadamard_eq (hf : Differentiable ℂ f) (ht : AnalysisToolkit.IsExpTypeLE t f)
    (h0 : f 0 ≠ 0) (z : ℂ) :
    f z = f 0 * Complex.exp (logDeriv f 0 * z) * TauCeti.divisorProductOne f z :=
  (orderLE_one_of_isExpTypeLE ht).eq_mul_cexp_logDeriv_mul_divisorProductOne hf h0 z

/-- The canonical product of genus one converges unconditionally, each zero `ρ` repeated according
to its multiplicity. -/
private theorem hadamard_hasProd (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE t f) (z : ℂ) :
    HasProd (fun ρ : ℂ ↦ ((1 - ρ⁻¹ * z) * Complex.exp (ρ⁻¹ * z)) ^ analyticOrderNatAt f ρ)
      (TauCeti.divisorProductOne f z) := by
  have h := TauCeti.hasProd_divisorProductOne
    ((orderLE_one_of_isExpTypeLE ht).summable_divisor_toNat_mul_norm_inv_sq hf (by norm_num)) z
  simpa only [hf.divisor_univ_eq_analyticOrderNatAt, Int.toNat_natCast,
    Complex.weierstrassFactor_one_left] using h

/-- A nonzero entire function has finitely many zeros in a bounded set of real numbers. -/
theorem finite_realZeros_inter_Icc (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (a b : ℝ) :
    (realZeros f ∩ Icc a b).Finite := by
  by_contra h
  obtain ⟨x, -, hx⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact h isCompact_Icc inter_subset_right
  have h1 : ∃ᶠ y : ℝ in 𝓝[≠] x, f y = 0 :=
    (accPt_iff_frequently_nhdsNE.1 hx).mono fun y hy ↦ hy.1
  have h2 : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.continuousWithinAt,
      eventually_nhdsWithin_of_forall fun y hy ↦ by simpa using hy⟩
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf.analyticAt w
  exact h0 (hfa.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ (x : ℂ)) (h2.frequently h1) (mem_univ 0))

/-- Real on `ℝ`: `f(conj z) = conj f(z)`. -/
theorem conj_apply_conj_of_real (hf : Differentiable ℂ f) (hr : ∀ x : ℝ, (f x).im = 0) (z : ℂ) :
    starRingEnd ℂ (f (starRingEnd ℂ z)) = f z := by
  have hg : Differentiable ℂ fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w)) := fun w ↦ by
    have := (hf (starRingEnd ℂ w)).conj_conj
    simpa [Function.comp_def] using this
  have h2 : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.continuousWithinAt,
      eventually_nhdsWithin_of_forall fun y hy ↦ by simpa using hy⟩
  have h3 : ∃ᶠ w in 𝓝[≠] (0 : ℂ), starRingEnd ℂ (f (starRingEnd ℂ w)) = f w :=
    h2.frequently (Frequently.of_forall fun x : ℝ ↦ by
      rw [Complex.conj_ofReal, Complex.conj_eq_iff_im.2 (hr x)])
  have h4 := AnalyticOnNhd.eq_of_frequently_eq (𝕜 := ℂ)
    (fun w _ ↦ hg.analyticAt w) (fun w _ ↦ hf.analyticAt w) h3
  exact congrFun h4 z

/-- If `f` is real on `ℝ`, then `f'(0)/f(0)` is real. -/
private theorem im_logDeriv_zero (hf : Differentiable ℂ f) (hr : ∀ x : ℝ, (f x).im = 0) :
    (logDeriv f 0).im = 0 := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (f x).im) (deriv f 0).im 0 := by
    have h : HasDerivAt f (deriv f 0) ((0 : ℝ) : ℂ) := by simpa using (hf 0).hasDerivAt
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h.comp_ofReal
  have h2 : (deriv f 0).im = 0 := by
    refine h1.unique ?_
    simp only [hr]
    exact hasDerivAt_const _ _
  have h3 : (f 0).im = 0 := by simpa using hr 0
  rw [logDeriv_apply, Complex.div_im, h2, h3]
  ring

/-- For a real zero `ρ`, the elementary factor is smallest on the real axis. -/
private theorem norm_factor_ofReal_le (ρ x y : ℝ) :
    ‖(1 - (ρ : ℂ)⁻¹ * x) * Complex.exp ((ρ : ℂ)⁻¹ * x)‖ ≤
      ‖(1 - (ρ : ℂ)⁻¹ * (x + y * Complex.I)) *
        Complex.exp ((ρ : ℂ)⁻¹ * (x + y * Complex.I))‖ := by
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have h1 : ((ρ : ℂ)⁻¹ * (x + y * Complex.I)).re = ((ρ : ℂ)⁻¹ * x).re := by
    simp [← Complex.ofReal_inv, Complex.mul_re]
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h2 : 1 - (ρ : ℂ)⁻¹ * x = ((1 - ρ⁻¹ * x : ℝ) : ℂ) := by push_cast; rfl
  have h3 : (1 - (ρ : ℂ)⁻¹ * (x + y * Complex.I)).re = 1 - ρ⁻¹ * x := by
    simp [← Complex.ofReal_inv, Complex.mul_re]
  rw [h2, Complex.norm_real, Real.norm_eq_abs, ← h3]
  exact Complex.abs_re_le_norm _

/-- For a function of exponential type, real on `ℝ` and with real zeros, `|f(x)| ≤ |f(x + iy)|`. -/
theorem norm_ofReal_le_norm_add_mul_I (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE t f) (h0 : f 0 ≠ 0) (hr : ∀ x : ℝ, (f x).im = 0)
    (hz : ∀ z, f z = 0 → z.im = 0) (x y : ℝ) : ‖f x‖ ≤ ‖f (x + y * Complex.I)‖ := by
  have hP (w : ℂ) := (hadamard_hasProd hf ht w).norm
  have hle : ‖TauCeti.divisorProductOne f x‖ ≤
      ‖TauCeti.divisorProductOne f (x + y * Complex.I)‖ := by
    refine le_of_tendsto_of_tendsto' (hP x) (hP (x + y * Complex.I)) fun s ↦
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ρ _ ↦ ?_
    simp only [norm_pow]
    by_cases hm : analyticOrderNatAt f ρ = 0
    · simp [hm]
    have hρ : ((ρ.re : ℝ) : ℂ) = ρ :=
      Complex.ext rfl (by simp [hz ρ (apply_eq_zero_of_analyticOrderNatAt_ne_zero hm)])
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [← hρ]
    exact norm_factor_ofReal_le _ _ _
  have hexp : ‖Complex.exp (logDeriv f 0 * x)‖ =
      ‖Complex.exp (logDeriv f 0 * (x + y * Complex.I))‖ := by
    rw [Complex.norm_exp, Complex.norm_exp]
    simp [Complex.mul_re, im_logDeriv_zero hf hr]
  rw [hadamard_eq hf ht h0 x, hadamard_eq hf ht h0 (x + y * Complex.I), norm_mul, norm_mul,
    norm_mul, norm_mul, hexp]
  gcongr

/-- Two functions of exponential type with the same zeros, with multiplicities, differ by a factor
`c e^{az}`. -/
theorem exists_eq_mul_exp_mul (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (htf : AnalysisToolkit.IsExpTypeLE t f) (htg : AnalysisToolkit.IsExpTypeLE t g)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) (h : ∀ z, analyticOrderAt f z = analyticOrderAt g z) :
    ∃ a : ℂ, ∀ z, g z = g 0 / f 0 * Complex.exp (a * z) * f z := by
  have hP : TauCeti.divisorProductOne g = TauCeti.divisorProductOne f := by
    funext z
    refine (hadamard_hasProd hg htg z).unique ?_
    have hord (ρ : ℂ) : analyticOrderNatAt g ρ = analyticOrderNatAt f ρ := by
      rw [analyticOrderNatAt, analyticOrderNatAt, h ρ]
    simpa only [hord] using hadamard_hasProd hf htf z
  refine ⟨logDeriv g 0 - logDeriv f 0, fun z ↦ ?_⟩
  rw [hadamard_eq hg htg hg0 z, hP, sub_mul, Complex.exp_sub]
  conv_rhs => rw [hadamard_eq hf htf hf0 z]
  have := Complex.exp_ne_zero (logDeriv f 0 * z)
  field_simp

/-- A function of exponential type with real zeros is, up to a factor `f(0) e^{iaz}` with `a` real,
a function that is real on `ℝ`; if `f` is bounded on `ℝ`, the type of this function is not
larger. -/
theorem exists_real_factor {τ M : ℝ} (hf : Differentiable ℂ f)
    (hτ : AnalysisToolkit.IsExpTypeLE τ f) (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (h0 : f 0 ≠ 0)
    (hz : ∀ z, f z = 0 → z.im = 0) :
    ∃ (a : ℝ) (g : ℂ → ℂ), Differentiable ℂ g ∧ AnalysisToolkit.IsExpTypeLE τ g ∧ g 0 = 1 ∧
      (∀ x : ℝ, (g x).im = 0) ∧ ∀ z, f z = f 0 * Complex.exp (Complex.I * a * z) * g z := by
  have hτ0 : 0 ≤ τ := by
    by_contra h
    exact h0 (congrFun (hτ.eq_zero_of_neg hf (not_le.1 h)) 0)
  set α := (logDeriv f 0).im
  set g : ℂ → ℂ := fun z ↦ f z * Complex.exp (-(Complex.I * α * z)) / f 0 with hg_def
  have hg : Differentiable ℂ g := by
    rw [hg_def]
    fun_prop
  have hfg (z : ℂ) : f z = f 0 * Complex.exp (Complex.I * α * z) * g z := by
    simp only [hg_def, Complex.exp_neg]
    have := Complex.exp_ne_zero (Complex.I * α * z)
    field_simp
  have hgP (z : ℂ) : g z = Complex.exp ((logDeriv f 0).re * z) * TauCeti.divisorProductOne f z := by
    have hb : logDeriv f 0 * z = (logDeriv f 0).re * z + Complex.I * α * z := by
      conv_lhs => rw [← Complex.re_add_im (logDeriv f 0)]
      ring
    refine mul_left_cancel₀ (mul_ne_zero h0 (Complex.exp_ne_zero (Complex.I * α * z))) ?_
    rw [← hfg z, hadamard_eq hf hτ h0 z, hb, Complex.exp_add]
    ring
  have hgr (x : ℝ) : (g x).im = 0 := by
    have hP : starRingEnd ℂ (TauCeti.divisorProductOne f x) = TauCeti.divisorProductOne f x := by
      have h1 := hadamard_hasProd hf hτ x
      refine (h1.map (starRingEnd ℂ) Complex.continuous_conj).unique (h1.congr_fun fun ρ ↦ ?_)
      by_cases hm : analyticOrderNatAt f ρ = 0
      · simp [hm]
      have hρ : starRingEnd ℂ ρ = ρ :=
        Complex.conj_eq_iff_im.2 (hz ρ (apply_eq_zero_of_analyticOrderNatAt_ne_zero hm))
      simp [← Complex.exp_conj, hρ]
    rw [← Complex.conj_eq_iff_im, hgP, map_mul, hP, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal]
  set M' := M / ‖f 0‖ with hM'
  have hf0 : 0 < ‖f 0‖ := norm_pos_iff.2 h0
  have hM'0 : 0 ≤ M' := div_nonneg ((norm_nonneg _).trans (hM 0)) hf0.le
  have hbound (z : ℂ) : ‖g z‖ ≤ M' * Real.exp (τ * |z.im| + α * z.im) := by
    have h1 := hτ.norm_le_mul_exp_abs_im hf hM z
    have h2 : ‖Complex.exp (-(Complex.I * α * z))‖ = Real.exp (α * z.im) := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    simp only [hg_def, norm_div, norm_mul, h2]
    rw [Real.exp_add, hM', div_mul_eq_mul_div, ← mul_assoc]
    gcongr
  have hsymm (z : ℂ) : ‖g (starRingEnd ℂ z)‖ = ‖g z‖ := by
    conv_rhs => rw [← conj_apply_conj_of_real hg hgr z]
    rw [RCLike.norm_conj]
  have hstrip (z : ℂ) : ‖g z‖ ≤ M' * Real.exp (τ * |z.im|) := by
    have h1 := hbound z
    have h2 := hbound (starRingEnd ℂ z)
    rw [hsymm, Complex.conj_im, abs_neg] at h2
    rcases le_total (α * z.im) 0 with h | h
    · exact h1.trans (by gcongr; linarith)
    · exact h2.trans (by gcongr; linarith)
  have hgb : ∃ C : ℝ, ∀ x : ℝ, ‖g x‖ ≤ C := ⟨M', fun x ↦ by simpa using hstrip x⟩
  refine ⟨α, g, hg, (AnalysisToolkit.isExpTypeLE_iff_exists_norm_le_im hτ0 hg hgb).2 ⟨M', hstrip⟩,
    ?_, hgr, hfg⟩
  simp [hg_def, h0]

/-- The product representation of an even function of exponential type whose zeros are the simple
zeros `±t_n`. -/
theorem hasProd_one_sub_sq_div_sq (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE t f) (h0 : f 0 = 1) (he : ∀ z, f (-z) = f z)
    {s : ℕ → ℝ} (hs : StrictMono s) (hs0 : 0 < s 0)
    (hz : ∀ z : ℂ, f z = 0 ↔ ∃ n, z = s n ∨ z = -s n) (h1 : ∀ n, deriv f (s n) ≠ 0) (z : ℂ) :
    HasProd (fun n ↦ 1 - z ^ 2 / (s n : ℂ) ^ 2) (f z) := by
  have h00 : f 0 ≠ 0 := by simp [h0]
  have hfa (w : ℂ) : AnalyticAt ℂ f w := hf.analyticAt w
  have hd0 : deriv f 0 = 0 := by
    have h1 : deriv (fun w ↦ f (-w)) 0 = -deriv f (-0) := deriv_comp_neg f 0
    rw [funext he, neg_zero] at h1
    exact CharZero.eq_neg_self_iff.1 h1
  have hP : TauCeti.divisorProductOne f z = f z := by
    rw [hadamard_eq hf ht h00 z, logDeriv_apply, hd0, h0]
    simp
  have hsn (n : ℕ) : 0 < s n := hs0.trans_le (hs.monotone n.zero_le)
  set e : ℕ × Bool → ℂ := fun q ↦ bif q.2 then (s q.1 : ℂ) else -(s q.1 : ℂ) with he_def
  have he_inj : Function.Injective e := by
    rintro ⟨n, b⟩ ⟨m, c⟩ h
    have h' := congrArg Complex.re h
    have hn := hsn n
    have hm := hsn m
    cases b <;> cases c <;>
      simp only [he_def, Bool.cond_true, Bool.cond_false, Complex.neg_re, Complex.ofReal_re] at h'
    · rw [hs.injective (neg_injective h')]
    · linarith
    · linarith
    · rw [hs.injective h']
  have hsimple (q : ℕ × Bool) : analyticOrderNatAt f (e q) = 1 := by
    obtain ⟨n, b⟩ := q
    have hz0 : f (e (n, b)) = 0 := by
      rw [hz]
      exact ⟨n, by cases b <;> simp [he_def]⟩
    have hd : deriv f (e (n, b)) ≠ 0 := by
      cases b
      · have h1' : deriv (fun w ↦ f (-w)) (s n : ℂ) = -deriv f (-(s n : ℂ)) := deriv_comp_neg f _
        rw [funext he] at h1'
        simp only [he_def, Bool.cond_false]
        intro h
        exact h1 n (by rw [h1', h, neg_zero])
      · exact h1 n
    have := (hfa (e (n, b))).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
    simp only [hz0, sub_zero] at this
    rw [analyticOrderNatAt, this]
    rfl
  have hsupp : ∀ ρ ∉ Set.range e,
      ((1 - ρ⁻¹ * z) * Complex.exp (ρ⁻¹ * z)) ^ analyticOrderNatAt f ρ = 1 := by
    intro ρ hρ
    by_cases hm : analyticOrderNatAt f ρ = 0
    · rw [hm, pow_zero]
    obtain ⟨n, hn | hn⟩ := (hz ρ).1 (apply_eq_zero_of_analyticOrderNatAt_ne_zero hm)
    · exact absurd ⟨(n, true), hn.symm⟩ hρ
    · exact absurd ⟨(n, false), hn.symm⟩ hρ
  have h2 := (he_inj.hasProd_iff hsupp).2 (hadamard_hasProd hf ht z)
  rw [hP] at h2
  refine h2.prod_fiberwise fun n ↦ ?_
  have h3 := hasProd_fintype fun b : Bool ↦
    ((1 - (e (n, b))⁻¹ * z) * Complex.exp ((e (n, b))⁻¹ * z)) ^ analyticOrderNatAt f (e (n, b))
  have h4 : 1 - z ^ 2 / (s n : ℂ) ^ 2 = ∏ b : Bool,
      ((1 - (e (n, b))⁻¹ * z) * Complex.exp ((e (n, b))⁻¹ * z)) ^
        analyticOrderNatAt f (e (n, b)) := by
    simp only [Fintype.prod_bool, hsimple, pow_one]
    simp only [he_def, Bool.cond_true, Bool.cond_false, inv_neg, neg_mul, sub_neg_eq_add]
    rw [mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    ring
  rw [h4]
  exact h3

/-- Local symmetrization of a function real on `ℝ` with real zeros:
`f(x - y) f(x + y) = f(x)² ∏ (1 - y²/(x - t)²)`, the product over the zeros with multiplicities. -/
theorem hasProd_symmetrization (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE t f) (hz : ∀ z, f z = 0 → z.im = 0) {x : ℝ} (hx : f x ≠ 0)
    (y : ℂ) :
    HasProd (fun s : realZeros f ↦
        (1 - y ^ 2 / ((x : ℂ) - (s : ℝ)) ^ 2) ^ analyticOrderNatAt f (s : ℝ))
      (f (x - y) * f (x + y) / f x ^ 2) := by
  set F : ℂ → ℂ := fun w ↦ f (w + x) with hF_def
  have hF : Differentiable ℂ F := by
    rw [hF_def]
    fun_prop
  have hFt : AnalysisToolkit.IsExpTypeLE t F := ht.comp_add_const _
  have hF0 : F 0 ≠ 0 := by simpa [hF_def] using hx
  have hord (ρ : ℂ) : analyticOrderNatAt F ρ = analyticOrderNatAt f (ρ + x) := by
    have h := analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun w : ℂ ↦ w + x)
      (z₀ := ρ) (by fun_prop) (by simp)
    exact congrArg ENat.toNat h
  set e : realZeros f → ℂ := fun s ↦ ((s : ℝ) : ℂ) - x with he_def
  have he_inj : Function.Injective e := fun a b h ↦
    Subtype.ext (Complex.ofReal_injective (sub_left_injective h))
  set P : ℂ → ℂ := fun ρ ↦ ((1 - ρ⁻¹ * y) * Complex.exp (ρ⁻¹ * y)) ^ analyticOrderNatAt F ρ *
    ((1 - ρ⁻¹ * -y) * Complex.exp (ρ⁻¹ * -y)) ^ analyticOrderNatAt F ρ with hP_def
  have hP : HasProd P (TauCeti.divisorProductOne F y * TauCeti.divisorProductOne F (-y)) :=
    (hadamard_hasProd hF hFt y).mul (hadamard_hasProd hF hFt (-y))
  have hsupp : ∀ ρ ∉ Set.range e, P ρ = 1 := by
    intro ρ hρ
    by_cases hm : analyticOrderNatAt F ρ = 0
    · simp only [hP_def, hm, pow_zero, mul_one]
    have hρ0 : f (ρ + x) = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero (f := F) hm
    have hre : (((ρ + x).re : ℝ) : ℂ) = ρ + x := Complex.ext rfl (by simp [hz _ hρ0])
    refine absurd ⟨⟨(ρ + x).re, ?_⟩, ?_⟩ hρ
    · change f (((ρ + x).re : ℝ) : ℂ) = 0
      rw [hre, hρ0]
    · simp only [he_def, hre, add_sub_cancel_right]
  have h2 := (he_inj.hasProd_iff hsupp).2 hP
  have hval : f (x - y) * f (x + y) / f x ^ 2 =
      TauCeti.divisorProductOne F y * TauCeti.divisorProductOne F (-y) := by
    have h1 : f (x + y) = F y := by simp only [hF_def, add_comm]
    have h3 : f (x - y) = F (-y) := by simp only [hF_def, neg_add_eq_sub]
    have h4 : f x = F 0 := by simp [hF_def]
    rw [h1, h3, h4, hadamard_eq hF hFt hF0 y, hadamard_eq hF hFt hF0 (-y), mul_neg,
      Complex.exp_neg]
    have := Complex.exp_ne_zero (logDeriv F 0 * y)
    field_simp
  rw [hval]
  refine h2.congr_fun fun s ↦ ?_
  have hsq : ((x : ℂ) - (s : ℝ)) ^ 2 = (e s) ^ 2 := by
    simp only [he_def]
    ring
  have hes : e s + x = (s : ℝ) := by simp only [he_def, sub_add_cancel]
  rw [Function.comp_apply, hP_def]
  simp only [hord, hes, ← mul_pow]
  rw [mul_mul_mul_comm, ← Complex.exp_add, mul_neg, add_neg_cancel, Complex.exp_zero, mul_one,
    hsq]
  ring_nf

/-! ### Countability of the real zeros, and the sequence of positive zeros -/

/-- An entire function with `f 0 ≠ 0` has countably many real zeros. -/
lemma countable_realZeros (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) : (realZeros f).Countable := by
  refine (countable_iUnion fun n : ℕ ↦
    (finite_realZeros_inter_Icc hf h0 (-n) n).countable).mono fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  exact mem_iUnion.2 ⟨n, hx, abs_le.1 hn⟩

variable {s : ℕ → ℝ}

/-- The terms of the sequence of positive zeros are positive. -/
lemma IsZeroSeq.pos (ht : IsZeroSeq f s) (n : ℕ) : 0 < s n :=
  ht.2.1.trans_le (ht.1.monotone (Nat.zero_le n))

/-- The terms of the sequence of positive zeros are zeros. -/
lemma IsZeroSeq.apply_eq_zero (ht : IsZeroSeq f s) (n : ℕ) : f (s n) = 0 :=
  (ht.2.2.2 _).2 ⟨n, Or.inl rfl⟩

/-- There is no zero strictly between two consecutive positive zeros. -/
lemma IsZeroSeq.apply_ne_zero_of_mem_Ioo (ht : IsZeroSeq f s) {n : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (s n) (s (n + 1))) : f x ≠ 0 := by
  intro h0
  obtain ⟨m, hm | hm⟩ := (ht.2.2.2 _).1 h0
  · have hm' : x = s m := by exact_mod_cast hm
    rw [hm'] at hx
    have h1 := ht.1.lt_iff_lt.1 hx.1
    have h2 := ht.1.lt_iff_lt.1 hx.2
    omega
  · have hm' : x = -s m := by exact_mod_cast hm
    linarith [hx.1, ht.pos m, ht.pos n]

end PointEval
