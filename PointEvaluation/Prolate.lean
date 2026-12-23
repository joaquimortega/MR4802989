/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Basic

/-!
# Concentration of the functions of `PW²` on an interval (Section 3.3)

The paper quotes the largest eigenvalue `λ₀(c)` of the time–frequency concentration operator from
tables. Here `∫_I |f|² ≤ Λ ∫ |f|²` is proved with `Λ` the Hilbert–Schmidt norm of the operator on
even functions: a little larger than `λ₀`, and enough for Section 5.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {f : ℂ → ℂ}

/-- The even and odd parts (`s = 1`, `s = -1`) of the kernel `sin(π(x-y))/(π(x-y))`. -/
noncomputable def parityKernel (s x y : ℝ) : ℝ :=
  (Real.sinc (Real.pi * (x - y)) + s * Real.sinc (Real.pi * (x + y))) / 2

/-! ### An abstract Hilbert–Schmidt bound -/

/-- Cauchy–Schwarz for nonnegative real functions. -/
private lemma integral_mul_sq_le' {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}
    (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * ∫ x, v x ^ 2 ∂μ := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (.of_forall hu0) (.of_forall hv0) (by simpa using hu) (by simpa using hv)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have h0 : 0 ≤ ∫ x, u x * v x ∂μ := integral_nonneg fun x ↦ mul_nonneg (hu0 x) (hv0 x)
  refine (pow_le_pow_left₀ h0 h 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)]

/-- If `⟪K x, K y⟫ = k x y`, then `∫_J |⟪K x, v⟫|² ≤ ‖k‖_{L²(J²)} ‖v‖²`. -/
private lemma setIntegral_norm_inner_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {K : ℝ → E} (hK : Continuous K) (v : E)
    {k : ℝ → ℝ → ℝ} (hk : Continuous (Function.uncurry k))
    (hKk : ∀ x y, inner ℂ (K x) (K y) = (k x y : ℂ)) {a b H : ℝ} (hH : 0 ≤ H)
    (h : ∫ x in Icc a b, ∫ y in Icc a b, k x y ^ 2 ≤ H ^ 2) :
    ∫ x in Icc a b, ‖inner ℂ (K x) v‖ ^ 2 ≤ H * ‖v‖ ^ 2 := by
  set ν : Measure ℝ := volume.restrict (Icc a b) with hν
  set g : ℝ → ℂ := fun x ↦ inner ℂ (K x) v
  have hgc : Continuous g := hK.inner continuous_const
  set G := ∫ x, ‖g x‖ ^ 2 ∂ν with hG
  change G ≤ H * ‖v‖ ^ 2
  have hint : Integrable (fun x ↦ g x • K x) ν :=
    (hgc.smul hK).continuousOn.integrableOn_compact isCompact_Icc
  set w := ∫ x, g x • K x ∂ν with hw
  have hvw : inner ℂ v w = (G : ℂ) := by
    rw [hw, ← integral_inner hint, hG, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [inner_smul_right]
    rw [← inner_conj_symm v (K x), Complex.ofReal_pow]
    exact Complex.mul_conj' (g x)
  have hG0 : 0 ≤ G := integral_nonneg fun x ↦ sq_nonneg _
  have h1 : G ≤ ‖v‖ * ‖w‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) v w
    rwa [hvw, Complex.norm_real, Real.norm_of_nonneg hG0] at this
  set F : ℝ × ℝ → ℝ := fun z ↦ (‖g z.1‖ * ‖g z.2‖) * |k z.1 z.2| with hF
  have hprod : ν.prod ν = (volume.prod volume).restrict (Icc a b ×ˢ Icc a b) := by
    rw [hν, Measure.prod_restrict]
  have hcomp : IsCompact (Icc a b ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hcont : ∀ φ : ℝ × ℝ → ℝ, Continuous φ → Integrable φ (ν.prod ν) := fun φ hφ ↦ by
    rw [hprod]
    exact hφ.continuousOn.integrableOn_compact hcomp
  have hu : Continuous fun z : ℝ × ℝ ↦ ‖g z.1‖ * ‖g z.2‖ :=
    (hgc.comp continuous_fst).norm.mul (hgc.comp continuous_snd).norm
  have hv : Continuous fun z : ℝ × ℝ ↦ |k z.1 z.2| := hk.abs
  have hFi : Integrable F (ν.prod ν) := hcont F (hu.mul hv)
  have h2 : ‖w‖ ^ 2 ≤ ∫ z, F z ∂(ν.prod ν) := by
    have hwK : ∀ x, ‖inner ℂ w (K x)‖ ≤ ∫ y, ‖g y‖ * |k x y| ∂ν := fun x ↦ by
      rw [norm_inner_symm, hw, ← integral_inner hint]
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun y ↦ ?_))
      simp only [inner_smul_right, hKk, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hww : ‖w‖ ^ 2 = ‖∫ x, inner ℂ w (g x • K x) ∂ν‖ := by
      rw [integral_inner hint, ← hw, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_norm]
    rw [hww, integral_prod F hFi]
    refine norm_integral_le_of_norm_le hFi.integral_prod_left (.of_forall fun x ↦ ?_)
    rw [inner_smul_right, norm_mul]
    refine (mul_le_mul_of_nonneg_left (hwK x) (norm_nonneg _)).trans_eq ?_
    rw [← integral_const_mul]
    simp only [hF, mul_assoc]
  have h3 : (∫ z, F z ∂(ν.prod ν)) ^ 2 ≤ G ^ 2 * H ^ 2 := by
    have hmem : ∀ φ : ℝ × ℝ → ℝ, Continuous φ → MemLp φ 2 (ν.prod ν) := fun φ hφ ↦
      (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).2 (hcont _ (hφ.pow 2))
    refine (integral_mul_sq_le' (fun z ↦ by positivity) (fun z ↦ abs_nonneg _)
      (hmem _ hu) (hmem _ hv)).trans ?_
    have e1 : ∫ z, (‖g z.1‖ * ‖g z.2‖) ^ 2 ∂(ν.prod ν) = G ^ 2 := by
      simp only [mul_pow]
      rw [integral_prod_mul (fun x ↦ ‖g x‖ ^ 2) (fun x ↦ ‖g x‖ ^ 2), ← hG, sq]
    have e2 : ∫ z, |k z.1 z.2| ^ 2 ∂(ν.prod ν) ≤ H ^ 2 := by
      simp only [sq_abs]
      rw [integral_prod _ (hcont (fun z ↦ k z.1 z.2 ^ 2) (hk.pow 2))]
      exact h
    rw [e1]
    exact mul_le_mul_of_nonneg_left e2 (sq_nonneg _)
  have h4 : ‖w‖ ^ 2 ≤ G * H := by
    refine h2.trans (le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hG0 hH) ?_)
    rwa [mul_pow]
  rcases hG0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_left ?_ h0
    calc G * G ≤ (‖v‖ * ‖w‖) * (‖v‖ * ‖w‖) := mul_self_le_mul_self hG0 h1
      _ = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by ring
      _ ≤ ‖v‖ ^ 2 * (G * H) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = G * (H * ‖v‖ ^ 2) := by ring

/-! ### The reproducing formula on `ℝ`, for functions of a given parity -/

private lemma kernel_ofReal (x : ℝ) :
    TauCeti.paleyWienerKernel Real.pi 0 x = (Real.sinc (Real.pi * x) : ℂ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h := TauCeti.paleyWienerKernel_ofReal_self Real.pi 0
    rw [Complex.ofReal_zero] at h
    rw [Complex.ofReal_zero, h, mul_zero, Real.sinc_zero, Complex.ofReal_one]
    exact div_self (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  · have h : (x : ℂ) ≠ starRingEnd ℂ (0 : ℂ) := by simpa using hx
    rw [TauCeti.paleyWienerKernel_eq _ h, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)]
    simp

private lemma kernel_mem : TauCeti.paleyWienerKernel Real.pi 0 ∈ PW 2 := by
  rw [PW, ENNReal.ofReal_ofNat]
  refine (AnalysisToolkit.mem_paleyWienerLp_two_iff Real.pi_pos.le).2
    ⟨_, TauCeti.memLp_paleyWienerKernel_density Real.pi 0, ?_⟩
  funext z
  exact (TauCeti.paleyWienerKernel_def _ _ _).symm

private lemma memLp_of_mem_PW (hf : f ∈ PW 2) : MemLp (fun x : ℝ ↦ f x) 2 := by
  have h := hf.2.2
  rwa [ENNReal.ofReal_ofNat] at h

private lemma comp_add_mem (hf : f ∈ PW 2) (a : ℝ) : (fun z ↦ f (z + a)) ∈ PW 2 :=
  AnalysisToolkit.comp_add_ofReal_mem_paleyWienerLp hf a

private lemma comp_neg_mem (hf : f ∈ PW 2) : (fun z ↦ f (-z)) ∈ PW 2 := by
  have h := AnalysisToolkit.comp_ofReal_mul_mem_paleyWienerLp hf (a := -1) (by norm_num)
  rw [abs_neg, abs_one, one_mul] at h
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at h
  exact h

private lemma integral_mul_sinc_sub (hf : f ∈ PW 2) (x : ℝ) :
    ∫ y : ℝ, f y * (Real.sinc (Real.pi * (x - y)) : ℂ) = f x := by
  have h := integral_mul_sinc (comp_add_mem hf x)
  simp only [zero_add, ← Complex.ofReal_add] at h
  rw [← h, ← integral_add_right_eq_self (fun y : ℝ ↦ f y * (Real.sinc (Real.pi * (x - y)) : ℂ)) x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [sub_add_cancel_right, mul_neg, Real.sinc_neg]

private lemma memLp_sinc_sub (x : ℝ) :
    MemLp (fun y : ℝ ↦ (Real.sinc (Real.pi * (x - y)) : ℂ)) 2 := by
  have h : MemLp (fun y : ℝ ↦ (Real.sinc (Real.pi * y) : ℂ)) 2 := by
    simpa only [kernel_ofReal] using memLp_of_mem_PW kernel_mem
  exact h.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)

private lemma memLp_parityKernel (s x : ℝ) :
    MemLp (fun y : ℝ ↦ (parityKernel s x y : ℂ)) 2 := by
  have h2 := (memLp_sinc_sub (-x)).const_mul (s : ℂ)
  have h := ((memLp_sinc_sub x).add h2).const_mul (2⁻¹ : ℂ)
  refine h.ae_eq (.of_forall fun y ↦ ?_)
  have e : Real.pi * (-x - y) = -(Real.pi * (x + y)) := by ring
  simp only [Pi.add_apply, parityKernel, e, Real.sinc_neg]
  push_cast
  ring

/-- The part of parity `s` of `g`. -/
private noncomputable def parityPart (s : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ := (g z + s * g (-z)) / 2

private lemma parityPart_mem (s : ℝ) (hf : f ∈ PW 2) : parityPart s f ∈ PW 2 := by
  have h : parityPart s f = (2⁻¹ : ℂ) • (f + (s : ℂ) • fun z ↦ f (-z)) := by
    funext z
    simp only [parityPart, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ hf (Submodule.smul_mem _ _ (comp_neg_mem hf)))

private lemma integral_parityPart_mul_parityKernel (hf : f ∈ PW 2) {s : ℝ} (hs : s ^ 2 = 1)
    (x : ℝ) : ∫ y : ℝ, parityPart s f y * (parityKernel s x y : ℂ) = parityPart s f x := by
  have hg := parityPart_mem s hf
  set g := parityPart s f with hgdef
  have hodd : ∀ z, g (-z) = s * g z := fun z ↦ by
    have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    simp only [hgdef, parityPart, neg_neg]
    linear_combination (-(f (-z)) / 2) * hs'
  have hint : ∀ a : ℝ, Integrable fun y : ℝ ↦ g y * (Real.sinc (Real.pi * (a - y)) : ℂ) :=
    fun a ↦ (memLp_of_mem_PW hg).integrable_mul (memLp_sinc_sub a)
  have h2 : ∫ y : ℝ, g y * (Real.sinc (Real.pi * (x + y)) : ℂ) = s * g x := by
    have e : ∫ y : ℝ, g y * (Real.sinc (Real.pi * (x + y)) : ℂ)
        = ∫ y : ℝ, g y * (Real.sinc (Real.pi * (-x - y)) : ℂ) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have : Real.pi * (-x - y) = -(Real.pi * (x + y)) := by ring
      simp only [this, Real.sinc_neg]
    rw [e, integral_mul_sinc_sub hg, Complex.ofReal_neg, hodd]
  have hint' : Integrable fun y : ℝ ↦ g y * (Real.sinc (Real.pi * (x + y)) : ℂ) := by
    refine (hint (-x)).congr (.of_forall fun y ↦ ?_)
    have : Real.pi * (-x - y) = -(Real.pi * (x + y)) := by ring
    simp only [this, Real.sinc_neg]
  have e : ∀ y : ℝ, g y * (parityKernel s x y : ℂ)
      = 2⁻¹ * (g y * (Real.sinc (Real.pi * (x - y)) : ℂ))
        + (s / 2) * (g y * (Real.sinc (Real.pi * (x + y)) : ℂ)) := fun y ↦ by
    simp only [parityKernel]
    push_cast
    ring
  simp only [e]
  rw [integral_add ((hint x).const_mul _) (hint'.const_mul _), integral_const_mul,
    integral_const_mul, integral_mul_sinc_sub hg, h2]
  have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  linear_combination (g x / 2) * hs'

private lemma integral_parityKernel_mul {s : ℝ} (hs : s ^ 2 = 1) (x x' : ℝ) :
    ∫ y : ℝ, parityKernel s x' y * parityKernel s x y = parityKernel s x' x := by
  have hm := comp_add_mem kernel_mem (-x')
  have e : ∀ y : ℝ,
      parityPart s (fun z ↦ TauCeti.paleyWienerKernel Real.pi 0 (z + (-x' : ℝ))) y
        = (parityKernel s x' y : ℂ) := fun y ↦ by
    have e1 : Real.pi * (y + -x') = -(Real.pi * (x' - y)) := by ring
    have e2 : Real.pi * (-y + -x') = -(Real.pi * (x' + y)) := by ring
    simp only [parityPart, ← Complex.ofReal_neg, ← Complex.ofReal_add, kernel_ofReal, e1, e2,
      Real.sinc_neg, parityKernel]
    push_cast
    ring
  have h := integral_parityPart_mul_parityKernel hm hs x
  simp only [e, ← Complex.ofReal_mul] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

private lemma setIntegral_parityPart_le (hf : f ∈ PW 2) {s : ℝ} (hs : s ^ 2 = 1) {δ H : ℝ}
    (hH : 0 ≤ H)
    (h : ∫ x in Icc (-δ) δ, ∫ y in Icc (-δ) δ, parityKernel s x y ^ 2 ≤ H ^ 2) :
    ∫ x in Icc (-δ) δ, ‖parityPart s f x‖ ^ 2 ≤ H * ∫ x : ℝ, ‖parityPart s f x‖ ^ 2 := by
  set K : ℝ → Lp ℂ 2 (volume : Measure ℝ) := fun x ↦ (memLp_parityKernel s x).toLp _ with hK
  set v : Lp ℂ 2 (volume : Measure ℝ) := (memLp_of_mem_PW (parityPart_mem s hf)).toLp _ with hv
  have hinner : ∀ (x : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ 2),
      inner ℂ (K x) (hφ.toLp φ) = ∫ y, φ y * (parityKernel s x y : ℂ) := fun x φ hφ ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_parityKernel s x).coeFn_toLp, hφ.coeFn_toLp] with y h1 h2
    rw [hK, h1, h2, RCLike.inner_apply, Complex.conj_ofReal]
  have hKk : ∀ x y, inner ℂ (K x) (K y) = (parityKernel s x y : ℂ) := fun x y ↦ by
    rw [hK]
    refine (hinner x _ (memLp_parityKernel s y)).trans ?_
    simp only [← Complex.ofReal_mul]
    rw [integral_complex_ofReal, integral_parityKernel_mul hs]
    simp only [parityKernel, add_comm x y]
    rw [← Real.sinc_neg (Real.pi * (y - x)), ← mul_neg, neg_sub]
  have hk : Continuous (Function.uncurry (parityKernel s)) := by
    unfold Function.uncurry parityKernel
    fun_prop
  have hKc : Continuous K := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    have hsq : ∀ y, ‖K y - K x‖ ^ 2
        = parityKernel s y y - 2 * parityKernel s y x + parityKernel s x x := fun y ↦ by
      rw [@norm_sub_sq ℂ, @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ (x := K x), hKk, hKk, hKk]
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
    have hc : Continuous fun y ↦
        √(parityKernel s y y - 2 * parityKernel s y x + parityKernel s x x) := by
      unfold parityKernel
      fun_prop
    have h0 := hc.tendsto x
    rw [show parityKernel s x x - 2 * parityKernel s x x + parityKernel s x x = 0 by ring,
      Real.sqrt_zero] at h0
    refine tendsto_iff_norm_sub_tendsto_zero.2 (h0.congr fun y ↦ ?_)
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hmain := setIntegral_norm_inner_sq_le hKc v hk hKk hH h
  have e1 : ∀ x : ℝ, inner ℂ (K x) v = parityPart s f x := fun x ↦ by
    rw [hv, hinner, integral_parityPart_mul_parityKernel hf hs]
  have e2 : ‖v‖ ^ 2 = ∫ x : ℝ, ‖parityPart s f x‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner v v)]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_of_mem_PW (parityPart_mem s hf)).coeFn_toLp] with y h1
    rw [hv, h1, ← norm_sq_eq_re_inner]
  simp only [e1, e2] at hmain
  exact hmain

private lemma integrable_normSq (hf : f ∈ PW 2) : Integrable fun x : ℝ ↦ ‖f x‖ ^ 2 :=
  (memLp_of_mem_PW hf).integrable_norm_pow two_ne_zero

private lemma normSq_add_normSq_neg (g : ℂ → ℂ) (x : ℝ) :
    ‖g x‖ ^ 2 + ‖g (-x : ℝ)‖ ^ 2
      = 2 * (‖parityPart 1 g x‖ ^ 2 + ‖parityPart (-1) g x‖ ^ 2) := by
  have h := parallelogram_law_with_norm ℂ (g x) (g (-x))
  simp only [parityPart, Complex.ofReal_neg, Complex.ofReal_one, one_mul, neg_one_mul,
    ← sub_eq_add_neg, norm_div, RCLike.norm_ofNat]
  linear_combination (-1 / 2 : ℝ) * h

/-- Concentration on an interval, with the Hilbert–Schmidt norms of the two parts of the kernel. -/
theorem setIntegral_normSq_le_of_hilbertSchmidt (hf : f ∈ PW 2) {δ H : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H)
    (h : ∀ s ∈ ({1, -1} : Set ℝ),
      ∫ x in Icc (-δ) δ, ∫ y in Icc (-δ) δ, parityKernel s x y ^ 2 ≤ H ^ 2) (μ : ℝ) :
    ∫ x in Icc (μ - δ) (μ + δ), ‖f x‖ ^ 2 ≤ H * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  set g : ℂ → ℂ := fun z ↦ f (z + μ) with hgdef
  have hg : g ∈ PW 2 := comp_add_mem hf μ
  have hδ' : -δ ≤ δ := by linarith
  have eJ : ∫ x in Icc (μ - δ) (μ + δ), ‖f x‖ ^ 2 = ∫ x in (-δ)..δ, ‖g x‖ ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      show μ - δ = -δ + μ by ring, show μ + δ = δ + μ by ring,
      ← intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ ‖f x‖ ^ 2)]
    simp only [hgdef, Complex.ofReal_add]
  have eR : ∫ x : ℝ, ‖f x‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
    rw [← integral_add_right_eq_self (fun x : ℝ ↦ ‖f x‖ ^ 2) μ]
    simp only [hgdef, Complex.ofReal_add]
  have hci : ∀ φ ∈ PW 2, IntervalIntegrable (fun x : ℝ ↦ ‖φ x‖ ^ 2) volume (-δ) δ :=
    fun φ hφ ↦ (integrable_normSq hφ).intervalIntegrable
  have hsplitJ : ∫ x in (-δ)..δ, ‖g x‖ ^ 2
      = (∫ x in (-δ)..δ, ‖parityPart 1 g x‖ ^ 2)
        + ∫ x in (-δ)..δ, ‖parityPart (-1) g x‖ ^ 2 := by
    have hn : ∫ x in (-δ)..δ, ‖g (-x : ℝ)‖ ^ 2 = ∫ x in (-δ)..δ, ‖g x‖ ^ 2 := by
      rw [intervalIntegral.integral_comp_neg (fun x : ℝ ↦ ‖g x‖ ^ 2), neg_neg]
    have h2 := intervalIntegral.integral_congr (μ := volume) (a := -δ) (b := δ)
      (fun x _ ↦ normSq_add_normSq_neg g x)
    rw [intervalIntegral.integral_add (hci g hg) (by
          simpa only [Complex.ofReal_neg] using hci _ (comp_neg_mem hg)), hn,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (hci _ (parityPart_mem 1 hg)) (hci _ (parityPart_mem (-1) hg))] at h2
    linarith
  have hsplitR : ∫ x : ℝ, ‖g x‖ ^ 2
      = (∫ x : ℝ, ‖parityPart 1 g x‖ ^ 2) + ∫ x : ℝ, ‖parityPart (-1) g x‖ ^ 2 := by
    have hn : ∫ x : ℝ, ‖g (-x : ℝ)‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 :=
      integral_neg_eq_self (fun x : ℝ ↦ ‖g x‖ ^ 2) volume
    have h2 := integral_congr_ae (μ := volume) (.of_forall fun x ↦ normSq_add_normSq_neg g x)
    rw [integral_add (integrable_normSq hg) (by
          simpa only [Complex.ofReal_neg] using integrable_normSq (comp_neg_mem hg)), hn,
      integral_const_mul, integral_add (integrable_normSq (parityPart_mem 1 hg))
        (integrable_normSq (parityPart_mem (-1) hg))] at h2
    linarith
  have hpart : ∀ s ∈ ({1, -1} : Set ℝ), s ^ 2 = 1 →
      ∫ x in (-δ)..δ, ‖parityPart s g x‖ ^ 2 ≤ H * ∫ x : ℝ, ‖parityPart s g x‖ ^ 2 := by
    intro s hs hs2
    rw [intervalIntegral.integral_of_le hδ', ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_parityPart_le hg hs2 hH (h s hs)
  rw [eJ, eR, hsplitJ, hsplitR, mul_add]
  exact add_le_add (hpart 1 (by simp) (one_pow 2)) (hpart (-1) (by simp) (by norm_num))

/-! ### Moments of the square `[-1, 1]²` -/

private lemma integral_one_sub_pow_mul_one_add_pow (n a : ℕ) :
    ∫ v in (-1 : ℝ)..1, (1 - v) ^ a * (1 + v) ^ n
      = 2 ^ (a + n + 1) * a.factorial * n.factorial / (a + n + 1).factorial := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, add_zero, Nat.factorial_zero, Nat.cast_one]
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ a), integral_pow,
      Nat.factorial_succ]
    have : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 a.factorial_ne_zero
    rw [show (1 : ℝ) - 1 = 0 by ring, show (1 : ℝ) - -1 = 2 by ring, zero_pow (by omega), sub_zero]
    push_cast
    field_simp
  | succ n ih =>
    have hu : ∀ x : ℝ, HasDerivAt (fun v ↦ (1 + v) ^ (n + 1)) ((n + 1 : ℕ) * (1 + x) ^ n) x :=
      fun x ↦ by simpa using ((hasDerivAt_id x).const_add 1).fun_pow (n + 1)
    have hv : ∀ x : ℝ,
        HasDerivAt (fun v : ℝ ↦ -(1 - v) ^ (a + 1) / (a + 1 : ℕ)) ((1 - x) ^ a) x := by
      intro x
      have h := (((hasDerivAt_id x).const_sub 1).fun_pow (a + 1)).fun_neg.div_const
        ((a + 1 : ℕ) : ℝ)
      refine h.congr_deriv ?_
      have : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero a)
      simp only [id, Nat.add_sub_cancel]
      field_simp
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
      (fun x _ ↦ hu x) (fun x _ ↦ hv x) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have e1 : ∫ v in (-1 : ℝ)..1, (1 - v) ^ a * (1 + v) ^ (n + 1)
        = ∫ v in (-1 : ℝ)..1, (1 + v) ^ (n + 1) * (1 - v) ^ a := by simp only [mul_comm]
    have e2 : ∫ v in (-1 : ℝ)..1, ((n + 1 : ℕ) : ℝ) * (1 + v) ^ n
          * (-(1 - v) ^ (a + 1) / (a + 1 : ℕ))
        = -(((n + 1 : ℕ) : ℝ) / (a + 1 : ℕ))
          * ∫ v in (-1 : ℝ)..1, (1 - v) ^ (a + 1) * (1 + v) ^ n := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ ↦ by ring
    rw [e1, h, e2, ih (a + 1), show (1 : ℝ) - 1 = 0 by ring, show (1 : ℝ) + -1 = 0 by ring,
      zero_pow (Nat.succ_ne_zero a), zero_pow (Nat.succ_ne_zero n),
      show a + 1 + n + 1 = a + (n + 1) + 1 by ring, Nat.factorial_succ a, Nat.factorial_succ n]
    have : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero a)
    push_cast at this ⊢
    field_simp
    ring

/-- The moment `∫∫_{[-1,1]²} (u - v)^m (u + v)^n`. -/
private noncomputable def moment (m n : ℕ) : ℝ :=
  ∫ v in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1, (u - v) ^ m * (u + v) ^ n

private lemma moment_of_odd {m : ℕ} (hm : Odd m) (n : ℕ) : moment m n = 0 := by
  have h : moment m n = -moment m n := by
    have hc : Continuous fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ m * (z.1 + z.2) ^ n := by fun_prop
    have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap
      (F := fun a b : ℝ ↦ (a - b) ^ m * (a + b) ^ n) (a := -1) (b := 1) (c := -1) (d := 1)
      ((hc.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
    conv_lhs => rw [moment, ← hswap]
    rw [moment, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have h : (v - u) ^ m = -(u - v) ^ m := by rw [← neg_sub, hm.neg_pow]
    rw [h, add_comm v u]
    ring
  linarith

private lemma moment_of_even {m n : ℕ} (hm : Even m) (hn : Even n) :
    moment m n = 2 ^ (m + n + 3) * m.factorial * n.factorial / (m + n + 2).factorial := by
  have hm1 : Odd (m + 1) := hm.add_one
  have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  have hparts : ∀ v : ℝ, ∫ u in (-1 : ℝ)..1, (u - v) ^ m * (u + v) ^ n
      = ((1 - v) ^ (m + 1) * (1 + v) ^ n + (1 + v) ^ (m + 1) * (1 - v) ^ n) / (m + 1 : ℕ)
        - (n / (m + 1 : ℕ))
          * ∫ u in (-1 : ℝ)..1, (u - v) ^ (m + 1) * (u + v) ^ (n - 1) := fun v ↦ by
    have hu : ∀ x : ℝ, HasDerivAt (fun u ↦ (u + v) ^ n) (n * (x + v) ^ (n - 1)) x :=
      fun x ↦ by simpa using ((hasDerivAt_id x).add_const v).fun_pow n
    have hv : ∀ x : ℝ,
        HasDerivAt (fun u ↦ (u - v) ^ (m + 1) / (m + 1 : ℕ)) ((x - v) ^ m) x := by
      intro x
      have h := (((hasDerivAt_id x).sub_const v).fun_pow (m + 1)).div_const ((m + 1 : ℕ) : ℝ)
      refine h.congr_deriv ?_
      simp only [id, Nat.add_sub_cancel]
      field_simp
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
      (fun x _ ↦ hu x) (fun x _ ↦ hv x) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have e1 : ∫ u in (-1 : ℝ)..1, (u - v) ^ m * (u + v) ^ n
        = ∫ u in (-1 : ℝ)..1, (u + v) ^ n * (u - v) ^ m := by simp only [mul_comm]
    have e2 : ∫ u in (-1 : ℝ)..1, (n : ℝ) * (u + v) ^ (n - 1) * ((u - v) ^ (m + 1) / (m + 1 : ℕ))
        = (n / (m + 1 : ℕ))
          * ∫ u in (-1 : ℝ)..1, (u - v) ^ (m + 1) * (u + v) ^ (n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    have e3 : (-1 - v) ^ (m + 1) = -(1 + v) ^ (m + 1) := by
      rw [show -1 - v = -(1 + v) by ring]
      exact (hm.add_one).neg_pow _
    have e4 : (-1 + v) ^ n = (1 - v) ^ n := by
      rw [show -1 + v = -(1 - v) by ring, hn.neg_pow]
    rw [e1, h, e2, e3, e4]
    ring_nf
  have hneg : ∫ v in (-1 : ℝ)..1, (1 + v) ^ (m + 1) * (1 - v) ^ n
      = ∫ v in (-1 : ℝ)..1, (1 - v) ^ (m + 1) * (1 + v) ^ n := by
    have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
      (fun v : ℝ ↦ (1 - v) ^ (m + 1) * (1 + v) ^ n)
    rw [neg_neg] at h
    rw [← h]
    simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  have h0 : ∫ v in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1, (u - v) ^ (m + 1) * (u + v) ^ (n - 1) = 0 :=
    moment_of_odd hm1 (n - 1)
  have hc : Continuous fun v : ℝ ↦
      ∫ u in (-1 : ℝ)..1, (u - v) ^ (m + 1) * (u + v) ^ (n - 1) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by unfold Function.uncurry; fun_prop) _ _
  unfold moment
  simp only [hparts]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((hc.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul _ (fun v : ℝ ↦
      ∫ u in (-1 : ℝ)..1, (u - v) ^ (m + 1) * (u + v) ^ (n - 1)),
    h0, mul_zero, sub_zero, intervalIntegral.integral_div,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    hneg, integral_one_sub_pow_mul_one_add_pow, Nat.factorial_succ m,
    show m + 1 + n + 1 = m + n + 2 by ring]
  push_cast at hm0 ⊢
  field_simp
  ring

/-! ### Taylor's polynomials of `sinc` -/

private noncomputable def sinSum (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, (-1) ^ j * x ^ (2 * j + 1) / (2 * j + 1).factorial

private noncomputable def cosSum (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, (-1) ^ j * x ^ (2 * j) / (2 * j).factorial

private lemma pow_div_factorial_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ (k + 1) / (k + 1).factorial) (x ^ k / k.factorial) x := by
  refine ((hasDerivAt_pow (k + 1) x).div_const _).congr_deriv ?_
  have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

private lemma hasDerivAt_sinSum (N : ℕ) (x : ℝ) : HasDerivAt (sinSum N) (cosSum N x) x := by
  unfold sinSum cosSum
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  simp only [mul_div_assoc]
  exact (pow_div_factorial_deriv (2 * j) x).const_mul _

private lemma hasDerivAt_cosSum (N : ℕ) (x : ℝ) :
    HasDerivAt (cosSum (N + 1)) (-sinSum N x) x := by
  have e : cosSum (N + 1) = fun y : ℝ ↦
      (∑ j ∈ Finset.range N, (-1) ^ (j + 1) * (y ^ (2 * j + 1 + 1) / (2 * j + 1 + 1).factorial))
        + 1 := by
    funext y
    rw [cosSum, Finset.sum_range_succ']
    simp only [mul_add_one, mul_div_assoc, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one]
  rw [e, sinSum, ← Finset.sum_neg_distrib]
  refine (HasDerivAt.fun_sum fun j _ ↦ ?_).add_const 1
  refine ((pow_div_factorial_deriv (2 * j + 1) x).const_mul _).congr_deriv ?_
  ring

private lemma abs_le_of_deriv_le {F F' : ℝ → ℝ} {k : ℕ} (hF : ∀ x, HasDerivAt F (F' x) x)
    (h0 : F 0 = 0) (h : ∀ x, 0 ≤ x → |F' x| ≤ x ^ k / k.factorial) {x : ℝ} (hx : 0 ≤ x) :
    |F x| ≤ x ^ (k + 1) / (k + 1).factorial := by
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x) (f := F)
    (f' := F') (B := fun y ↦ y ^ (k + 1) / (k + 1).factorial)
    (B' := fun y ↦ y ^ k / k.factorial)
    (fun y _ ↦ (hF y).continuousAt.continuousWithinAt) (fun y _ ↦ (hF y).hasDerivWithinAt)
    (by simp [h0]) (fun y ↦ pow_div_factorial_deriv k y) (fun y hy ↦ h y hy.1)
  exact h1 ⟨hx, le_rfl⟩

private lemma abs_sin_sub_sinSum_le (N : ℕ) :
    ∀ x : ℝ, 0 ≤ x → |Real.sin x - sinSum N x| ≤ x ^ (2 * N + 1) / (2 * N + 1).factorial := by
  induction N with
  | zero =>
    intro x hx
    simpa [sinSum, abs_of_nonneg hx] using Real.abs_sin_le_abs (x := x)
  | succ N ih =>
    have hc : ∀ x : ℝ, 0 ≤ x →
        |Real.cos x - cosSum (N + 1) x| ≤ x ^ (2 * N + 2) / (2 * N + 2).factorial := by
      intro x hx
      refine abs_le_of_deriv_le (F := fun y ↦ Real.cos y - cosSum (N + 1) y)
        (fun y ↦ (Real.hasDerivAt_cos y).sub (hasDerivAt_cosSum N y)) ?_ (fun y hy ↦ ?_) hx
      · simp [cosSum, Finset.sum_range_succ']
      · rw [neg_sub_neg, abs_sub_comm]
        exact ih y hy
    intro x hx
    refine abs_le_of_deriv_le (F := fun y ↦ Real.sin y - sinSum (N + 1) y)
      (fun y ↦ (Real.hasDerivAt_sin y).sub (hasDerivAt_sinSum (N + 1) y)) ?_ hc hx
    simp [sinSum]

private lemma abs_sinc_sub_le (N : ℕ) (x : ℝ) :
    |Real.sinc x - ∑ j ∈ Finset.range N, (-1) ^ j * x ^ (2 * j) / (2 * j + 1).factorial|
      ≤ x ^ (2 * N) / (2 * N + 1).factorial := by
  wlog hx : 0 ≤ x generalizing x
  · have h := this (-x) (by linarith)
    simpa only [Real.sinc_neg, (even_two_mul _).neg_pow] using h
  rcases hx.eq_or_lt with rfl | hx
  · rcases N with _ | N
    · simp
    · simp [Finset.sum_range_succ']
  have e : ∑ j ∈ Finset.range N, (-1) ^ j * x ^ (2 * j) / (2 * j + 1).factorial
      = sinSum N x / x := by
    rw [sinSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    field_simp
  rw [e, Real.sinc_of_ne_zero hx.ne', ← sub_div, abs_div, abs_of_pos hx, div_le_iff₀ hx]
  refine (abs_sin_sub_sinSum_le N x hx.le).trans_eq ?_
  rw [pow_succ]
  ring

/-! ### The rational bound -/

private def coeffQ (c : ℚ) (j : ℕ) : ℚ := (-c ^ 2) ^ j / (2 * j + 1).factorial

private def momentQ (m n : ℕ) : ℚ :=
  2 ^ (m + n + 3) * m.factorial * n.factorial / (m + n + 2).factorial

private def errQ (N : ℕ) (c : ℚ) : ℚ := (2 * c) ^ (2 * N) / (2 * N + 1).factorial

private def sumQ (N : ℕ) (c s : ℚ) : ℚ :=
  ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
    coeffQ c j * coeffQ c k * (momentQ (2 * j + 2 * k) 0 + s * momentQ (2 * j) (2 * k))

/-- The rational upper bound of the square of the Hilbert–Schmidt norm, for `c = πδ`. -/
private def boundQ (N : ℕ) (c s : ℚ) : ℚ :=
  c ^ 2 * (2 * sumQ N c s + 32 * errQ N c + 16 * errQ N c ^ 2) / (4 * (3141592 / 1000000) ^ 2)

private noncomputable def sincPoly (N : ℕ) (c w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, (-c ^ 2) ^ j / (2 * j + 1).factorial * w ^ (2 * j)

private lemma abs_sinc_sub_sincPoly_le (N : ℕ) {c w : ℝ} (hc : 0 ≤ c) (hw : |w| ≤ 2) :
    |Real.sinc (c * w) - sincPoly N c w| ≤ (2 * c) ^ (2 * N) / (2 * N + 1).factorial := by
  have e : sincPoly N c w
      = ∑ j ∈ Finset.range N, (-1) ^ j * (c * w) ^ (2 * j) / (2 * j + 1).factorial := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_pow, mul_pow, ← pow_mul]
    ring
  rw [e]
  refine (abs_sinc_sub_le N (c * w)).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [← (even_two_mul N).pow_abs, abs_mul, abs_of_nonneg hc, mul_comm 2 c]
  exact pow_le_pow_left₀ (mul_nonneg hc (abs_nonneg w)) (mul_le_mul_of_nonneg_left hw hc) _

/-- The integral of a continuous function over the square `[-1, 1]²`. -/
private noncomputable def sq₂ (F : ℝ → ℝ → ℝ) : ℝ :=
  ∫ v in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1, F u v

private lemma continuous_inner {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun v ↦ ∫ u in (-1 : ℝ)..1, F u v :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun v u ↦ F u v) (hF.comp continuous_swap) _ _

private lemma sq₂_add {F G : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) :
    sq₂ (fun u v ↦ F u v + G u v) = sq₂ F + sq₂ G := by
  unfold sq₂
  rw [← intervalIntegral.integral_add ((continuous_inner hF).intervalIntegrable _ _)
    ((continuous_inner hG).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun v _ ↦ intervalIntegral.integral_add ?_ ?_
  · exact (hF.comp (Continuous.prodMk_left v)).intervalIntegrable _ _
  · exact (hG.comp (Continuous.prodMk_left v)).intervalIntegrable _ _

private lemma sq₂_const_mul (a : ℝ) (F : ℝ → ℝ → ℝ) :
    sq₂ (fun u v ↦ a * F u v) = a * sq₂ F := by
  simp only [sq₂, intervalIntegral.integral_const_mul]

private lemma sq₂_sum {ι : Type*} (t : Finset ι) {F : ι → ℝ → ℝ → ℝ}
    (hF : ∀ i, Continuous (Function.uncurry (F i))) :
    sq₂ (fun u v ↦ ∑ i ∈ t, F i u v) = ∑ i ∈ t, sq₂ (F i) := by
  unfold sq₂
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦
    (continuous_inner (hF i)).intervalIntegrable _ _]
  exact intervalIntegral.integral_congr fun v _ ↦ intervalIntegral.integral_finsetSum fun i _ ↦
    ((hF i).comp (Continuous.prodMk_left v)).intervalIntegrable _ _

private lemma sq₂_mono {F G : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (h : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1, F u v ≤ G u v) : sq₂ F ≤ sq₂ G := by
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_inner hF).intervalIntegrable _ _)
    ((continuous_inner hG).intervalIntegrable _ _) fun v hv ↦ ?_
  exact intervalIntegral.integral_mono_on (by norm_num)
    ((hF.comp (Continuous.prodMk_left v)).intervalIntegrable _ _)
    ((hG.comp (Continuous.prodMk_left v)).intervalIntegrable _ _) fun u hu ↦ h u hu v hv

private lemma sq₂_sincPoly_mul (N : ℕ) (c : ℝ) {a b : ℝ → ℝ → ℝ}
    (ha : Continuous (Function.uncurry a)) (hb : Continuous (Function.uncurry b)) :
    sq₂ (fun u v ↦ sincPoly N c (a u v) * sincPoly N c (b u v))
      = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        ((-c ^ 2) ^ j / (2 * j + 1).factorial) * ((-c ^ 2) ^ k / (2 * k + 1).factorial)
          * sq₂ (fun u v ↦ a u v ^ (2 * j) * b u v ^ (2 * k)) := by
  have ha' : Continuous fun z : ℝ × ℝ ↦ a z.1 z.2 := ha
  have hb' : Continuous fun z : ℝ × ℝ ↦ b z.1 z.2 := hb
  simp only [sincPoly, Finset.sum_mul_sum, mul_mul_mul_comm _ (_ ^ (2 * _))]
  rw [sq₂_sum _ fun j ↦ by unfold Function.uncurry; fun_prop]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq₂_sum _ fun k ↦ by unfold Function.uncurry; fun_prop]
  exact Finset.sum_congr rfl fun k _ ↦ sq₂_const_mul _ _

private lemma sq₂_sincPoly_sq_le (N : ℕ) (c : ℚ) {s : ℚ} (hs : s ^ 2 = 1) :
    sq₂ (fun u v ↦ (sincPoly N c (u - v) + s * sincPoly N c (u + v)) ^ 2)
      = 2 * (sumQ N c s : ℝ) := by
  have hs' : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
  have hc : Continuous (sincPoly N c) := by
    unfold sincPoly
    fun_prop
  have hm : Continuous (Function.uncurry fun u v : ℝ ↦ u - v) := by
    unfold Function.uncurry
    fun_prop
  have hp : Continuous (Function.uncurry fun u v : ℝ ↦ u + v) := by
    unfold Function.uncurry
    fun_prop
  have hrefl : sq₂ (fun u v ↦ sincPoly N c (u + v) * sincPoly N c (u + v))
      = sq₂ (fun u v ↦ sincPoly N c (u - v) * sincPoly N c (u - v)) := by
    have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
      (fun v : ℝ ↦ ∫ u in (-1 : ℝ)..1, sincPoly N c (u - v) * sincPoly N c (u - v))
    rw [neg_neg] at h
    simp only [sub_neg_eq_add] at h
    exact h
  have e : (fun u v : ℝ ↦ (sincPoly N c (u - v) + s * sincPoly N c (u + v)) ^ 2)
      = fun u v ↦ (sincPoly N c (u - v) * sincPoly N c (u - v)
          + sincPoly N c (u + v) * sincPoly N c (u + v))
          + 2 * s * (sincPoly N c (u - v) * sincPoly N c (u + v)) := by
    funext u v
    linear_combination sincPoly N c (u + v) ^ 2 * hs'
  rw [e, sq₂_add (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop),
    sq₂_add (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop),
    sq₂_const_mul, hrefl, sq₂_sincPoly_mul N c hm hm, sq₂_sincPoly_mul N c hm hp]
  simp only [sumQ, Rat.cast_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : sq₂ (fun u v ↦ (u - v) ^ (2 * j) * (u - v) ^ (2 * k))
      = moment (2 * j + 2 * k) 0 := by
    simp only [sq₂, moment, pow_add, pow_zero, mul_one]
  have h2 : sq₂ (fun u v ↦ (u - v) ^ (2 * j) * (u + v) ^ (2 * k)) = moment (2 * j) (2 * k) := rfl
  rw [h1, h2, moment_of_even ((even_two_mul j).add (even_two_mul k)) Even.zero,
    moment_of_even (even_two_mul j) (even_two_mul k)]
  simp only [coeffQ, momentQ]
  push_cast
  ring_nf

private lemma integral_parityKernel_sq_le (N : ℕ) {c s : ℚ} (hc : 0 ≤ c) (hs : s ^ 2 = 1) {H : ℝ}
    (hbound : (boundQ N c s : ℝ) ≤ H ^ 2) :
    ∫ x in Icc (-(c / Real.pi)) (c / Real.pi), ∫ y in Icc (-(c / Real.pi)) (c / Real.pi),
      parityKernel s x y ^ 2 ≤ H ^ 2 := by
  set δ : ℝ := c / Real.pi with hδ
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hδ0 : 0 ≤ δ := div_nonneg hc' Real.pi_pos.le
  have hπδ : Real.pi * δ = c := mul_div_cancel₀ _ Real.pi_ne_zero
  have hs' : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
  have habs : |(s : ℝ)| = 1 :=
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).1 (by rw [sq_abs, hs', one_pow])
  set R : ℝ → ℝ → ℝ := fun u v ↦ Real.sinc (c * (u - v)) + s * Real.sinc (c * (u + v)) with hR
  have hscale : ∀ g : ℝ → ℝ, ∫ x in Icc (-δ) δ, g x = δ * ∫ u in (-1 : ℝ)..1, g (δ * u) := by
    intro g
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left, mul_neg, mul_one]
  have hker : ∀ u v : ℝ, parityKernel s (δ * v) (δ * u) ^ 2 = 4⁻¹ * R u v ^ 2 := fun u v ↦ by
    have e1 : Real.pi * (δ * v - δ * u) = -(c * (u - v)) := by rw [← hπδ]; ring
    have e2 : Real.pi * (δ * v + δ * u) = c * (u + v) := by rw [← hπδ]; ring
    simp only [parityKernel, e1, e2, Real.sinc_neg, hR]
    ring
  have heq : ∫ x in Icc (-δ) δ, ∫ y in Icc (-δ) δ, parityKernel s x y ^ 2
      = δ ^ 2 / 4 * sq₂ (fun u v ↦ R u v ^ 2) := by
    simp only [hscale, hker, intervalIntegral.integral_const_mul, sq₂]
    ring
  set e : ℝ := (errQ N c : ℝ) with he
  have he' : e = (2 * c) ^ (2 * N) / (2 * N + 1).factorial := by
    simp only [he, errQ]
    push_cast
    rfl
  have he0 : 0 ≤ e := by
    rw [he']
    positivity
  have hpt : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1, R u v ^ 2
      ≤ (sincPoly N c (u - v) + s * sincPoly N c (u + v)) ^ 2 + (8 * e + 4 * e ^ 2) := by
    intro u hu v hv
    have hm : |u - v| ≤ 2 := abs_le.2 ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    have hp : |u + v| ≤ 2 := abs_le.2 ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
    set Q := sincPoly N c (u - v) + s * sincPoly N c (u + v) with hQ
    have hd : |R u v - Q| ≤ 2 * e := by
      have h1 := abs_sinc_sub_sincPoly_le N hc' hm
      have h2 := abs_sinc_sub_sincPoly_le N hc' hp
      rw [← he'] at h1 h2
      have : R u v - Q = (Real.sinc (c * (u - v)) - sincPoly N c (u - v))
          + s * (Real.sinc (c * (u + v)) - sincPoly N c (u + v)) := by
        simp only [hR, hQ]
        ring
      rw [this, two_mul]
      refine (abs_add_le _ _).trans (add_le_add h1 ?_)
      rwa [abs_mul, habs, one_mul]
    have hR2 : |R u v| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, habs, one_mul, ← one_add_one_eq_two]
      exact add_le_add (Real.abs_sinc_le_one _) (Real.abs_sinc_le_one _)
    have hsum : |R u v + Q| ≤ 4 + 2 * e := by
      have : R u v + Q = 2 * R u v - (R u v - Q) := by ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, Nat.abs_ofNat]
      linarith
    have h := (le_abs_self ((R u v - Q) * (R u v + Q))).trans_eq (abs_mul _ _)
    have h' := h.trans (mul_le_mul hd hsum (abs_nonneg _) (by positivity))
    linear_combination h'
  have hRc : Continuous (Function.uncurry fun u v ↦ R u v ^ 2) := by
    unfold Function.uncurry
    simp only [hR]
    fun_prop
  have hQc : Continuous (Function.uncurry fun u v ↦
      (sincPoly N c (u - v) + s * sincPoly N c (u + v)) ^ 2) := by
    unfold Function.uncurry sincPoly
    fun_prop
  have hconst : sq₂ (fun _ _ ↦ 8 * e + 4 * e ^ 2) = 32 * e + 16 * e ^ 2 := by
    simp only [sq₂, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hle : sq₂ (fun u v ↦ R u v ^ 2) ≤ 2 * (sumQ N c s : ℝ) + (32 * e + 16 * e ^ 2) := by
    rw [← sq₂_sincPoly_sq_le N c hs, ← hconst, ← sq₂_add hQc continuous_const]
    exact sq₂_mono hRc (hQc.add continuous_const) hpt
  have hpos : 0 ≤ sq₂ (fun u v ↦ R u v ^ 2) := by
    have h0 : sq₂ (fun _ _ ↦ (0 : ℝ)) = 0 := by simp [sq₂]
    rw [← h0]
    exact sq₂_mono continuous_const hRc fun u _ v _ ↦ sq_nonneg _
  have hπ : δ ^ 2 ≤ (c : ℝ) ^ 2 / (3141592 / 1000000) ^ 2 := by
    rw [hδ, div_pow]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) ?_
    refine pow_le_pow_left₀ (by norm_num) (le_of_lt ?_) 2
    exact lt_of_eq_of_lt (by norm_num) Real.pi_gt_d6
  rw [heq]
  refine le_trans ?_ hbound
  refine (mul_le_mul (div_le_div_of_nonneg_right hπ (by norm_num : (0 : ℝ) ≤ 4)) hle hpos
    (by positivity)).trans_eq ?_
  simp only [boundQ, he]
  push_cast
  ring

private lemma boundQ_even_three_fifths : boundQ 10 (1885 / 1000) 1 ≤ (8595 / 10000) ^ 2 := by
  decide +kernel

private lemma boundQ_odd_three_fifths : boundQ 6 (1885 / 1000) (-1) ≤ (8595 / 10000) ^ 2 := by
  decide +kernel

private lemma boundQ_even_two : boundQ 10 2 1 ≤ (8813 / 10000) ^ 2 := by
  decide +kernel

private lemma boundQ_odd_two : boundQ 6 2 (-1) ≤ (8813 / 10000) ^ 2 := by
  decide +kernel

private lemma boundQ_even_two_thirds : boundQ 10 (20944 / 10000) 1 ≤ (8973 / 10000) ^ 2 := by
  decide +kernel

private lemma boundQ_odd_two_thirds : boundQ 6 (20944 / 10000) (-1) ≤ (8973 / 10000) ^ 2 := by
  decide +kernel

/-- From the two rational inequalities to the concentration on intervals of half-length at most
`c / π`. -/
private lemma concentration_of_boundQ (hf : f ∈ PW 2) {c h : ℚ} (hc : 0 < c) (hh : 0 ≤ h)
    (heven : boundQ 10 c 1 ≤ h ^ 2) (hodd : boundQ 6 c (-1) ≤ h ^ 2) {δ : ℝ}
    (hδ : δ ≤ c / Real.pi) (μ : ℝ) :
    ∫ x in Icc (μ - δ) (μ + δ), ‖f x‖ ^ 2 ≤ h * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  have hsub : Icc (μ - δ) (μ + δ) ⊆ Icc (μ - c / Real.pi) (μ + c / Real.pi) :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine (setIntegral_mono_set (integrable_normSq hf).integrableOn
    (.of_forall fun x ↦ sq_nonneg _) (Eventually.of_forall hsub)).trans ?_
  refine setIntegral_normSq_le_of_hilbertSchmidt hf (div_pos hc' Real.pi_pos) hh' ?_ μ
  intro s hs
  rcases hs with rfl | rfl
  · have := integral_parityKernel_sq_le 10 hc.le (one_pow 2) (H := h) (by exact_mod_cast heven)
    simpa only [Rat.cast_one] using this
  · have := integral_parityKernel_sq_le 6 hc.le (s := -1) (by norm_num) (H := h)
      (by exact_mod_cast hodd)
    simpa only [Rat.cast_neg, Rat.cast_one] using this

/-- `λ₀(3π/5) ≤ 0.8595` (Table 1: `0.85899…`). -/
theorem concentration_three_fifths (hf : f ∈ PW 2) {δ : ℝ} (hδ : δ ≤ 3 / 5) (μ : ℝ) :
    ∫ x in Icc (μ - δ) (μ + δ), ‖f x‖ ^ 2 ≤ 0.8595 * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have h := concentration_of_boundQ hf (c := 1885 / 1000) (h := 8595 / 10000) (by norm_num)
    (by norm_num) boundQ_even_three_fifths boundQ_odd_three_fifths (δ := δ) (by
      refine hδ.trans ((le_div_iff₀ Real.pi_pos).2 ?_)
      push_cast
      linarith [Real.pi_lt_d6]) μ
  exact h.trans_eq (by norm_num)

/-- `λ₀(2) ≤ 0.8813` (Table 1: `0.88055…`). -/
theorem concentration_two_div_pi (hf : f ∈ PW 2) {δ : ℝ} (hδ : δ ≤ 2 / Real.pi) (μ : ℝ) :
    ∫ x in Icc (μ - δ) (μ + δ), ‖f x‖ ^ 2 ≤ 0.8813 * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have h := concentration_of_boundQ hf (c := 2) (h := 8813 / 10000) two_pos (by norm_num)
    boundQ_even_two boundQ_odd_two (δ := δ) (hδ.trans_eq (by norm_num)) μ
  exact h.trans_eq (by norm_num)

/-- `λ₀(2π/3) ≤ 0.8973` (Table 1: `0.89610…`). -/
theorem concentration_two_thirds (hf : f ∈ PW 2) {δ : ℝ} (hδ : δ ≤ 2 / 3) (μ : ℝ) :
    ∫ x in Icc (μ - δ) (μ + δ), ‖f x‖ ^ 2 ≤ 0.8973 * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have h := concentration_of_boundQ hf (c := 20944 / 10000) (h := 8973 / 10000) (by norm_num)
    (by norm_num) boundQ_even_two_thirds boundQ_odd_two_thirds (δ := δ) (by
      refine hδ.trans ((le_div_iff₀ Real.pi_pos).2 ?_)
      push_cast
      linarith [Real.pi_lt_d6]) μ
  exact h.trans_eq (by norm_num)

end PointEval
