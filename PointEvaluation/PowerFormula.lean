/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Zeros
public import TauCeti.Analysis.Analytic.ExtractZeros
public import TauCeti.Analysis.Complex.BranchLogRoot
public import TauCeti.Analysis.Convex.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import TauCeti.Analysis.SpecialFunctions.Exp.Taylor
public import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The power trick for positive powers (Theorem 2.4)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p q : ℝ} {f : ℂ → ℂ}

/-- The number of zeros between `0` and `x`, with multiplicities. -/
noncomputable def zerosBetween (f : ℂ → ℂ) (x : ℝ) : ℕ := zeroCount f (uIoc 0 x)

/-! ### Step 0: the reduction to a function real on the real line -/

/-- The functions to which Theorem 2.4 is reduced: entire, real on `ℝ`, equal to `1` at `0`, with
real zeros, of type at most `π` and with `|g|^p` integrable on `ℝ`. -/
private structure Normalized (p M : ℝ) (g : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ g
  real : ∀ x : ℝ, (g x).im = 0
  one : g 0 = 1
  zeros : ∀ z, g z = 0 → z.im = 0
  bound : ∀ z, ‖g z‖ ≤ M * Real.exp (Real.pi * |z.im|)
  int : Integrable fun x : ℝ ↦ ‖g x‖ ^ p

variable {M δ η x : ℝ} {g L : ℂ → ℂ}

/-- A normalized function is bounded by `M` on `ℝ`. -/
private theorem Normalized.norm_ofReal_le (hg : Normalized p M g) (x : ℝ) : ‖g x‖ ≤ M := by
  simpa using hg.bound x

/-- The bound `M` of a normalized function is at least `1`. -/
private theorem Normalized.one_le (hg : Normalized p M g) : 1 ≤ M := by
  simpa [hg.one] using hg.norm_ofReal_le 0

/-- Step 0 of the blueprint: `|f| = |f 0| |g|` on `ℝ` for a normalized function `g` with the same
zeros as `f`. -/
private theorem exists_normalized (hp : 0 < p) (hf : f ∈ PW p) (h0 : f 0 ≠ 0)
    (hz : ∀ z, f z = 0 → z.im = 0) :
    ∃ (M : ℝ) (g : ℂ → ℂ), Normalized p M g ∧ (∀ x : ℝ, ‖f x‖ = ‖f 0‖ * ‖g x‖) ∧
      ∀ x, zerosBetween f x = zerosBetween g x := by
  obtain ⟨hd, ht, M, hM⟩ := AnalysisToolkit.mem_paleyWienerLp_top_iff.1
    (AnalysisToolkit.paleyWienerLp_le_top _ _ hf)
  obtain ⟨a, g, hgd, hgt, hg1, hgr, hfg⟩ := exists_real_factor hd ht hM h0 hz
  have hnorm (x : ℝ) : ‖f x‖ = ‖f 0‖ * ‖g x‖ := by
    have h : Complex.I * a * x = ((a * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hfg x, norm_mul, norm_mul, h, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hf0 : 0 < ‖f 0‖ := norm_pos_iff.2 h0
  have hzero (z : ℂ) : f z = 0 ↔ g z = 0 := by
    rw [hfg z]
    simp [h0, Complex.exp_ne_zero]
  have hint : Integrable fun x : ℝ ↦ ‖g x‖ ^ p := by
    refine ((integrable_norm_rpow_of_mem_PW hp hf).const_mul (‖f 0‖ ^ p)⁻¹).congr
      (Eventually.of_forall fun x ↦ ?_)
    have := (Real.rpow_pos_of_pos hf0 p).ne'
    simp only [hnorm x]
    rw [Real.mul_rpow hf0.le (norm_nonneg _)]
    field_simp
  have hgb (x : ℝ) : ‖g x‖ ≤ M / ‖f 0‖ := by
    rw [le_div_iff₀ hf0, mul_comm, ← hnorm]
    exact hM x
  refine ⟨M / ‖f 0‖, g, ⟨hgd, hgr, hg1, fun z h ↦ hz z ((hzero z).2 h),
    hgt.norm_le_mul_exp_abs_im hgd hgb, hint⟩, hnorm, fun x ↦ ?_⟩
  have hord (z : ℂ) : analyticOrderNatAt f z = analyticOrderNatAt g z := by
    set e : ℂ → ℂ := fun z ↦ f 0 * Complex.exp (Complex.I * a * z) with he
    have hea : AnalyticAt ℂ e z := Differentiable.analyticAt (by rw [he]; fun_prop) z
    have he0 : analyticOrderAt e z = 0 :=
      hea.analyticOrderAt_eq_zero.2 (mul_ne_zero h0 (Complex.exp_ne_zero _))
    have h : analyticOrderAt f z = analyticOrderAt (e * g) z := by
      congr 1
      exact funext hfg
    rw [analyticOrderNatAt, analyticOrderNatAt, h,
      analyticOrderAt_mul hea (hgd.analyticAt z), he0, zero_add]
  simp only [zerosBetween, zeroCount, hzero, hord]

/-! ### The zeros between `0` and `x` -/

/-- There are finitely many zeros between `0` and `x`. -/
private theorem finite_zeros_uIoc (hg : Normalized p M g) (x : ℝ) :
    {t : ℝ | t ∈ uIoc 0 x ∧ g t = 0}.Finite := by
  refine (finite_realZeros_inter_Icc hg.diff (by simp [hg.one]) (min 0 x) (max 0 x)).subset ?_
  exact fun t ht ↦ ⟨ht.2, Ioc_subset_Icc_self ht.1⟩

/-- The count of zeros between `0` and `x` as a finite sum of multiplicities. -/
private theorem zerosBetween_eq_sum (hg : Normalized p M g) (x : ℝ) :
    zerosBetween g x = ∑ t ∈ (finite_zeros_uIoc hg x).toFinset, analyticOrderNatAt g t :=
  finsum_mem_eq_finite_toFinset_sum _ (finite_zeros_uIoc hg x)

/-- The number of zeros increases with the interval. -/
private theorem zerosBetween_mono (hg : Normalized p M g) {a b : ℝ} (h : uIoc 0 a ⊆ uIoc 0 b) :
    zerosBetween g a ≤ zerosBetween g b := by
  rw [zerosBetween_eq_sum hg, zerosBetween_eq_sum hg]
  refine Finset.sum_le_sum_of_subset fun t ht ↦ ?_
  rw [Set.Finite.mem_toFinset] at ht ⊢
  exact ⟨h ht.1, ht.2⟩

/-- There is no zero between `0` and `0`. -/
private theorem zerosBetween_zero (f : ℂ → ℂ) : zerosBetween f 0 = 0 := by
  simp [zerosBetween, zeroCount]

/-- The counting function of the zeros is measurable. -/
private theorem measurable_zerosBetween (hg : Normalized p M g) :
    Measurable fun x ↦ (zerosBetween g x : ℝ) := by
  have h1 : Monotone fun x ↦ (zerosBetween g (max x 0) : ℝ) := fun a b hab ↦ by
    refine Nat.cast_le.2 (zerosBetween_mono hg ?_)
    rw [uIoc_of_le (le_max_right _ _), uIoc_of_le (le_max_right _ _)]
    exact Ioc_subset_Ioc_right (max_le_max hab le_rfl)
  have h2 : Antitone fun x ↦ (zerosBetween g (min x 0) : ℝ) := fun a b hab ↦ by
    refine Nat.cast_le.2 (zerosBetween_mono hg ?_)
    rw [uIoc_of_ge (min_le_right _ _), uIoc_of_ge (min_le_right _ _)]
    exact Ioc_subset_Ioc_left (min_le_min hab le_rfl)
  have h : (fun x ↦ (zerosBetween g x : ℝ)) =
      fun x ↦ (zerosBetween g (max x 0) : ℝ) + (zerosBetween g (min x 0) : ℝ) := by
    funext x
    rcases le_total 0 x with h | h <;> simp [h, zerosBetween_zero]
  rw [h]
  exact h1.measurable.add h2.measurable

/-! ### Step 1: integrability -/

/-- `|g|^q / |x|` is integrable away from `0`, for every `q > 0`. -/
private theorem integrableOn_norm_rpow_div (hg : Normalized p M g) (hp : 0 < p) (hq : 0 < q)
    (hδ : 0 < δ) : IntegrableOn (fun x : ℝ ↦ ‖g x‖ ^ q / |x|) {x : ℝ | δ ≤ |x|} := by
  have hmeas : MeasurableSet {x : ℝ | δ ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  have hgm : Measurable fun x : ℝ ↦ ‖g x‖ :=
    (hg.diff.continuous.comp Complex.continuous_ofReal).norm.measurable
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ ‖g x‖ ^ q / |x|)
      (volume.restrict {x : ℝ | δ ≤ |x|}) :=
    ((hgm.pow_const q).div (by fun_prop : Measurable fun x : ℝ ↦ |x|)).aestronglyMeasurable
  have hnn (x : ℝ) : ‖‖g x‖ ^ q / |x|‖ = ‖g x‖ ^ q / |x| :=
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
  rcases le_or_gt p q with hpq | hqp
  · refine Integrable.mono' (hg.int.const_mul (M ^ (q - p) / δ)).integrableOn hm
      ((ae_restrict_iff' hmeas).2 (Eventually.of_forall fun x (hx : δ ≤ |x|) ↦ ?_))
    have h1 : ‖g x‖ ^ q ≤ M ^ (q - p) * ‖g x‖ ^ p := by
      have h2 : ‖g x‖ ^ q = ‖g x‖ ^ (q - p) * ‖g x‖ ^ p := by
        rw [← Real.rpow_add' (norm_nonneg _) (by linarith), sub_add_cancel]
      rw [h2]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (hg.norm_ofReal_le x) (by linarith))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hM : 0 ≤ M ^ (q - p) * ‖g x‖ ^ p :=
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hg.one_le) _)
        (Real.rpow_nonneg (norm_nonneg _) _)
    rw [hnn, div_mul_eq_mul_div]
    exact div_le_div₀ hM h1 hδ hx
  · set r : ℝ := p / (p - q) with hr
    have hpq : 0 < p - q := by linarith
    have hr1 : 1 < r := by rw [hr, one_lt_div hpq]; linarith
    have hfar : IntegrableOn (fun x : ℝ ↦ |x| ^ (-r)) {x : ℝ | δ ≤ |x|} := by
      have h := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := (volume : Measure ℝ))
        (s := -r) (half_pos hδ)).2 (by simpa using hr1)
      refine h.mono_set fun x (hx : δ ≤ |x|) ↦ ?_
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, Real.norm_eq_abs]
      linarith
    refine Integrable.mono' ((hg.int.const_mul (q / p)).integrableOn.add
      (hfar.const_mul (1 - q / p))) hm
      ((ae_restrict_iff' hmeas).2 (Eventually.of_forall fun x (hx : δ ≤ |x|) ↦ ?_))
    have hx0 : 0 < |x| := hδ.trans_le hx
    have hw : q / p ≤ 1 := (div_le_one hp).2 hqp.le
    have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := q / p) (w₂ := 1 - q / p)
      (p₁ := ‖g x‖ ^ p) (p₂ := |x| ^ (-r)) (div_nonneg hq.le hp.le) (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hx0.le _) (by ring)
    have h1 : (‖g x‖ ^ p) ^ (q / p) = ‖g x‖ ^ q := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp.ne']
    have h2 : (|x| ^ (-r)) ^ (1 - q / p) = |x|⁻¹ := by
      have h3 : -r * (1 - q / p) = -1 := by
        rw [hr]
        field_simp [hp.ne', hpq.ne']
      rw [← Real.rpow_mul hx0.le, h3, Real.rpow_neg_one]
    rw [h1, h2, ← div_eq_mul_inv] at h
    rw [hnn]
    exact h

/-- The dominating function of Steps 1 and 5. -/
private theorem integrable_piecewise_dom (hg : Normalized p M g) (hp : 0 < p) (hq : 0 < q)
    (hδ : 0 < δ) (C : ℝ) :
    Integrable ((Ioo (-δ) δ).piecewise (fun _ ↦ C) fun x : ℝ ↦ ‖g x‖ ^ q / |x|) := by
  have h : (Ioo (-δ) δ)ᶜ = {x : ℝ | δ ≤ |x|} := by
    ext x
    rw [mem_compl_iff, mem_Ioo, ← abs_lt, not_lt]
    rfl
  refine Integrable.piecewise measurableSet_Ioo.nullMeasurableSet (integrableOn_const (by simp)) ?_
  rw [h]
  exact integrableOn_norm_rpow_div hg hp hq hδ

/-! ### Step 2: the logarithm on a star-shaped domain -/

/-- The points `z` such that `h` has no zero on the segment `[0, z]`. -/
private def segDom (h : ℂ → ℂ) : Set ℂ := {z | ∀ s ∈ Icc (0 : ℝ) 1, h (s * z) ≠ 0}

/-- `segDom h` is open if `h` is continuous. -/
private theorem isOpen_segDom {h : ℂ → ℂ} (hh : Continuous h) : IsOpen (segDom h) := by
  have hc : IsClosed {w : Icc (0 : ℝ) 1 × ℂ | h ((w.1 : ℝ) * w.2) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have h1 : (segDom h)ᶜ = Prod.snd '' {w : Icc (0 : ℝ) 1 × ℂ | h ((w.1 : ℝ) * w.2) = 0} := by
    ext z
    simp [segDom, and_assoc]
  rw [← isClosed_compl_iff, h1]
  exact isClosedMap_snd_of_compactSpace _ hc

/-- `segDom h` is star-shaped about `0`. -/
private theorem starConvex_segDom (h : ℂ → ℂ) : StarConvex ℝ 0 (segDom h) := by
  intro y hy a b ha hb hab s hs
  have hb1 : b ≤ 1 := by linarith
  have h1 := hy (s * b) ⟨mul_nonneg hs.1 hb,
    (mul_le_mul hs.2 hb1 hb zero_le_one).trans_eq (one_mul 1)⟩
  rwa [smul_zero, zero_add, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]

/-- `0` belongs to `segDom h` if `h 0 = 1`. -/
private theorem zero_mem_segDom {h : ℂ → ℂ} (h1 : h 0 = 1) : (0 : ℂ) ∈ segDom h := by
  intro s _
  simp [h1]

/-- `h` does not vanish on `segDom h`. -/
private theorem ne_zero_of_mem_segDom {h : ℂ → ℂ} {z : ℂ} (hz : z ∈ segDom h) : h z ≠ 0 := by
  simpa using hz 1 (by simp)

/-- An entire function with `h 0 = 1` has a holomorphic logarithm on `segDom h` vanishing at `0`. -/
private theorem exists_log_segDom {h : ℂ → ℂ} (hh : Differentiable ℂ h) (h1 : h 0 = 1) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (segDom h) ∧
      EqOn (fun z ↦ Complex.exp (L z)) h (segDom h) ∧ L 0 = 0 := by
  have h0 := zero_mem_segDom h1
  obtain ⟨L, hL, heq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    ((starConvex_segDom h).isSimplyConnected ⟨0, h0⟩) (isOpen_segDom hh.continuous)
    hh.differentiableOn (fun ⟨z, hz, hz0⟩ ↦ ne_zero_of_mem_segDom hz hz0)
  have hL0 : Complex.exp (L 0) = 1 := (heq h0).trans h1
  refine ⟨fun z ↦ L z - L 0, hL.sub_const _, fun z hz ↦ ?_, sub_self _⟩
  change Complex.exp (L z - L 0) = h z
  rw [Complex.exp_sub, hL0, div_one]
  exact heq hz

/-! ### Step 3: boundary values -/

/-- Since the zeros of `g` are real, `segDom g` contains all the points off the real line. -/
private theorem mem_segDom_of_im_ne_zero (hg : Normalized p M g) {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ segDom g := by
  intro s _ h
  have h1 := hg.zeros _ h
  rw [Complex.im_ofReal_mul, mul_eq_zero] at h1
  rcases h1 with rfl | h1
  · simp [hg.one] at h
  · exact hz h1

/-- A continuous logarithm, vanishing at `0`, of a function real on `[0, x]` is real there. -/
private theorem im_log_eq_zero {h : ℂ → ℂ} (hL : DifferentiableOn ℂ L (segDom h))
    (heq : EqOn (fun z ↦ Complex.exp (L z)) h (segDom h)) (hL0 : L 0 = 0)
    (hseg : ∀ t ∈ uIcc 0 x, (t : ℂ) ∈ segDom h) (hreal : ∀ t : ℝ, (h t).im = 0) :
    (L x).im = 0 := by
  by_contra hne
  have hc : ContinuousOn (fun t : ℝ ↦ (L t).im) (uIcc 0 x) :=
    Complex.continuous_im.comp_continuousOn
      (hL.continuousOn.comp Complex.continuous_ofReal.continuousOn hseg)
  have hsin : ∀ t ∈ uIcc 0 x, Real.sin (L t).im = 0 := by
    intro t ht
    have h1 := congrArg Complex.im (heq (hseg t ht))
    rw [hreal, Complex.exp_im] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne'
  have hsmall : |(L x).im| < Real.pi → (L x).im = 0 := fun h ↦
    (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 h).1 (abs_lt.1 h).2).1 (hsin x right_mem_uIcc)
  have hbig : Real.pi ≤ |(L x).im| := not_lt.1 fun h ↦ hne (hsmall h)
  have hpi := Real.pi_pos
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ, c ∈ uIcc (L ((0 : ℝ) : ℂ)).im (L x).im ∧ Real.sin c ≠ 0 := by
    rw [Complex.ofReal_zero, hL0, Complex.zero_im]
    rcases le_abs.1 hbig with h | h
    · refine ⟨Real.pi / 2, mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩), by simp⟩
    · refine ⟨-(Real.pi / 2), mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩), by simp⟩
  obtain ⟨t, ht, htc⟩ := intermediate_value_uIcc hc hc1
  exact hc2 (htc ▸ hsin t ht)

/-- The factorization of `g` by its zeros between `0` and `x`. -/
private theorem exists_factor (hg : Normalized p M g) (hx : g x ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ h 0 = 1 ∧ (∀ t : ℝ, (h t).im = 0) ∧
      (∀ z, g z = (∏ s ∈ (finite_zeros_uIoc hg x).toFinset,
        (1 - z / (s : ℂ)) ^ analyticOrderNatAt g s) * h z) ∧
      ∀ t ∈ uIcc 0 x, h t ≠ 0 := by
  set S := (finite_zeros_uIoc hg x).toFinset with hS
  have hmem (s : ℝ) (hs : s ∈ S) : s ∈ uIoc 0 x ∧ g s = 0 := by
    simpa [hS] using hs
  have hs0 (s : ℝ) (hs : s ∈ S) : (s : ℂ) ≠ 0 := fun h ↦ by
    have h1 := (hmem s hs).2
    rw [h, hg.one] at h1
    exact one_ne_zero h1
  have hga : AnalyticOnNhd ℂ g univ := fun w _ ↦ hg.diff.analyticAt w
  have htop (w : ℂ) : analyticOrderAt g w ≠ ⊤ := by
    refine hga.analyticOrderAt_ne_top_of_isPreconnected (x := 0) isPreconnected_univ
      (mem_univ _) (mem_univ _) ?_
    rw [(hg.diff.analyticAt 0).analyticOrderAt_eq_zero.2 (by simp [hg.one])]
    exact ENat.zero_ne_top
  set T : Finset ℂ := S.image (fun s : ℝ ↦ (s : ℂ)) with hT
  have hinj : Set.InjOn (fun s : ℝ ↦ (s : ℂ)) S := fun a _ b _ h ↦ Complex.ofReal_injective h
  obtain ⟨g₁, hg₁, hfac⟩ := hga.exists_eq_prod_pow_smul T (analyticOrderNatAt g)
    fun w _ ↦ (Nat.cast_analyticOrderNatAt (htop w)).le
  have hfac' (z : ℂ) : g z = (∏ s ∈ S, (z - s) ^ analyticOrderNatAt g s) * g₁ z := by
    rw [hfac z, smul_eq_mul, hT, Finset.prod_image hinj]
  set c : ℂ := ∏ s ∈ S, (-(s : ℂ)) ^ analyticOrderNatAt g s with hc
  set h : ℂ → ℂ := fun z ↦ c * g₁ z with hh
  have hd : Differentiable ℂ h := fun z ↦
    ((hg₁ z (mem_univ _)).differentiableAt).const_mul c
  have hprod (z : ℂ) : g z = (∏ s ∈ S, (1 - z / (s : ℂ)) ^ analyticOrderNatAt g s) * h z := by
    rw [hfac' z, hh, hc]
    simp only
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    rw [← mul_pow]
    congr 1
    have := hs0 s hs
    field_simp
    ring
  have h01 : h 0 = 1 := by simpa [hg.one] using (hprod 0).symm
  have hreal (t : ℝ) : (h t).im = 0 := by
    have hcont : Continuous fun t : ℝ ↦ (h t).im :=
      Complex.continuous_im.comp (hd.continuous.comp Complex.continuous_ofReal)
    have heq : EqOn (fun t : ℝ ↦ (h t).im) (fun _ ↦ 0) (S : Set ℝ)ᶜ := by
      intro t ht
      set P : ℝ := ∏ s ∈ S, (1 - t / s) ^ analyticOrderNatAt g s with hP
      have hP0 : P ≠ 0 := by
        refine Finset.prod_ne_zero_iff.2 fun s hs ↦ pow_ne_zero _ fun h1 ↦ ht ?_
        have hs' : s ≠ 0 := fun h ↦ hs0 s hs (by simp [h])
        rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hs'] at h1
        exact h1 ▸ hs
      have h2 := congrArg Complex.im (hprod t)
      have h3 : (∏ s ∈ S, (1 - (t : ℂ) / (s : ℂ)) ^ analyticOrderNatAt g s) = P := by
        rw [hP]
        push_cast
        rfl
      rw [hg.real, h3, Complex.im_ofReal_mul] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left hP0
    exact congrFun (Continuous.ext_on (S.finite_toSet.countable.dense_compl ℝ) hcont
      continuous_const heq) t
  refine ⟨h, hd, h01, hreal, hprod, fun t ht h0 ↦ ?_⟩
  have hgt : g t = 0 := by rw [hprod, h0, mul_zero]
  have htS : t ∈ S := by
    have ht0 : t ≠ 0 := fun h ↦ by simp [h, hg.one] at hgt
    have htx : t ≠ x := fun h ↦ hx (h ▸ hgt)
    rw [hS, Set.Finite.mem_toFinset]
    refine ⟨?_, hgt⟩
    rcases mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Ioc_subset_uIoc ⟨lt_of_le_of_ne h1 ht0.symm, h2⟩
    · exact Ioc_subset_uIoc' ⟨lt_of_le_of_ne h1 htx.symm, h2⟩
  have hg1t : g₁ t = 0 := by
    have hc0 : c ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun s hs ↦ pow_ne_zero _ (neg_ne_zero.2 (hs0 s hs))
    exact (mul_eq_zero.1 h0).resolve_left hc0
  -- the order of `g` at `t` is larger than the multiplicity that was divided out
  set k := analyticOrderNatAt g t with hk
  set R : ℂ → ℂ := fun z ↦ ∏ s ∈ S.erase t, (z - s) ^ analyticOrderNatAt g s with hR
  have hsplit : g = (fun z ↦ (z - (t : ℂ)) ^ k) * (R * g₁) := by
    funext z
    rw [hfac' z, ← Finset.mul_prod_erase S _ htS, mul_assoc]
    rfl
  have hRa : AnalyticAt ℂ R t := Differentiable.analyticAt (by rw [hR]; fun_prop) _
  have hg1a : AnalyticAt ℂ g₁ t := hg₁ _ (mem_univ _)
  have hpow : AnalyticAt ℂ (fun z ↦ (z - (t : ℂ)) ^ k) t := by fun_prop
  have h1 : analyticOrderAt g t =
      k + (analyticOrderAt R t + analyticOrderAt g₁ t) := by
    conv_lhs => rw [hsplit]
    have hm : analyticOrderAt (fun z ↦ (z - (t : ℂ)) ^ k) t = k :=
      analyticOrderAt_centeredMonomial
    rw [analyticOrderAt_mul hpow (hRa.mul hg1a), analyticOrderAt_mul hRa hg1a, hm]
  have h2 : analyticOrderAt g₁ t ≠ 0 := hg1a.analyticOrderAt_ne_zero.2 hg1t
  rw [← Nat.cast_analyticOrderNatAt (htop t), ← hk] at h1
  have h3 : analyticOrderAt R t + analyticOrderAt g₁ t = 0 := by
    exact nonpos_iff_eq_zero.1 ((ENat.add_le_add_iff_left (ENat.natCast_ne_top k)).1
      (h1.symm.le.trans_eq (add_zero _).symm))
  exact h2 (add_eq_zero.1 h3).2

/-- The sign of `x`, with value `1` at `0`. -/
private noncomputable def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- `x + iε → x` as `ε → 0+`. -/
private theorem tendsto_add_mul_I (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ (x : ℂ) + ε * Complex.I) (𝓝[>] 0) (𝓝 x) := by
  have h : Continuous fun ε : ℝ ↦ (x : ℂ) + ε * Complex.I := by fun_prop
  simpa using h.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)

/-- The boundary value of `log (1 - z / s)` from above, for `s` strictly between `0` and `x`. -/
private theorem tendsto_log_factor {s : ℝ} (hs : s ∈ uIoc 0 x) (hs0 : s ≠ 0) (hsx : s ≠ x) :
    Tendsto (fun ε : ℝ ↦ Complex.log (1 - ((x : ℂ) + ε * Complex.I) / s)) (𝓝[>] 0)
      (𝓝 (Real.log |1 - x / s| - sgn x * Real.pi * Complex.I)) := by
  have hw : Tendsto (fun ε : ℝ ↦ 1 - ((x : ℂ) + ε * Complex.I) / s) (𝓝[>] 0)
      (𝓝 ((1 - x / s : ℝ) : ℂ)) := by
    push_cast
    exact ((tendsto_add_mul_I x).div_const _).const_sub 1
  have him (ε : ℝ) : (1 - ((x : ℂ) + ε * Complex.I) / s).im = -(ε / s) := by
    simp [Complex.div_ofReal_im]
  have hnorm : ‖((1 - x / s : ℝ) : ℂ)‖ = |1 - x / s| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hcase : (0 < s ∧ s < x) ∨ (x < s ∧ s < 0) := by
    rcases mem_uIoc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, lt_of_le_of_ne h2 hsx⟩
    · exact Or.inr ⟨h1, lt_of_le_of_ne h2 hs0⟩
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hre : ((1 - x / s : ℝ) : ℂ).re < 0 := by
      rw [Complex.ofReal_re, sub_neg, one_lt_div h1]
      exact h2
    have h := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre
      (Complex.ofReal_im _)).comp (tendsto_nhdsWithin_iff.2 ⟨hw,
        eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by
          change (1 - ((x : ℂ) + ε * Complex.I) / s).im < 0
          rw [him]
          exact neg_neg_of_pos (div_pos hε h1)⟩)
    rw [hnorm] at h
    have hx : sgn x = 1 := ite_eq_left (h1.trans h2).le
    simpa [hx, Function.comp_def] using h
  · have hre : ((1 - x / s : ℝ) : ℂ).re < 0 := by
      rw [Complex.ofReal_re, sub_neg, one_lt_div_of_neg h2]
      exact h1
    have h := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre
      (Complex.ofReal_im _)).comp (tendsto_nhdsWithin_iff.2 ⟨hw,
        eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by
          change 0 ≤ (1 - ((x : ℂ) + ε * Complex.I) / s).im
          rw [him]
          exact neg_nonneg.2 (div_neg_of_pos_of_neg hε h2).le⟩)
    rw [hnorm] at h
    have hx : sgn x = -1 := ite_eq_right (not_le.2 (h1.trans h2))
    simpa [hx, Function.comp_def] using h

/-- For a zero `s` of `g` and `z ∈ segDom g`, the principal logarithm of `1 - z / s` is holomorphic
at `z`. -/
private theorem one_sub_div_mem_slitPlane (hg : Normalized p M g) {s : ℝ} (hs : g s = 0)
    {z : ℂ} (hz : z ∈ segDom g) : 1 - z / (s : ℂ) ∈ Complex.slitPlane := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h, hg.one] at hs
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  set r := (1 - z / (s : ℂ)).re
  have h1 : 1 - z / (s : ℂ) = r := Complex.ext rfl (by simpa using h.2)
  have h2 : z = ((s * (1 - r) : ℝ) : ℂ) := by
    have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
    push_cast
    rw [← h1]
    field_simp
    ring
  have h3 : 0 < 1 - r := by linarith [h.1]
  refine hz (1 - r)⁻¹ ⟨(inv_pos.2 h3).le, inv_le_one_of_one_le₀ (by linarith [h.1])⟩ ?_
  have h4 : (((1 - r)⁻¹ : ℝ) : ℂ) * z = s := by
    rw [h2, ← Complex.ofReal_mul]
    congr 1
    field_simp
  rw [h4, hs]

/-- On `segDom g`, the logarithm of `g` is the sum of the principal logarithms of the factors
`1 - z / s` and of a logarithm of the remaining factor `h`: both sides are logarithms of `g` that
vanish at `0`. -/
private theorem eqOn_sum_log_add (hg : Normalized p M g) (hL : DifferentiableOn ℂ L (segDom g))
    (heq : EqOn (fun z ↦ Complex.exp (L z)) g (segDom g)) (hL0 : L 0 = 0) {S : Finset ℝ}
    {m : ℝ → ℕ} (hS : ∀ s ∈ S, g s = 0) {h L₁ : ℂ → ℂ}
    (hprod : ∀ z, g z = (∏ s ∈ S, (1 - z / (s : ℂ)) ^ m s) * h z)
    (hL₁ : DifferentiableOn ℂ L₁ (segDom h))
    (heq₁ : EqOn (fun z ↦ Complex.exp (L₁ z)) h (segDom h)) (hL₁0 : L₁ 0 = 0) :
    EqOn L (fun z ↦ (∑ s ∈ S, (m s : ℂ) * Complex.log (1 - z / (s : ℂ))) + L₁ z) (segDom g) := by
  set A : ℂ → ℂ := fun z ↦ (∑ s ∈ S, (m s : ℂ) * Complex.log (1 - z / (s : ℂ))) + L₁ z with hA
  have hsub : segDom g ⊆ segDom h := fun z hz t ht h0 ↦ hz t ht (by rw [hprod, h0, mul_zero])
  have hAd : DifferentiableOn ℂ A (segDom g) := by
    refine DifferentiableOn.add (DifferentiableOn.fun_sum fun s hs ↦ ?_) (hL₁.mono hsub)
    refine DifferentiableOn.const_mul (DifferentiableOn.clog (by fun_prop) fun z hz ↦ ?_) _
    exact one_sub_div_mem_slitPlane hg (hS s hs) hz
  have hAexp : EqOn (Complex.exp ∘ L) (Complex.exp ∘ A) (segDom g) := fun z hz ↦ by
    have h1 : Complex.exp (L₁ z) = h z := heq₁ (hsub hz)
    have h2 : Complex.exp (L z) = g z := heq hz
    simp only [Function.comp_apply, hA]
    rw [h2, hprod z, Complex.exp_add, Complex.exp_sum, h1]
    congr 1
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    rw [Complex.exp_natCast_mul,
      Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_div_mem_slitPlane hg (hS s hs) hz))]
  have h0d : (0 : ℂ) ∈ segDom g := zero_mem_segDom hg.one
  have hconn : IsPreconnected (segDom g) :=
    ((starConvex_segDom g).isPathConnected h0d).isConnected.isPreconnected
  refine hL.continuousOn.eqOn_of_eqOn_exp_comp hAd.continuousOn hconn hAexp h0d ?_
  simp [hA, hL0, hL₁0]

/-- `log |g(x)|` for a product of factors `1 - z / s` and a function `h = exp L₁`. -/
private theorem log_norm_eq_sum_log_add {S : Finset ℝ} {m : ℝ → ℕ} {h L₁ : ℂ → ℂ}
    (hprod : ∀ z, g z = (∏ s ∈ S, (1 - z / (s : ℂ)) ^ m s) * h z)
    (hexp : Complex.exp (L₁ x) = h x) (hne : ∀ s ∈ S, 1 - x / s ≠ 0) :
    Real.log ‖g x‖ = (∑ s ∈ S, (m s : ℝ) * Real.log |1 - x / s|) + (L₁ x).re := by
  have hne1 (s : ℝ) (hs : s ∈ S) : |1 - x / s| ^ m s ≠ 0 :=
    pow_ne_zero _ (abs_ne_zero.2 (hne s hs))
  have h1 : ‖h x‖ = Real.exp (L₁ x).re := by rw [← hexp, Complex.norm_exp]
  have h2 : ‖g x‖ = (∏ s ∈ S, |1 - x / s| ^ m s) * Real.exp (L₁ x).re := by
    rw [hprod x, norm_mul, norm_prod, h1]
    congr 1
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [norm_pow, ← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  rw [h2, Real.log_mul (Finset.prod_ne_zero_iff.2 hne1) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_prod hne1]
  simp only [Real.log_pow]

/-- Step 3 of the blueprint: `L (x + iε) → log |g(x)| - iπ σ n(x)`, where `σ` is the sign of `x`. -/
private theorem tendsto_log (hg : Normalized p M g) (hL : DifferentiableOn ℂ L (segDom g))
    (heq : EqOn (fun z ↦ Complex.exp (L z)) g (segDom g)) (hL0 : L 0 = 0) (hx : g x ≠ 0) :
    Tendsto (fun ε : ℝ ↦ L (x + ε * Complex.I)) (𝓝[>] 0)
      (𝓝 (Real.log ‖g x‖ - sgn x * zerosBetween g x * Real.pi * Complex.I)) := by
  obtain ⟨h, hd, h01, hreal, hprod, hne⟩ := exists_factor hg hx
  set S := (finite_zeros_uIoc hg x).toFinset with hS
  have hmem (s : ℝ) (hs : s ∈ S) : s ∈ uIoc 0 x ∧ g s = 0 := by simpa [hS] using hs
  have hs0 (s : ℝ) (hs : s ∈ S) : s ≠ 0 := fun h0 ↦ by
    have h2 := (hmem s hs).2
    simp [h0, hg.one] at h2
  have hsx (s : ℝ) (hs : s ∈ S) : s ≠ x := fun h0 ↦ hx (h0 ▸ (hmem s hs).2)
  obtain ⟨L₁, hL₁, heq₁, hL₁0⟩ := exists_log_segDom hd h01
  have hseg : ∀ t ∈ uIcc 0 x, (t : ℂ) ∈ segDom h := by
    intro t ht s hs
    rw [← Complex.ofReal_mul]
    refine hne _ ?_
    have h1 := (convex_uIcc (0 : ℝ) x).smul_mem_of_zero_mem left_mem_uIcc ht hs
    simpa using h1
  have hxd : (x : ℂ) ∈ segDom h := hseg x right_mem_uIcc
  have hLA := eqOn_sum_log_add hg hL heq hL0 (fun s hs ↦ (hmem s hs).2) hprod hL₁ heq₁ hL₁0
  have hlim1 : Tendsto (fun ε : ℝ ↦ L₁ (x + ε * Complex.I)) (𝓝[>] 0) (𝓝 (L₁ x)) :=
    ((hL₁.continuousOn.continuousAt
      ((isOpen_segDom hd.continuous).mem_nhds hxd)).tendsto).comp (tendsto_add_mul_I x)
  have hlim : Tendsto (fun ε : ℝ ↦ (∑ s ∈ S, (analyticOrderNatAt g s : ℂ) *
        Complex.log (1 - ((x : ℂ) + ε * Complex.I) / s)) + L₁ (x + ε * Complex.I)) (𝓝[>] 0)
      (𝓝 ((∑ s ∈ S, (analyticOrderNatAt g s : ℂ) *
        (Real.log |1 - x / s| - sgn x * Real.pi * Complex.I)) + L₁ x)) :=
    (tendsto_finsetSum _ fun s hs ↦
      (tendsto_log_factor (hmem s hs).1 (hs0 s hs) (hsx s hs)).const_mul _).add hlim1
  have hfinal : (∑ s ∈ S, (analyticOrderNatAt g s : ℂ) *
        (Real.log |1 - x / s| - sgn x * Real.pi * Complex.I)) + L₁ x =
      Real.log ‖g x‖ - sgn x * zerosBetween g x * Real.pi * Complex.I := by
    have him : (L₁ x).im = 0 := im_log_eq_zero hL₁ heq₁ hL₁0 hseg hreal
    have hL₁x : L₁ x = ((L₁ x).re : ℂ) := Complex.ext rfl (by simpa using him)
    have hlog := log_norm_eq_sum_log_add (x := x) hprod (heq₁ hxd) fun s hs h1 ↦ by
      rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq (hs0 s hs)] at h1
      exact hsx s hs h1.symm
    rw [hlog, zerosBetween_eq_sum hg, ← hS, hL₁x]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Complex.ofReal_re]
    ring
  rw [hfinal] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
  refine (hLA (mem_segDom_of_im_ne_zero hg ?_)).symm
  simpa using hε.ne'

/-- The boundary values of `F` on the real line. -/
private noncomputable def bdry (q : ℝ) (g : ℂ → ℂ) (x : ℝ) : ℂ :=
  ((‖g x‖ ^ q : ℝ) : ℂ) *
    Complex.exp (((Real.pi * q * (x - sgn x * zerosBetween g x) : ℝ) : ℂ) * Complex.I)

/-- The function `F = g ^ q e^{iπqz}` of the upper half-plane. -/
private noncomputable def powFun (q : ℝ) (L : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (q * L z + Real.pi * q * z * Complex.I)

/-- `|F_b(x)| = |g(x)|^q`. -/
private theorem norm_bdry (q : ℝ) (g : ℂ → ℂ) (x : ℝ) : ‖bdry q g x‖ = ‖g x‖ ^ q := by
  rw [bdry, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- `F_b` is the boundary value of `F` at the points where `g` does not vanish. -/
private theorem tendsto_powFun (hg : Normalized p M g) (hL : DifferentiableOn ℂ L (segDom g))
    (heq : EqOn (fun z ↦ Complex.exp (L z)) g (segDom g)) (hL0 : L 0 = 0) (hx : g x ≠ 0) :
    Tendsto (fun ε : ℝ ↦ powFun q L (x + ε * Complex.I)) (𝓝[>] 0) (𝓝 (bdry q g x)) := by
  have h := (((tendsto_log hg hL heq hL0 hx).const_mul (q : ℂ)).add
    ((tendsto_add_mul_I x).const_mul ((Real.pi : ℂ) * q) |>.mul_const Complex.I)).cexp
  have h1 : bdry q g x = Complex.exp
      (q * (Real.log ‖g x‖ - sgn x * zerosBetween g x * Real.pi * Complex.I) +
        Real.pi * q * x * Complex.I) := by
    rw [bdry, Real.rpow_def_of_pos (norm_pos_iff.2 hx), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1]
  exact h

/-- The identity (★) of the blueprint: `Im F_b(x) / x` is the kernel of Theorem 2.4. -/
private theorem im_bdry_div (q : ℝ) (g : ℂ → ℂ) (x : ℝ) :
    (bdry q g x).im / x =
      ‖g x‖ ^ q * (Real.sin (Real.pi * q * (|x| - zerosBetween g x)) / |x|) := by
  rw [bdry, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, mul_div_assoc]
  congr 1
  rcases le_or_gt 0 x with h | h
  · rw [sgn, ite_eq_left h, abs_of_nonneg h, one_mul]
  · rw [sgn, ite_eq_right (not_le.2 h), abs_of_neg h,
      show Real.pi * q * (x - -1 * zerosBetween g x) =
        -(Real.pi * q * (-x - zerosBetween g x)) by ring, Real.sin_neg, neg_div, div_neg]

/-! ### Step 4: Cauchy's theorem -/

/-- The function `(e^w - 1) / w`. -/
private noncomputable def expSlope (w : ℂ) : ℂ := dslope Complex.exp 0 w

/-- `expSlope` is entire. -/
private theorem differentiable_expSlope : Differentiable ℂ expSlope :=
  differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2
    Complex.differentiable_exp.differentiableOn)

/-- The value of `expSlope` at `0` is `1`. -/
private theorem expSlope_zero : expSlope 0 = 1 := by simp [expSlope]

/-- `w * expSlope w = e^w - 1`. -/
private theorem mul_expSlope (w : ℂ) : w * expSlope w = Complex.exp w - 1 := by
  have h := sub_smul_dslope Complex.exp 0 w
  rwa [sub_zero, smul_eq_mul, Complex.exp_zero] at h

/-- The regularizing factor `h_η`. -/
private noncomputable def reg (η : ℝ) (z : ℂ) : ℂ := expSlope (2 * η * z * Complex.I) ^ 2

/-- `h_η` is entire. -/
private theorem differentiable_reg (η : ℝ) : Differentiable ℂ (reg η) := by
  have := differentiable_expSlope
  unfold reg
  fun_prop

/-- `h_η 0 = 1`. -/
private theorem reg_zero (η : ℝ) : reg η 0 = 1 := by simp [reg, expSlope_zero]

/-- In the upper half-plane, `|h_η z| ≤ min 1 (1 / (η |z|)²)`. -/
private theorem norm_reg_le (hη : 0 < η) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖reg η z‖ ≤ 1 ∧ (η * ‖z‖) ^ 2 * ‖reg η z‖ ≤ 1 := by
  set w : ℂ := 2 * η * z * Complex.I with hw
  have hre : w.re ≤ 0 := by
    have h : w.re = -(2 * η * z.im) := by simp [hw]
    rw [h, neg_nonpos]
    positivity
  have hnw : ‖w‖ = 2 * (η * ‖z‖) := by
    simp [hw, abs_of_pos hη, mul_assoc]
  have h1 : ‖w‖ * ‖expSlope w‖ = ‖Complex.exp w - 1‖ := by rw [← norm_mul, mul_expSlope]
  have h2 : ‖expSlope w‖ ≤ 1 := by
    by_cases h0 : w = 0
    · simp [h0, expSlope_zero]
    have h3 := h1.trans_le (by simpa using Complex.norm_exp_sub_sum_range_le_of_re_nonpos w 1 hre)
    exact le_of_mul_le_mul_left (h3.trans_eq (mul_one _).symm) (norm_pos_iff.2 h0)
  have h4 : ‖w‖ * ‖expSlope w‖ ≤ 2 := by
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp]
    have := Real.exp_le_one_iff.2 hre
    linarith
  have h5 : η * ‖z‖ * ‖expSlope w‖ ≤ 1 := by
    rw [hnw] at h4
    linarith
  rw [reg, ← hw, norm_pow]
  refine ⟨pow_le_one₀ (norm_nonneg _) h2, ?_⟩
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) h5

/-- The function `k(z) = i / (z + i)`. -/
private noncomputable def kern (z : ℂ) : ℂ := Complex.I / (z + Complex.I)

/-- `|k z| ≤ 1 / |z|` in the upper half-plane. -/
private theorem norm_kern_le {z : ℂ} (hz : 0 ≤ z.im) (h0 : z ≠ 0) : ‖kern z‖ ≤ ‖z‖⁻¹ := by
  have h : ‖z‖ ≤ ‖z + Complex.I‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im]
    nlinarith
  rw [kern, norm_div, Complex.norm_I, one_div]
  exact inv_anti₀ (norm_pos_iff.2 h0) h

/-- `F` is bounded by `M^q` in the upper half-plane. -/
private theorem norm_powFun_le (hg : Normalized p M g)
    (heq : EqOn (fun z ↦ Complex.exp (L z)) g (segDom g)) (hq : 0 < q) {z : ℂ} (hz : 0 < z.im) :
    ‖powFun q L z‖ ≤ M ^ q := by
  have hzd := mem_segDom_of_im_ne_zero hg hz.ne'
  have h1 : Real.exp (L z).re = ‖g z‖ := by
    rw [← Complex.norm_exp]
    exact congrArg _ (heq hzd)
  have h2 : ‖powFun q L z‖ = ‖g z‖ ^ q * Real.exp (-(Real.pi * q * z.im)) := by
    rw [powFun, Complex.norm_exp, ← h1, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    simp [Complex.mul_re, mul_comm]
  have h3 : ‖g z‖ ^ q ≤ M ^ q * Real.exp (Real.pi * q * z.im) := by
    have h4 := Real.rpow_le_rpow (norm_nonneg _) (hg.bound z) hq.le
    rw [Real.mul_rpow (zero_le_one.trans hg.one_le) (Real.exp_pos _).le, ← Real.exp_mul,
      abs_of_pos hz] at h4
    rwa [show Real.pi * q * z.im = Real.pi * z.im * q by ring]
  rw [h2, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h3

/-- A bound `C / (1 + |z|²)` in the upper half-plane gives an integrable bound, uniform in the
height, on the horizontal lines. -/
private theorem norm_line_le {G : ℂ → ℂ} {C ε : ℝ}
    (hb : ∀ z : ℂ, 0 < z.im → ‖G z‖ ≤ C / (1 + ‖z‖ ^ 2)) (hε : 0 < ε) (x : ℝ) :
    ‖G (x + ε * Complex.I)‖ ≤ C * (1 + x ^ 2)⁻¹ := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hb Complex.I (by simp))
    norm_num at h
    linarith
  refine (hb _ (by simpa using hε)).trans ?_
  rw [← div_eq_mul_inv]
  have h1 := Complex.abs_re_le_norm (x + ε * Complex.I)
  have h2 : x ^ 2 ≤ ‖(x : ℂ) + ε * Complex.I‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using h1) 2
  exact div_le_div_of_nonneg_left hC (by positivity) (by linarith)

/-- Cauchy's theorem on the upper half-plane above the line `Im z = ε`. -/
private theorem integral_line_eq_zero {G : ℂ → ℂ} {C ε : ℝ} (hε : 0 < ε)
    (hG : DifferentiableOn ℂ G {z : ℂ | 0 < z.im})
    (hb : ∀ z : ℂ, 0 < z.im → ‖G z‖ ≤ C / (1 + ‖z‖ ^ 2)) :
    ∫ x : ℝ, G (x + ε * Complex.I) = 0 := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hb Complex.I (by simp))
    norm_num at h
    linarith
  have hline (y : ℝ) (hy : 0 < y) : Continuous fun x : ℝ ↦ G (x + y * Complex.I) :=
    hG.continuousOn.comp_continuous (by fun_prop) fun x ↦ by simpa using hy
  have hint : Integrable fun x : ℝ ↦ G (x + ε * Complex.I) :=
    (integrable_inv_one_add_sq.const_mul C).mono' (hline ε hε).aestronglyMeasurable
      (Eventually.of_forall (norm_line_le hb hε))
  have hlim : Tendsto (fun R : ℝ ↦ ∫ x in -R..R, G (x + ε * Complex.I)) atTop
      (𝓝 (∫ x : ℝ, G (x + ε * Complex.I))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hbound : ∀ᶠ R : ℝ in atTop, ‖∫ x in -R..R, G (x + ε * Complex.I)‖ ≤ 4 * C / R := by
    filter_upwards [eventually_ge_atTop ε, eventually_gt_atTop 0] with R hεR hR
    have hmem (z : ℂ) (h1 : 0 < z.im) (h2 : R ≤ ‖z‖) : ‖G z‖ ≤ C / R ^ 2 := by
      refine (hb z h1).trans (div_le_div_of_nonneg_left hC (by positivity) ?_)
      have := pow_le_pow_left₀ hR.le h2 2
      linarith
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      ((-R : ℝ) + ε * Complex.I) ((R : ℝ) + R * Complex.I) (hG.mono fun z hz ↦ by
        have h1 := hz.2
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, mem_preimage] at h1
        rw [uIcc_of_le hεR] at h1
        exact hε.trans_le h1.1)
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_add, smul_eq_mul] at hrect
    have htop : ‖∫ x in -R..R, G (x + R * Complex.I)‖ ≤ C / R ^ 2 * |R - -R| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ ?_
      refine hmem _ (by simpa using hR) ?_
      have h := Complex.abs_im_le_norm (x + R * Complex.I)
      simpa [abs_of_pos hR] using h
    have hside (a : ℝ) (ha : |a| = R) :
        ‖∫ y in ε..R, G (a + y * Complex.I)‖ ≤ C / R ^ 2 * |R - ε| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [uIoc_of_le hεR] at hy
      refine hmem _ (by simpa using hε.trans hy.1) ?_
      have h := Complex.abs_re_le_norm (a + y * Complex.I)
      simpa [ha] using h
    have h1 := hside R (abs_of_pos hR)
    have h2 := hside (-R) (by rw [abs_neg, abs_of_pos hR])
    rw [abs_of_nonneg (by linarith : 0 ≤ R - ε)] at h1 h2
    rw [abs_of_nonneg (by linarith : 0 ≤ R - -R)] at htop
    have h3 : C / R ^ 2 * (R - ε) ≤ C / R ^ 2 * R :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have heq : (∫ x in -R..R, G (x + ε * Complex.I)) =
        (∫ x in -R..R, G (x + R * Complex.I)) -
          Complex.I * (∫ y in ε..R, G ((R : ℝ) + y * Complex.I)) +
          Complex.I * (∫ y in ε..R, G ((-R : ℝ) + y * Complex.I)) := by
      linear_combination hrect
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
    have h4 : 4 * C / R = C / R ^ 2 * (R - -R) + C / R ^ 2 * R + C / R ^ 2 * R := by
      field_simp
      ring
    rw [h4]
    exact add_le_add (add_le_add htop (h1.trans h3)) (h2.trans h3)
  have h0 : Tendsto (fun R : ℝ ↦ ∫ x in -R..R, G (x + ε * Complex.I)) atTop (𝓝 0) :=
    squeeze_zero_norm' hbound (tendsto_const_nhds.div_atTop tendsto_id)
  exact tendsto_nhds_unique hlim h0

/-- Almost every real `x` is nonzero and is not a zero of `g`. -/
private theorem ae_ne_zero (hg : Normalized p M g) : ∀ᵐ x : ℝ, x ≠ 0 ∧ g x ≠ 0 := by
  have hc : {x : ℝ | g x = 0}.Countable := by
    have h : {x : ℝ | g x = 0} ⊆ ⋃ n : ℕ, realZeros g ∩ Icc (-n : ℝ) n := fun x hx ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact mem_iUnion.2 ⟨n, hx, abs_le.1 hn⟩
    exact (countable_iUnion fun n : ℕ ↦
      (finite_realZeros_inter_Icc hg.diff (by simp [hg.one]) _ _).countable).mono h
  filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem volume, hc.ae_notMem volume]
    with x h1 h2
  exact ⟨h1, h2⟩

/-- Cauchy's theorem for the boundary values: if `G` is holomorphic and `O(1 / (1 + |z|²))` in the
upper half-plane and has boundary values `Gb` almost everywhere, then `∫ Gb = 0`. -/
private theorem integral_boundary_eq_zero {G : ℂ → ℂ} {Gb : ℝ → ℂ} {C : ℝ}
    (hG : DifferentiableOn ℂ G {z : ℂ | 0 < z.im})
    (hb : ∀ z : ℂ, 0 < z.im → ‖G z‖ ≤ C / (1 + ‖z‖ ^ 2))
    (htend : ∀ᵐ x : ℝ, Tendsto (fun ε : ℝ ↦ G (x + ε * Complex.I)) (𝓝[>] 0) (𝓝 (Gb x))) :
    Integrable Gb ∧ ∫ x : ℝ, Gb x = 0 := by
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hline (ε : ℝ) (hε : 0 < ε) : Continuous fun x : ℝ ↦ G (x + ε * Complex.I) :=
    hG.continuousOn.comp_continuous (by fun_prop) fun x ↦ by simpa using hε
  have hseq : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity⟩
  have hGbm : AEStronglyMeasurable Gb volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n : ℕ ↦ (hline (1 / ((n : ℝ) + 1)) (by positivity)).aestronglyMeasurable)
      (htend.mono fun x hx ↦ hx.comp hseq)
  have hGbb : ∀ᵐ x : ℝ, ‖Gb x‖ ≤ C * (1 + x ^ 2)⁻¹ := by
    filter_upwards [htend] with x hx
    exact le_of_tendsto hx.norm (hmem.mono fun ε hε ↦ norm_line_le hb hε x)
  refine ⟨(integrable_inv_one_add_sq.const_mul C).mono' hGbm hGbb, ?_⟩
  have h1 := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (l := 𝓝[>] (0 : ℝ)) (F := fun (ε : ℝ) (x : ℝ) ↦ G (x + ε * Complex.I)) (f := Gb)
    (fun x ↦ C * (1 + x ^ 2)⁻¹) (hmem.mono fun ε hε ↦ (hline ε hε).aestronglyMeasurable)
    (hmem.mono fun ε hε ↦ Eventually.of_forall (norm_line_le hb hε))
    (integrable_inv_one_add_sq.const_mul C) htend
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (hmem.mono fun ε hε ↦ ?_))
  exact (integral_line_eq_zero hε hG hb).symm

/-- A function bounded near `0` and `O(1 / |z|²)` at infinity in the upper half-plane is
`O(1 / (1 + |z|²))` there. -/
private theorem exists_norm_le_div_one_add_sq {G : ℂ → ℂ} {U : Set ℂ} {A : ℝ} (hU : IsOpen U)
    (h0 : (0 : ℂ) ∈ U) (hG : ContinuousOn G U) (hA : 0 ≤ A)
    (hfar : ∀ z : ℂ, 0 < z.im → ‖G z‖ ≤ (A / ‖z‖ + 1) / ‖z‖ ^ 2) :
    ∃ C : ℝ, ∀ z : ℂ, 0 < z.im → ‖G z‖ ≤ C / (1 + ‖z‖ ^ 2) := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0
  set δ := r / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδU : Metric.closedBall (0 : ℂ) δ ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrU
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) δ).exists_bound_of_continuousOn (hG.mono hδU)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Metric.mem_closedBall_self hδ0.le))
  refine ⟨max (B * (1 + δ ^ 2)) ((A / δ + 1) * (1 + (δ ^ 2)⁻¹)), fun z hz ↦ ?_⟩
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt ‖z‖ δ with h | h
  · refine le_trans ?_ (le_max_left _ _)
    refine mul_le_mul (hB z (by simpa using h)) ?_ (by positivity) hB0
    have := pow_le_pow_left₀ (norm_nonneg z) h 2
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have hz0 : 0 < ‖z‖ := hδ0.trans h
    have h3 : ‖G z‖ ≤ (A / δ + 1) / ‖z‖ ^ 2 := (hfar z hz).trans (by gcongr)
    have h5 : 1 + ‖z‖ ^ 2 ≤ (1 + (δ ^ 2)⁻¹) * ‖z‖ ^ 2 := by
      have h6 : 1 ≤ (δ ^ 2)⁻¹ * ‖z‖ ^ 2 := by
        rw [inv_mul_eq_div, one_le_div (by positivity)]
        exact pow_le_pow_left₀ hδ0.le h.le 2
      linarith
    calc ‖G z‖ * (1 + ‖z‖ ^ 2) ≤ (A / δ + 1) / ‖z‖ ^ 2 * ((1 + (δ ^ 2)⁻¹) * ‖z‖ ^ 2) :=
          mul_le_mul h3 h5 (by positivity) (by positivity)
      _ = (A / δ + 1) * (1 + (δ ^ 2)⁻¹) := by field_simp

/-- The function `G = (F h_η - k) / z` of Step 4. -/
private noncomputable def cauchyFun (q η : ℝ) (L : ℂ → ℂ) : ℂ → ℂ :=
  dslope (fun z ↦ powFun q L z * reg η z - kern z) 0

/-- The value of `cauchyFun` away from `0`. -/
private theorem cauchyFun_of_ne (hL0 : L 0 = 0) {z : ℂ} (hz : z ≠ 0) :
    cauchyFun q η L z = (powFun q L z * reg η z - kern z) / z := by
  have h0 : powFun q L 0 * reg η 0 - kern 0 = 0 := by simp [powFun, hL0, reg_zero, kern]
  rw [cauchyFun, dslope_of_ne _ hz, slope_def_field, h0, sub_zero, sub_zero]

/-- The domain of `cauchyFun`: the part of `segDom g` above the line `Im z = -1`. -/
private def cauchyDom (g : ℂ → ℂ) : Set ℂ := segDom g ∩ {z : ℂ | -1 < z.im}

/-- `cauchyDom g` is open. -/
private theorem isOpen_cauchyDom (hg : Normalized p M g) : IsOpen (cauchyDom g) :=
  (isOpen_segDom hg.diff.continuous).inter (isOpen_lt continuous_const Complex.continuous_im)

/-- `0` belongs to `cauchyDom g`. -/
private theorem zero_mem_cauchyDom (hg : Normalized p M g) : (0 : ℂ) ∈ cauchyDom g :=
  ⟨zero_mem_segDom hg.one, by simp⟩

/-- `cauchyDom g` contains the upper half-plane. -/
private theorem upperHalfPlane_subset_cauchyDom (hg : Normalized p M g) :
    {z : ℂ | 0 < z.im} ⊆ cauchyDom g := fun z (hz : 0 < z.im) ↦
  ⟨mem_segDom_of_im_ne_zero hg hz.ne', show -1 < z.im by linarith⟩

/-- `cauchyFun` is holomorphic on `cauchyDom g`, including at `0`. -/
private theorem differentiableOn_cauchyFun (hg : Normalized p M g)
    (hL : DifferentiableOn ℂ L (segDom g)) :
    DifferentiableOn ℂ (cauchyFun q η L) (cauchyDom g) := by
  refine (Complex.differentiableOn_dslope
    ((isOpen_cauchyDom hg).mem_nhds (zero_mem_cauchyDom hg))).2 ?_
  refine DifferentiableOn.sub (DifferentiableOn.mul ?_ (differentiable_reg η).differentiableOn)
    (DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz h ↦ ?_)
  · have h := hL.mono (inter_subset_left : cauchyDom g ⊆ segDom g)
    unfold powFun
    fun_prop
  · have h1 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at h1
    have h2 : -1 < z.im := hz.2
    linarith

/-- `cauchyFun` is `O(1 / (1 + |z|²))` in the upper half-plane. -/
private theorem exists_norm_cauchyFun_le (hg : Normalized p M g)
    (hL : DifferentiableOn ℂ L (segDom g)) (heq : EqOn (fun z ↦ Complex.exp (L z)) g (segDom g))
    (hL0 : L 0 = 0) (hq : 0 < q) (hη : 0 < η) :
    ∃ C : ℝ, ∀ z : ℂ, 0 < z.im → ‖cauchyFun q η L z‖ ≤ C / (1 + ‖z‖ ^ 2) := by
  have hMq : 0 ≤ M ^ q := Real.rpow_nonneg (zero_le_one.trans hg.one_le) _
  refine exists_norm_le_div_one_add_sq (A := M ^ q / η ^ 2) (isOpen_cauchyDom hg)
    (zero_mem_cauchyDom hg) (differentiableOn_cauchyFun hg hL).continuousOn (by positivity)
    fun z hz ↦ ?_
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h1 : ‖reg η z‖ ≤ 1 / (η * ‖z‖) ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (norm_reg_le hη hz.le).2
  have h2 : ‖cauchyFun q η L z‖ ≤ (M ^ q * (1 / (η * ‖z‖) ^ 2) + ‖z‖⁻¹) / ‖z‖ := by
    rw [cauchyFun_of_ne hL0 hz0, norm_div]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_mul]
    exact add_le_add (mul_le_mul (norm_powFun_le hg heq hq hz) h1 (norm_nonneg _) hMq)
      (norm_kern_le hz.le hz0)
  refine h2.trans_eq ?_
  field_simp

/-- The boundary values of `cauchyFun` at the points `x ≠ 0` with `g x ≠ 0`. -/
private theorem tendsto_cauchyFun (hg : Normalized p M g) (hL : DifferentiableOn ℂ L (segDom g))
    (heq : EqOn (fun z ↦ Complex.exp (L z)) g (segDom g)) (hL0 : L 0 = 0) (hx0 : x ≠ 0)
    (hx : g x ≠ 0) :
    Tendsto (fun ε : ℝ ↦ cauchyFun q η L (x + ε * Complex.I)) (𝓝[>] 0)
      (𝓝 ((bdry q g x * reg η x - kern x) / x)) := by
  have hx0' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0
  have h1 : Tendsto (fun ε : ℝ ↦ reg η (x + ε * Complex.I)) (𝓝[>] 0) (𝓝 (reg η x)) :=
    ((differentiable_reg η).continuous.tendsto _).comp (tendsto_add_mul_I x)
  have h2 : Tendsto (fun ε : ℝ ↦ kern (x + ε * Complex.I)) (𝓝[>] 0) (𝓝 (kern x)) := by
    refine tendsto_const_nhds.div ((tendsto_add_mul_I x).add_const _) fun h ↦ ?_
    simpa using congrArg Complex.im h
  have h3 := (((tendsto_powFun (q := q) hg hL heq hL0 hx).mul h1).sub h2).div
    (tendsto_add_mul_I x) hx0'
  refine h3.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
  have h4 : (x : ℂ) + ε * Complex.I ≠ 0 := fun h ↦ hε.ne' (by simpa using congrArg Complex.im h)
  exact (cauchyFun_of_ne hL0 h4).symm

/-- The identity (★★) of the blueprint: `∫ Im(F h_η)(x) / x dx = π`. -/
private theorem integral_im_bdry_mul_reg (hg : Normalized p M g)
    (hL : DifferentiableOn ℂ L (segDom g)) (heq : EqOn (fun z ↦ Complex.exp (L z)) g (segDom g))
    (hL0 : L 0 = 0) (hq : 0 < q) (hη : 0 < η) :
    Integrable (fun x : ℝ ↦ (bdry q g x * reg η x).im / x) ∧
      ∫ x : ℝ, (bdry q g x * reg η x).im / x = Real.pi := by
  obtain ⟨C, hC⟩ := exists_norm_cauchyFun_le hg hL heq hL0 hq hη
  set Gb : ℝ → ℂ := fun x ↦ (bdry q g x * reg η x - kern x) / x with hGb
  obtain ⟨hGbi, hGb0⟩ := integral_boundary_eq_zero (Gb := Gb)
    ((differentiableOn_cauchyFun hg hL).mono (upperHalfPlane_subset_cauchyDom hg)) hC
    ((ae_ne_zero hg).mono fun x hx ↦ tendsto_cauchyFun hg hL heq hL0 hx.1 hx.2)
  -- the imaginary part
  have him (x : ℝ) (hx : x ≠ 0) :
      (bdry q g x * reg η x).im / x = (Gb x).im + (1 + x ^ 2)⁻¹ := by
    have h1 : (kern x).im / x = (1 + x ^ 2)⁻¹ := by
      have h2 : (kern x).im = x * (1 + x ^ 2)⁻¹ := by
        rw [kern, Complex.div_im]
        simp [Complex.normSq_apply, pow_two, add_comm, div_eq_mul_inv]
      rw [h2, mul_div_cancel_left₀ _ hx]
    rw [hGb]
    simp only [Complex.div_ofReal_im, Complex.sub_im]
    rw [sub_div, h1, sub_add_cancel]
  have hae : (fun x : ℝ ↦ (Gb x).im + (1 + x ^ 2)⁻¹) =ᵐ[volume]
      fun x ↦ (bdry q g x * reg η x).im / x := by
    filter_upwards [ae_ne_zero hg] with x hx
    exact (him x hx.1).symm
  have hGim : Integrable fun x ↦ (Gb x).im := hGbi.im
  refine ⟨(hGim.add integrable_inv_one_add_sq).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_add hGim integrable_inv_one_add_sq,
    integral_univ_inv_one_add_sq]
  have h : ∫ x : ℝ, (Gb x).im = (∫ x : ℝ, Gb x).im := integral_im hGbi
  rw [h, hGb0, Complex.zero_im, zero_add]

/-! ### Step 5: the limit `η → 0` -/

/-- The derivative of `F h_η` is bounded on a closed disc of radius at most `1`, uniformly in
`η ≤ 1`. -/
private theorem exists_norm_deriv_mul_reg_le {F : ℂ → ℂ} {V : Set ℂ} {δ : ℝ} (hV : IsOpen V)
    (hF : DifferentiableOn ℂ F V) (hδV : Metric.closedBall (0 : ℂ) δ ⊆ V) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ z ∈ Metric.closedBall (0 : ℂ) δ,
      DifferentiableAt ℂ (fun z ↦ F z * reg η z) z ∧
        ‖deriv (fun z ↦ F z * reg η z) z‖ ≤ C := by
  have hE := differentiable_expSlope
  have hE' : Continuous (deriv expSlope) := hE.contDiff.continuous_deriv le_top
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : ℂ) δ).exists_bound_of_continuousOn
    (hF.continuousOn.mono hδV)
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : ℂ) δ).exists_bound_of_continuousOn
    ((hF.deriv hV).continuousOn.mono hδV)
  obtain ⟨E₀, hE₀⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    hE.continuous.continuousOn
  obtain ⟨E₁, hE₁⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    hE'.continuousOn
  refine ⟨B₁ * E₀ ^ 2 + B₀ * (4 * E₀ * E₁), fun η hη hη1 z hz ↦ ?_⟩
  have hFz := (hF z (hδV hz)).differentiableAt (hV.mem_nhds (hδV hz))
  set w : ℂ := 2 * η * z * Complex.I with hw
  have hwb : w ∈ Metric.closedBall (0 : ℂ) 2 := by
    have hz1 : ‖z‖ ≤ 1 := (mem_closedBall_zero_iff.1 hz).trans hδ1
    have h1 : ‖w‖ = 2 * (η * ‖z‖) := by simp [hw, abs_of_pos hη, mul_assoc]
    have h2 : η * ‖z‖ ≤ 1 :=
      (mul_le_mul hη1 hz1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [mem_closedBall_zero_iff, h1]
    linarith
  have hr : HasDerivAt (reg η)
      (2 * expSlope w * (deriv expSlope w * (2 * η * Complex.I))) z := by
    have h1 : HasDerivAt (fun z : ℂ ↦ 2 * η * z * Complex.I) (2 * η * Complex.I) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * (η : ℂ))).mul_const Complex.I
    have h2 := ((hE w).hasDerivAt.comp z h1).pow 2
    simp only [Function.comp_apply, ← hw, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h2
    exact h2
  have hm := hFz.hasDerivAt.mul hr
  refine ⟨hm.differentiableAt, ?_⟩
  change ‖deriv (F * reg η) z‖ ≤ _
  rw [hm.deriv]
  have hE₀0 : 0 ≤ E₀ := (norm_nonneg _).trans (hE₀ w hwb)
  have hB₀0 : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ z hz)
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ z hz)
  have h1 : ‖reg η z‖ ≤ E₀ ^ 2 := by
    rw [reg, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hE₀ w hwb) 2
  have h2 : ‖2 * expSlope w * (deriv expSlope w * (2 * η * Complex.I))‖ ≤ 4 * E₀ * E₁ := by
    have h3 : ‖2 * expSlope w * (deriv expSlope w * (2 * η * Complex.I))‖ =
        4 * ‖expSlope w‖ * ‖deriv expSlope w‖ * η := by
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hη.le,
        Complex.norm_ofNat]
      ring
    rw [h3]
    refine (mul_le_of_le_one_right (by positivity) hη1).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hE₀ w hwb) (by norm_num)) (hE₁ w hwb)
      (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul (hB₁ z hz) h1 (norm_nonneg _) hB₁0)
    (mul_le_mul (hB₀ z hz) h2 (norm_nonneg _) hB₀0)

/-- Domination near `0`: `F h_η` is real at `0` and has a bounded derivative, so
`Im(F_b h_η)(x) / x` is bounded uniformly in `η ≤ 1`. -/
private theorem exists_abs_im_bdry_mul_reg_div_le (hg : Normalized p M g)
    (hL : DifferentiableOn ℂ L (segDom g)) (heq : EqOn (fun z ↦ Complex.exp (L z)) g (segDom g))
    (hL0 : L 0 = 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδU : Metric.closedBall (0 : ℂ) δ ⊆ segDom g) :
    ∃ C : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ x : ℝ, |x| < δ → g x ≠ 0 →
      |(bdry q g x * reg η x).im / x| ≤ C := by
  have hopen : IsOpen (segDom g) := isOpen_segDom hg.diff.continuous
  have hF : DifferentiableOn ℂ (powFun q L) (segDom g) := by
    unfold powFun
    fun_prop
  have hF0 : powFun q L 0 = 1 := by simp [powFun, hL0]
  obtain ⟨C, hC⟩ := exists_norm_deriv_mul_reg_le hopen hF hδU hδ1
  refine ⟨C, fun η hη hη1 x hx hgx ↦ ?_⟩
  have hxb : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) δ := by simpa using hx.le
  have h0b : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) δ := Metric.mem_closedBall_self hδ0.le
  have hbF : bdry q g x = powFun q L x := by
    refine tendsto_nhds_unique (tendsto_powFun hg hL heq hL0 hgx) ?_
    exact ((hF.continuousOn.continuousAt (hopen.mem_nhds (hδU hxb))).tendsto).comp
      (tendsto_add_mul_I x)
  have hmv := (convex_closedBall (0 : ℂ) δ).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (hC η hη hη1 z hz).1) (fun z hz ↦ (hC η hη hη1 z hz).2) h0b hxb
  rw [hF0, reg_zero, one_mul, sub_zero, ← hbF, Complex.norm_real, Real.norm_eq_abs] at hmv
  have h1 := (Complex.abs_im_le_norm _).trans hmv
  rw [Complex.sub_im, Complex.one_im, sub_zero] at h1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC η hη hη1 0 h0b).2
  rw [abs_div]
  exact div_le_of_le_mul₀ (abs_nonneg _) hC0 h1

/-- `h_η → 1` as `η → 0+`. -/
private theorem tendsto_reg (z : ℂ) : Tendsto (fun η : ℝ ↦ reg η z) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous fun η : ℝ ↦ reg η z := by
    have := differentiable_expSlope.continuous
    unfold reg
    fun_prop
  have h0 : reg 0 z = 1 := by simp [reg, expSlope_zero]
  simpa only [h0] using h.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)

/-- Step 5 of the blueprint: `∫ Im F_b(x) / x dx = π`. -/
private theorem integral_im_bdry_div (hg : Normalized p M g)
    (hL : DifferentiableOn ℂ L (segDom g)) (heq : EqOn (fun z ↦ Complex.exp (L z)) g (segDom g))
    (hL0 : L 0 = 0) (hp : 0 < p) (hq : 0 < q) :
    ∫ x : ℝ, (bdry q g x).im / x = Real.pi := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (isOpen_segDom hg.diff.continuous) 0
    (zero_mem_segDom hg.one)
  set δ := min (r / 2) 1
  have hδ0 : 0 < δ := lt_min (by positivity) one_pos
  have hδU : Metric.closedBall (0 : ℂ) δ ⊆ segDom g :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))).trans hrU
  obtain ⟨C, hC⟩ := exists_abs_im_bdry_mul_reg_div_le (q := q) hg hL heq hL0 hδ0
    (min_le_right _ _) hδU
  -- dominated convergence
  have hmem : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η ≤ 1 :=
    (eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds one_pos))
  have h1 := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (l := 𝓝[>] (0 : ℝ)) (F := fun (η : ℝ) (x : ℝ) ↦ (bdry q g x * reg η x).im / x)
    (f := fun x ↦ (bdry q g x).im / x)
    ((Ioo (-δ) δ).piecewise (fun _ ↦ C) fun x : ℝ ↦ ‖g x‖ ^ q / |x|)
    (hmem.mono fun η hη ↦
      (integral_im_bdry_mul_reg hg hL heq hL0 hq hη.1).1.aestronglyMeasurable)
    (hmem.mono fun η hη ↦ by
      filter_upwards [ae_ne_zero hg] with x hx
      rw [Real.norm_eq_abs]
      by_cases hxδ : x ∈ Ioo (-δ) δ
      · rw [piecewise_eq_of_mem _ _ _ hxδ]
        exact hC η hη.1 hη.2 x (abs_lt.2 hxδ) hx.2
      · rw [piecewise_eq_of_notMem _ _ _ hxδ, abs_div]
        refine div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans ?_) (abs_nonneg _)
        rw [norm_mul, norm_bdry]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _)
          (norm_reg_le hη.1 (by simp)).1)
    (integrable_piecewise_dom hg hp hq hδ0 C)
    (Eventually.of_forall fun x ↦ by
      have h2 := (Complex.continuous_im.tendsto _).comp ((tendsto_reg x).const_mul (bdry q g x))
      rw [mul_one] at h2
      exact h2.div_const x)
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (hmem.mono fun η hη ↦ ?_))
  exact (integral_im_bdry_mul_reg hg hL heq hL0 hq hη.1).2.symm

/-! ### Theorem 2.4 for the reduced functions -/

/-- The kernel of Theorem 2.4 is integrable, for a normalized function. -/
private theorem integrable_kernel (hg : Normalized p M g) (hp : 0 < p) (hq : 0 < q) :
    Integrable fun x : ℝ ↦ ‖g x‖ ^ q *
      (Real.sin (Real.pi * q * (|x| - zerosBetween g x)) / (Real.pi * |x|)) := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (isOpen_segDom hg.diff.continuous) 0
    (zero_mem_segDom hg.one)
  set δ := r / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hpi := Real.pi_pos
  refine (integrable_piecewise_dom hg hp hq hδ0 (M ^ q * q)).mono' ?_
    (Eventually.of_forall fun x ↦ ?_)
  · have h1 : Measurable fun x : ℝ ↦ ‖g x‖ :=
      (hg.diff.continuous.comp Complex.continuous_ofReal).norm.measurable
    have h2 := measurable_zerosBetween hg
    exact ((h1.pow_const q).mul ((Real.measurable_sin.comp
      ((measurable_id.abs.sub h2).const_mul _)).div
      (measurable_id.abs.const_mul _))).aestronglyMeasurable
  have hgq : 0 ≤ ‖g x‖ ^ q := Real.rpow_nonneg (norm_nonneg _) _
  rw [norm_mul, Real.norm_of_nonneg hgq, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (by positivity : 0 ≤ Real.pi * |x|)]
  by_cases hxδ : x ∈ Ioo (-δ) δ
  · rw [piecewise_eq_of_mem _ _ _ hxδ]
    have hxd : |x| < δ := abs_lt.2 hxδ
    have hn : zerosBetween g x = 0 := by
      rw [zerosBetween_eq_sum hg]
      refine Finset.sum_eq_zero fun t ht ↦ False.elim ?_
      rw [Set.Finite.mem_toFinset] at ht
      have htx : |t| ≤ |x| := by
        rcases mem_uIoc.1 ht.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_pos h1, abs_of_pos (h1.trans_le h2)]
          exact h2
        · rw [abs_of_nonpos h2, abs_of_neg (h1.trans_le h2)]
          linarith
      have htU : (t : ℂ) ∈ segDom g := by
        refine hrU (mem_ball_zero_iff.2 ?_)
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith
      exact ne_zero_of_mem_segDom htU ht.2
    refine mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hg.norm_ofReal_le x) hq.le) ?_
      (by positivity) (Real.rpow_nonneg (zero_le_one.trans hg.one_le) _)
    rw [hn, Nat.cast_zero, sub_zero]
    refine div_le_of_le_mul₀ (by positivity) hq.le ?_
    refine Real.abs_sin_le_abs.trans_eq ?_
    rw [abs_of_nonneg (by positivity)]
    ring
  · rw [piecewise_eq_of_notMem _ _ _ hxδ, div_eq_mul_one_div (‖g x‖ ^ q)]
    refine mul_le_mul_of_nonneg_left ?_ hgq
    have hx0 : 0 < |x| := hδ0.trans_le (not_lt.1 fun h ↦ hxδ (abs_lt.1 h))
    refine div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hx0 ?_
    exact le_mul_of_one_le_left hx0.le (by linarith [Real.two_le_pi])

/-- Theorem 2.4 for a normalized function. -/
private theorem integral_kernel (hg : Normalized p M g) (hp : 0 < p) (hq : 0 < q) :
    ∫ x : ℝ, ‖g x‖ ^ q *
      (Real.sin (Real.pi * q * (|x| - zerosBetween g x)) / (Real.pi * |x|)) = 1 := by
  obtain ⟨L, hL, heq, hL0⟩ := exists_log_segDom hg.diff hg.one
  have h : (fun x : ℝ ↦ ‖g x‖ ^ q *
      (Real.sin (Real.pi * q * (|x| - zerosBetween g x)) / (Real.pi * |x|))) =
      fun x ↦ (bdry q g x).im / x / Real.pi := by
    funext x
    rw [im_bdry_div, mul_div_assoc, div_div, mul_comm |x|]
  rw [h, integral_div, integral_im_bdry_div hg hL heq hL0 hp hq, div_self Real.pi_ne_zero]

/-- The kernel of Theorem 2.4 is integrable. -/
theorem integrable_norm_rpow_mul_sin_div (hp : 0 < p) (hq : 0 < q) (hf : f ∈ PW p) (h0 : f 0 ≠ 0)
    (hz : ∀ z, f z = 0 → z.im = 0) :
    Integrable fun x : ℝ ↦ ‖f x‖ ^ q *
      (Real.sin (Real.pi * q * (|x| - zerosBetween f x)) / (Real.pi * |x|)) := by
  obtain ⟨M, g, hg, hnorm, hn⟩ := exists_normalized hp hf h0 hz
  refine ((integrable_kernel hg hp hq).const_mul (‖f 0‖ ^ q)).congr
    (Eventually.of_forall fun x ↦ ?_)
  simp only [hnorm x, hn x]
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  ring

/-- **Theorem 2.4.** For `f ∈ PW^p` with real zeros and `f(0) ≠ 0`, and every `0 < q < ∞`,
`|f(0)|^q = ∫ |f(x)|^q sin(πq(|x| - n(x))) / (π|x|) dx`, where `n(x)` is the number of zeros between
`0` and `x`. On `(t_n, t_{n+1})` and on `(t_{-n-1}, t_{-n})` one has `n(x) = n`: this is the sum of
integrals of the paper. -/
theorem norm_rpow_eq_integral_zerosBetween (hp : 0 < p) (hq : 0 < q) (hf : f ∈ PW p)
    (h0 : f 0 ≠ 0) (hz : ∀ z, f z = 0 → z.im = 0) :
    ‖f 0‖ ^ q = ∫ x : ℝ, ‖f x‖ ^ q *
      (Real.sin (Real.pi * q * (|x| - zerosBetween f x)) / (Real.pi * |x|)) := by
  obtain ⟨M, g, hg, hnorm, hn⟩ := exists_normalized hp hf h0 hz
  have h : (fun x : ℝ ↦ ‖f x‖ ^ q *
      (Real.sin (Real.pi * q * (|x| - zerosBetween f x)) / (Real.pi * |x|))) =
      fun x : ℝ ↦ ‖f 0‖ ^ q * (‖g x‖ ^ q *
        (Real.sin (Real.pi * q * (|x| - zerosBetween g x)) / (Real.pi * |x|))) := by
    funext x
    rw [hnorm x, hn x, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_assoc]
  rw [h, integral_const_mul, integral_kernel hg hp hq, mul_one]

end PointEval
