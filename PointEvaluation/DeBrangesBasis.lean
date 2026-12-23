/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Quotient
public import AnalysisToolkit.PaleyWiener.Zeros

/-!
# The measure `|φ|^{p-2} dx` and the orthogonal system of Section 8.2

The definitions of the de Branges space of an extremal function, the basic facts on the measure
`m_p`, and the functions `e_s`: orthogonality and the estimate (8.10).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-- The measure `dm_p = |φ(x)|^{p-2} dx`. -/
noncomputable def dBMeasure (p : ℝ) (φ : ℂ → ℂ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (‖φ x‖ ^ (p - 2))

/-- The space `B_p`: the entire functions of exponential type at most `π` that are limits in
`L²(m_p)` of functions of `PW^p ∩ L²(m_p)`. By `dBSpace_complete` it is the closure of
`PW^p ∩ L²(m_p)` in `L²(m_p)`. -/
def dBSpace (p : ℝ) (φ : ℂ → ℂ) : Set (ℂ → ℂ) :=
  {F | Differentiable ℂ F ∧ AnalysisToolkit.IsExpTypeLE Real.pi F ∧
    MemLp (fun x : ℝ ↦ F x) 2 (dBMeasure p φ) ∧
    ∀ ε : ℝ, 0 < ε → ∃ f ∈ PW p, MemLp (fun x : ℝ ↦ f x) 2 (dBMeasure p φ) ∧
      ∫ x : ℝ, ‖F x - f x‖ ^ 2 ∂dBMeasure p φ < ε}

/-- The functions `e_0 = φ` and `e_s(z) = z φ(z) / (z - s)` for the zeros `s` of `φ`. -/
noncomputable def dBBasis (φ : ℂ → ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  if s = 0 then φ z else z * dslope φ s z

/-! ### The measure `m_p` -/

/-- A function of `PW^p` is bounded on the real line. -/
lemma exists_norm_ofReal_le_of_mem_PW (hp : 0 < p) {f : ℂ → ℂ} (hf : f ∈ PW p) :
    ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M := by
  refine ⟨(pointConst p * normPow p f) ^ p⁻¹, fun x ↦ ?_⟩
  have h1 := norm_rpow_ofReal_le_pointConst_mul hp hf x
  have h2 := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.2 hp.le)
  rwa [Real.rpow_rpow_inv (norm_nonneg _) hp.ne'] at h2

/-- An extremal function has almost no zeros on `ℝ`. -/
lemma IsExtremal.ae_ne_zero (hφ : IsExtremal p φ) : ∀ᵐ x : ℝ, φ x ≠ 0 := by
  filter_upwards [(countable_realZeros hφ.1.1 (by simp [hφ.2.1])).ae_notMem volume]
    with x hx using hx

/-- The powers of `|φ|` are measurable on `ℝ`. -/
private lemma IsExtremal.measurable_weight (hφ : IsExtremal p φ) (a : ℝ) :
    Measurable fun x : ℝ ↦ ‖φ x‖ ^ a :=
  hφ.1.1.continuous_comp_ofReal.norm.measurable.pow_const _

/-- Lebesgue measure and `m_p` have the same null sets. -/
private lemma IsExtremal.volume_absolutelyContinuous (hφ : IsExtremal p φ) :
    volume ≪ dBMeasure p φ := by
  refine withDensity_absolutelyContinuous' (hφ.measurable_weight _).ennreal_ofReal.aemeasurable ?_
  filter_upwards [hφ.ae_ne_zero] with x hx
  exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _)).ne'

/-- `m_p` has a density with respect to Lebesgue measure. -/
private lemma dBMeasure_absolutelyContinuous : dBMeasure p φ ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- Integrals with respect to `m_p`. -/
lemma IsExtremal.integral_dBMeasure (hφ : IsExtremal p φ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ x, g x ∂dBMeasure p φ = ∫ x : ℝ, ‖φ x‖ ^ (p - 2) • g x := by
  rw [dBMeasure, integral_withDensity_eq_integral_toReal_smul
    (hφ.measurable_weight _).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

/-- Integrability with respect to `m_p`. -/
private lemma IsExtremal.integrable_dBMeasure_iff (hφ : IsExtremal p φ) {g : ℝ → ℝ} :
    Integrable g (dBMeasure p φ) ↔ Integrable fun x : ℝ ↦ ‖φ x‖ ^ (p - 2) * g x := by
  rw [dBMeasure, integrable_withDensity_iff_integrable_smul'
    (hφ.measurable_weight _).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _), smul_eq_mul]

/-- Membership in `L²(m_p)`. -/
lemma IsExtremal.memLp_dBMeasure_iff (hφ : IsExtremal p φ) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f) :
    MemLp f 2 (dBMeasure p φ) ↔ Integrable fun x : ℝ ↦ ‖φ x‖ ^ (p - 2) * ‖f x‖ ^ 2 := by
  rw [memLp_two_iff_integrable_sq_norm (hf.mono_ac dBMeasure_absolutelyContinuous),
    hφ.integrable_dBMeasure_iff]

/-- `|φ|^{p-2} |φ|² = |φ|^p`, also at the zeros. -/
lemma norm_rpow_sub_two_mul_sq (hp : 0 < p) (z : ℂ) : ‖z‖ ^ (p - 2) * ‖z‖ ^ 2 = ‖z‖ ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_add' (norm_nonneg _) (by rw [sub_add_cancel]; exact hp.ne'),
    sub_add_cancel]

/-! ### Norms and inner products in `L²` -/

/-- The square of the norm in `L²` is the integral of the square. -/
lemma _root_.MeasureTheory.MemLp.norm_toLp_sq {μ : Measure ℝ} {f : ℝ → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, ← norm_sq_eq_re_inner]

/-- The inner product in `L²` as an integral. -/
lemma _root_.MeasureTheory.MemLp.inner_toLp_toLp {μ : Measure ℝ} {f g : ℝ → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (hg.toLp g) (hf.toLp f) = ∫ x, f x * starRingEnd ℂ (g x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply]

/-- The square of a distance in `L²`. -/
lemma _root_.MeasureTheory.MemLp.norm_toLp_sub_sq {μ : Measure ℝ} {f g : ℝ → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by
  rw [← MemLp.toLp_sub, MemLp.norm_toLp_sq]
  rfl

/-- The triangle inequality for squares in `L²`. -/
lemma _root_.MeasureTheory.MemLp.integral_normSq_add_le {μ : Measure ℝ} {u v : ℝ → ℂ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (c : ℂ) :
    ∫ x, ‖u x + c * v x‖ ^ 2 ∂μ ≤
      2 * (∫ x, ‖u x‖ ^ 2 ∂μ) + 2 * ‖c‖ ^ 2 * ∫ x, ‖v x‖ ^ 2 ∂μ := by
  have h1 := (hu.integrable_norm_pow two_ne_zero).const_mul 2
  have h2 := (hv.integrable_norm_pow two_ne_zero).const_mul (2 * ‖c‖ ^ 2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
  refine integral_mono ((hu.add (hv.const_mul c)).integrable_norm_pow two_ne_zero) (h1.add h2)
    fun x ↦ ?_
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u x) (c * v x)) 2
  rw [norm_mul] at h3
  refine h3.trans ((add_sq_le).trans_eq ?_)
  ring

/-- Two entire functions that agree `m_p`-almost everywhere on `ℝ` agree. -/
lemma IsExtremal.eq_of_ae_eq_dBMeasure (hφ : IsExtremal p φ) {F G : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ᵐ x : ℝ ∂dBMeasure p φ, F x = G x) : F = G := by
  have h1 : (fun x : ℝ ↦ F x) =ᵐ[volume] fun x : ℝ ↦ G x :=
    hφ.volume_absolutelyContinuous.ae_le h
  have h2 := (hF.continuous_comp_ofReal.ae_eq_iff_eq volume hG.continuous_comp_ofReal).1 h1
  refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
    (Complex.analyticOnNhd_univ_iff_differentiable.2 hF)
    (Complex.analyticOnNhd_univ_iff_differentiable.2 hG) ?_
  have h3 : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
        nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun x hx ↦ Complex.ofReal_ne_zero.2 hx
  exact h3.frequently (Frequently.of_forall fun x ↦ congrFun h2 x)

/-! ### The functions `e_s` -/

/-- The origin is not a zero of an extremal function. -/
lemma ne_zero_of_apply_eq_zero (hφ : IsExtremal p φ) {s : ℝ} (hs : φ s = 0) : s ≠ 0 := by
  rintro rfl
  rw [Complex.ofReal_zero, hφ.2.1] at hs
  exact one_ne_zero hs

/-- `e_s(x) = x φ(x) / (x - s)`, also for `s = 0`. -/
lemma dBBasis_ofReal {s x : ℝ} (hs : s = 0 ∨ φ s = 0)
    (hx : x ≠ s) : dBBasis φ s x = x * φ x / (x - s) := by
  have hxs : (x : ℂ) - s ≠ 0 := sub_ne_zero.2 (Complex.ofReal_injective.ne hx)
  unfold dBBasis
  split_ifs with h
  · subst h
    rw [Complex.ofReal_zero, sub_zero] at hxs ⊢
    field_simp
  · have h1 := sub_smul_dslope φ (s : ℂ) x
    rw [hs.resolve_left h, sub_zero, smul_eq_mul] at h1
    rw [eq_div_iff hxs, ← h1]
    ring

/-- The functions `e_s` are in `PW^p`. -/
lemma dBBasis_mem_PW (hφ : IsExtremal p φ) {s : ℝ} (hs : s = 0 ∨ φ s = 0) :
    dBBasis φ s ∈ PW p := by
  rcases eq_or_ne s 0 with h | h
  · have e : dBBasis φ s = φ := funext fun z ↦ by simp [dBBasis, h]
    rw [e]
    exact hφ.1
  have h0 := hs.resolve_left h
  have e : dBBasis φ s = φ + (s : ℂ) • dslope φ s := funext fun z ↦ by
    have h1 := sub_smul_dslope φ (s : ℂ) z
    rw [h0, sub_zero, smul_eq_mul] at h1
    simp only [dBBasis, ite_eq_right h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h1]
    ring
  rw [e]
  exact Submodule.add_mem _ hφ.1
    (Submodule.smul_mem _ _ (AnalysisToolkit.dslope_mem_paleyWienerLp hφ.1 h0))

/-- `e_s(s) ≠ 0`. -/
lemma dBBasis_apply_self (hp : 1 ≤ p) (hφ : IsExtremal p φ) {s : ℝ}
    (hs : s = 0 ∨ φ s = 0) : dBBasis φ s s ≠ 0 := by
  unfold dBBasis
  split_ifs with h
  · simp [h, hφ.2.1]
  · rw [dslope_same]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 h)
      (hφ.deriv_ne_zero (by linarith) (hs.resolve_left h))

/-- `e_s` vanishes at the other points of `Z(φ) ∪ {0}`. -/
lemma dBBasis_apply_of_ne {s r : ℝ} (hs : s = 0 ∨ φ s = 0)
    (hr : r = 0 ∨ φ r = 0) (hsr : r ≠ s) : dBBasis φ s r = 0 := by
  rw [dBBasis_ofReal hs hsr]
  rcases hr with h | h
  · rw [h, Complex.ofReal_zero, zero_mul, zero_div]
  · rw [h, mul_zero, zero_div]

/-- The bound `|e_s(z)| ≤ e^π (1 + |z|)² e^{π|Im z|} / |s|`, with `1` for `1 / |s|` if `s = 0`. -/
lemma norm_dBBasis_le (hp : 1 ≤ p) (hφ : IsExtremal p φ) {s : ℝ}
    (hs : s = 0 ∨ φ s = 0) (z : ℂ) :
    ‖dBBasis φ s z‖ ≤ Real.exp Real.pi * (1 + ‖z‖) ^ 2 * Real.exp (Real.pi * |z.im|) *
      (if s = 0 then 1 else |s|⁻¹) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hgrow := hφ.norm_le_exp_abs_im hp0
  have h1z : (1 : ℝ) ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h1pi : (1 : ℝ) ≤ Real.exp Real.pi := Real.one_le_exp Real.pi_pos.le
  split_ifs with h
  · have e : dBBasis φ s z = φ z := by simp [dBBasis, h]
    rw [e, mul_one]
    refine (hgrow z).trans (le_mul_of_one_le_left (Real.exp_pos _).le ?_)
    exact one_le_mul_of_one_le_of_one_le h1pi (one_le_pow₀ h1z)
  have h0 := hs.resolve_left h
  have hs0 : 0 < |s| := abs_pos.2 h
  have hsn : ‖(s : ℂ)‖ = |s| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [← div_eq_mul_inv, le_div_iff₀ hs0]
  have e : dBBasis φ s z = z * dslope φ s z := by simp [dBBasis, h]
  rw [e, norm_mul]
  rcases le_or_gt 1 ‖z - s‖ with hz | hz
  · have h1 := sub_smul_dslope φ (s : ℂ) z
    rw [h0, sub_zero, smul_eq_mul] at h1
    have h2 : ‖dslope φ s z‖ * ‖z - s‖ = ‖φ z‖ := by rw [mul_comm, ← norm_mul, h1]
    have h3 : |s| ≤ ‖z - s‖ * (1 + ‖z‖) := by
      have h4 : |s| ≤ ‖z - s‖ + ‖z‖ := by
        have h5 := norm_sub_le z (z - s)
        rw [sub_sub_cancel, hsn] at h5
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hz (norm_nonneg z)]
    have h6 : ‖dslope φ s z‖ * |s| ≤ (1 + ‖z‖) * Real.exp (Real.pi * |z.im|) := by
      refine (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans ?_
      rw [← mul_assoc, h2, mul_comm]
      exact mul_le_mul_of_nonneg_left (hgrow z) (by positivity)
    calc ‖z‖ * ‖dslope φ s z‖ * |s| = ‖z‖ * (‖dslope φ s z‖ * |s|) := mul_assoc _ _ _
      _ ≤ (1 + ‖z‖) * ((1 + ‖z‖) * Real.exp (Real.pi * |z.im|)) :=
          mul_le_mul (le_add_of_nonneg_left zero_le_one) h6 (by positivity) (by positivity)
      _ = 1 * (1 + ‖z‖) ^ 2 * Real.exp (Real.pi * |z.im|) := by ring
      _ ≤ _ := by gcongr
  · have hd := Duality.differentiable_dslope hφ.1.1 s
    have h1 : ‖dslope φ s z‖ ≤ Real.exp Real.pi := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := (s : ℂ))
        (r := 1)) hd.diffContOnCl (fun w hw ↦ ?_) (subset_closure ?_)
      swap
      · rwa [Metric.mem_ball, dist_eq_norm]
      rw [frontier_ball _ one_ne_zero, mem_sphere_iff_norm] at hw
      have h2 := sub_smul_dslope φ (s : ℂ) w
      rw [h0, sub_zero, smul_eq_mul] at h2
      have h3 : ‖dslope φ s w‖ = ‖φ w‖ := by rw [← h2, norm_mul, hw, one_mul]
      rw [h3]
      refine (hgrow w).trans (Real.exp_le_exp.2 (mul_le_of_le_one_right Real.pi_pos.le ?_))
      have h4 := Complex.abs_im_le_norm (w - s)
      rwa [Complex.sub_im, Complex.ofReal_im, sub_zero, hw] at h4
    have h5 : |s| ≤ 1 + ‖z‖ := by
      have h6 := norm_sub_le z (z - s)
      rw [sub_sub_cancel, hsn] at h6
      linarith
    calc ‖z‖ * ‖dslope φ s z‖ * |s| ≤ (1 + ‖z‖) * Real.exp Real.pi * (1 + ‖z‖) :=
          mul_le_mul (mul_le_mul (le_add_of_nonneg_left zero_le_one) h1 (norm_nonneg _)
            (by positivity)) h5 (abs_nonneg _) (by positivity)
      _ = Real.exp Real.pi * (1 + ‖z‖) ^ 2 * 1 := by ring
      _ ≤ _ := by
          gcongr
          exact Real.one_le_exp (by positivity)

/-- The weight of `|e_s|²` with respect to `dx`. -/
lemma weight_mul_normSq_dBBasis (hp : 0 < p) {s x : ℝ}
    (hs : s = 0 ∨ φ s = 0) (hx : x ≠ s) :
    ‖φ x‖ ^ (p - 2) * ‖dBBasis φ s x‖ ^ 2 = ‖φ x‖ ^ p * x ^ 2 / (x - s) ^ 2 := by
  rw [dBBasis_ofReal hs hx, ← norm_rpow_sub_two_mul_sq hp (φ x), norm_div, norm_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, div_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- The functions `e_s` are in `L²(m_p)`. -/
lemma memLp_dBBasis (hp : 1 < p) (hφ : IsExtremal p φ) {s : ℝ} (hs : s = 0 ∨ φ s = 0) :
    MemLp (fun x : ℝ ↦ dBBasis φ s x) 2 (dBMeasure p φ) := by
  have hp0 : 0 < p := one_pos.trans hp
  have hd : Differentiable ℂ (dBBasis φ s) := (dBBasis_mem_PW hφ hs).1
  rw [hφ.memLp_dBMeasure_iff hd.continuous_comp_ofReal.aestronglyMeasurable]
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ ‖φ x‖ ^ (p - 2) * ‖dBBasis φ s x‖ ^ 2) volume :=
    ((hφ.measurable_weight _).mul
      (hd.continuous_comp_ofReal.norm.pow 2).measurable).aestronglyMeasurable
  have hφp := integrable_norm_rpow_of_mem_PW hp0 hφ.1
  have hne : ∀ᵐ x : ℝ, x ≠ s := volume.ae_ne s
  rcases eq_or_ne s 0 with h | h
  · refine hφp.congr (.of_forall fun x ↦ ?_)
    have e : dBBasis φ s x = φ x := by simp [dBBasis, h]
    change ‖φ x‖ ^ p = ‖φ x‖ ^ (p - 2) * ‖dBBasis φ s x‖ ^ 2
    rw [e, norm_rpow_sub_two_mul_sq hp0]
  have h0 := hs.resolve_left h
  have hds := Duality.differentiable_dslope hφ.1.1 s
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := s - 1) (b := s + 1)).exists_bound_of_continuousOn
    hds.continuous_comp_ofReal.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s ⟨by linarith, by linarith⟩)
  set C : ℝ := (|s| + 1) ^ 2 * M ^ p with hC
  have hsing : Integrable ((Ioo (s - 1) (s + 1)).indicator fun x : ℝ ↦ C * |x - s| ^ (p - 2)) := by
    have h1 : IntegrableOn (fun x : ℝ ↦ |x| ^ (p - 2)) (Ioo (-1) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1
        (Duality.intervalIntegrable_abs_rpow (by linarith) _ _)
    have h6 := (((integrable_indicator_iff measurableSet_Ioo).2 h1).comp_sub_right s).const_mul C
    refine h6.congr (.of_forall fun x ↦ ?_)
    have e : x - s ∈ Ioo (-1 : ℝ) 1 ↔ x ∈ Ioo (s - 1) (s + 1) := by
      simp only [mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    by_cases hx : x ∈ Ioo (s - 1) (s + 1)
    · change C * (Ioo (-1 : ℝ) 1).indicator (fun x ↦ |x| ^ (p - 2)) (x - s) = _
      rw [indicator_of_mem (e.2 hx), indicator_of_mem hx]
    · change C * (Ioo (-1 : ℝ) 1).indicator (fun x ↦ |x| ^ (p - 2)) (x - s) = _
      rw [indicator_of_notMem (mt e.1 hx), indicator_of_notMem hx, mul_zero]
  refine (hsing.add (hφp.const_mul ((1 + |s|) ^ 2))).mono' hmeas ?_
  filter_upwards [hne] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)),
    Pi.add_apply, weight_mul_normSq_dBBasis hp0 hs hx]
  have hxs : 0 < |x - s| := abs_pos.2 (sub_ne_zero.2 hx)
  have hφp0 : 0 ≤ ‖φ x‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  by_cases hmem : x ∈ Ioo (s - 1) (s + 1)
  · rw [indicator_of_mem hmem]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have h1 : |x - s| < 1 := abs_lt.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have h2 : ‖φ x‖ ≤ |x - s| * M := by
      have h3 := sub_smul_dslope φ (s : ℂ) x
      rw [h0, sub_zero, smul_eq_mul] at h3
      rw [← h3, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM x (Ioo_subset_Icc_self hmem)) (abs_nonneg _)
    have h4 : ‖φ x‖ ^ p ≤ |x - s| ^ p * M ^ p := by
      rw [← Real.mul_rpow (abs_nonneg _) hM0]
      exact Real.rpow_le_rpow (norm_nonneg _) h2 hp0.le
    have h5 : x ^ 2 ≤ (|s| + 1) ^ 2 := by
      refine sq_le_sq.2 ?_
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |s| + 1)]
      have h6 := abs_add_le (x - s) s
      rw [sub_add_cancel] at h6
      linarith
    have h7 : |x - s| ^ p = |x - s| ^ (p - 2) * (x - s) ^ 2 := by
      rw [← sq_abs (x - s), ← Real.rpow_two, ← Real.rpow_add hxs, sub_add_cancel]
    rw [div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.2 hx))]
    refine (mul_le_mul h4 h5 (sq_nonneg _) (by positivity)).trans_eq ?_
    rw [h7, hC]
    ring
  · rw [indicator_of_notMem hmem, zero_add]
    have h1 : 1 ≤ |x - s| := by
      by_contra! h
      have h2 := abs_lt.1 h
      exact hmem ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have h2 : |x| ≤ (1 + |s|) * |x - s| := by
      have h3 := abs_add_le (x - s) s
      rw [sub_add_cancel] at h3
      nlinarith [abs_nonneg s]
    have h4 : x ^ 2 ≤ (1 + |s|) ^ 2 * (x - s) ^ 2 := by
      rw [← sq_abs x, ← sq_abs (x - s), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.2 hx))]
    refine (mul_le_mul_of_nonneg_left h4 hφp0).trans_eq ?_
    ring

/-- `‖e_s‖²` in `L²(m_p)`. -/
noncomputable def dBNormSq (p : ℝ) (φ : ℂ → ℂ) (s : ℝ) : ℝ :=
  ∫ x : ℝ, ‖dBBasis φ s x‖ ^ 2 ∂dBMeasure p φ

/-- `e_s` is not zero in `L²(m_p)`. -/
lemma dBNormSq_pos (hp : 1 < p) (hφ : IsExtremal p φ) {s : ℝ} (hs : s = 0 ∨ φ s = 0) :
    0 < dBNormSq p φ s := by
  have hc := (dBBasis_mem_PW hφ hs).1.continuous_comp_ofReal
  refine (integral_nonneg fun _ ↦ sq_nonneg _).lt_of_ne fun h ↦ ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    ((memLp_dBBasis hp hφ hs).integrable_norm_pow two_ne_zero)).1 h.symm
  have h2 : (fun x : ℝ ↦ dBBasis φ s x) =ᵐ[volume] fun _ ↦ 0 := by
    filter_upwards [hφ.volume_absolutelyContinuous.ae_le h1] with x hx
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)
  exact dBBasis_apply_self hp.le hφ hs
    (congrFun ((hc.ae_eq_iff_eq volume continuous_const).1 h2) s)

/-- The functions `e_s` are orthogonal (Lemma 3.3). -/
lemma integral_dBBasis_mul_conj (hp : 1 < p) (hφ : IsExtremal p φ) {s r : ℝ}
    (hs : s = 0 ∨ φ s = 0) (hr : r = 0 ∨ φ r = 0) (hsr : s ≠ r) :
    ∫ x : ℝ, dBBasis φ s x * starRingEnd ℂ (dBBasis φ r x) ∂dBMeasure p φ = 0 := by
  have hp0 : 0 < p := one_pos.trans hp
  have h1 : ∫ x : ℝ, dBBasis φ s x * starRingEnd ℂ (dBBasis φ r x) ∂dBMeasure p φ =
      ((∫ x : ℝ, ‖φ x‖ ^ p * (x ^ 2 / ((x - s) * (x - r))) : ℝ) : ℂ) := by
    rw [hφ.integral_dBMeasure, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne s, volume.ae_ne r] with x hxs hxr
    have hre : ((φ x).re : ℂ) = φ x :=
      Complex.ext rfl (by simp [hφ.im_ofReal_eq_zero hp0 x])
    have hn : ‖φ x‖ ^ p = ‖φ x‖ ^ (p - 2) * (φ x).re ^ 2 := by
      rw [← norm_rpow_sub_two_mul_sq hp0 (φ x)]
      congr 1
      rw [← hre, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re]
    rw [dBBasis_ofReal hs hxs, dBBasis_ofReal hr hxr, hn, Complex.real_smul]
    simp only [map_div₀, map_mul, map_sub, Complex.conj_ofReal]
    rw [← hre]
    simp only [Complex.conj_ofReal, Complex.ofReal_re]
    simp only [div_eq_mul_inv, mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_sub, Complex.ofReal_pow]
    ring
  have key : ∀ a : ℝ, φ a = 0 → ∫ x : ℝ, ‖φ x‖ ^ p * (x ^ 2 / ((x - a) * (x - 0))) = 0 := by
    intro a ha
    refine Eq.trans (integral_congr_ae ?_) (hφ.integral_mul_div_sub_eq_zero hp0 ha).2
    filter_upwards [volume.ae_ne 0] with x hx
    rw [sub_zero, sq, mul_div_mul_right _ _ hx]
  rw [h1, Complex.ofReal_eq_zero]
  rcases eq_or_ne r 0 with h | h
  · subst h
    exact key s (hs.resolve_left hsr)
  rcases eq_or_ne s 0 with h' | h'
  · subst h'
    simp only [mul_comm (_ - (0 : ℝ))]
    exact key r (hr.resolve_left h)
  exact (hφ.integral_mul_sq_div_eq_zero hp0 (hs.resolve_left h') (hr.resolve_left h) hsr).2

/-- The index set of the basis: `0` and the zeros of `φ`. -/
abbrev DBIndex (φ : ℂ → ℂ) : Type := {s : ℝ // s = 0 ∨ φ s = 0}

/-- `Z(φ) ∪ {0}` is countable. -/
lemma IsExtremal.countable_dBIndex (hφ : IsExtremal p φ) : Countable (DBIndex φ) := by
  refine ((countable_realZeros hφ.1.1 (by simp [hφ.2.1])).insert 0).to_subtype.of_equiv _
    (Equiv.subtypeEquivRight ?_)
  exact fun _ ↦ Iff.rfl

/-- `e_s` as an element of `L²(m_p)`. -/
noncomputable def dBVec (hp : 1 < p) (hφ : IsExtremal p φ) (s : DBIndex φ) :
    Lp ℂ 2 (dBMeasure p φ) :=
  (memLp_dBBasis hp hφ s.property).toLp _

/-- A finite linear combination of the `e_s` in `L²(m_p)` is represented by the combination of the
functions. -/
lemma coeFn_sum_smul_dBVec (hp : 1 < p) (hφ : IsExtremal p φ) (a : DBIndex φ → ℂ)
    (T : Finset (DBIndex φ)) : ∀ᵐ x : ℝ ∂dBMeasure p φ,
      (∑ s ∈ T, a s • dBVec hp hφ s : Lp ℂ 2 (dBMeasure p φ)) x =
        ∑ s ∈ T, a s * dBBasis φ s x := by
  have h : ∀ᵐ x : ℝ ∂dBMeasure p φ, ∀ s ∈ T,
      (a s • dBVec hp hφ s : Lp ℂ 2 (dBMeasure p φ)) x = a s * dBBasis φ s x := by
    refine (ae_ball_iff T.countable_toSet).2 fun s _ ↦ ?_
    filter_upwards [Lp.coeFn_smul (a s) (dBVec hp hφ s),
      (memLp_dBBasis hp hφ s.property).coeFn_toLp] with x hx hy
    rw [hx, Pi.smul_apply, smul_eq_mul, dBVec, hy]
  filter_upwards [Lp.coeFn_fun_finsetSum T fun s ↦ a s • dBVec hp hφ s, h] with x hx hy
  rw [hx]
  exact Finset.sum_congr rfl hy

/-- The normalized functions `e_s / ‖e_s‖`. -/
noncomputable def dBUnit (hp : 1 < p) (hφ : IsExtremal p φ) (s : DBIndex φ) :
    Lp ℂ 2 (dBMeasure p φ) :=
  ((Real.sqrt (dBNormSq p φ s))⁻¹ : ℂ) • dBVec hp hφ s

/-- The normalized functions `e_s` are orthonormal. -/
lemma orthonormal_dBUnit (hp : 1 < p) (hφ : IsExtremal p φ) :
    Orthonormal ℂ (dBUnit hp hφ) := by
  refine ⟨fun s ↦ ?_, fun s r hsr ↦ ?_⟩
  · have h1 : ‖dBVec hp hφ s‖ = Real.sqrt (dBNormSq p φ s) := by
      rw [← Real.sqrt_sq (norm_nonneg (dBVec hp hφ s)), dBVec, MemLp.norm_toLp_sq, dBNormSq]
    have h2 : 0 < Real.sqrt (dBNormSq p φ s) := Real.sqrt_pos.2 (dBNormSq_pos hp hφ s.property)
    unfold dBUnit
    rw [norm_smul, h1, norm_inv, Complex.norm_real, Real.norm_of_nonneg h2.le,
      inv_mul_cancel₀ h2.ne']
  · change inner ℂ (dBUnit hp hφ s) (dBUnit hp hφ r) = 0
    unfold dBUnit
    rw [inner_smul_left, inner_smul_right, dBVec, dBVec, MemLp.inner_toLp_toLp,
      integral_dBBasis_mul_conj hp hφ r.property s.property (Subtype.coe_injective.ne hsr.symm),
      mul_zero, mul_zero]

/-- The coefficient of `x φ(x) 1_{(0, u)}(x)` on `e_s / ‖e_s‖`, for a zero `s ≥ u` of `φ`, is at
least `A / (s ‖e_s‖)`, where `A = ∫_0^u x² |φ|^p`. This is the step of (8.10). -/
private lemma sq_div_le_sq_norm_inner (hp : 1 < p) (hφ : IsExtremal p φ) {s u A : ℝ}
    (hs : φ s = 0) (hu0 : 0 < u) (hus : u ≤ s) (hApos : 0 < A)
    (hSint : ∫ x, (Ioo 0 u).indicator (fun x ↦ x ^ 2 * ‖φ x‖ ^ p) x = A)
    (hf2 : MemLp ((Ioo 0 u).indicator fun x : ℝ ↦ x * φ x) 2 (dBMeasure p φ)) :
    (A / s) ^ 2 * (dBNormSq p φ s)⁻¹ ≤
      ‖inner ℂ (dBUnit hp hφ ⟨s, Or.inr hs⟩) (hf2.toLp _)‖ ^ 2 := by
  have hs' : s = 0 ∨ φ s = 0 := Or.inr hs
  have hp0 : 0 < p := one_pos.trans hp
  have hcont : Continuous fun x : ℝ ↦ x ^ 2 * ‖φ x‖ ^ p := Duality.continuous_sq_mul hp0 hφ
  set S : Set ℝ := Ioo 0 u
  set f : ℝ → ℂ := S.indicator fun x ↦ x * φ x with hf
  have hN : 0 < dBNormSq p φ (s) := dBNormSq_pos hp hφ (Or.inr hs)
  set B : ℝ := ∫ x, S.indicator (fun x ↦ x ^ 2 * ‖φ x‖ ^ p / (s - x)) x with hB
  have hin : inner ℂ (dBVec hp hφ ⟨s, Or.inr hs⟩) (hf2.toLp f) = ((-B : ℝ) : ℂ) := by
    rw [dBVec, MemLp.inner_toLp_toLp, hφ.integral_dBMeasure, hB, ← integral_neg,
      ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only
    by_cases hx : x ∈ S
    · have hxt : x ≠ s := (hx.2.trans_le hus).ne
      have hre : ((φ x).re : ℂ) = φ x :=
        Complex.ext rfl (by simp [hφ.im_ofReal_eq_zero hp0 x])
      have hn : ‖φ x‖ ^ p = ‖φ x‖ ^ (p - 2) * (φ x).re ^ 2 := by
        rw [← norm_rpow_sub_two_mul_sq hp0 (φ x)]
        congr 1
        rw [← hre, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re]
      rw [hf, indicator_of_mem hx, indicator_of_mem hx, dBBasis_ofReal hs' hxt, hn,
        Complex.real_smul]
      simp only [map_div₀, map_mul, map_sub, Complex.conj_ofReal]
      rw [← hre]
      simp only [Complex.conj_ofReal, Complex.ofReal_re]
      rw [← neg_sub (s : ℂ) x, div_neg]
      push_cast
      ring
    · rw [hf, indicator_of_notMem hx, indicator_of_notMem hx, zero_mul, smul_zero, neg_zero,
        Complex.ofReal_zero]
  have hBA : A / s ≤ B := by
    rw [← hSint, ← integral_div]
    have hi : Integrable (S.indicator fun x ↦ x ^ 2 * ‖φ x‖ ^ p) := by
      rw [integrable_indicator_iff measurableSet_Ioo]
      exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hiB : Integrable (S.indicator fun x ↦ x ^ 2 * ‖φ x‖ ^ p / (s - x)) := by
      have h1 : Integrable fun x : ℝ ↦ ‖φ x‖ ^ (p - 2) *
          ‖f x * starRingEnd ℂ (dBBasis φ (s) x)‖ := by
        have h2 := (hf2.integrable_mul (memLp_dBBasis hp hφ hs').star).norm
        exact hφ.integrable_dBMeasure_iff.1 h2
      refine h1.congr (.of_forall fun x ↦ ?_)
      simp only
      by_cases hx : x ∈ S
      · have hxt : x ≠ s := (hx.2.trans_le hus).ne
        have hpos : 0 < s - x := sub_pos.2 (hx.2.trans_le hus)
        rw [hf, indicator_of_mem hx, indicator_of_mem hx, dBBasis_ofReal hs' hxt,
          norm_mul, RCLike.norm_conj, norm_div, norm_mul, ← Complex.ofReal_sub,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_sub_comm, abs_of_pos hpos, ← norm_rpow_sub_two_mul_sq hp0 (φ x), ← sq_abs x]
        ring
      · rw [hf, indicator_of_notMem hx, indicator_of_notMem hx, zero_mul, norm_zero, mul_zero]
    refine integral_mono (hi.div_const _) hiB fun x ↦ ?_
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      have hpos : 0 < s - x := sub_pos.2 (hx.2.trans_le hus)
      exact div_le_div_of_nonneg_left
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)) hpos
        (sub_le_self _ hx.1.le)
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_div]
  have hB0 : 0 ≤ A / s := (div_pos hApos (hu0.trans_le hus)).le
  have e : ‖inner ℂ (dBUnit hp hφ ⟨s, Or.inr hs⟩) (hf2.toLp f)‖ ^ 2 =
      B ^ 2 * (dBNormSq p φ (s))⁻¹ := by
    unfold dBUnit
    rw [inner_smul_left, hin, norm_mul, RCLike.norm_conj, norm_inv, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_neg, Real.norm_eq_abs,
      mul_pow, sq_abs, inv_pow, Real.sq_sqrt (by exact hN.le), mul_comm]
  rw [e]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB0 hBA 2) (inv_nonneg.2 hN.le)

/-- (8.10), with the explicit bound of the proof. -/
lemma summable_inv_dBNormSq (hp : 1 < p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t) :
    Summable (fun n : ℕ ↦ (dBNormSq p φ (t n) * t n ^ 2)⁻¹) ∧
      ∑' n : ℕ, (dBNormSq p φ (t n) * t n ^ 2)⁻¹ ≤
        (∫ x in (0 : ℝ)..t 0, x ^ 2 * ‖φ x‖ ^ p)⁻¹ := by
  have hp0 : 0 < p := one_pos.trans hp
  set A : ℝ := ∫ x in (0 : ℝ)..t 0, x ^ 2 * ‖φ x‖ ^ p with hA
  have hz := ht.apply_eq_zero
  have htpos := ht.pos
  have hle : ∀ n, t 0 ≤ t n := fun n ↦ ht.1.monotone (Nat.zero_le n)
  have hcont : Continuous fun x : ℝ ↦ x ^ 2 * ‖φ x‖ ^ p := Duality.continuous_sq_mul hp0 hφ
  have hApos : 0 < A := by
    have h2 := intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable 0 (t 0))
      (fun x hx ↦ (?_ : 0 < x ^ 2 * ‖φ x‖ ^ p)) ht.2.1
    · exact h2
    refine mul_pos (pow_pos hx.1 2) (Real.rpow_pos_of_pos (norm_pos_iff.2 fun h0 ↦ ?_) _)
    obtain ⟨m, hm | hm⟩ := (ht.2.2.2 _).1 h0
    · have hm' : x = t m := by exact_mod_cast hm
      linarith [hx.2, hle m]
    · have hm' : x = -t m := by exact_mod_cast hm
      linarith [hx.1, htpos m]
  set S : Set ℝ := Ioo 0 (t 0)
  set f : ℝ → ℂ := S.indicator fun x ↦ x * φ x with hf
  have hfm : AEStronglyMeasurable f :=
    ((Complex.continuous_ofReal.mul hφ.1.1.continuous_comp_ofReal).aestronglyMeasurable).indicator
      measurableSet_Ioo
  have hsq : (fun x : ℝ ↦ ‖φ x‖ ^ (p - 2) * ‖f x‖ ^ 2) =
      S.indicator fun x ↦ x ^ 2 * ‖φ x‖ ^ p := by
    funext x
    by_cases hx : x ∈ S
    · rw [hf, indicator_of_mem hx, indicator_of_mem hx, norm_mul, Complex.norm_real, mul_pow,
        Real.norm_eq_abs, sq_abs, mul_left_comm, norm_rpow_sub_two_mul_sq hp0]
    · rw [hf, indicator_of_notMem hx, indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero,
        mul_zero]
  have hSint : ∫ x, S.indicator (fun x ↦ x ^ 2 * ‖φ x‖ ^ p) x = A := by
    rw [integral_indicator measurableSet_Ioo, hA, intervalIntegral.integral_of_le ht.2.1.le,
      integral_Ioc_eq_integral_Ioo]
  have hf2 : MemLp f 2 (dBMeasure p φ) := by
    rw [hφ.memLp_dBMeasure_iff hfm, hsq, integrable_indicator_iff measurableSet_Ioo]
    exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hfnorm : ‖hf2.toLp f‖ ^ 2 = A := by
    rw [MemLp.norm_toLp_sq, hφ.integral_dBMeasure, ← hSint, ← hsq]
    rfl
  set v : ℕ → DBIndex φ := fun n ↦ ⟨t n, Or.inr (hz n)⟩
  have hvinj : Function.Injective v := fun n m h ↦ ht.1.injective (congrArg Subtype.val h)
  have hcoef : ∀ n, (A / t n) ^ 2 * (dBNormSq p φ (t n))⁻¹ ≤
      ‖inner ℂ (dBUnit hp hφ (v n)) (hf2.toLp f)‖ ^ 2 := fun n ↦
    sq_div_le_sq_norm_inner hp hφ (hz n) ht.2.1 (hle n) hApos hSint hf2
  have hfin : ∀ N : ℕ, ∑ n ∈ Finset.range N, (dBNormSq p φ (t n) * t n ^ 2)⁻¹ ≤ A⁻¹ := by
    intro N
    have h1 := ((orthonormal_dBUnit hp hφ).comp v hvinj).sum_inner_products_le (hf2.toLp f)
      (s := Finset.range N)
    rw [hfnorm] at h1
    have h2 := (Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) ↦ hcoef n).trans h1
    have e : ∑ n ∈ Finset.range N, (A / t n) ^ 2 * (dBNormSq p φ (t n))⁻¹ =
        A ^ 2 * ∑ n ∈ Finset.range N, (dBNormSq p φ (t n) * t n ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_inv, div_pow]
      ring
    rw [e] at h2
    have h3 : A ^ 2 * A⁻¹ = A := by rw [sq, mul_inv_cancel_right₀ hApos.ne']
    exact le_of_mul_le_mul_left (h2.trans_eq h3.symm) (pow_pos hApos 2)
  have hnonneg : ∀ n, 0 ≤ (dBNormSq p φ (t n) * t n ^ 2)⁻¹ := fun n ↦
    inv_nonneg.2 (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
  exact ⟨summable_of_sum_range_le hnonneg hfin, Real.tsum_le_of_sum_range_le hnonneg hfin⟩

/-- `‖e_{-s}‖ = ‖e_s‖`. -/
private lemma dBNormSq_neg (hp : 1 < p) (hφ : IsExtremal p φ) {s : ℝ} (hs : φ s = 0) :
    dBNormSq p φ (-s) = dBNormSq p φ s := by
  have heven := hφ.even hp.le
  have hs' : φ (-s : ℝ) = 0 := by rw [Complex.ofReal_neg, heven, hs]
  rw [dBNormSq, dBNormSq, hφ.integral_dBMeasure, hφ.integral_dBMeasure,
    ← integral_neg_eq_self (fun x : ℝ ↦ ‖φ x‖ ^ (p - 2) • ‖dBBasis φ s x‖ ^ 2) volume]
  refine integral_congr_ae ?_
  filter_upwards [volume.ae_ne (-s)] with x hx
  have hx' : -x ≠ s := fun h ↦ hx (by linarith)
  rw [dBBasis_ofReal (Or.inr hs') hx, dBBasis_ofReal (Or.inr hs) hx', Complex.ofReal_neg x,
    heven]
  congr 3
  rw [Complex.ofReal_neg, sub_neg_eq_add, neg_mul, ← neg_add', neg_div_neg_eq]

/-- The weights `b_s² / ‖e_s‖²`, `b_s = 1 / |s|` or `1`, are summable. -/
lemma summable_dBWeight (hp : 1 < p) (hφ : IsExtremal p φ) :
    Summable fun s : DBIndex φ ↦
      (if (s : ℝ) = 0 then 1 else |(s : ℝ)|⁻¹) ^ 2 / dBNormSq p φ s := by
  obtain ⟨t, ht, -⟩ := hφ.exists_zeros hp.le
  have htpos := ht.pos
  have hz := ht.apply_eq_zero
  set κ : ℝ → ℝ := fun s ↦ (dBNormSq p φ s * s ^ 2)⁻¹ with hκ
  have hκ0 : ∀ s, 0 ≤ κ s := fun s ↦
    inv_nonneg.2 (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
  have hsum : Summable fun n ↦ κ (t n) := (summable_inv_dBNormSq hp hφ ht).1
  set w : DBIndex φ → ℝ := fun s ↦
    (if (s : ℝ) = 0 then 1 else |(s : ℝ)|⁻¹) ^ 2 / dBNormSq p φ s
  refine summable_of_sum_le (c := (dBNormSq p φ 0)⁻¹ + 2 * ∑' n, κ (t n))
    (fun s ↦ div_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) fun T ↦ ?_
  set U : Finset ℝ := T.map (Function.Embedding.subtype _) with hU
  have e : ∑ s ∈ T, w s =
      ∑ s ∈ U, (if s = 0 then 1 else |s|⁻¹) ^ 2 / dBNormSq p φ s := by
    rw [hU, Finset.sum_map]
    rfl
  have hUZ : ∀ s ∈ U, s = 0 ∨ φ s = 0 := by
    intro s hs
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hs
    exact u.property
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ s ∈ U, |s| < t N := by
    obtain ⟨B, hB⟩ := (U.image fun s ↦ |s|).bddAbove
    obtain ⟨N, hN⟩ := (ht.2.2.1.eventually_gt_atTop B).exists
    exact ⟨N, fun s hs ↦ (hB (Finset.mem_image_of_mem _ hs)).trans_lt hN⟩
  set V : Finset ℝ := (Finset.range N).image t with hV
  set W : Finset ℝ := (Finset.range N).image (fun n ↦ -t n) with hW
  have hsub : U ⊆ {0} ∪ V ∪ W := by
    intro s hs
    rcases hUZ s hs with h | h
    · simp [h]
    have h1 := hN s hs
    obtain ⟨n, hn | hn⟩ := (ht.2.2.2 _).1 h
    · have hn' : s = t n := by exact_mod_cast hn
      rw [hn', abs_of_pos (htpos n), ht.1.lt_iff_lt] at h1
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨n, Finset.mem_range.2 h1, hn'.symm⟩))
    · have hn' : s = -t n := by exact_mod_cast hn
      rw [hn', abs_neg, abs_of_pos (htpos n), ht.1.lt_iff_lt] at h1
      exact Finset.mem_union_right _
        (Finset.mem_image.2 ⟨n, Finset.mem_range.2 h1, hn'.symm⟩)
  set g : ℝ → ℝ := fun s ↦ (if s = 0 then 1 else |s|⁻¹) ^ 2 / dBNormSq p φ s with hg
  have hg0 : ∀ s, 0 ≤ g s := fun s ↦
    div_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hgκ : ∀ s : ℝ, s ≠ 0 → g s = κ s := fun s hs ↦ by
    simp only [hg, hκ, ite_eq_right hs, inv_pow, sq_abs, mul_inv, div_eq_mul_inv, mul_comm]
  have hunion : ∀ A B : Finset ℝ, ∑ s ∈ A ∪ B, g s ≤ ∑ s ∈ A, g s + ∑ s ∈ B, g s := fun A B ↦ by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦ hg0 s)
  have hsumV : ∑ s ∈ V, g s ≤ ∑' n, κ (t n) := by
    rw [hV, Finset.sum_image fun n _ m _ h ↦ ht.1.injective h]
    simp only [hgκ _ (htpos _).ne']
    exact hsum.sum_le_tsum _ fun n _ ↦ hκ0 _
  have hsumW : ∑ s ∈ W, g s ≤ ∑' n, κ (t n) := by
    rw [hW, Finset.sum_image fun n _ m _ h ↦ ht.1.injective (neg_injective h)]
    have h1 : ∀ n, g (-t n) = κ (t n) := fun n ↦ by
      rw [hgκ _ (neg_ne_zero.2 (htpos n).ne')]
      simp only [hκ, dBNormSq_neg hp hφ (hz n), neg_sq]
    simp only [h1]
    exact hsum.sum_le_tsum _ fun n _ ↦ hκ0 _
  have hg00 : g 0 = (dBNormSq p φ 0)⁻¹ := by
    simp only [hg, ite_true, one_pow, one_div]
  rw [e]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ hg0 s).trans ?_
  refine (hunion _ _).trans ?_
  refine (add_le_add_left (hunion _ _) _).trans ?_
  rw [Finset.sum_singleton, hg00]
  linarith

end PointEval
