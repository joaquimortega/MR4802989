/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.DeBrangesBasis
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The expansion in the functions `e_s`

Every function of `PW^p ∩ L²(m_p)` is the sum of its expansion in the functions `e_s`. This gives
continuity of the point evaluations in `B_p` and its completeness.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-! ### The expansion in the functions `e_s` -/

/-- The inner product of `f ∈ PW^p ∩ L²(m_p)` with `e_s` is `(f(s) / e_s(s)) ‖e_s‖²`. -/
private lemma inner_dBVec (hp : 1 < p) (hφ : IsExtremal p φ) {f : ℂ → ℂ} (hf : f ∈ PW p)
    (hf2 : MemLp (fun x : ℝ ↦ f x) 2 (dBMeasure p φ)) (s : DBIndex φ) :
    inner ℂ (dBVec hp hφ s) (hf2.toLp _) = f s / dBBasis φ s s * dBNormSq p φ s := by
  have hp0 : 0 < p := one_pos.trans hp
  set F : Lp ℂ 2 (dBMeasure p φ) := hf2.toLp _ with hF
  set a : DBIndex φ → ℂ := fun s ↦ f s / dBBasis φ s s
  change inner ℂ (dBVec hp hφ s) F = a s * dBNormSq p φ s
  have haself : a s * dBBasis φ s s = f s :=
    div_mul_cancel₀ _ (dBBasis_apply_self hp.le hφ s.property)
  set e := dBBasis φ s with he
  have hemem : e ∈ PW p := dBBasis_mem_PW hφ s.property
  have he2 : MemLp (fun x : ℝ ↦ e x) 2 (dBMeasure p φ) := memLp_dBBasis hp hφ s.property
  set g : ℂ → ℂ := f - a s • e with hg
  have hgmem : g ∈ PW p := Submodule.sub_mem _ hf (Submodule.smul_mem _ _ hemem)
  have hg2 : MemLp (fun x : ℝ ↦ g x) 2 (dBMeasure p φ) := hf2.sub (he2.const_smul (a s))
  have hgs : g s = 0 := by
    rw [hg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, haself, sub_self]
  have h36 := (isExtremal_iff_forall_integral_mul_dualFun hp.le hφ.1 (fun h ↦ by
    have h1 := hφ.2.1
    rw [h] at h1
    exact zero_ne_one h1)).1 hφ
  have hN : 0 < normPow p φ := normPow_pos hp0 hφ.1 (by simp [hφ.2.1])
  have horth : ∫ x : ℝ, g x * starRingEnd ℂ (e x) ∂dBMeasure p φ = 0 := by
    obtain ⟨G, hGmem, hG0, hGg⟩ : ∃ G ∈ PW p, G 0 = 0 ∧
        ∀ x : ℝ, x ≠ s → G x * φ x = g x * e x := by
      have hex : ∀ x : ℝ, x ≠ s → e x = x * φ x / (x - s) := fun x hx ↦
        dBBasis_ofReal s.property hx
      rcases eq_or_ne (s : ℝ) 0 with h | -
      · refine ⟨g, hgmem, by rwa [h, Complex.ofReal_zero] at hgs, fun x _ ↦ ?_⟩
        simp [he, dBBasis, h]
      refine ⟨fun z ↦ z * dslope g s z, ?_, by simp, fun x hx ↦ ?_⟩
      · have e1 : (fun z ↦ z * dslope g s z) = g + (s : ℂ) • dslope g s := funext fun z ↦ by
          have h1 := sub_smul_dslope g (s : ℂ) z
          rw [hgs, sub_zero, smul_eq_mul] at h1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h1]
          ring
        rw [e1]
        exact Submodule.add_mem _ hgmem
          (Submodule.smul_mem _ _ (AnalysisToolkit.dslope_mem_paleyWienerLp hgmem hgs))
      have hxs : (x : ℂ) - (s : ℝ) ≠ 0 := sub_ne_zero.2 (Complex.ofReal_injective.ne hx)
      have h1 := sub_smul_dslope g ((s : ℝ) : ℂ) x
      rw [hgs, sub_zero, smul_eq_mul] at h1
      simp only [hex x hx, ← h1]
      field_simp
    have h1 := h36 G hGmem
    rw [hG0] at h1
    have h2 : ∫ x : ℝ, g x * starRingEnd ℂ (e x) ∂dBMeasure p φ =
        (normPow p φ : ℂ) * ∫ x : ℝ, G x * dualFun p φ x := by
      rw [hφ.integral_dBMeasure, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [volume.ae_ne (s : ℝ)] with x hx
      have hereal : starRingEnd ℂ (e x) = e x := by
        have hre : ((φ x).re : ℂ) = φ x :=
          Complex.ext rfl (by simp [hφ.im_ofReal_eq_zero hp0 x])
        rw [he, dBBasis_ofReal s.property hx, ← hre]
        simp only [map_div₀, map_mul, map_sub, Complex.conj_ofReal]
      have hNc : (normPow p φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
      rw [hereal, ← hGg x hx, dualFun, Complex.real_smul]
      push_cast
      field_simp
    rw [h2, h1, mul_zero]
  have h3 : inner ℂ (dBVec hp hφ s) (hg2.toLp _) = 0 := by
    rw [dBVec, inner_toLp]
    exact horth
  have h4 : hg2.toLp _ = F - a s • dBVec hp hφ s := by
    rw [hF, dBVec, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]
    rfl
  have h5 : inner ℂ (dBVec hp hφ s) (dBVec hp hφ s) = (dBNormSq p φ s : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, dBVec, ← RCLike.ofReal_pow, norm_toLp_sq]
    rfl
  rwa [h4, inner_sub_right, inner_smul_right, h5, sub_eq_zero] at h3

/-- The coefficients `a_s = f(s) / e_s(s)` of `f`: `∑ |a_s| / |s| ≤ K ‖f‖`, and the series
`∑ a_s e_s` converges in `L²(m_p)`. -/
private lemma exists_coeff_bound (hp : 1 < p) (hφ : IsExtremal p φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f ∈ PW p, ∀ hf2 : MemLp (fun x : ℝ ↦ f x) 2 (dBMeasure p φ),
      (Summable fun s : DBIndex φ ↦ ‖f s / dBBasis φ s s‖ *
        (if (s : ℝ) = 0 then 1 else |(s : ℝ)|⁻¹)) ∧
      ∑' s : DBIndex φ, ‖f s / dBBasis φ s s‖ * (if (s : ℝ) = 0 then 1 else |(s : ℝ)|⁻¹) ≤
        K * ‖hf2.toLp _‖ ∧
      Summable fun s : DBIndex φ ↦ (f s / dBBasis φ s s) • dBVec hp hφ s := by
  classical
  set b : DBIndex φ → ℝ := fun s ↦ if (s : ℝ) = 0 then 1 else |(s : ℝ)|⁻¹ with hb
  have hb0 : ∀ s, 0 ≤ b s := fun s ↦ by
    simp only [hb]
    split_ifs
    exacts [zero_le_one, inv_nonneg.2 (abs_nonneg _)]
  set β : DBIndex φ → ℝ := fun s ↦ b s ^ 2 / dBNormSq p φ s
  have hβs : Summable β := summable_dBWeight hp hφ
  have hβ0 : ∀ s, 0 ≤ β s := fun s ↦
    div_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  set K : ℝ := Real.sqrt (∑' s, β s)
  refine ⟨K, Real.sqrt_nonneg _, fun f hf hf2 ↦ ?_⟩
  set F : Lp ℂ 2 (dBMeasure p φ) := hf2.toLp _
  set a : DBIndex φ → ℂ := fun s ↦ f s / dBBasis φ s s
  have hinner : ∀ s : DBIndex φ, inner ℂ (dBVec hp hφ s) F = a s * dBNormSq p φ s :=
    inner_dBVec hp hφ hf hf2
  have hNpos : ∀ s : DBIndex φ, 0 < dBNormSq p φ s := fun s ↦ dBNormSq_pos hp hφ s.property
  set c : DBIndex φ → ℂ := fun s ↦ a s * Real.sqrt (dBNormSq p φ s) with hc
  have hcnorm : ∀ s, ‖c s‖ = ‖a s‖ * Real.sqrt (dBNormSq p φ s) := fun s ↦ by
    rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hcinner : ∀ s, inner ℂ (dBUnit hp hφ s) F = c s := by
    intro s
    have h1 : (Real.sqrt (dBNormSq p φ s) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hNpos s)).ne'
    have h2 : (dBNormSq p φ s : ℂ) = (Real.sqrt (dBNormSq p φ s) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hNpos s).le]
    unfold dBUnit
    rw [inner_smul_left, hinner, h2, map_inv₀, Complex.conj_ofReal, hc]
    field_simp
  have hcsum : ∀ T : Finset (DBIndex φ), ∑ s ∈ T, ‖c s‖ ^ 2 ≤ ‖F‖ ^ 2 := fun T ↦ by
    simpa only [hcinner] using (orthonormal_dBUnit hp hφ).sum_inner_products_le F (s := T)
  have hT : ∀ T : Finset (DBIndex φ), ∑ s ∈ T, ‖a s‖ * b s ≤ K * ‖F‖ := by
    intro T
    have h1 : ∑ s ∈ T, ‖a s‖ * b s =
        ∑ s ∈ T, (b s / Real.sqrt (dBNormSq p φ s)) * ‖c s‖ := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have := (Real.sqrt_pos.2 (hNpos s)).ne'
      rw [hcnorm]
      field_simp
    rw [h1]
    refine (Real.sum_mul_le_sqrt_mul_sqrt T _ _).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · have e : ∀ s ∈ T, (b s / Real.sqrt (dBNormSq p φ s)) ^ 2 = β s := fun s _ ↦ by
        rw [div_pow, Real.sq_sqrt (hNpos s).le]
      rw [Finset.sum_congr rfl e]
      exact hβs.sum_le_tsum _ fun s _ ↦ hβ0 s
    · rw [← Real.sqrt_sq (norm_nonneg F)]
      exact Real.sqrt_le_sqrt (hcsum T)
  have hab : Summable fun s ↦ ‖a s‖ * b s :=
    summable_of_sum_le (fun s ↦ mul_nonneg (norm_nonneg _) (hb0 s)) hT
  have habK : ∑' s, ‖a s‖ * b s ≤ K * ‖F‖ := hab.tsum_le_of_sum_le hT
  -- the sum of the series in `L²`
  have hLs : Summable fun s ↦ a s • dBVec hp hφ s := by
    have h1 := ((orthonormal_dBUnit hp hφ).orthogonalFamily.summable_iff_norm_sq_summable c).2
      (summable_of_sum_le (fun s ↦ sq_nonneg _) hcsum)
    refine h1.congr fun s ↦ ?_
    have h2 : (Real.sqrt (dBNormSq p φ s) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hNpos s)).ne'
    rw [LinearIsometry.toSpanSingleton_apply]
    unfold dBUnit
    rw [smul_smul, hc, mul_inv_cancel_right₀ h2]
  exact ⟨hab, habK, hLs⟩

/-- The series `∑ a_s e_s` with `∑ |a_s| / |s| < ∞`: its sum is entire, with the bound (E1), and
it represents the sum of the series in `L²(m_p)`. -/
private lemma series_dBBasis (hp : 1 < p) (hφ : IsExtremal p φ) {a : DBIndex φ → ℂ}
    (hab : Summable fun s ↦ ‖a s‖ * (if (s : ℝ) = 0 then 1 else |(s : ℝ)|⁻¹))
    (hLs : Summable fun s ↦ a s • dBVec hp hφ s) :
    (∀ z, Summable fun s : DBIndex φ ↦ a s * dBBasis φ s z) ∧
    Differentiable ℂ (fun z ↦ ∑' s : DBIndex φ, a s * dBBasis φ s z) ∧
    (∀ z, ‖∑' s : DBIndex φ, a s * dBBasis φ s z‖ ≤
      Real.exp Real.pi * (1 + ‖z‖) ^ 2 * Real.exp (Real.pi * |z.im|) *
        ∑' s : DBIndex φ, ‖a s‖ * (if (s : ℝ) = 0 then 1 else |(s : ℝ)|⁻¹)) ∧
    ∀ᵐ x ∂dBMeasure p φ,
      (∑' s, a s • dBVec hp hφ s : Lp ℂ 2 (dBMeasure p φ)) x =
        ∑' s : DBIndex φ, a s * dBBasis φ s x := by
  have := hφ.countable_dBIndex
  set b : DBIndex φ → ℝ := fun s ↦ if (s : ℝ) = 0 then 1 else |(s : ℝ)|⁻¹ with hb
  have hb0 : ∀ s, 0 ≤ b s := fun s ↦ by
    simp only [hb]
    split_ifs
    exacts [zero_le_one, inv_nonneg.2 (abs_nonneg _)]
  -- the sum of the series, pointwise
  set H : ℂ → ℂ := fun z ↦ ∑' s : DBIndex φ, a s * dBBasis φ s z
  set B : ℂ → ℝ := fun z ↦
    Real.exp Real.pi * (1 + ‖z‖) ^ 2 * Real.exp (Real.pi * |z.im|) with hB
  have hterm : ∀ (s : DBIndex φ) z, ‖a s * dBBasis φ s z‖ ≤ B z * (‖a s‖ * b s) := fun s z ↦ by
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_dBBasis_le hp.le hφ s.property z) (norm_nonneg _)
  have hHs : ∀ z, Summable fun s : DBIndex φ ↦ a s * dBBasis φ s z := fun z ↦
    Summable.of_norm_bounded (hab.mul_left (B z)) fun s ↦ hterm s z
  have hHb : ∀ z, ‖H z‖ ≤ B z * ∑' s, ‖a s‖ * b s := fun z ↦ by
    refine (tsum_of_norm_bounded (hab.mul_left (B z)).hasSum fun s ↦ hterm s z).trans ?_
    rw [tsum_mul_left]
  have hHd : Differentiable ℂ H := by
    intro z
    set R : ℝ := ‖z‖ + 1
    set B' : ℝ := Real.exp Real.pi * (1 + R) ^ 2 * Real.exp (Real.pi * R) with hB'
    have h1 : DifferentiableOn ℂ H (Metric.ball 0 R) := by
      refine Complex.differentiableOn_tsum_of_summable_norm (u := fun s ↦ B' * (‖a s‖ * b s))
        (hab.mul_left _) (fun s ↦ ?_) Metric.isOpen_ball fun s w hw ↦ ?_
      · exact ((differentiable_const _).mul (dBBasis_mem_PW hφ s.property).1).differentiableOn
      rw [mem_ball_zero_iff] at hw
      refine (hterm s w).trans
        (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (hb0 s)))
      have him : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans hw.le
      simp only [hB, hB']
      gcongr
    exact h1.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))
  set L : Lp ℂ 2 (dBMeasure p φ) := ∑' s, a s • dBVec hp hφ s
  have hLH : ∀ᵐ x ∂dBMeasure p φ, L x = H x := by
    have h1 : Tendsto (fun T : Finset (DBIndex φ) ↦ ∑ s ∈ T, a s • dBVec hp hφ s) atTop (𝓝 L) :=
      hLs.hasSum
    obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter (Finset (DBIndex φ)))
    obtain ⟨v, hv, hva⟩ := (tendstoInMeasure_of_tendsto_Lp (h1.comp hu)).exists_seq_tendsto_ae
    have h2 : ∀ᵐ x ∂dBMeasure p φ, ∀ n : ℕ,
        (∑ s ∈ u (v n), a s • dBVec hp hφ s : Lp ℂ 2 (dBMeasure p φ)) x =
          ∑ s ∈ u (v n), a s * dBBasis φ s x := by
      refine ae_all_iff.2 fun n ↦ ?_
      have h3 : ∀ᵐ x ∂dBMeasure p φ, ∀ s ∈ u (v n),
          (a s • dBVec hp hφ s : Lp ℂ 2 (dBMeasure p φ)) x = a s * dBBasis φ s x := by
        refine (ae_ball_iff (u (v n)).countable_toSet).2 fun s _ ↦ ?_
        filter_upwards [Lp.coeFn_smul (a s) (dBVec hp hφ s),
          (memLp_dBBasis hp hφ s.property).coeFn_toLp] with x hx hy
        rw [hx, Pi.smul_apply, smul_eq_mul, dBVec, hy]
      filter_upwards [Lp.coeFn_fun_finsetSum (u (v n)) fun s ↦ a s • dBVec hp hφ s, h3]
        with x hx hy
      rw [hx]
      exact Finset.sum_congr rfl hy
    filter_upwards [hva, h2] with x hx hy
    refine tendsto_nhds_unique hx ?_
    have h3 := (hHs x).hasSum.comp (hu.comp hv.tendsto_atTop)
    exact h3.congr fun n ↦ (hy n).symm
  exact ⟨hHs, hHd, hHb, hLH⟩

/-- Every function of `PW^p ∩ L²(m_p)` is the sum of its expansion in the `e_s`, in `L²(m_p)`,
and this gives the bound (E2) of its values. -/
lemma exists_expansion (hp : 1 < p) (hφ : IsExtremal p φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f ∈ PW p, ∀ hf2 : MemLp (fun x : ℝ ↦ f x) 2 (dBMeasure p φ),
      (∃ a : DBIndex φ → ℂ, HasSum (fun s ↦ a s • dBVec hp hφ s) (hf2.toLp _)) ∧
        ∀ z, ‖f z‖ ≤ Real.exp Real.pi * (1 + ‖z‖) ^ 2 * Real.exp (Real.pi * |z.im|) *
          (K * ‖hf2.toLp _‖) := by
  have hp0 : 0 < p := one_pos.trans hp
  obtain ⟨K, hK0, hK⟩ := exists_coeff_bound hp hφ
  refine ⟨K, hK0, fun f hf hf2 ↦ ?_⟩
  have hfd : Differentiable ℂ f := hf.1
  set F : Lp ℂ 2 (dBMeasure p φ) := hf2.toLp _
  set a : DBIndex φ → ℂ := fun s ↦ f s / dBBasis φ s s
  have haself : ∀ s : DBIndex φ, a s * dBBasis φ s s = f s := fun s ↦
    div_mul_cancel₀ _ (dBBasis_apply_self hp.le hφ s.property)
  obtain ⟨hab, habK, hLs⟩ := hK f hf hf2
  obtain ⟨-, hHd, hHb', hLH⟩ := series_dBBasis hp hφ hab hLs
  set H : ℂ → ℂ := fun z ↦ ∑' s : DBIndex φ, a s * dBBasis φ s z
  set B : ℂ → ℝ := fun z ↦
    Real.exp Real.pi * (1 + ‖z‖) ^ 2 * Real.exp (Real.pi * |z.im|) with hB
  have hHb : ∀ z, ‖H z‖ ≤ B z * (K * ‖F‖) := fun z ↦
    (hHb' z).trans (mul_le_mul_of_nonneg_left habK (by positivity))
  set L : Lp ℂ 2 (dBMeasure p φ) := ∑' s, a s • dBVec hp hφ s
  -- the difference `f - H` vanishes
  set h : ℂ → ℂ := f - H with hh
  have hhd : Differentiable ℂ h := hfd.sub hHd
  have hHr : ∀ r : DBIndex φ, H r = f r := fun r ↦ by
    rw [← haself r]
    refine tsum_eq_single r fun s hs ↦ ?_
    rw [dBBasis_apply_of_ne s.property r.property (Subtype.coe_injective.ne hs.symm), mul_zero]
  have hhr : ∀ r : DBIndex φ, h r = 0 := fun r ↦ by
    rw [hh, Pi.sub_apply, hHr, sub_self]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M := by
    refine ⟨(pointConst p * normPow p f) ^ p⁻¹, fun x ↦ ?_⟩
    have h1 := norm_rpow_ofReal_le_pointConst_mul hp0 hf x
    have h2 := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.2 hp0.le)
    rwa [Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'] at h2
  have hfgrow := hf.2.1.norm_le_mul_exp_abs_im hfd hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hzero : ∀ z, z * φ z = 0 → h z = 0 ∧ deriv (fun w ↦ w * φ w) z ≠ 0 := by
    intro z hz
    have hder : deriv (fun w ↦ w * φ w) z = φ z + z * deriv φ z := by
      have h1 := (hasDerivAt_id z).mul (hφ.1.1 z).hasDerivAt
      rw [one_mul] at h1
      exact h1.deriv
    rw [hder]
    rcases mul_eq_zero.1 hz with h0 | h0
    · subst h0
      refine ⟨?_, by simp [hφ.2.1]⟩
      simpa using hhr ⟨0, Or.inl rfl⟩
    have him := hφ.im_eq_zero_of_apply_eq_zero hp0 h0
    have hzs : z = z.re := Complex.ext rfl (by simp [him])
    have hφs : φ (z.re : ℂ) = 0 := by rwa [← hzs]
    refine ⟨?_, ?_⟩
    · rw [hzs]
      exact hhr ⟨z.re, Or.inr hφs⟩
    rw [h0, zero_add]
    refine mul_ne_zero ?_ (hφ.deriv_ne_zero (by linarith) h0)
    rw [hzs]
    exact Complex.ofReal_ne_zero.2 (ne_zero_of_apply_eq_zero hφ hφs)
  obtain ⟨ω, hω, hhω⟩ := exists_eq_mul_of_simple_zeros hhd (differentiable_id.mul hφ.1.1) hzero
  obtain ⟨P, hP⟩ := hφ.exists_polynomial_of_norm_mul_le hp.le (ω := fun z ↦ z * ω z)
    (differentiable_id.mul hω) 1 2 (C := M + Real.exp Real.pi * (K * ‖F‖)) fun z ↦ by
    have h1 : ‖z * ω z‖ * ‖φ z‖ ^ 1 = ‖h z‖ := by
      rw [pow_one, ← norm_mul, hhω]
      simp only [Pi.mul_apply]
      ring_nf
    rw [h1, Nat.cast_one, one_mul, hh, Pi.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    have h2 : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    have h3 : ‖f z‖ ≤ M * (1 + ‖z‖) ^ 2 * Real.exp (Real.pi * |z.im|) :=
      (hfgrow z).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM0 h2) (Real.exp_pos _).le)
    refine (add_le_add h3 (hHb z)).trans_eq ?_
    simp only [hB]
    ring
  have hP0 : P.coeff 0 = 0 := by
    have h1 := hP 0
    rw [zero_mul, ← Polynomial.coeff_zero_eq_eval_zero] at h1
    exact h1.symm
  set Q := P.divX
  have hPQ : ∀ z, P.eval z = z * Q.eval z := fun z ↦ by
    conv_lhs => rw [← P.X_mul_divX_add]
    rw [hP0, map_zero, add_zero, Polynomial.eval_mul, Polynomial.eval_X]
  have hωQ : ω = fun z ↦ Q.eval z := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hω.continuous Q.continuous
      fun z hz ↦ ?_
    exact mul_left_cancel₀ hz ((hP z).trans (hPQ z))
  have hhQ : ∀ z, h z = z * φ z * Q.eval z := fun z ↦ by
    rw [hhω, hωQ]
    rfl
  have hQ0 : Q = 0 := by
    by_contra hQne
    obtain ⟨d, R, hd, hR⟩ := exists_le_norm_eval_of_ne_zero hQne
    have h1 : MemLp (fun x : ℝ ↦ h x) 2 (dBMeasure p φ) := by
      refine (hf2.sub (Lp.memLp L)).ae_eq ?_
      filter_upwards [hLH] with x hx
      rw [Pi.sub_apply, hx, hh, Pi.sub_apply]
    have h2 := (hφ.memLp_dBMeasure_iff (continuous_comp_ofReal hhd).aestronglyMeasurable).1 h1
    have e : (fun x : ℝ ↦ ‖φ x‖ ^ (p - 2) * ‖h x‖ ^ 2) =
        fun x : ℝ ↦ ‖(x : ℂ) * Q.eval (x : ℂ)‖ ^ 2 * ‖φ x‖ ^ p := funext fun x ↦ by
      rw [hhQ, ← rpow_sub_two_mul_sq hp0 (φ x)]
      simp only [norm_mul]
      ring
    rw [e] at h2
    refine h2.lintegral_lt_top.ne (hφ.lintegral_normSq_mul_eq_top_of_le hp.le
      (w := fun x : ℝ ↦ (x : ℂ) * Q.eval (x : ℂ)) (c := d ^ 2) (R := R) (pow_pos hd 2)
      fun x hx ↦ ?_)
    have h3 := hR x (by rwa [Complex.norm_real])
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm (x ^ 2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le h3 2) (sq_nonneg _)
  have hfH : f = H := funext fun z ↦ by
    have h1 := hhQ z
    rwa [hQ0, Polynomial.eval_zero, mul_zero, hh, Pi.sub_apply, sub_eq_zero] at h1
  have hLF : L = F := by
    refine Lp.ext ?_
    filter_upwards [hLH, hf2.coeFn_toLp] with x hx hy
    exact hx.trans ((congrFun hfH x).symm.trans hy.symm)
  refine ⟨⟨a, hLF ▸ hLs.hasSum⟩, fun z ↦ ?_⟩
  rw [hfH]
  exact hHb z

/-- A sequence in `PW^p ∩ L²(m_p)` that converges in `L²(m_p)` converges at every point to an
entire function of type at most `π`, which represents its limit. -/
lemma exists_of_tendsto_toLp (hp : 1 < p) (hφ : IsExtremal p φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : ℕ → ℂ → ℂ, (∀ n, f n ∈ PW p) →
      ∀ hf2 : ∀ n, MemLp (fun x : ℝ ↦ f n x) 2 (dBMeasure p φ),
      ∀ L : Lp ℂ 2 (dBMeasure p φ), Tendsto (fun n ↦ (hf2 n).toLp _) atTop (𝓝 L) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ AnalysisToolkit.IsExpTypeLE Real.pi F ∧
        (∀ᵐ x ∂dBMeasure p φ, L x = F x) ∧ (∀ z, Tendsto (fun n ↦ f n z) atTop (𝓝 (F z))) ∧
        ∀ z, ‖F z‖ ≤ Real.exp Real.pi * (1 + ‖z‖) ^ 2 * Real.exp (Real.pi * |z.im|) *
          (K * ‖L‖) := by
  obtain ⟨K, hK0, hK⟩ := exists_expansion hp hφ
  refine ⟨K, hK0, fun f hf hf2 L hL ↦ ?_⟩
  set B : ℂ → ℝ := fun z ↦
    Real.exp Real.pi * (1 + ‖z‖) ^ 2 * Real.exp (Real.pi * |z.im|) with hB
  have hdiff : ∀ n m z, ‖f n z - f m z‖ ≤ B z * (K * ‖(hf2 n).toLp _ - (hf2 m).toLp _‖) := by
    intro n m z
    have h1 := (hK _ (Submodule.sub_mem _ (hf n) (hf m)) ((hf2 n).sub (hf2 m))).2 z
    rw [← MemLp.toLp_sub]
    exact h1
  set R : ℝ → ℝ := fun r ↦ Real.exp Real.pi * (1 + r) ^ 2 * Real.exp (Real.pi * r) with hR
  have hBR : ∀ (r : ℝ) (z : ℂ), ‖z‖ ≤ r → B z ≤ R r := fun r z hz ↦ by
    have him : |z.im| ≤ r := (Complex.abs_im_le_norm z).trans hz
    simp only [hB, hR]
    gcongr
  have hcauchy : ∀ r : ℝ, UniformCauchySeqOn f atTop (Metric.ball 0 r) := by
    intro r
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hC : 0 ≤ R r * K := mul_nonneg (by positivity) hK0
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hL.cauchySeq (ε / (R r * K + 1)) (by positivity)
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    rw [mem_ball_zero_iff] at hz
    rw [dist_eq_norm]
    have h1 := hN m hm n hn
    rw [dist_eq_norm] at h1
    refine (hdiff m n z).trans_lt ?_
    refine (mul_le_mul_of_nonneg_right (hBR r z hz.le)
      (mul_nonneg hK0 (norm_nonneg _))).trans_lt ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left h1.le hC).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hball : ∀ z : ℂ, z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := fun z ↦ by simp
  have hex : ∀ z, ∃ w, Tendsto (fun n ↦ f n z) atTop (𝓝 w) := fun z ↦
    cauchySeq_tendsto_of_complete ((hcauchy _).cauchySeq (hball z))
  choose F hF using hex
  have hFd : Differentiable ℂ F := fun z ↦ by
    have h1 := (hcauchy (‖z‖ + 1)).tendstoUniformlyOn_of_tendsto fun w _ ↦ hF w
    have h2 : DifferentiableOn ℂ F (Metric.ball 0 (‖z‖ + 1)) :=
      h1.tendstoLocallyUniformlyOn.differentiableOn
        (.of_forall fun n ↦ (hf n).1.differentiableOn) Metric.isOpen_ball
    exact h2.differentiableAt (Metric.isOpen_ball.mem_nhds (hball z))
  have hFb : ∀ z, ‖F z‖ ≤ B z * (K * ‖L‖) := fun z ↦
    le_of_tendsto_of_tendsto' (hF z).norm ((hL.norm.const_mul K).const_mul (B z))
      fun n ↦ (hK _ (hf n) (hf2 n)).2 z
  refine ⟨F, hFd, ?_, ?_, hF, hFb⟩
  · intro ε hε
    set c : ℝ := max 1 (2 / ε)
    refine ⟨Real.exp Real.pi * c ^ 2 * (K * ‖L‖), fun z ↦ (hFb z).trans ?_⟩
    have h1 : 1 + ‖z‖ ≤ c * Real.exp (ε / 2 * ‖z‖) := by
      have h2 := Real.add_one_le_exp (ε / 2 * ‖z‖)
      have h3 : 1 ≤ c := le_max_left _ _
      have h4 : 1 ≤ c * (ε / 2) := by
        have h5 := mul_le_mul_of_nonneg_right (le_max_right 1 (2 / ε)) (half_pos hε).le
        have h6 : 2 / ε * (ε / 2) = 1 := by field_simp
        rwa [h6] at h5
      nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h3),
        mul_le_mul_of_nonneg_right h4 (norm_nonneg z)]
    have h6 : (1 + ‖z‖) ^ 2 ≤ c ^ 2 * Real.exp (ε * ‖z‖) := by
      refine (pow_le_pow_left₀ (by positivity) h1 2).trans_eq ?_
      rw [mul_pow, ← Real.exp_natCast_mul]
      ring_nf
    have h7 : Real.exp (Real.pi * |z.im|) ≤ Real.exp (Real.pi * ‖z‖) := by
      gcongr
      exact Complex.abs_im_le_norm z
    have e : Real.exp ((Real.pi + ε) * ‖z‖) =
        Real.exp (ε * ‖z‖) * Real.exp (Real.pi * ‖z‖) := by
      rw [← Real.exp_add]
      ring_nf
    simp only [hB]
    rw [e]
    have : 0 ≤ K * ‖L‖ := mul_nonneg hK0 (norm_nonneg _)
    calc Real.exp Real.pi * (1 + ‖z‖) ^ 2 * Real.exp (Real.pi * |z.im|) * (K * ‖L‖)
        ≤ Real.exp Real.pi * (c ^ 2 * Real.exp (ε * ‖z‖)) * Real.exp (Real.pi * ‖z‖) *
            (K * ‖L‖) := by gcongr
      _ = _ := by ring
  · obtain ⟨v, hv, hva⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
    have h1 : ∀ᵐ x ∂dBMeasure p φ, ∀ n : ℕ, (hf2 (v n)).toLp _ x = f (v n) x :=
      ae_all_iff.2 fun n ↦ (hf2 (v n)).coeFn_toLp
    filter_upwards [hva, h1] with x hx hy
    exact tendsto_nhds_unique hx (((hF x).comp hv.tendsto_atTop).congr fun n ↦ (hy n).symm)

/-- The approximation clause of `dBSpace`, as a sequence that converges in `L²(m_p)`. -/
lemma exists_seq_of_mem_dBSpace {F : ℂ → ℂ} (hF : F ∈ dBSpace p φ) :
    ∃ (f : ℕ → ℂ → ℂ) (hf2 : ∀ n, MemLp (fun x : ℝ ↦ f n x) 2 (dBMeasure p φ)),
      (∀ n, f n ∈ PW p) ∧ Tendsto (fun n ↦ (hf2 n).toLp _) atTop (𝓝 (hF.2.2.1.toLp _)) := by
  choose f hf hf2 hfF using fun n : ℕ ↦ hF.2.2.2 (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨f, hf2, hf, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
    rwa [Real.sqrt_zero] at h2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h1
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sub_rev, norm_toLp_sub_sq]
  exact (hfF n).le

/-- The bound (E2) in `B_p`, and pointwise convergence of the approximating functions. -/
lemma exists_bound_dBSpace (hp : 1 < p) (hφ : IsExtremal p φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ F : ℂ → ℂ, ∀ hF : F ∈ dBSpace p φ,
      ∀ z, ‖F z‖ ≤ Real.exp Real.pi * (1 + ‖z‖) ^ 2 * Real.exp (Real.pi * |z.im|) *
        (K * ‖hF.2.2.1.toLp _‖) := by
  obtain ⟨K, hK0, hK⟩ := exists_of_tendsto_toLp hp hφ
  refine ⟨K, hK0, fun F hF z ↦ ?_⟩
  obtain ⟨f, hf2, hf, hlim⟩ := exists_seq_of_mem_dBSpace hF
  obtain ⟨G, hGd, -, hGL, -, hGb⟩ := hK f hf hf2 _ hlim
  have h3 : G = F := hφ.eq_of_ae_eq_dBMeasure hGd hF.1 (by
    filter_upwards [hGL, hF.2.2.1.coeFn_toLp] with x hx hy
    exact hx.symm.trans hy)
  rw [h3] at hGb
  exact hGb z

end PointEval
