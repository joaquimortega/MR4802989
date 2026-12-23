/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.DeBrangesExpansion
public import PointEvaluation.DeBrangesMidpoint

/-!
# The de Branges space of an extremal function (Section 8.2)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-- **Lemma 8.4.** For `1 ≤ p < ∞` and `ω` entire of exponential type `0`, not constant,
`∫ |ω|² |φ|^p = ∞`. -/
theorem IsExtremal.lintegral_normSq_mul_eq_top (hp : 1 ≤ p) (hφ : IsExtremal p φ) {ω : ℂ → ℂ}
    (hω : Differentiable ℂ ω) (h0 : AnalysisToolkit.IsExpTypeLE 0 ω)
    (hc : ¬ ∃ c, ∀ z, ω z = c) :
    ∫⁻ x : ℝ, ENNReal.ofReal (‖ω x‖ ^ 2 * ‖φ x‖ ^ p) = ∞ := by
  have hp0 : 0 < p := one_pos.trans_le hp
  by_contra hfin
  obtain ⟨k, hk⟩ := exists_nat_ge (p / 2)
  have hk0 : 0 < k := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hk)
  set h : ℂ → ℂ := fun z ↦ ω z * φ z ^ k with hh
  have hhd : Differentiable ℂ h := hω.mul (hφ.1.1.pow k)
  have hht : AnalysisToolkit.IsExpTypeLE (k * Real.pi) h := by
    have h1 := h0.mul (hφ.1.2.1.pow k)
    rwa [zero_add] at h1
  have hle : ∀ x : ℝ, ‖h x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (‖ω x‖ ^ 2 * ‖φ x‖ ^ p) := by
    intro x
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hh, norm_mul, norm_pow]
    rw [mul_pow, ← pow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge_of_imp (norm_nonneg _)
      (hφ.norm_ofReal_le_one hp0 x) ?_ fun _ h ↦ absurd h (by positivity)
    push_cast
    linarith
  have hfin' : ∫⁻ x : ℝ, ‖h x‖ₑ ^ (2 : ℝ) ≠ ∞ := ne_top_of_le_ne_top hfin (lintegral_mono hle)
  set I : ℝ≥0∞ := ∫⁻ x : ℝ, ‖h x‖ₑ ^ (2 : ℝ) with hI
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x : ℝ, ‖h x‖ ≤ M := by
    set B : ℝ≥0∞ := ENNReal.ofReal (2 * Real.exp (2 * |(k : ℝ) * Real.pi| * 1) / (Real.pi * 1))
      with hB
    refine ⟨((B * I).toReal) ^ (2 : ℝ)⁻¹, fun x ↦ ?_⟩
    have h1 := hht.enorm_rpow_le_lintegral hhd (p := 2) two_pos one_pos x
    rw [Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one, ← hB, ← hI] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin') h1
    rw [← ENNReal.toReal_rpow, toReal_eNorm] at h2
    have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rwa [Real.rpow_rpow_inv (norm_nonneg _) two_ne_zero] at h3
  have hgrow := hht.norm_le_mul_exp_abs_im hhd hM
  obtain ⟨P, hP⟩ := hφ.exists_polynomial_of_norm_mul_le hp hω k 0 (C := M) fun z ↦ by
    have h1 := hgrow z
    simp only [hh, norm_mul, norm_pow] at h1
    rwa [pow_zero, mul_one]
  have hdeg : P.divX ≠ 0 := by
    intro h1
    refine hc ⟨P.coeff 0, fun z ↦ ?_⟩
    have h2 := P.X_mul_divX_add
    rw [h1, mul_zero, zero_add] at h2
    rw [hP z, ← h2, Polynomial.eval_C, Polynomial.coeff_C_zero]
  obtain ⟨c, R, hc0, hR⟩ := exists_le_norm_eval_of_ne_zero hdeg
  refine hfin (hφ.lintegral_normSq_mul_eq_top_of_le hp (c := (c / 2) ^ 2)
    (R := max R (2 * ‖P.coeff 0‖ / c)) (by positivity) fun x hx ↦ ?_)
  have h1 : R ≤ ‖(x : ℂ)‖ := by
    rw [Complex.norm_real]
    exact (le_max_left _ _).trans hx
  have h2 : 2 * ‖P.coeff 0‖ ≤ c * |x| := (div_le_iff₀' hc0).1 ((le_max_right _ _).trans hx)
  have h3 : c / 2 * |x| ≤ ‖ω x‖ := by
    have e : ω x = x * P.divX.eval (x : ℂ) + P.coeff 0 := by
      conv_lhs => rw [hP, ← P.X_mul_divX_add]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    have h4 := norm_sub_norm_le ((x : ℂ) * P.divX.eval (x : ℂ)) (-P.coeff 0)
    rw [sub_neg_eq_add, ← e, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h4
    nlinarith [mul_le_mul_of_nonneg_left (hR _ h1) (abs_nonneg x)]
  have h5 := pow_le_pow_left₀ (by positivity) h3 2
  rwa [mul_pow, sq_abs] at h5

/-- A polynomial has exponential type `0`. -/
private lemma isExpTypeLE_zero_eval (P : Polynomial ℂ) :
    AnalysisToolkit.IsExpTypeLE 0 fun z ↦ P.eval z := by
  have hid : AnalysisToolkit.IsExpTypeLE 0 fun z : ℂ ↦ z := fun ε hε ↦ by
    refine ⟨ε⁻¹, fun z ↦ ?_⟩
    rw [zero_add, le_inv_mul_iff₀ hε]
    linarith [Real.add_one_le_exp (ε * ‖z‖)]
  have hconst : ∀ a : ℂ, AnalysisToolkit.IsExpTypeLE 0 fun _ : ℂ ↦ a := fun a ↦
    AnalysisToolkit.isExpTypeLE_of_norm_le (C := ‖a‖) fun z ↦ by simp
  induction P using Polynomial.induction_on with
  | C a => simpa only [Polynomial.eval_C] using hconst a
  | add f g hf hg =>
    simp only [Polynomial.eval_add]
    exact hf.add hg
  | monomial n a ih =>
    have h := ih.mul hid
    rw [zero_add] at h
    have e : (fun z ↦ (Polynomial.C a * Polynomial.X ^ (n + 1)).eval z) =
        (fun z ↦ (Polynomial.C a * Polynomial.X ^ n).eval z) * fun z ↦ z := by
      funext z
      simp only [Pi.mul_apply, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X, pow_succ, mul_assoc]
    rwa [e]

/-- The space `B_1` is trivial (remark before Theorem 8.5). -/
theorem mem_dBSpace_one_iff (hφ : IsExtremal 1 φ) {F : ℂ → ℂ} :
    F ∈ dBSpace 1 φ ↔ ∃ c : ℂ, F = c • φ := by
  have hsm : ∀ g : ℂ → ℂ, Differentiable ℂ g → AEStronglyMeasurable (fun x : ℝ ↦ g x) :=
    fun g hg ↦ (continuous_comp_ofReal hg).aestronglyMeasurable
  constructor
  swap
  · rintro ⟨c, rfl⟩
    have hmem : c • φ ∈ PW 1 := Submodule.smul_mem _ c hφ.1
    have hLp : MemLp (fun x : ℝ ↦ (c • φ) x) 2 (dBMeasure 1 φ) := by
      rw [hφ.memLp_dBMeasure_iff (hsm _ hmem.1)]
      refine ((integrable_norm_rpow_of_mem_PW one_pos hφ.1).const_mul (‖c‖ ^ 2)).congr
        (.of_forall fun x ↦ ?_)
      simp only [Pi.smul_apply, norm_smul, mul_pow]
      rw [mul_left_comm (‖φ x‖ ^ ((1 : ℝ) - 2)), rpow_sub_two_mul_sq one_pos]
    refine ⟨hmem.1, hmem.2.1, hLp, fun ε hε ↦ ⟨_, hmem, hLp, ?_⟩⟩
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero, integral_zero] using hε
  rintro ⟨hFd, hFt, hF2, -⟩
  have hint : Integrable fun x : ℝ ↦ ‖φ x‖ ^ ((1 : ℝ) - 2) * ‖F x‖ ^ 2 :=
    (hφ.memLp_dBMeasure_iff (hsm F hFd)).1 hF2
  -- `F` is in `PW²`, hence bounded on `ℝ`
  have hF2' : MemLp (fun x : ℝ ↦ F x) 2 := by
    rw [memLp_two_iff_integrable_sq_norm (hsm F hFd)]
    refine hint.mono' ((hsm F hFd).norm.pow 2) ?_
    filter_upwards [hφ.ae_ne_zero] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine le_mul_of_one_le_left (sq_nonneg _) ?_
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.2 hx)
      (hφ.norm_ofReal_le_one one_pos x) (by norm_num)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x : ℝ, ‖F x‖ ≤ M := by
    have hmem : F ∈ PW 2 := ⟨hFd, hFt, by rwa [ENNReal.ofReal_ofNat]⟩
    refine ⟨(pointConst 2 * normPow 2 F) ^ (2 : ℝ)⁻¹, fun x ↦ ?_⟩
    have h1 := norm_rpow_ofReal_le_pointConst_mul two_pos hmem x
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rwa [Real.rpow_rpow_inv (norm_nonneg _) two_ne_zero] at h2
  have hgrow := hFt.norm_le_mul_exp_abs_im hFd hM
  -- `F` vanishes at the zeros of `φ`
  have hzero : ∀ z, φ z = 0 → F z = 0 ∧ deriv φ z ≠ 0 := by
    intro z hz
    refine ⟨?_, hφ.deriv_ne_zero (by norm_num) hz⟩
    have him := hφ.im_eq_zero_of_apply_eq_zero one_pos hz
    set s : ℝ := z.re
    have hzs : z = s := Complex.ext rfl (by simp [him])
    rw [hzs] at hz ⊢
    by_contra hFs
    have hderiv : HasDerivAt (fun x : ℝ ↦ φ x) (deriv φ s) s := (hφ.1.1 s).hasDerivAt.comp_ofReal
    obtain ⟨K, hK0, hK⟩ := hderiv.isBigO_sub.exists_pos
    have hFev : ∀ᶠ x : ℝ in 𝓝 s, ‖F s‖ / 2 < ‖F x‖ :=
      (continuous_comp_ofReal hFd).norm.continuousAt.eventually_const_lt
        (half_lt_self (norm_pos_iff.2 hFs))
    have hne : ∀ᶠ x : ℝ in 𝓝 s, φ x ≠ 0 → True := .of_forall fun _ _ ↦ trivial
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hK.bound.and hFev).and hne)
    have hsimple : ∀ᶠ x : ℝ in 𝓝[≠] s, φ x ≠ 0 :=
      hderiv.eventually_ne (hφ.deriv_ne_zero (by norm_num) hz)
        (c := 0)
    obtain ⟨δ', hδ', hball'⟩ := Metric.eventually_nhds_iff_ball.1
      (eventually_nhdsWithin_iff.1 hsimple)
    set r : ℝ := min δ δ' / 2 with hr
    have hr0 : 0 < r := by positivity
    have hinv : IntervalIntegrable (fun x : ℝ ↦ (x - s)⁻¹) volume s (s + r) := by
      refine IntervalIntegrable.mono_fun'
        (g := fun x ↦ K / (‖F s‖ / 2) ^ 2 * (‖φ x‖ ^ ((1 : ℝ) - 2) * ‖F x‖ ^ 2))
        (hint.const_mul _).intervalIntegrable
        (measurable_id.sub_const s).inv.aestronglyMeasurable ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
      refine .of_forall fun x hx ↦ ?_
      rw [uIoc_of_le (by linarith)] at hx
      have hxs : 0 < x - s := sub_pos.2 hx.1
      have hxball : ∀ d, r < d → x ∈ Metric.ball s d := fun d hd ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hxs]
        linarith [hx.2]
      have h1 := hball x (hxball δ (by linarith [min_le_left δ δ', hr0]))
      have h2 : φ x ≠ 0 :=
        hball' x (hxball δ' (by linarith [min_le_right δ δ', hr0])) (sub_ne_zero.1 hxs.ne')
      have h3 : ‖φ x‖ ≤ K * (x - s) := by
        have h4 := h1.1.1
        rwa [hz, sub_zero, Real.norm_of_nonneg hxs.le] at h4
      have h5 : 0 < ‖φ x‖ := norm_pos_iff.2 h2
      have h6 : (‖F s‖ / 2) ^ 2 ≤ ‖F x‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1.1.2.le 2
      have h7 : (0 : ℝ) < (‖F s‖ / 2) ^ 2 := by
        have := norm_pos_iff.2 hFs
        positivity
      have e : ‖φ x‖ ^ ((1 : ℝ) - 2) = ‖φ x‖⁻¹ := by
        rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      have h8 : (x - s)⁻¹ ≤ K * ‖φ x‖⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ h5, inv_mul_le_iff₀ hxs, mul_comm]
        exact h3
      rw [Real.norm_of_nonneg (inv_nonneg.2 hxs.le), e, div_mul_eq_mul_div, le_div_iff₀ h7,
        ← mul_assoc]
      exact mul_le_mul h8 h6 h7.le (by positivity)
    rcases intervalIntegrable_sub_inv_iff.1 hinv with h | h
    · linarith
    · exact h left_mem_uIcc
  obtain ⟨ω, hω, hFω⟩ := exists_eq_mul_of_simple_zeros hFd hφ.1.1 hzero
  obtain ⟨P, hP⟩ := hφ.exists_polynomial_of_norm_mul_le le_rfl hω 1 0 (C := M) fun z ↦ by
    have h1 := hgrow z
    rw [hFω, norm_mul, mul_comm] at h1
    rwa [pow_one, pow_zero, mul_one, Nat.cast_one, one_mul]
  have hconst : ∃ c, ∀ z, ω z = c := by
    by_contra hc
    have hlt : ∫⁻ x : ℝ, ENNReal.ofReal (‖ω x‖ ^ 2 * ‖φ x‖ ^ (1 : ℝ)) ≠ ∞ := ?_
    · refine hlt (hφ.lintegral_normSq_mul_eq_top le_rfl hω ?_ hc)
      rw [show ω = fun z ↦ P.eval z from funext hP]
      exact isExpTypeLE_zero_eval P
    · have e : (fun x : ℝ ↦ ‖φ x‖ ^ ((1 : ℝ) - 2) * ‖F x‖ ^ 2) =
          fun x : ℝ ↦ ‖ω x‖ ^ 2 * ‖φ x‖ ^ (1 : ℝ) := funext fun x ↦ by
        rw [hFω, norm_mul, mul_pow, ← mul_assoc, rpow_sub_two_mul_sq one_pos, mul_comm]
      rw [e] at hint
      exact hint.lintegral_lt_top.ne
  obtain ⟨c, hc⟩ := hconst
  refine ⟨c, funext fun z ↦ ?_⟩
  rw [hFω, hc, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **Theorem 8.5**: `B_p` is a linear space. -/
theorem dBSpace_add_smul_mem {F G : ℂ → ℂ} (hF : F ∈ dBSpace p φ) (hG : G ∈ dBSpace p φ) (c : ℂ) :
    F + c • G ∈ dBSpace p φ := by
  obtain ⟨hFd, hFt, hF2, hFa⟩ := hF
  obtain ⟨hGd, hGt, hG2, hGa⟩ := hG
  refine ⟨hFd.add (hGd.const_smul c), hFt.add (hGt.const_smul c), hF2.add (hG2.const_smul c),
    fun ε hε ↦ ?_⟩
  obtain ⟨f, hf, hf2, hfF⟩ := hFa (ε / 4) (by positivity)
  obtain ⟨g, hg, hg2, hgG⟩ := hGa (ε / (4 * (‖c‖ ^ 2 + 1))) (by positivity)
  refine ⟨f + c • g, Submodule.add_mem _ hf (Submodule.smul_mem _ c hg),
    hf2.add (hg2.const_smul c), ?_⟩
  have h := integral_normSq_add_le (hF2.sub hf2) (hG2.sub hg2) c
  have e : (fun x : ℝ ↦ ‖(F + c • G) x - (f + c • g) x‖ ^ 2) =
      fun x : ℝ ↦ ‖(F x - f x) + c * (G x - g x)‖ ^ 2 := funext fun x ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 2
    ring
  rw [e]
  refine h.trans_lt ?_
  have h1 : ‖c‖ ^ 2 * (ε / (4 * (‖c‖ ^ 2 + 1))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hgG.le (sq_nonneg ‖c‖)
  simp only [Pi.sub_apply] at h ⊢
  nlinarith

/-- **Theorem 8.5**: `B_p` is complete, so it is the closure of `PW^p ∩ L²(m_p)`. -/
theorem deBranges_complete (hp : 1 < p) (hφ : IsExtremal p φ) {f : ℕ → ℂ → ℂ}
    (hf : ∀ k, f k ∈ PW p ∧ MemLp (fun x : ℝ ↦ f k x) 2 (dBMeasure p φ))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ x : ℝ, ‖f k x - f l x‖ ^ 2 ∂dBMeasure p φ < ε) :
    ∃ F ∈ dBSpace p φ,
      Tendsto (fun k ↦ ∫ x : ℝ, ‖F x - f k x‖ ^ 2 ∂dBMeasure p φ) atTop (𝓝 0) := by
  set u : ℕ → Lp ℂ 2 (dBMeasure p φ) := fun k ↦ (hf k).2.toLp _ with hu
  have hcauchy : CauchySeq u := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hc (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [hu, norm_toLp_sub_sq]
    exact hN k hk l hl
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨K, -, hK⟩ := exists_of_tendsto_toLp hp hφ
  obtain ⟨F, hFd, hFt, hFL, -, -⟩ := hK f (fun k ↦ (hf k).1) (fun k ↦ (hf k).2) L hL
  have hF2 : MemLp (fun x : ℝ ↦ F x) 2 (dBMeasure p φ) := (Lp.memLp L).ae_eq hFL
  have hFu : hF2.toLp _ = L := by
    refine Lp.ext ?_
    filter_upwards [hF2.coeFn_toLp, hFL] with x hx hy
    rw [hx, hy]
  have hlim : Tendsto (fun k ↦ ∫ x : ℝ, ‖F x - f k x‖ ^ 2 ∂dBMeasure p φ) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := L)).sub hL).norm.pow 2
    rw [sub_self, norm_zero, zero_pow two_ne_zero] at h1
    refine h1.congr fun k ↦ ?_
    rw [← hFu, hu, norm_toLp_sub_sq]
  refine ⟨F, ⟨hFd, hFt, hF2, fun ε hε ↦ ?_⟩, hlim⟩
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hε).exists
  exact ⟨f k, (hf k).1, (hf k).2, hk⟩

/-- **Theorem 8.5**: `B_p` is complete. -/
theorem dBSpace_complete (hp : 1 < p) (hφ : IsExtremal p φ) {F : ℕ → ℂ → ℂ}
    (hF : ∀ k, F k ∈ dBSpace p φ)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ x : ℝ, ‖F k x - F l x‖ ^ 2 ∂dBMeasure p φ < ε) :
    ∃ G ∈ dBSpace p φ,
      Tendsto (fun k ↦ ∫ x : ℝ, ‖G x - F k x‖ ^ 2 ∂dBMeasure p φ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf hf2 hfF using fun k : ℕ ↦ (hF k).2.2.2 (1 / ((k : ℝ) + 1)) (by positivity)
  set u : ℕ → Lp ℂ 2 (dBMeasure p φ) := fun k ↦ (hF k).2.2.1.toLp _ with hu
  set v : ℕ → Lp ℂ 2 (dBMeasure p φ) := fun k ↦ (hf2 k).toLp _ with hv
  have huv : Tendsto (fun k ↦ u k - v k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := h0.sqrt
    rw [Real.sqrt_zero] at h1
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ Real.le_sqrt_of_sq_le ?_) h1
    rw [hu, hv, norm_toLp_sub_sq]
    exact (hfF k).le
  have hu_cauchy : CauchySeq u := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hc (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [hu, norm_toLp_sub_sq]
    exact hN k hk l hl
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hvL : Tendsto v atTop (𝓝 L) := by
    have h1 := hL.sub huv
    rw [sub_zero] at h1
    exact h1.congr fun k ↦ sub_sub_cancel _ _
  have hvc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ x : ℝ, ‖f k x - f l x‖ ^ 2 ∂dBMeasure p φ < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hvL.cauchySeq (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    have h1 := hN k hk l hl
    rw [dist_eq_norm] at h1
    have h2 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt hε.le, hv, norm_toLp_sub_sq] at h2
  obtain ⟨G, hG, hlim⟩ := deBranges_complete hp hφ (fun k ↦ ⟨hf k, hf2 k⟩) hvc
  refine ⟨G, hG, ?_⟩
  set g : Lp ℂ 2 (dBMeasure p φ) := hG.2.2.1.toLp _ with hg
  have hvg : Tendsto v atTop (𝓝 g) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := hlim.sqrt
    rw [Real.sqrt_zero] at h1
    refine h1.congr fun k ↦ ?_
    rw [← norm_toLp_sub_sq hG.2.2.1 (hf2 k), Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
  have hLg : L = g := tendsto_nhds_unique hvL hvg
  have h1 := ((tendsto_const_nhds (x := g)).sub (hLg ▸ hL)).norm.pow 2
  rw [sub_self, norm_zero, zero_pow two_ne_zero] at h1
  refine h1.congr fun k ↦ ?_
  rw [hg, hu, norm_toLp_sub_sq]

/-- **Theorem 8.5**: the functions `e_s`, `s ∈ Z(φ) ∪ {0}`, are in `B_p`, are not zero and are
orthogonal. -/
theorem dBBasis_orthogonal (hp : 1 < p) (hφ : IsExtremal p φ) {s r : ℝ}
    (hs : s = 0 ∨ φ s = 0) (hr : r = 0 ∨ φ r = 0) :
    dBBasis φ s ∈ dBSpace p φ ∧ 0 < ∫ x : ℝ, ‖dBBasis φ s x‖ ^ 2 ∂dBMeasure p φ ∧
      (s ≠ r → ∫ x : ℝ, dBBasis φ s x * starRingEnd ℂ (dBBasis φ r x) ∂dBMeasure p φ = 0) := by
  have hmem := dBBasis_mem_PW hφ hs
  have hLp := memLp_dBBasis hp hφ hs
  refine ⟨⟨hmem.1, hmem.2.1, hLp, fun ε hε ↦ ⟨_, hmem, hLp, ?_⟩⟩, dBNormSq_pos hp hφ hs,
    integral_dBBasis_mul_conj hp hφ hs hr⟩
  simpa only [sub_self, norm_zero, zero_pow two_ne_zero, integral_zero] using hε

/-- (8.10), with the explicit bound of the proof. -/
theorem IsExtremal.tsum_inv_norm_dBBasis_le (hp : 1 < p) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) :
    Summable (fun n : ℕ ↦ ((∫ x : ℝ, ‖dBBasis φ (t n) x‖ ^ 2 ∂dBMeasure p φ) * t n ^ 2)⁻¹) ∧
      ∑' n : ℕ, ((∫ x : ℝ, ‖dBBasis φ (t n) x‖ ^ 2 ∂dBMeasure p φ) * t n ^ 2)⁻¹ ≤
        (∫ x in (0 : ℝ)..t 0, x ^ 2 * ‖φ x‖ ^ p)⁻¹ := by
  exact summable_inv_dBNormSq hp hφ ht

/-- **Theorem 8.5**: the functions `e_s` span a dense subspace of `B_p`. -/
theorem dBBasis_dense (hp : 1 < p) (hφ : IsExtremal p φ) {F : ℂ → ℂ} (hF : F ∈ dBSpace p φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℝ) (c : ℝ → ℂ), (∀ s ∈ S, s = 0 ∨ φ s = 0) ∧
      ∫ x : ℝ, ‖F x - ∑ s ∈ S, c s * dBBasis φ s x‖ ^ 2 ∂dBMeasure p φ < ε := by
  classical
  obtain ⟨f, hf, hf2, hfF⟩ := hF.2.2.2 (ε / 4) (by positivity)
  obtain ⟨K, -, hK⟩ := exists_expansion hp hφ
  obtain ⟨a, ha⟩ := (hK f hf hf2).1
  have h1 : Tendsto (fun T : Finset (DBIndex φ) ↦
      ‖hf2.toLp _ - ∑ s ∈ T, a s • dBVec hp hφ s‖ ^ 2) atTop (𝓝 0) := by
    have h2 := ((tendsto_const_nhds (x := hf2.toLp _)).sub ha).norm.pow 2
    rwa [sub_self, norm_zero, zero_pow two_ne_zero] at h2
  obtain ⟨T, hT⟩ := (h1.eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity)).exists
  set c : ℝ → ℂ := fun r ↦ if h : r = 0 ∨ φ r = 0 then a ⟨r, h⟩ else 0 with hc
  set S : Finset ℝ := T.map (Function.Embedding.subtype _) with hS
  refine ⟨S, c, fun s hs ↦ ?_, ?_⟩
  · obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hs
    exact u.property
  set g : ℝ → ℂ := fun x ↦ ∑ s ∈ S, c s * dBBasis φ s x with hg
  have eg : g = fun x : ℝ ↦ ∑ s ∈ T, a s * dBBasis φ s x := funext fun x ↦ by
    rw [hg]
    simp only [hS, Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [hc, Function.Embedding.subtype_apply, dite_eq_left s.property]
  have hg2 : MemLp g 2 (dBMeasure p φ) := by
    rw [eg]
    exact memLp_finsetSum _ fun s _ ↦ (memLp_dBBasis hp hφ s.property).const_mul (a s)
  have hgv : hg2.toLp _ = ∑ s ∈ T, a s • dBVec hp hφ s := by
    refine Lp.ext ?_
    have h3 : ∀ᵐ x ∂dBMeasure p φ, ∀ s ∈ T,
        (a s • dBVec hp hφ s : Lp ℂ 2 (dBMeasure p φ)) x = a s * dBBasis φ s x := by
      refine (ae_ball_iff T.countable_toSet).2 fun s _ ↦ ?_
      filter_upwards [Lp.coeFn_smul (a s) (dBVec hp hφ s),
        (memLp_dBBasis hp hφ s.property).coeFn_toLp] with x hx hy
      rw [hx, Pi.smul_apply, smul_eq_mul, dBVec, hy]
    filter_upwards [hg2.coeFn_toLp, Lp.coeFn_fun_finsetSum T fun s ↦ a s • dBVec hp hφ s, h3]
      with x hx hy hz
    rw [hx, hy, eg]
    exact (Finset.sum_congr rfl hz).symm
  rw [← hgv, norm_toLp_sub_sq] at hT
  have h4 := integral_normSq_add_le (hF.2.2.1.sub hf2) (hf2.sub hg2) 1
  simp only [Pi.sub_apply, one_mul, norm_one, one_pow, mul_one, sub_add_sub_cancel] at h4
  change ∫ x : ℝ, ‖F x - g x‖ ^ 2 ∂dBMeasure p φ < ε
  linarith

/-- **Theorem 8.5**, axiom (H1): division by a nonreal zero. -/
theorem dBSpace_H1 (hp : 1 < p) (hφ : IsExtremal p φ) {F : ℂ → ℂ} (hF : F ∈ dBSpace p φ) {w : ℂ}
    (hw : w.im ≠ 0) (h0 : F w = 0) :
    (fun z ↦ (z - starRingEnd ℂ w) * dslope F w z) ∈ dBSpace p φ ∧
      ∫ x : ℝ, ‖((x : ℂ) - starRingEnd ℂ w) * dslope F w x‖ ^ 2 ∂dBMeasure p φ =
        ∫ x : ℝ, ‖F x‖ ^ 2 ∂dBMeasure p φ := by
  have hp0 : 0 < p := one_pos.trans hp
  set G : ℂ → ℂ := fun z ↦ (z - starRingEnd ℂ w) * dslope F w z with hG
  have hxw : ∀ x : ℝ, (x : ℂ) ≠ w := fun x h ↦ hw (by rw [← h, Complex.ofReal_im])
  have hxw' : ∀ x : ℝ, ‖(x : ℂ) - starRingEnd ℂ w‖ = ‖(x : ℂ) - w‖ := fun x ↦ by
    rw [← RCLike.norm_conj ((x : ℂ) - w), map_sub, Complex.conj_ofReal]
  have hds : ∀ g : ℂ → ℂ, g w = 0 → ∀ x : ℝ,
      ‖((x : ℂ) - starRingEnd ℂ w) * dslope g w x‖ = ‖g x‖ := by
    intro g hg x
    have h1 := sub_smul_dslope g w x
    rw [hg, sub_zero, smul_eq_mul] at h1
    rw [norm_mul, hxw', ← norm_mul, h1]
  have hnorm : ∀ x : ℝ, ‖G x‖ = ‖F x‖ := hds F h0
  have hFd : Differentiable ℂ F := hF.1
  have hsd : Differentiable ℂ (dslope F w) := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 hFd.differentiableOn)
  have hGd : Differentiable ℂ G := (differentiable_id.sub_const _).mul hsd
  have hGt : AnalysisToolkit.IsExpTypeLE Real.pi G := by
    have e : G = F + (w - starRingEnd ℂ w) • dslope F w := funext fun z ↦ by
      have h1 := sub_smul_dslope F w z
      rw [h0, sub_zero, smul_eq_mul] at h1
      simp only [hG, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h1]
      ring
    rw [e]
    exact hF.2.1.add ((hF.2.1.dslope hFd w).const_smul _)
  have hG2 : MemLp (fun x : ℝ ↦ G x) 2 (dBMeasure p φ) :=
    hF.2.2.1.of_le (continuous_comp_ofReal hGd).aestronglyMeasurable
      (.of_forall fun x ↦ (hnorm x).le)
  refine ⟨⟨hGd, hGt, hG2, fun ε hε ↦ ?_⟩, ?_⟩
  swap
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change ‖G x‖ ^ 2 = ‖F x‖ ^ 2
    rw [hnorm]
  obtain ⟨f, hf2, hf, hlim⟩ := exists_seq_of_mem_dBSpace hF
  have hφw : φ w ≠ 0 := fun h ↦ hw (hφ.im_eq_zero_of_apply_eq_zero hp0 h)
  have hφ2 : MemLp (fun x : ℝ ↦ φ x) 2 (dBMeasure p φ) := by
    have h1 := memLp_dBBasis hp hφ (s := 0) (Or.inl rfl)
    have e : dBBasis φ 0 = φ := funext fun z ↦ by simp [dBBasis]
    rwa [e] at h1
  -- the values at `w` of the approximating functions tend to `0`
  have hfw : Tendsto (fun n ↦ f n w) atTop (𝓝 0) := by
    obtain ⟨K', -, hK'⟩ := exists_of_tendsto_toLp hp hφ
    obtain ⟨H, hHd, -, hHL, hHt, -⟩ := hK' f hf hf2 _ hlim
    have h3 : H = F := hφ.eq_of_ae_eq_dBMeasure hHd hFd (by
      filter_upwards [hHL, hF.2.2.1.coeFn_toLp] with x hx hy
      exact hx.symm.trans hy)
    have h5 := hHt w
    rwa [h3, h0] at h5
  set d : ℕ → ℂ := fun n ↦ f n w / φ w with hd
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have h1 := hfw.div_const (φ w)
    rwa [zero_div] at h1
  set g : ℕ → ℂ → ℂ := fun n ↦ f n - d n • φ with hg
  have hgmem : ∀ n, g n ∈ PW p := fun n ↦
    Submodule.sub_mem _ (hf n) (Submodule.smul_mem _ _ hφ.1)
  have hg2 : ∀ n, MemLp (fun x : ℝ ↦ g n x) 2 (dBMeasure p φ) := fun n ↦
    (hf2 n).sub (hφ2.const_smul (d n))
  have hgw : ∀ n, g n w = 0 := fun n ↦ by
    simp only [hg, hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hφw, sub_self]
  have hglim : Tendsto (fun n ↦ (hg2 n).toLp _) atTop (𝓝 (hF.2.2.1.toLp _)) := by
    have h1 := hlim.sub (hd0.smul_const (hφ2.toLp _))
    rw [zero_smul, sub_zero] at h1
    refine h1.congr fun n ↦ ?_
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_sub]
    rfl
  have hint : Tendsto (fun n ↦ ∫ x : ℝ, ‖F x - g n x‖ ^ 2 ∂dBMeasure p φ) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := hF.2.2.1.toLp _)).sub hglim).norm.pow 2
    rw [sub_self, norm_zero, zero_pow two_ne_zero] at h1
    exact h1.congr fun n ↦ norm_toLp_sub_sq _ _
  obtain ⟨n, hn⟩ := (hint.eventually_lt_const hε).exists
  set g' : ℂ → ℂ := fun z ↦ (z - starRingEnd ℂ w) * dslope (g n) w z with hg'
  have hg'mem : g' ∈ PW p :=
    AnalysisToolkit.sub_mul_dslope_mem_paleyWienerLp (hgmem n) (hgw n) _
  have hg'2 : MemLp (fun x : ℝ ↦ g' x) 2 (dBMeasure p φ) :=
    (hg2 n).of_le (continuous_comp_ofReal hg'mem.1).aestronglyMeasurable
      (.of_forall fun x ↦ (hds (g n) (hgw n) x).le)
  refine ⟨g', hg'mem, hg'2, lt_of_eq_of_lt (integral_congr_ae (.of_forall fun x ↦ ?_)) hn⟩
  have h1 := sub_smul_dslope F w x
  have h2 := sub_smul_dslope (g n) w x
  rw [h0, sub_zero, smul_eq_mul] at h1
  rw [hgw, sub_zero, smul_eq_mul] at h2
  have h3 : ((x : ℂ) - w) * (G x - g' x) = ((x : ℂ) - starRingEnd ℂ w) * (F x - g n x) := by
    rw [← h1, ← h2]
    simp only [hG, hg']
    ring
  have h4 := congrArg norm h3
  rw [norm_mul, norm_mul, hxw'] at h4
  change ‖G x - g' x‖ ^ 2 = ‖F x - g n x‖ ^ 2
  rw [mul_left_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hxw x))) h4]

/-- **Theorem 8.5**, axiom (H2): point evaluations are continuous (at every point). -/
theorem dBSpace_H2 (hp : 1 < p) (hφ : IsExtremal p φ) (w : ℂ) :
    ∃ C : ℝ, ∀ F ∈ dBSpace p φ, ‖F w‖ ^ 2 ≤ C * ∫ x : ℝ, ‖F x‖ ^ 2 ∂dBMeasure p φ := by
  obtain ⟨K, -, hK⟩ := exists_bound_dBSpace hp hφ
  set B : ℝ := Real.exp Real.pi * (1 + ‖w‖) ^ 2 * Real.exp (Real.pi * |w.im|) with hB
  refine ⟨(B * K) ^ 2, fun F hF ↦ ?_⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hK F hF w) 2
  rwa [← hB, ← mul_assoc, mul_pow, norm_toLp_sq] at h1

/-- **Theorem 8.5**, axiom (H3): the reflection `F*(z) = conj F(conj z)`. -/
theorem dBSpace_H3 {F : ℂ → ℂ} (hF : F ∈ dBSpace p φ) :
    (fun z ↦ starRingEnd ℂ (F (starRingEnd ℂ z))) ∈ dBSpace p φ ∧
      ∫ x : ℝ, ‖starRingEnd ℂ (F (starRingEnd ℂ (x : ℂ)))‖ ^ 2 ∂dBMeasure p φ =
        ∫ x : ℝ, ‖F x‖ ^ 2 ∂dBMeasure p φ := by
  obtain ⟨hFd, hFt, hF2, hFa⟩ := hF
  have hstar : ∀ g : ℂ → ℂ, MemLp (fun x : ℝ ↦ g x) 2 (dBMeasure p φ) →
      MemLp (fun x : ℝ ↦ starRingEnd ℂ (g (starRingEnd ℂ (x : ℂ)))) 2 (dBMeasure p φ) := by
    intro g hg
    simp only [Complex.conj_ofReal]
    exact hg.star
  have hnorm : ∀ x : ℝ, ‖starRingEnd ℂ (F (starRingEnd ℂ (x : ℂ)))‖ = ‖F x‖ := fun x ↦ by
    rw [Complex.conj_ofReal, RCLike.norm_conj]
  refine ⟨⟨fun z ↦ ?_, hFt.conj_conj, hstar F hF2, fun ε hε ↦ ?_⟩, by simp only [hnorm]⟩
  · exact differentiableAt_conj_conj_iff.2 (hFd (starRingEnd ℂ z))
  obtain ⟨f, hf, hf2, hfF⟩ := hFa ε hε
  refine ⟨_, AnalysisToolkit.conj_conj_mem_paleyWienerLp hf, hstar f hf2, ?_⟩
  have e : ∀ x : ℝ, ‖starRingEnd ℂ (F (starRingEnd ℂ (x : ℂ))) -
      starRingEnd ℂ (f (starRingEnd ℂ (x : ℂ)))‖ = ‖F x - f x‖ := fun x ↦ by
    rw [← map_sub, RCLike.norm_conj, Complex.conj_ofReal]
  simpa only [e] using hfF

/-- **Theorem 8.6**, corrected: `∑ 1 / (|φ(μ_n)|^p n⁴) < ∞`, `μ_n` the midpoints between the zeros.
The paper has `n²`, which is false: `IsExtremal.not_summable_midpoint`. -/
theorem IsExtremal.summable_midpoint (hp : 1 < p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t) :
    Summable fun n : ℕ ↦
      (‖φ ((t n + t (n + 1)) / 2 : ℝ)‖ ^ p * ((n : ℝ) + 1) ^ 4)⁻¹ := by
  have : 0 < p := one_pos.trans hp
  obtain ⟨C, hC, hbound⟩ := hφ.exists_dBNormSq_le_midpoint hp ht
  obtain ⟨L, hL, hgap⟩ := hφ.exists_zeroSeq_le hp.le ht
  have htpos : ∀ n, 0 < t n := fun n ↦ ht.2.1.trans_le (ht.1.monotone (Nat.zero_le n))
  refine (summable_nat_add_iff 1).1 ?_
  have h810 := (summable_nat_add_iff 1).2 (summable_inv_dBNormSq hp hφ ht).1
  refine Summable.of_nonneg_of_le (fun n ↦ inv_nonneg.2 (mul_nonneg
    (Real.rpow_nonneg (norm_nonneg _) _) (by positivity))) (fun n ↦ ?_)
    (h810.mul_left (C * (4 * L ^ 2) ^ 2))
  set m := n + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 n
  set μ : ℝ := (t m + t (m + 1)) / 2 with hμ
  set a : ℝ := ‖φ μ‖ ^ p
  set N : ℝ := dBNormSq p φ (t m)
  have hNpos : 0 < N := dBNormSq_pos hp hφ (Or.inr ((ht.2.2.2 _).2 ⟨m, Or.inl rfl⟩))
  obtain ⟨hapos, h1⟩ := hbound m hm1
  change 0 < a at hapos
  change N ≤ C * μ ^ 2 * a at h1
  set k : ℝ := (m : ℝ) + 1
  have hk0 : 0 < k := by positivity
  have htm : t m ≤ 2 * L * k := by
    have h2 := (hgap m).2
    nlinarith [hL.le, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hμk : μ ≤ 2 * L * k := by
    have h2 := (hgap (m + 1)).2
    have h3 := ht.1.monotone (Nat.le_succ m)
    push_cast at h2
    simp only [Nat.succ_eq_add_one] at h3
    nlinarith [hL.le, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hμ0 : 0 ≤ μ := by
    have h2 := htpos m
    have h3 := htpos (m + 1)
    positivity
  have h4 : N * t m ^ 2 ≤ C * (4 * L ^ 2) ^ 2 * (a * k ^ 4) := by
    have h5 : μ ^ 2 ≤ (2 * L * k) ^ 2 := pow_le_pow_left₀ hμ0 hμk 2
    have h6 : t m ^ 2 ≤ (2 * L * k) ^ 2 := pow_le_pow_left₀ (htpos m).le htm 2
    have h7 : N ≤ C * (2 * L * k) ^ 2 * a :=
      h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hC.le) hapos.le)
    refine (mul_le_mul h7 h6 (sq_nonneg _)
      (mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) hapos.le)).trans_eq ?_
    ring
  have h8 : 0 < N * t m ^ 2 := mul_pos hNpos (pow_pos (htpos m) 2)
  change (a * k ^ 4)⁻¹ ≤ C * (4 * L ^ 2) ^ 2 * (N * t m ^ 2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ h8, inv_mul_le_iff₀ (mul_pos hapos (pow_pos hk0 4))]
  exact h4.trans_eq (by ring)

/-- The series (8.12) of the paper, with `n²`, diverges for every `p`. -/
theorem IsExtremal.not_summable_midpoint (hp : 1 ≤ p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t) :
    ¬ Summable fun n : ℕ ↦
      (‖φ ((t n + t (n + 1)) / 2 : ℝ)‖ ^ p * ((n : ℝ) + 1) ^ 2)⁻¹ := by
  intro hsum
  have hp0 : 0 < p := one_pos.trans_le hp
  set μ : ℕ → ℝ := fun n ↦ (t n + t (n + 1)) / 2 with hμ
  obtain ⟨σ, hσ, hsep⟩ := hφ.uniformlyDiscrete (by linarith)
  have hzero : ∀ n, t n ∈ realZeros φ := fun n ↦ (ht.2.2.2 _).2 ⟨n, Or.inl rfl⟩
  have hgap : ∀ n m, n < m → σ ≤ t m - t n := fun n m h ↦ by
    have h1 : σ ≤ |t m - t n| := hsep (hzero m) (hzero n) (ht.1 h).ne'
    rwa [abs_of_pos (sub_pos.2 (ht.1 h))] at h1
  have hμmono : StrictMono μ := fun n m h ↦ by
    have h1 := ht.1 h
    have h2 := ht.1 (Nat.add_lt_add_right h 1)
    simp only [hμ]
    linarith
  have hμsep : (range μ).Pairwise fun a b ↦ σ ≤ |a - b| := by
    have key : ∀ n m, n < m → σ ≤ μ m - μ n := fun n m h ↦ by
      have h1 := hgap n m h
      have h2 := hgap (n + 1) (m + 1) (Nat.add_lt_add_right h 1)
      simp only [hμ]
      linarith
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hne
    rcases lt_trichotomy n m with h | h | h
    · rw [abs_sub_comm]
      exact (key n m h).trans (le_abs_self _)
    · exact absurd (congrArg μ h) hne
    · exact (key m n h).trans (le_abs_self _)
  set a : ℕ → ℝ := fun n ↦ ‖φ (μ n)‖ ^ p
  have hapos : ∀ n, 0 < a n := by
    intro n
    refine Real.rpow_pos_of_pos (norm_pos_iff.2 fun h0 ↦ ?_) _
    have h1 : μ n ∈ Ioo (t n) (t (n + 1)) := by
      have h2 := ht.1 n.lt_add_one
      constructor <;> simp only [hμ] <;> linarith
    obtain ⟨m, hm | hm⟩ := (ht.2.2.2 _).1 h0
    · have hm' : μ n = t m := by exact_mod_cast hm
      rw [hm'] at h1
      have h3 := ht.1.lt_iff_lt.1 h1.1
      have h4 := ht.1.lt_iff_lt.1 h1.2
      omega
    · have hm' : μ n = -t m := by exact_mod_cast hm
      have h3 : 0 < t m := ht.2.1.trans_le (ht.1.monotone (Nat.zero_le m))
      have h4 : 0 < t n := ht.2.1.trans_le (ht.1.monotone (Nat.zero_le n))
      linarith [h1.1]
  have hasum : Summable a := by
    have hfin : ∫⁻ x : ℝ, ‖φ x‖ₑ ^ p ≠ ∞ := by
      have h1 := (integrable_norm_rpow_of_mem_PW hp0 hφ.1).lintegral_lt_top.ne
      simpa only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le] using h1
    have h := hφ.1.2.1.tsum_enorm_rpow_le_lintegral hφ.1.1 hp0 hσ hμsep
    have h' := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
    rw [tsum_range (fun x : ℝ ↦ ‖φ x‖ₑ ^ p) hμmono.injective] at h'
    refine (ENNReal.summable_toReal h').congr fun n ↦ ?_
    rw [← ENNReal.toReal_rpow, toReal_eNorm]
  have h1 : Summable fun n : ℕ ↦ 2 / ((n : ℝ) + 1) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (hasum.add hsum)
    have h2 := hapos n
    have : (0 : ℝ) < n + 1 := by positivity
    have h4 : a n + (a n * ((n : ℝ) + 1) ^ 2)⁻¹ - 2 / ((n : ℝ) + 1) =
        (a n * ((n : ℝ) + 1) - 1) ^ 2 / (a n * ((n : ℝ) + 1) ^ 2) := by
      field_simp
      ring
    have h5 : 0 ≤ (a n * ((n : ℝ) + 1) - 1) ^ 2 / (a n * ((n : ℝ) + 1) ^ 2) := by positivity
    change 2 / ((n : ℝ) + 1) ≤ a n + (a n * ((n : ℝ) + 1) ^ 2)⁻¹
    linarith
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
  refine (h1.mul_left 2⁻¹).congr fun n ↦ ?_
  push_cast
  ring

end PointEval
