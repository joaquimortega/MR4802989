/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.DeBrangesBasis

/-!
# The values of an extremal function at the midpoints between its zeros

The estimate `‖e_{t_n}‖² ≤ C μ_n² |φ(μ_n)|^p` behind Theorem 8.6.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-! ### Theorem 8.6 -/

/-- The zeros of `φ` have bounded gaps, and `t_n ≤ L (n + 1)`. -/
lemma IsExtremal.exists_zeroSeq_le (hp : 1 ≤ p) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) :
    ∃ L : ℝ, 0 < L ∧ ∀ n, t (n + 1) - t n ≤ L ∧ t n ≤ L * (n + 1) := by
  obtain ⟨L, hL, hdense⟩ := hφ.uniformlyDense hp
  have htpos : ∀ n, 0 < t n := fun n ↦ ht.2.1.trans_le (ht.1.monotone (Nat.zero_le n))
  -- an interval without zeros is not longer than `L`
  have key : ∀ u v : ℝ, (∀ s, u < s → s < v → φ s ≠ 0) → v - u ≤ L := by
    intro u v h
    by_contra! hlt
    obtain ⟨s, hs, hs1, hs2⟩ := hdense (u + (v - u - L) / 2)
    exact h s (by linarith) (by linarith) hs
  have h0 : t 0 - -t 0 ≤ L := by
    refine key _ _ fun s hs1 hs2 hs ↦ ?_
    obtain ⟨m, hm | hm⟩ := (ht.2.2.2 _).1 hs
    · have hm' : s = t m := by exact_mod_cast hm
      linarith [ht.1.monotone (Nat.zero_le m)]
    · have hm' : s = -t m := by exact_mod_cast hm
      linarith [ht.1.monotone (Nat.zero_le m)]
  have hgap : ∀ n, t (n + 1) - t n ≤ L := by
    intro n
    refine key _ _ fun s hs1 hs2 hs ↦ ?_
    obtain ⟨m, hm | hm⟩ := (ht.2.2.2 _).1 hs
    · have hm' : s = t m := by exact_mod_cast hm
      rw [hm', ht.1.lt_iff_lt] at hs1 hs2
      omega
    · have hm' : s = -t m := by exact_mod_cast hm
      linarith [htpos n, htpos m]
  refine ⟨L, hL, fun n ↦ ⟨hgap n, ?_⟩⟩
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, mul_one]
    linarith [htpos 0]
  | succ n ih =>
    have h1 := hgap n
    push_cast
    linarith

/-- A function `ψ` with simple separated real zeros: `|ψ(x₀)|^p` is bounded by the integral of
`|ψ|^p` over `σ/4 ≤ |x - x₀| ≤ 3σ/8`. -/
private lemma rpow_le_integral_of_symmetrization {ψ : ℂ → ℂ} (hp : 0 < p)
    (hψ : Differentiable ℂ ψ) (ht : AnalysisToolkit.IsExpTypeLE Real.pi ψ)
    (hz : ∀ z, ψ z = 0 → z.im = 0) {η x₀ : ℝ} {m : ℕ} (hη : 0 < η)
    (hm : ∀ a : ℝ, zeroCount ψ (Icc a (a + η)) ≤ m) (hx₀ : ∀ s ∈ realZeros ψ, η ≤ |x₀ - s|)
    {u v : ℝ} (huv : u ≤ v) (hu : 0 ≤ u) (hv : v ≤ η / 2) :
    (v - u) * (2 * ((2 / Real.pi) ^ (2 * m)) ^ (p / 2)) * ‖ψ x₀‖ ^ p ≤
      ∫ y in u..v, (‖ψ ((x₀ - y : ℝ) : ℂ)‖ ^ p + ‖ψ ((x₀ + y : ℝ) : ℂ)‖ ^ p) := by
  set c : ℝ := (2 / Real.pi) ^ (2 * m)
  have hc0 : 0 ≤ c := by positivity
  have hcont : ∀ g : ℝ → ℝ, Continuous g → Continuous fun y ↦ ‖ψ (g y)‖ ^ p := fun g hg ↦
    (hψ.continuous.comp (Complex.continuous_ofReal.comp hg)).norm.rpow_const
      fun _ ↦ Or.inr hp.le
  have hint : IntervalIntegrable
      (fun y ↦ ‖ψ ((x₀ - y : ℝ) : ℂ)‖ ^ p + ‖ψ ((x₀ + y : ℝ) : ℂ)‖ ^ p) volume u v :=
    ((hcont _ (continuous_const.sub continuous_id)).add
      (hcont _ (continuous_const.add continuous_id))).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on huv
    (intervalIntegrable_const (c := 2 * c ^ (p / 2) * ‖ψ x₀‖ ^ p)) hint fun y hy ↦ ?_
  · rw [intervalIntegral.integral_const, smul_eq_mul] at h
    exact le_of_eq_of_le (by ring) h
  have hy0 : 0 ≤ y := hu.trans hy.1
  have h1 := symmetrization_lower_bound hψ ht hz hη hm hx₀ (y := y)
    (by rw [abs_of_nonneg hy0]; exact hy.2.trans hv)
  set A : ℝ := ‖ψ ((x₀ - y : ℝ) : ℂ)‖
  set B : ℝ := ‖ψ ((x₀ + y : ℝ) : ℂ)‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have h2 : c ^ (p / 2) * ‖ψ x₀‖ ^ p ≤ A ^ (p / 2) * B ^ (p / 2) := by
    have h3 := Real.rpow_le_rpow (by positivity) h1 (half_pos hp).le
    rw [Real.mul_rpow hc0 (sq_nonneg _), Real.mul_rpow hA hB] at h3
    have e : (‖ψ x₀‖ ^ 2) ^ (p / 2) = ‖ψ x₀‖ ^ p := by
      rw [← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
    rwa [e] at h3
  have hsq : ∀ X : ℝ, 0 ≤ X → X ^ p = (X ^ (p / 2)) ^ 2 := fun X hX ↦ by
    rw [← Real.rpow_mul_natCast hX, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
  rw [hsq A hA, hsq B hB]
  nlinarith [sq_nonneg (A ^ (p / 2) - B ^ (p / 2))]

/-- `|φ(x)| = |x - a| |φ(x) / (x - a)|` for a zero `a` of `φ`. -/
private lemma norm_ofReal_eq_mul_dslope {a : ℝ} (hφa : φ a = 0) (x : ℝ) :
    ‖φ x‖ = |x - a| * ‖dslope φ a x‖ := by
  have h1 := sub_smul_dslope φ (a : ℂ) x
  rw [hφa, sub_zero, smul_eq_mul] at h1
  rw [← h1, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The zeros of `φ / (z - a)`, for a zero `a` of `φ`, are the other zeros of `φ`. -/
private lemma dslope_eq_zero (hp : 1 ≤ p) (hφ : IsExtremal p φ) {a : ℝ} (hφa : φ a = 0) {z : ℂ}
    (hz : dslope φ a z = 0) : φ z = 0 ∧ z ≠ a := by
  have hza : z ≠ a := by
    rintro rfl
    rw [dslope_same] at hz
    exact hφ.deriv_ne_zero (by linarith) hφa hz
  have h1 := sub_smul_dslope φ (a : ℂ) z
  rw [hz, smul_zero, hφa, sub_zero] at h1
  exact ⟨h1.symm, hza⟩

/-- `φ / (z - a)` has at most one zero in an interval shorter than the separation of `Z(φ)`. -/
private lemma zeroCount_dslope_le (hp : 1 ≤ p) (hφ : IsExtremal p φ) {a σ : ℝ}
    (hsep : IsSeparated σ (realZeros φ))
    (hσ : 0 < σ) (hφa : φ a = 0) (c : ℝ) : zeroCount (dslope φ a) (Icc c (c + 3 * σ / 4)) ≤ 1 := by
  have : 0 < p := one_pos.trans_le hp
  set ψ : ℂ → ℂ := dslope φ a
  have hψd : Differentiable ℂ ψ := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 hφ.1.1.differentiableOn)
  have hψZ : ∀ s ∈ realZeros ψ, s ∈ realZeros φ ∧ s ≠ a := fun s hs ↦
    have h := dslope_eq_zero hp hφ hφa hs
    ⟨h.1, fun e ↦ h.2 (by rw [e])⟩
  set η : ℝ := 3 * σ / 4 with hη
  set S : Set ℝ := {s : ℝ | s ∈ Icc c (c + η) ∧ ψ s = 0}
  have hsub : S.Subsingleton := by
    intro x hx y hy
    by_contra hxy
    have h1 := hsep (hψZ x hx.2).1 (hψZ y hy.2).1 hxy
    have h2 : |x - y| ≤ η := abs_le.2
      ⟨by linarith [hx.1.1, hy.1.2], by linarith [hx.1.2, hy.1.1]⟩
    rw [hη] at h2
    linarith
  have horder : ∀ s ∈ S, analyticOrderNatAt ψ s = 1 := by
    intro s hs
    have hsφ := hψZ s hs.2
    have : (s : ℂ) - a ≠ 0 := sub_ne_zero.2 (Complex.ofReal_injective.ne hsφ.2)
    have hder : deriv ψ s ≠ 0 := by
      intro h0
      have e : φ = fun z ↦ (z - a) * ψ z := funext fun z ↦ by
        have h1 := sub_smul_dslope φ (a : ℂ) z
        rw [hφa, sub_zero, smul_eq_mul] at h1
        exact h1.symm
      have h2 := ((hasDerivAt_id (s : ℂ)).sub_const (a : ℂ)).mul (hψd s).hasDerivAt
      rw [h0, mul_zero, add_zero, one_mul, hs.2] at h2
      have h3 : deriv φ s = 0 := by
        conv_lhs => rw [e]
        exact h2.deriv
      exact hφ.deriv_ne_zero (by linarith) hsφ.1 h3
    have h4 := (hψd.analyticAt s).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hder
    rw [show (fun z ↦ ψ z - ψ s) = ψ by simp [hs.2]] at h4
    rw [analyticOrderNatAt, h4]
    rfl
  unfold zeroCount
  change ∑ᶠ s ∈ S, analyticOrderNatAt ψ s ≤ 1
  rcases hsub.eq_empty_or_singleton with h | ⟨s, h⟩
  · rw [h, finsum_mem_empty]
    exact zero_le_one
  · rw [h, finsum_mem_singleton]
    exact (horder s (h ▸ rfl)).le

/-- `∫ Ψ = 2 ∫_a^b Ψ` (Lemma 3.3 (b)). -/
private lemma integral_psiFun_eq (hp : 0 < p) (hφ : IsExtremal p φ) {a b : ℝ} (hφa : φ a = 0)
    (hφb : φ b = 0) (hab : a < b) :
    Integrable (psiFun p φ a b) ∧
      ∫ x, psiFun p φ a b x = 2 * ∫ x in Ioo a b, psiFun p φ a b x := by
  have hp0 := hp
  set Ψ : ℝ → ℝ := psiFun p φ a b with hΨ
  have h33 := hφ.integral_mul_sq_div_eq_zero hp0 hφa hφb hab.ne
  set q : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ p * (x ^ 2 / ((x - a) * (x - b))) with hq
  have hΨq : ∀ x, Ψ x = |q x| := fun x ↦ by
    simp only [hΨ, psiFun, hq]
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (sq_nonneg x), mul_div_assoc]
  have hΨint : Integrable Ψ := h33.1.abs.congr (.of_forall fun x ↦ (hΨq x).symm)
  have hIoo : ∫ x, Ψ x = 2 * ∫ x in Ioo a b, Ψ x := by
    have e : ∀ x, Ψ x = q x + 2 * (Ioo a b).indicator Ψ x := fun x ↦ by
      by_cases hx : x ∈ Ioo a b
      · have h1 : q x ≤ 0 := by
          refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg _) _)
            (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_)
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx.1.le) (sub_nonpos.2 hx.2.le)
        rw [indicator_of_mem hx, hΨq, abs_of_nonpos h1]
        ring
      · have h1 : 0 ≤ q x := by
          refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (div_nonneg (sq_nonneg _) ?_)
          rcases le_or_gt x a with h | h
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (by linarith)
          have h2 : b ≤ x := le_of_not_gt fun h3 ↦ hx ⟨h, h3⟩
          exact mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 h2)
        rw [indicator_of_notMem hx, hΨq, abs_of_nonneg h1, mul_zero, add_zero]
    have hi := (hΨint.indicator (measurableSet_Ioo (a := a) (b := b))).const_mul 2
    conv_lhs => rw [show Ψ = fun x ↦ q x + 2 * (Ioo a b).indicator Ψ x from funext e]
    rw [integral_add h33.1 hi, h33.2, zero_add, integral_const_mul,
      integral_indicator measurableSet_Ioo]
  exact ⟨hΨint, hIoo⟩

/-- `|φ(x) / (x - a)|^p` near a zero `a` is at most a constant times `∫ Ψ / a²`. -/
private lemma rpow_dslope_le (hp : 1 < p) (hφ : IsExtremal p φ) {a b σ L : ℝ}
    (hsep : IsSeparated σ (realZeros φ))
    (hσ : 0 < σ) (hφa : φ a = 0) (hφb : φ b = 0) (hgab : σ ≤ b - a) (hLab : b - a ≤ L)
    (haσ : σ ≤ a) {x₀ : ℝ} (hx₀ : |x₀ - a| ≤ σ / 8) :
    ‖dslope φ a x₀‖ ^ p ≤ 4 * (L + σ) /
      (σ / 8 * (2 * ((2 / Real.pi) ^ (2 * 1)) ^ (p / 2)) * (σ / 8) ^ (p - 1) * a ^ 2) *
        ∫ x, psiFun p φ a b x := by
  have hp0 : 0 < p := one_pos.trans hp
  have ha0 : 0 < a := hσ.trans_le haσ
  have hab : a < b := by linarith
  have hL : 0 < L := by linarith
  set ψ : ℂ → ℂ := dslope φ a
  set Ψ : ℝ → ℝ := psiFun p φ a b with hΨ
  set I : ℝ := ∫ x, Ψ x
  set c₁ : ℝ := (σ / 8) * (2 * ((2 / Real.pi) ^ (2 * 1)) ^ (p / 2)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set A : ℝ := (σ / 8) ^ (p - 1)
  have hA0 : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x ↦ div_nonneg
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)) (by positivity)
  have hΨint : Integrable Ψ := (integral_psiFun_eq hp0 hφ hφa hφb hab).1
  have hφψ : ∀ x : ℝ, ‖φ x‖ = |x - a| * ‖ψ x‖ := fun x ↦ norm_ofReal_eq_mul_dslope hφa x
  have hψd : Differentiable ℂ ψ := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 hφ.1.1.differentiableOn)
  have hψt : AnalysisToolkit.IsExpTypeLE Real.pi ψ := hφ.1.2.1.dslope hφ.1.1 _
  have hψim : ∀ z, ψ z = 0 → z.im = 0 := fun z hz ↦
    hφ.im_eq_zero_of_apply_eq_zero hp0 (dslope_eq_zero hp.le hφ hφa hz).1
  have hψZ : ∀ s ∈ realZeros ψ, s ∈ realZeros φ ∧ s ≠ a := fun s hs ↦
    have h := dslope_eq_zero hp.le hφ hφa hs
    ⟨h.1, fun e ↦ h.2 (by rw [e])⟩
  set η : ℝ := 3 * σ / 4 with hη
  have hη0 : 0 < η := by positivity
  have hcount : ∀ c : ℝ, zeroCount ψ (Icc c (c + η)) ≤ 1 :=
    zeroCount_dslope_le hp.le hφ hsep hσ hφa
  have hψp : Continuous fun x : ℝ ↦ ‖ψ x‖ ^ p :=
    (continuous_comp_ofReal hψd).norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hx₀' := abs_le.1 hx₀
  have h1 : ∀ s ∈ realZeros ψ, η ≤ |x₀ - s| := by
    intro s hs
    have h2 := hsep (hψZ s hs).1 hφa (hψZ s hs).2
    rcases le_abs.1 h2 with h | h
    · rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      rw [hη]
      linarith [hx₀'.2]
    · refine le_trans ?_ (le_abs_self _)
      rw [hη]
      linarith [hx₀'.1]
  have h3 := rpow_le_integral_of_symmetrization (p := p) hp0 hψd hψt hψim hη0 hcount h1
    (u := σ / 4) (v := 3 * σ / 8) (by linarith) (by positivity) (by rw [hη]; linarith)
  rw [show 3 * σ / 8 - σ / 4 = σ / 8 by ring, ← hc₁] at h3
  set W : ℝ := 4 * (L + σ) / (A * a ^ 2) with hW
  have hW0 : 0 ≤ W := by
    have : 0 < L + σ := by positivity
    positivity
  have hpt : ∀ x : ℝ, σ / 8 ≤ |x - a| → |x - a| ≤ σ / 2 → ‖ψ x‖ ^ p ≤ W * Ψ x := by
    intro x h4 h5
    have h6 := abs_le.1 h5
    have h7 : a / 2 ≤ x := by linarith [h6.1]
    have hxa : 0 < |x - a| := lt_of_lt_of_le (by positivity) h4
    have hxb : 0 < |x - b| := by
      refine abs_pos.2 (sub_ne_zero.2 fun h ↦ ?_)
      rw [h, abs_of_pos (sub_pos.2 hab)] at h5
      linarith
    have hxbL : |x - b| ≤ L + σ := abs_le.2 ⟨by linarith [h6.1], by linarith [h6.2]⟩
    have e : Ψ x = ‖ψ x‖ ^ p * |x - a| ^ (p - 1) * x ^ 2 / |x - b| := by
      have e1 : |x - a| ^ p = |x - a| ^ (p - 1) * |x - a| := by
        rw [← Real.rpow_add_one hxa.ne', sub_add_cancel]
      simp only [hΨ, psiFun, hφψ x]
      rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _), e1]
      field_simp
    have h8 : A ≤ |x - a| ^ (p - 1) :=
      Real.rpow_le_rpow (by positivity) h4 (by linarith)
    have h9 : a ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    have h10 : A * a ^ 2 * ‖ψ x‖ ^ p ≤ 4 * (L + σ) * Ψ x := by
      have h11 : Ψ x * |x - b| = ‖ψ x‖ ^ p * |x - a| ^ (p - 1) * x ^ 2 := by
        rw [e, div_mul_cancel₀ _ hxb.ne']
      have h12 : ‖ψ x‖ ^ p * A * a ^ 2 ≤ ‖ψ x‖ ^ p * |x - a| ^ (p - 1) * (4 * x ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h8 (Real.rpow_nonneg (norm_nonneg _) _)) h9
          (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (abs_nonneg _) _))
      have h13 := mul_le_mul_of_nonneg_left hxbL (hΨ0 x)
      nlinarith
    rw [hW, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hA0 (pow_pos ha0 2)), mul_comm]
    exact h10
  have hiΨ1 : Integrable fun y ↦ Ψ (x₀ - y) := hΨint.comp_sub_left x₀
  have hiΨ2 : Integrable fun y ↦ Ψ (x₀ + y) := hΨint.comp_add_left x₀
  have h14 : ∫ y in (σ / 4)..(3 * σ / 8),
        (‖ψ ((x₀ - y : ℝ) : ℂ)‖ ^ p + ‖ψ ((x₀ + y : ℝ) : ℂ)‖ ^ p) ≤
      ∫ y in (σ / 4)..(3 * σ / 8), W * (Ψ (x₀ - y) + Ψ (x₀ + y)) := by
    refine intervalIntegral.integral_mono_on (by linarith) ?_
      ((hiΨ1.add hiΨ2).const_mul W).intervalIntegrable fun y hy ↦ ?_
    · exact ((hψp.comp (continuous_const.sub continuous_id)).add
        (hψp.comp (continuous_const.add continuous_id))).intervalIntegrable _ _
    have h15 : σ / 8 ≤ |x₀ - y - a| ∧ |x₀ - y - a| ≤ σ / 2 := by
      rw [abs_of_nonpos (by linarith [hy.1, hx₀'.2])]
      constructor <;> linarith [hy.1, hy.2, hx₀'.1, hx₀'.2]
    have h16 : σ / 8 ≤ |x₀ + y - a| ∧ |x₀ + y - a| ≤ σ / 2 := by
      rw [abs_of_nonneg (by linarith [hy.1, hx₀'.1])]
      constructor <;> linarith [hy.1, hy.2, hx₀'.1, hx₀'.2]
    rw [mul_add]
    exact add_le_add (hpt _ h15.1 h15.2) (hpt _ h16.1 h16.2)
  have h17 : ∫ y in (σ / 4)..(3 * σ / 8), (Ψ (x₀ - y) + Ψ (x₀ + y)) ≤ I := by
    rw [intervalIntegral.integral_add hiΨ1.intervalIntegrable hiΨ2.intervalIntegrable,
      intervalIntegral.integral_comp_sub_left Ψ x₀,
      intervalIntegral.integral_comp_add_left Ψ x₀,
      intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_union _ measurableSet_Ioc hΨint.integrableOn hΨint.integrableOn]
    · exact setIntegral_le_integral hΨint (.of_forall hΨ0)
    refine disjoint_left.2 fun x hx hx' ↦ ?_
    linarith [hx.2, hx'.1]
  rw [intervalIntegral.integral_const_mul] at h14
  have h18 := h3.trans (h14.trans (mul_le_mul_of_nonneg_left h17 hW0))
  have e : 4 * (L + σ) / (c₁ * A * a ^ 2) * I = W * I / c₁ := by
    rw [hW]
    ring
  rw [e, le_div_iff₀ hc₁0, mul_comm]
  exact h18

/-- `‖e_a‖² ≤ E ∫ Ψ`, with a constant `E` that depends only on `p`, on the separation of the zeros
and on the length of the gaps. -/
private lemma exists_dBNormSq_le_integral (hp : 1 < p) (hφ : IsExtremal p φ) {σ L : ℝ}
    (hsep : IsSeparated σ (realZeros φ)) (hσ : 0 < σ) (hL : 0 < L) :
    ∃ E : ℝ, 0 < E ∧ ∀ a b : ℝ, φ a = 0 → φ b = 0 → σ ≤ b - a → b - a ≤ L → σ ≤ a →
      dBNormSq p φ a ≤ E * ∫ x, psiFun p φ a b x := by
  have hp0 : 0 < p := one_pos.trans hp
  set P : ℝ := ∫ x in Icc (-(σ / 8)) (σ / 8), |x| ^ (p - 2) with hP
  have hPint : IntegrableOn (fun x : ℝ ↦ |x| ^ (p - 2)) (Icc (-(σ / 8)) (σ / 8)) := by
    have h1 : IntervalIntegrable (fun x : ℝ ↦ |x| ^ (p - 2)) volume 0 (σ / 8) := by
      refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := σ / 8)
        (by linarith : (-1 : ℝ) < p - 2)).congr fun x hx ↦ ?_
      rw [uIoc_of_le (by positivity)] at hx
      rw [abs_of_pos hx.1]
    have h2 : IntervalIntegrable (fun x : ℝ ↦ |x| ^ (p - 2)) volume (-(σ / 8)) 0 := by
      have h3 := ((IntervalIntegrable.iff_comp_neg).1 h1).symm
      simpa only [abs_neg, neg_zero] using h3
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).1 (h2.trans h1)
  have : 0 ≤ P := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  set c₁ : ℝ := (σ / 8) * (2 * ((2 / Real.pi) ^ (2 * 1)) ^ (p / 2))
  have hc₁0 : 0 < c₁ := by positivity
  set A : ℝ := (σ / 8) ^ (p - 1)
  have hA0 : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  -- the constant of the near part
  set D : ℝ := 9 * (L + σ) * P / (c₁ * A) with hD
  have : 0 ≤ D := by
    have : 0 < L + σ := by positivity
    positivity
  set E : ℝ := 1 + 8 * L / σ + D with hE
  have hE0 : 0 < E := by positivity
  refine ⟨E, hE0, fun a b hφa hφb hgab hLab haσ ↦ ?_⟩
  have ha0 : 0 < a := hσ.trans_le haσ
  have hab : a < b := by linarith
  set ψ : ℂ → ℂ := dslope φ a
  set Ψ : ℝ → ℝ := psiFun p φ a b with hΨ
  set I : ℝ := ∫ x, Ψ x with hI
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x ↦ div_nonneg
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)) (by positivity)
  have hI0 : 0 ≤ I := integral_nonneg hΨ0
  have hΨint : Integrable Ψ := (integral_psiFun_eq hp0 hφ hφa hφb hab).1
  have hφψ : ∀ x : ℝ, ‖φ x‖ = |x - a| * ‖ψ x‖ := fun x ↦ norm_ofReal_eq_mul_dslope hφa x
  have hsup : ∀ x₀ : ℝ, |x₀ - a| ≤ σ / 8 → ‖ψ x₀‖ ^ p ≤ 4 * (L + σ) / (c₁ * A * a ^ 2) * I :=
    fun x₀ hx₀ ↦ rpow_dslope_le hp hφ hsep hσ hφa hφb hgab hLab haσ hx₀
  have hs : a = 0 ∨ φ a = 0 := Or.inr hφa
  have hNint : Integrable fun x : ℝ ↦ ‖φ x‖ ^ (p - 2) * ‖dBBasis φ a x‖ ^ 2 :=
    (hφ.memLp_dBMeasure_iff (continuous_comp_ofReal (dBBasis_mem_PW hφ hs).1
      ).aestronglyMeasurable).1 (memLp_dBBasis hp hφ hs)
  set M : ℝ := D * I / P * 1
  set J : Set ℝ := Icc (a - σ / 8) (a + σ / 8) with hJ
  set w : ℝ → ℝ := J.indicator fun x ↦ |x - a| ^ (p - 2) with hw
  have hwint : Integrable w := by
    have h1 := ((integrable_indicator_iff measurableSet_Icc).2 hPint).comp_sub_right a
    refine h1.congr (.of_forall fun x ↦ ?_)
    have e : x - a ∈ Icc (-(σ / 8)) (σ / 8) ↔ x ∈ J := by
      simp only [hJ, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    change (Icc (-(σ / 8)) (σ / 8)).indicator (fun x : ℝ ↦ |x| ^ (p - 2)) (x - a) = w x
    by_cases hx : x ∈ J
    · rw [hw, indicator_of_mem (e.2 hx), indicator_of_mem hx]
    · rw [hw, indicator_of_notMem (mt e.1 hx), indicator_of_notMem hx]
  have hwP : ∫ x, w x = P := by
    rw [hP, ← integral_indicator measurableSet_Icc,
      ← integral_sub_right_eq_self
        ((Icc (-(σ / 8)) (σ / 8)).indicator fun x : ℝ ↦ |x| ^ (p - 2)) a]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have e : x - a ∈ Icc (-(σ / 8)) (σ / 8) ↔ x ∈ J := by
      simp only [hJ, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    change w x = (Icc (-(σ / 8)) (σ / 8)).indicator (fun x : ℝ ↦ |x| ^ (p - 2)) (x - a)
    by_cases hx : x ∈ J
    · rw [hw, indicator_of_mem (e.2 hx), indicator_of_mem hx]
    · rw [hw, indicator_of_notMem (mt e.1 hx), indicator_of_notMem hx]
  set Y : ℝ := 9 * (L + σ) / (c₁ * A) * I with hY
  have hY0 : 0 ≤ Y := by
    have : 0 < L + σ := by positivity
    positivity
  have hpt : ∀ᵐ x : ℝ, ‖φ x‖ ^ (p - 2) * ‖dBBasis φ a x‖ ^ 2 ≤
      (1 + 8 * L / σ) * Ψ x + Y * w x := by
    filter_upwards [volume.ae_ne a, volume.ae_ne b] with x hxa hxb
    rw [weight_mul_normSq_dBBasis hp0 hs hxa]
    have hxa0 : 0 < |x - a| := abs_pos.2 (sub_ne_zero.2 hxa)
    have : 0 < |x - b| := abs_pos.2 (sub_ne_zero.2 hxb)
    have hw0 : 0 ≤ w x := indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    have h8 : 0 ≤ (1 + 8 * L / σ) * Ψ x := mul_nonneg (by positivity) (hΨ0 x)
    by_cases hx : x ∈ J
    · refine le_add_of_nonneg_of_le h8 ?_
      have hxa8 : |x - a| ≤ σ / 8 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h1 := hsup x hxa8
      have h2 : ‖φ x‖ ^ p * x ^ 2 / (x - a) ^ 2 = w x * (x ^ 2 * ‖ψ x‖ ^ p) := by
        have e1 : |x - a| ^ p = |x - a| ^ (p - 2) * (x - a) ^ 2 := by
          rw [← sq_abs (x - a), ← Real.rpow_two, ← Real.rpow_add hxa0, sub_add_cancel]
        rw [hw, indicator_of_mem hx, hφψ x, Real.mul_rpow (abs_nonneg _) (norm_nonneg _), e1]
        have : (x - a) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hxa)
        field_simp
      have h3 : x ^ 2 ≤ 9 / 4 * a ^ 2 := by
        have h4 := abs_le.1 hxa8
        have h5 : 0 ≤ x := by linarith [h4.1]
        have h6 : x ≤ 3 / 2 * a := by linarith [h4.2]
        nlinarith [mul_le_mul h6 h6 h5 (by positivity)]
      have h4 : x ^ 2 * ‖ψ x‖ ^ p ≤ Y := by
        refine (mul_le_mul h3 h1 (Real.rpow_nonneg (norm_nonneg _) _)
          (by positivity)).trans_eq ?_
        rw [hY]
        have := ha0.ne'
        field_simp
      rw [h2, mul_comm Y]
      exact mul_le_mul_of_nonneg_left h4 hw0
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hY0 hw0)
      have hxa8 : σ / 8 ≤ |x - a| := by
        by_contra! h
        have h1 := abs_lt.1 h
        exact hx ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have h1 : |x - b| ≤ (1 + 8 * L / σ) * |x - a| := by
        have h2 := abs_sub_le x a b
        rw [abs_sub_comm a b, abs_of_pos (sub_pos.2 hab)] at h2
        have h3 : L ≤ 8 * L / σ * |x - a| := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
          nlinarith [mul_le_mul_of_nonneg_left hxa8 hL.le]
        linarith
      have h4 : ‖φ x‖ ^ p * x ^ 2 / (x - a) ^ 2 = Ψ x * (|x - b| / |x - a|) := by
        simp only [hΨ, psiFun]
        rw [← sq_abs (x - a)]
        field_simp
      rw [h4, mul_comm (1 + 8 * L / σ)]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hxa0).2 h1) (hΨ0 x)
  have h1 : dBNormSq p φ a ≤ ∫ x, ((1 + 8 * L / σ) * Ψ x + Y * w x) := by
    rw [dBNormSq, hφ.integral_dBMeasure]
    exact integral_mono_ae hNint ((hΨint.const_mul _).add (hwint.const_mul _)) hpt
  rw [integral_add (hΨint.const_mul _) (hwint.const_mul _), integral_const_mul,
    integral_const_mul, hwP, ← hI] at h1
  refine h1.trans_eq ?_
  rw [hE, hD, hY]
  ring

/-- `‖e_{t_n}‖² ≤ C μ_n² |φ(μ_n)|^p`, `μ_n` the midpoint of `(t_n, t_{n+1})`, `n ≥ 1`. -/
lemma IsExtremal.exists_dBNormSq_le_midpoint (hp : 1 < p) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 1 ≤ n → 0 < ‖φ ((t n + t (n + 1)) / 2 : ℝ)‖ ^ p ∧
      dBNormSq p φ (t n) ≤
        C * ((t n + t (n + 1)) / 2) ^ 2 * ‖φ ((t n + t (n + 1)) / 2 : ℝ)‖ ^ p := by
  have hp0 : 0 < p := one_pos.trans hp
  obtain ⟨σ₀, hσ₀, hsep₀⟩ := hφ.uniformlyDiscrete (by linarith)
  obtain ⟨L, hL, hgapL⟩ := hφ.exists_zeroSeq_le hp.le ht
  set σ : ℝ := min σ₀ 1
  have hσ : 0 < σ := lt_min hσ₀ one_pos
  have hsep : IsSeparated σ (realZeros φ) := fun a ha b hb hab ↦
    (min_le_left _ _).trans (hsep₀ ha hb hab)
  have htpos : ∀ n, 0 < t n := fun n ↦ ht.2.1.trans_le (ht.1.monotone (Nat.zero_le n))
  have hzero : ∀ n, φ (t n) = 0 := fun n ↦ (ht.2.2.2 _).2 ⟨n, Or.inl rfl⟩
  have hgap : ∀ n, σ ≤ t (n + 1) - t n := fun n ↦ by
    have h1 := ht.1 n.lt_add_one
    have h2 : σ ≤ |t (n + 1) - t n| := hsep (hzero (n + 1)) (hzero n) h1.ne'
    rwa [abs_of_pos (sub_pos.2 h1)] at h2
  have hσL : σ ≤ L := (hgap 0).trans (hgapL 0).1
  set K : ℝ := L / σ with hK
  have hK1 : 1 ≤ K := (one_le_div hσ).2 hσL
  obtain ⟨C₄, hC₄, h44⟩ := hφ.exists_psiFun_le_midpoint hp ht hK1
  obtain ⟨E, hE0, hE⟩ := exists_dBNormSq_le_integral hp hφ hsep hσ hL
  set F : ℝ := E * (2 * L * (C₄ * L ^ 2) * (4 / σ ^ 2)) with hF
  have hF0 : 0 < F := by positivity
  refine ⟨F, hF0, fun n hn ↦ ?_⟩
  set a : ℝ := t n with ha
  set b : ℝ := t (n + 1) with hb
  set μ : ℝ := (a + b) / 2 with hμ
  have hab : a < b := ht.1 n.lt_add_one
  have hgab : σ ≤ b - a := hgap n
  have hLab : b - a ≤ L := (hgapL n).1
  have haσ : σ ≤ a := by
    have h1 := hgap 0
    have h2 := ht.1.monotone hn
    rw [zero_add] at h1
    linarith [htpos 0]
  have : 0 < a := htpos n
  have hφa : φ a = 0 := hzero n
  have hφb : φ b = 0 := hzero (n + 1)
  set Ψ : ℝ → ℝ := psiFun p φ a b with hΨ
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x ↦ div_nonneg
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)) (by positivity)
  obtain ⟨-, hIoo⟩ := integral_psiFun_eq hp0 hφ hφa hφb hab
  -- Lemma 4.4
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hgapK : ∀ i, t (i + 1) - t i ≤ K * (b - a) := fun i ↦ by
    refine (hgapL i).1.trans ?_
    rw [hK, div_mul_eq_mul_div, le_div_iff₀ hσ]
    exact mul_le_mul_of_nonneg_left hgab hL.le
  have h44' : ∀ x ∈ Ioo a b, Ψ x ≤ C₄ * (b - a) ^ 2 * Ψ μ := by
    have h1 := h44 k
    have e1 : t (k + 1) = a := by rw [ha, hk]
    have e2 : t (k + 2) = b := by rw [hb, hk]
    rw [e1, e2] at h1
    refine h1 (e1 ▸ hgapK k) ?_
    have h2 := hgapK (k + 2)
    rwa [e2] at h2
  have hμa : |μ - a| = (b - a) / 2 := by
    rw [abs_of_nonneg (by linarith)]
    ring
  have hμb : |μ - b| = (b - a) / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    ring
  have hφμ : φ μ ≠ 0 := fun h0 ↦ by
    obtain ⟨m, hm | hm⟩ := (ht.2.2.2 _).1 h0
    · have hm' : μ = t m := by exact_mod_cast hm
      have h1 : t n < t m := by rw [← hm', ← ha]; linarith
      have h2 : t m < t (n + 1) := by rw [← hm', ← hb]; linarith
      rw [ht.1.lt_iff_lt] at h1 h2
      omega
    · have hm' : μ = -t m := by exact_mod_cast hm
      linarith [htpos m]
  have hφμp : 0 < ‖φ μ‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 hφμ) _
  refine ⟨hφμp, ?_⟩
  have hΨμ : Ψ μ ≤ 4 / σ ^ 2 * (μ ^ 2 * ‖φ μ‖ ^ p) := by
    have e : Ψ μ = 4 / (b - a) ^ 2 * (μ ^ 2 * ‖φ μ‖ ^ p) := by
      simp only [hΨ, psiFun, hμa, hμb]
      have : b - a ≠ 0 := (sub_pos.2 hab).ne'
      field_simp
      ring
    rw [e]
    gcongr
  have hIΨ : ∫ x, Ψ x ≤ 2 * L * (C₄ * L ^ 2) * (4 / σ ^ 2) * (μ ^ 2 * ‖φ μ‖ ^ p) := by
    have h1 : ∫ x in Ioo a b, Ψ x ≤ (C₄ * L ^ 2 * Ψ μ) * L := by
      have h2 : ∀ x ∈ Ioo a b, ‖Ψ x‖ ≤ C₄ * L ^ 2 * Ψ μ := fun x hx ↦ by
        rw [Real.norm_of_nonneg (hΨ0 x)]
        refine (h44' x hx).trans (mul_le_mul_of_nonneg_right ?_ (hΨ0 μ))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLab 2) hC₄.le
      have h3 := norm_setIntegral_le_of_norm_le_const (measure_Ioo_lt_top (μ := volume)) h2
      rw [Real.volume_real_Ioo_of_le hab.le] at h3
      refine (Real.le_norm_self _).trans (h3.trans ?_)
      exact mul_le_mul_of_nonneg_left hLab (mul_nonneg (by positivity) (hΨ0 μ))
    rw [hIoo]
    refine (mul_le_mul_of_nonneg_left h1 zero_le_two).trans ?_
    have h4 := mul_le_mul_of_nonneg_left hΨμ (show 0 ≤ 2 * L * (C₄ * L ^ 2) by positivity)
    exact le_of_eq_of_le (by ring) (h4.trans_eq (by ring))
  have hNI : dBNormSq p φ a ≤ E * ∫ x, Ψ x := hE a b hφa hφb hgab hLab haσ
  refine hNI.trans ?_
  refine (mul_le_mul_of_nonneg_left hIΨ hE0.le).trans_eq ?_
  rw [hF]
  ring

end PointEval
