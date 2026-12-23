/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.SeparatedAux

/-!
# The zeros of an extremal function are separated (Theorem 1.4 (a), (b), and Lemma 4.1)
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ ψ : ℂ → ℂ}

/-- **Lemma 4.1.** `ψ` of exponential type with real zeros, at most `m` of them, with
multiplicities, in an interval of length `η`. If `0 < η ≤ dist(ξ, Z(ψ))` and `|y| ≤ η/2`, then
`|ψ(ξ - y) ψ(ξ + y)| ≥ (2/π)^{2m} |ψ(ξ)|²`. (The paper has an additional factor `3/4`.) -/
theorem symmetrization_lower_bound {t : ℝ} (hψ : Differentiable ℂ ψ)
    (ht : AnalysisToolkit.IsExpTypeLE t ψ) (hz : ∀ z, ψ z = 0 → z.im = 0) {η ξ y : ℝ} {m : ℕ}
    (hη : 0 < η) (hm : ∀ a : ℝ, zeroCount ψ (Icc a (a + η)) ≤ m)
    (hξ : ∀ s ∈ realZeros ψ, η ≤ |ξ - s|) (hy : |y| ≤ η / 2) :
    (2 / Real.pi) ^ (2 * m) * ‖ψ ξ‖ ^ 2 ≤ ‖ψ ((ξ - y : ℝ) : ℂ)‖ * ‖ψ ((ξ + y : ℝ) : ℂ)‖ := by
  have hξ0 : ψ ξ ≠ 0 := fun h ↦ by
    have := hξ ξ h
    rw [sub_self, abs_zero] at this
    linarith
  refine mul_sq_le_norm_mul_norm hψ ht hz hξ0 fun F hF ↦ ?_
  refine pow_le_prod_of_classes (ξ := ξ) F _ hη _ (fun j ↦ 1 - 1 / (4 * (j : ℝ) ^ 2)) ?_ ?_
    (by positivity) two_div_pi_le_prod_one_sub (fun s hs ↦ ?_) fun e ↦ ?_
  · intro j
    rcases j with _ | j
    · simp
    have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by simp)
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  · exact fun j ↦ sub_le_self _ (by positivity)
  · have hs' : η ≤ |ξ - s| := hξ s (hF hs)
    set j := ⌊|ξ - s| / η⌋₊
    have hj1 : 1 ≤ j := Nat.le_floor (by rwa [Nat.cast_one, one_le_div hη])
    have hjs : (j : ℝ) * η ≤ |ξ - s| := by
      rw [← le_div_iff₀ hη]
      exact Nat.floor_le (by positivity)
    refine le_trans (sub_le_sub_left ?_ 1) (le_abs_self _)
    have h0 : 0 < (ξ - s) ^ 2 := by
      rw [← sq_abs]
      exact pow_pos (hη.trans_le hs') 2
    rw [div_le_div_iff₀ h0 (by positivity), one_mul]
    have h1 : (2 * |y|) * j ≤ |ξ - s| :=
      (mul_le_mul_of_nonneg_right (by linarith : 2 * |y| ≤ η) (Nat.cast_nonneg j)).trans
        (by rwa [mul_comm])
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [sq_abs, mul_pow, mul_pow, sq_abs] at h2
    linarith
  · exact (sum_analyticOrderNatAt_le_zeroCount
      (finite_realZeros_inter_Icc_of_apply_ne_zero hψ hξ0 _ _) F hF).trans (hm e)

/-! ### The two integrals -/

/-- `Ψ` is integrable, and its integrals on `[a, b]` and outside `[a, b]` agree. -/
private lemma integrable_psiFun_and_integral_compl (hp : 0 < p) (hφ : IsExtremal p φ) {a b : ℝ}
    (ha : φ a = 0) (hb : φ b = 0) (hab : a < b) :
    Integrable (psiFun p φ a b) ∧
      ∫ x in (Icc a b)ᶜ, psiFun p φ a b x = ∫ x in Icc a b, psiFun p φ a b x := by
  obtain ⟨hi, h0⟩ := hφ.integral_mul_sq_div_eq_zero hp ha hb hab.ne
  set F : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ p * (x ^ 2 / ((x - a) * (x - b))) with hF
  have habs : ∀ x, psiFun p φ a b x = |F x| := fun x ↦ by
    simp only [psiFun, hF]
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (sq_nonneg x), mul_div_assoc]
  have hout : EqOn F (psiFun p φ a b) (Icc a b)ᶜ := by
    intro x hx
    rw [habs, abs_of_nonneg]
    refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (div_nonneg (sq_nonneg _) ?_)
    rcases lt_or_ge x a with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h' : b < x := not_le.1 fun h' ↦ hx ⟨h, h'⟩
      exact mul_nonneg (by linarith) (by linarith)
  have hin : EqOn F (fun x ↦ -psiFun p φ a b x) (Icc a b) := by
    intro x hx
    have h1 : F x ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg _) _)
        (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
    simp only
    rw [habs, abs_of_nonpos h1, neg_neg]
  refine ⟨hi.abs.congr (.of_forall fun x ↦ (habs x).symm), ?_⟩
  have h := integral_add_compl (measurableSet_Icc (a := a) (b := b)) hi
  rw [h0, setIntegral_congr_fun measurableSet_Icc hin,
    setIntegral_congr_fun measurableSet_Icc.compl hout, integral_neg] at h
  linarith

/-- The weight `x² ∏ |x - s_i|^p / (|x - a| |x - b|)` is large away from the zeros and from `0`. -/
private lemma weight_le {k : ℕ} (hk : 4 ≤ (k : ℝ) * p) (hp : 0 < p) (s : Fin k → ℝ) {a b x : ℝ}
    (hs : ∀ l, s l ∈ Icc a b) (ha : 1 ≤ a)
    (hab : a < b) (hL : b - a ≤ 1 / 3) (hx : x ∉ Ioo (a - 1 / 12) (b + 1 / 12))
    (hx0 : x ∉ Ioo (-(1 / 48) : ℝ) (1 / 48)) :
    (1 / 12 : ℝ) ^ ((k : ℝ) * p - 2) / 57600 * b ^ 2 ≤
      (∏ l, |x - s l| ^ p) * x ^ 2 / (|x - a| * |x - b|) := by
  set d : ℝ := if x < a then a - x else x - b with hd
  have hd0 : 1 / 12 ≤ d ∧ (∀ y ∈ Icc a b, d ≤ |x - y| ∧ |x - y| ≤ d + 1 / 3) := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with h | h
    · have hxa : x < a := by linarith
      simp only [hd, ite_eq_left hxa]
      refine ⟨by linarith, fun y hy ↦ ?_⟩
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.1])]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · have hxa : ¬ x < a := by linarith
      simp only [hd, ite_eq_right hxa]
      refine ⟨by linarith, fun y hy ↦ ?_⟩
      rw [abs_of_nonneg (by linarith [hy.2])]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨hd12, hdy⟩ := hd0
  have hdpos : 0 < d := by linarith
  have hsa : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hsb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hxa : 0 < |x - a| := hdpos.trans_le (hdy a hsa).1
  have hxb : 0 < |x - b| := hdpos.trans_le (hdy b hsb).1
  have hprod : d ^ ((k : ℝ) * p) ≤ ∏ l, |x - s l| ^ p := by
    have h1 : ∏ _l : Fin k, d ^ p ≤ ∏ l, |x - s l| ^ p :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        fun l _ ↦ Real.rpow_le_rpow hdpos.le (hdy _ (hs l)).1 hp.le
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast hdpos.le,
      mul_comm] at h1
  have hden : |x - a| * |x - b| ≤ 25 * d ^ 2 := by
    have h1 : |x - a| ≤ 5 * d := (hdy a hsa).2.trans (by linarith)
    have h2 : |x - b| ≤ 5 * d := (hdy b hsb).2.trans (by linarith)
    exact (mul_le_mul h1 h2 hxb.le (by positivity)).trans_eq (by ring)
  set e : ℝ := (k : ℝ) * p - 2 with he
  have he2 : 2 ≤ e := by linarith
  have hQ : d ^ e * x ^ 2 / 25 ≤ (∏ l, |x - s l| ^ p) * x ^ 2 / (|x - a| * |x - b|) := by
    have h1 : d ^ ((k : ℝ) * p) = d ^ e * d ^ 2 := by
      rw [← Real.rpow_natCast d 2, ← Real.rpow_add hdpos, he, Nat.cast_ofNat, sub_add_cancel]
    rw [div_le_div_iff₀ (by norm_num) (mul_pos hxa hxb)]
    calc d ^ e * x ^ 2 * (|x - a| * |x - b|) ≤ d ^ e * x ^ 2 * (25 * d ^ 2) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = d ^ ((k : ℝ) * p) * x ^ 2 * 25 := by rw [h1]; ring
      _ ≤ (∏ l, |x - s l| ^ p) * x ^ 2 * 25 := by gcongr
  refine le_trans ?_ hQ
  have hb1 : 1 ≤ b := ha.trans hab.le
  rcases le_or_gt (b / 2) |x| with h | h
  · have h1 : (1 / 12 : ℝ) ^ e ≤ d ^ e := Real.rpow_le_rpow (by norm_num) hd12 (by linarith)
    have h2 : (b / 2) ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (by positivity) h 2
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : 0 ≤ (1 / 12 : ℝ) ^ e * b ^ 2 := by positivity
    linear_combination h3 / 25 + (1 / 100 - 1 / 57600) * h4
  · have hxb2 : x < b / 2 := (le_abs_self x).trans_lt h
    have hxa' : x < a := by linarith
    have h1 : b / 6 ≤ d := by
      simp only [hd, ite_eq_left hxa']
      linarith
    have h2 : (1 / 48 : ℝ) ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]
      refine pow_le_pow_left₀ (by norm_num) (not_lt.1 fun h' ↦ hx0 ?_) 2
      exact abs_lt.1 h'
    have h3 : (1 / 12 : ℝ) ^ e * b ^ 2 ≤ d ^ e := by
      have h4 : (b / 6) ^ e ≤ d ^ e := Real.rpow_le_rpow (by positivity) h1 (by linarith)
      refine le_trans ?_ h4
      have h5 : b ^ 2 ≤ b ^ e := by
        rw [← Real.rpow_natCast b 2]
        exact Real.rpow_le_rpow_of_exponent_le hb1 (by simpa using he2)
      rw [div_eq_mul_one_div b 6, Real.mul_rpow (by positivity) (by norm_num), mul_comm (b ^ e)]
      exact mul_le_mul (Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)) h5
        (by positivity) (by positivity)
    have h6 := mul_le_mul h3 h2 (by positivity) (by positivity)
    linear_combination h6 / 25

/-- If `|φ| = ∏ |x - s_l| |ψ|` is bounded by `1` on `ℝ`, then `|ψ|` attains its maximum. -/
private lemma exists_forall_norm_quotient_le {k : ℕ} (s : Fin k → ℝ) (i : Fin k)
    (hψd : Differentiable ℂ ψ) (hψ0 : ψ 0 ≠ 0)
    (hnorm : ∀ x : ℝ, ‖φ x‖ = (∏ l, |x - s l|) * ‖ψ x‖) (hφ1 : ∀ x : ℝ, ‖φ x‖ ≤ 1) :
    ∃ ξ : ℝ, ∀ x : ℝ, ‖ψ x‖ ≤ ‖ψ ξ‖ := by
  have hψc : Continuous fun x : ℝ ↦ ‖ψ x‖ :=
    (hψd.continuous.comp Complex.continuous_ofReal).norm
  refine hψc.exists_forall_ge' 0 ?_
  have hlim : Tendsto (fun x : ℝ ↦ ∏ l, ‖x - s l‖) (cocompact ℝ) atTop := by
    have h1 : ∀ l, ∀ᶠ x in cocompact ℝ, 1 ≤ ‖x - s l‖ := fun l ↦
      (tendsto_norm_cocompact_atTop.comp
        (Homeomorph.subRight (s l)).isClosedEmbedding.tendsto_cocompact).eventually_ge_atTop 1
    refine tendsto_atTop_mono' _ (f₁ := fun x ↦ ‖x - s i‖) ?_
      (tendsto_norm_cocompact_atTop.comp
        (Homeomorph.subRight (s i)).isClosedEmbedding.tendsto_cocompact)
    filter_upwards [eventually_all.2 h1] with x hx
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    exact le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod₀ fun l _ ↦ hx l)
  have h00 : 0 < ‖ψ 0‖ := norm_pos_iff.2 hψ0
  filter_upwards [hlim.eventually_ge_atTop (‖ψ 0‖)⁻¹] with x hx
  have h1 : (∏ l, |x - s l|) * ‖ψ x‖ ≤ 1 := hnorm x ▸ hφ1 x
  simp only [Real.norm_eq_abs] at hx
  have h2 := (mul_le_mul_of_nonneg_right hx (norm_nonneg (ψ x))).trans h1
  rwa [inv_mul_le_iff₀ h00, mul_one, Complex.ofReal_zero.symm] at h2

/-- The right-hand side of Lemma 3.3 (b) in the proof of Theorem 1.4 (a): the upper bound of the
integral of `Ψ` on `[a, b]`, where `a` and `b` are the extreme zeros. -/
private lemma setIntegral_psiFun_Icc_le {k : ℕ} (hp : 0 < p) (hk : 2 ≤ k) (s : Fin k → ℝ)
    {a b ξ B : ℝ} (hsI : ∀ l, s l ∈ Icc a b) (hab : a < b) (ha1 : 1 ≤ a) {i j : Fin k}
    (hij : i ≠ j) (hi : s i = a) (hj : s j = b)
    (hξ : ∀ x : ℝ, ‖ψ x‖ ≤ ‖ψ ξ‖)
    (hΨ : ∀ x, psiFun p φ a b x =
      ‖ψ x‖ ^ p * ((∏ l, |x - s l| ^ p) * x ^ 2 / (|x - a| * |x - b|)))
    (hint : Integrable (psiFun p φ a b))
    (hbi : IntegrableOn (fun x ↦ (x - a) ^ (p - 1) * (b - x) ^ (p - 1)) (Ioo a b))
    (hbv : ∫ x in Ioo a b, (x - a) ^ (p - 1) * (b - x) ^ (p - 1) = B * (b - a) ^ (2 * p - 1)) :
    ∫ x in Icc a b, psiFun p φ a b x ≤
      ‖ψ ξ‖ ^ p * b ^ 2 * (b - a) ^ (p * ((k : ℝ) - 2)) * (B * (b - a) ^ (2 * p - 1)) := by
  set L : ℝ := b - a
  have hL0 : 0 < L := sub_pos.2 hab
  rw [← hbv, ← integral_const_mul, integral_Icc_eq_integral_Ioo]
  refine setIntegral_mono_on hint.integrableOn (hbi.const_mul _) measurableSet_Ioo
    fun x hx ↦ ?_
  have hxa : 0 < x - a := sub_pos.2 hx.1
  have hxb : 0 < b - x := sub_pos.2 hx.2
  have hprod : ∏ l, |x - s l| ^ p ≤ (x - a) ^ p * (b - x) ^ p * L ^ (p * ((k : ℝ) - 2)) := by
    have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_sdiff hsub, Finset.prod_pair hij, hi, hj, abs_of_pos hxa,
      abs_sub_comm x b, abs_of_pos hxb, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : ∏ l ∈ Finset.univ \ {i, j}, |x - s l| ^ p ≤
        ∏ _l ∈ Finset.univ \ {i, j}, L ^ p := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun l _ ↦
        Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
      rw [abs_le]
      exact ⟨by linarith [(hsI l).2, hx.1], by linarith [(hsI l).1, hx.2]⟩
    refine h1.trans_eq ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hij, ← Real.rpow_mul_natCast hL0.le, Nat.cast_sub hk, Nat.cast_ofNat]
  have hx2 : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith [hx.1]) hx.2.le 2
  rw [hΨ, abs_of_pos hxa, abs_sub_comm x b, abs_of_pos hxb, Real.rpow_sub_one hxa.ne',
    Real.rpow_sub_one hxb.ne']
  calc ‖ψ x‖ ^ p * ((∏ l, |x - s l| ^ p) * x ^ 2 / ((x - a) * (b - x)))
      ≤ ‖ψ ξ‖ ^ p * (((x - a) ^ p * (b - x) ^ p * L ^ (p * ((k : ℝ) - 2))) * b ^ 2 /
          ((x - a) * (b - x))) := by
        gcongr
        exact hξ x
    _ = _ := by field_simp

/-- The left-hand side of Lemma 3.3 (b) in the proof of Theorem 1.4 (a): by Lemma 3.4 the quotient
`ψ` is large near its maximum, so the integral of `Ψ` outside `[a, b]` is large. -/
private lemma le_setIntegral_psiFun_compl {k : ℕ} (hk : 4 ≤ (k : ℝ) * p) (hp : 0 < p)
    (s : Fin k → ℝ) {a b ξ : ℝ} (hsI : ∀ l, s l ∈ Icc a b) (ha1 : 1 ≤ a) (hab : a < b)
    (hL3 : b - a ≤ 1 / 3) (hψd : Differentiable ℂ ψ)
    (hψt : AnalysisToolkit.IsExpTypeLE Real.pi ψ) (hψr : ∀ x : ℝ, (ψ x).im = 0)
    (hξ : ∀ x : ℝ, ‖ψ x‖ ≤ ‖ψ ξ‖) (hM0 : 0 < ‖ψ ξ‖)
    (hΨ : ∀ x, psiFun p φ a b x =
      ‖ψ x‖ ^ p * ((∏ l, |x - s l| ^ p) * x ^ 2 / (|x - a| * |x - b|)))
    (hint : Integrable (psiFun p φ a b)) :
    (‖ψ ξ‖ / 2) ^ p * ((1 / 12 : ℝ) ^ ((k : ℝ) * p - 2) / 57600 * b ^ 2) * (1 / 8) ≤
      ∫ x in (Icc a b)ᶜ, psiFun p φ a b x := by
  set M : ℝ := ‖ψ ξ‖ with hM
  set c : ℝ := (1 / 12 : ℝ) ^ ((k : ℝ) * p - 2) / 57600
  have : 0 < c := by positivity
  set E : Set ℝ := Icc (ξ - 1 / 3) (ξ + 1 / 3) \
    (Ioo (a - 1 / 12) (b + 1 / 12) ∪ Ioo (-(1 / 48)) (1 / 48))
  have hEm : MeasurableSet E :=
    measurableSet_Icc.diff (measurableSet_Ioo.union measurableSet_Ioo)
  have hEfin : volume E ≠ ∞ := measure_ne_top_of_subset sdiff_subset measure_Icc_lt_top.ne
  have hEvol : 1 / 8 ≤ volume.real E := by
    have h1 := le_measureReal_sdiff (μ := volume) (s₁ := Icc (ξ - 1 / 3) (ξ + 1 / 3))
      (s₂ := Ioo (a - 1 / 12) (b + 1 / 12) ∪ Ioo (-(1 / 48)) (1 / 48))
      (measure_union_lt_top measure_Ioo_lt_top measure_Ioo_lt_top).ne
    have h2 := measureReal_union_le (μ := volume) (Ioo (a - 1 / 12) (b + 1 / 12))
      (Ioo (-(1 / 48) : ℝ) (1 / 48))
    rw [Real.volume_real_Icc_of_le (by linarith)] at h1
    rw [Real.volume_real_Ioo_of_le (by linarith), Real.volume_real_Ioo_of_le (by norm_num)] at h2
    linarith
  have hlow : (M / 2) ^ p * (c * b ^ 2) * volume.real E ≤
      ∫ x in (Icc a b)ᶜ, psiFun p φ a b x := by
    have hsub : E ⊆ (Icc a b)ᶜ := fun x hx h ↦
      hx.2 (Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩)
    refine le_trans (setIntegral_ge_of_const_le_real hEm hEfin (fun x hx ↦ ?_)
      hint.integrableOn) (setIntegral_mono_set hint.integrableOn
        (.of_forall fun x ↦ ?_) (Eventually.of_forall hsub))
    · have hx1 : |x - ξ| ≤ 1 / 3 := abs_sub_le_iff.2 ⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩
      have hψx : M / 2 ≤ ‖ψ x‖ := by
        refine le_trans ?_ (norm_mul_cos_le_norm hψd hψt hψr hξ (hx1.trans (by norm_num)))
        have hπ := Real.pi_pos
        have h1 : Real.cos (Real.pi / 3) ≤ Real.cos |Real.pi * (x - ξ)| := by
          refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
          rw [abs_mul, abs_of_pos hπ]
          exact (mul_le_mul_of_nonneg_left hx1 hπ.le).trans_eq (by ring)
        rw [Real.cos_pi_div_three, Real.cos_abs] at h1
        rw [← hM, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left h1 hM0.le
      rw [hΨ]
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) hψx hp.le)
        (weight_le hk hp s hsI ha1 hab hL3 (fun h ↦ hx.2 (Or.inl h))
          fun h ↦ hx.2 (Or.inr h)) (by positivity) (by positivity)
    · exact div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left hEvol (by positivity)).trans hlow

/-- The quantitative form of Theorem 1.4 (a): for `k ≥ max(2, 4/p)`, `k` distinct zeros in `[1, ∞)`
are not in an interval shorter than a number `δ` that depends only on `p` and `k`. -/
theorem exists_forall_zeros_spread (hp : 0 < p) {k : ℕ} (hk : 2 ≤ k) (hkp : 4 / p ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ, IsExtremal p φ → ∀ s : Fin k → ℝ, StrictMono s → (∀ i, 1 ≤ s i) →
      (∀ i, φ (s i) = 0) → ∀ i j, (∀ l, s i ≤ s l ∧ s l ≤ s j) → δ ≤ s j - s i := by
  have hk4 : 4 ≤ (k : ℝ) * p := by rwa [div_le_iff₀ hp] at hkp
  obtain ⟨B, hB, hbeta⟩ := exists_beta_integral hp
  set c : ℝ := (1 / 12 : ℝ) ^ ((k : ℝ) * p - 2) / 57600
  have : 0 < c := by positivity
  set κ : ℝ := (1 / 2 : ℝ) ^ p * c / 8 / B with hκ
  have hκ0 : 0 < κ := by positivity
  have he : 0 < (k : ℝ) * p - 1 := by linarith
  refine ⟨min (1 / 3) (κ ^ ((k : ℝ) * p - 1)⁻¹),
    lt_min (by norm_num) (Real.rpow_pos_of_pos hκ0 _), fun φ hφ s hs hs1 hs0 i j hij ↦ ?_⟩
  set a : ℝ := s i with ha
  set b : ℝ := s j with hb
  have hab : a < b := by
    have h1 : s ⟨0, by lia⟩ < s ⟨1, by lia⟩ := hs (Fin.mk_lt_mk.2 one_pos)
    have h2 := (hij ⟨0, by lia⟩).1
    have h3 := (hij ⟨1, by lia⟩).2
    linarith
  have hij' : i ≠ j := fun h ↦ hab.ne (by rw [ha, hb, h])
  by_contra! hlt
  have hL3 : b - a ≤ 1 / 3 := (hlt.trans_le (min_le_left _ _)).le
  have hL0 : 0 < b - a := sub_pos.2 hab
  refine (hlt.trans_le (min_le_right _ _)).not_ge ?_
  rw [Real.rpow_inv_le_iff_of_pos hκ0.le hL0.le he]
  set L : ℝ := b - a
  -- the quotient `ψ` and the maximum of `|ψ|`
  obtain ⟨ψ, hψ, heq, hψ0, hψr, -⟩ := hφ.exists_quotient hp (Finset.univ.image s) (by
    simpa using hs0)
  have hψd : Differentiable ℂ ψ := hψ.1
  have hnorm : ∀ x : ℝ, ‖φ x‖ = (∏ l, |x - s l|) * ‖ψ x‖ := fun x ↦ by
    rw [heq, norm_mul, norm_prod, Finset.prod_image hs.injective.injOn]
    congr 1
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hnormp : ∀ x : ℝ, ‖φ x‖ ^ p = (∏ l, |x - s l| ^ p) * ‖ψ x‖ ^ p := fun x ↦ by
    rw [hnorm, Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _),
      Real.finsetProd_rpow _ _ fun _ _ ↦ abs_nonneg _]
  obtain ⟨ξ, hξ⟩ := exists_forall_norm_quotient_le s i hψd hψ0 hnorm
    fun x ↦ hφ.norm_ofReal_le_one hp x
  set M : ℝ := ‖ψ ξ‖
  have hM0 : 0 < M := (norm_pos_iff.2 hψ0).trans_le (by simpa using hξ 0)
  obtain ⟨hint, hzero⟩ := integrable_psiFun_and_integral_compl hp hφ (hs0 i) (hs0 j) hab
  rw [← ha, ← hb] at hint hzero
  obtain ⟨hbi, hbv⟩ := hbeta a b hab
  have hsI : ∀ l, s l ∈ Icc a b := fun l ↦ hij l
  have ha1 : 1 ≤ a := hs1 i
  have hΨ : ∀ x, psiFun p φ a b x =
      ‖ψ x‖ ^ p * ((∏ l, |x - s l| ^ p) * x ^ 2 / (|x - a| * |x - b|)) := fun x ↦ by
    rw [psiFun, hnormp]
    ring
  -- the integral on `[a, b]`
  have hupper := setIntegral_psiFun_Icc_le hp hk s hsI hab ha1 hij' ha.symm hb.symm hξ
    hΨ hint hbi hbv
  -- the integral outside `[a, b]`
  have hlow := le_setIntegral_psiFun_compl hk4 hp s hsI ha1 hab hL3 hψd hψ.2.1 hψr hξ hM0
    hΨ hint
  have hfinal : (M ^ p * b ^ 2) * ((1 / 2 : ℝ) ^ p * c / 8) ≤
      (M ^ p * b ^ 2) * (B * L ^ ((k : ℝ) * p - 1)) := by
    have h1 : L ^ ((k : ℝ) * p - 1) = L ^ (p * ((k : ℝ) - 2)) * L ^ (2 * p - 1) := by
      rw [← Real.rpow_add hL0]
      ring_nf
    have h2 : (M / 2) ^ p = M ^ p * (1 / 2 : ℝ) ^ p := by
      rw [div_eq_mul_one_div, Real.mul_rpow hM0.le (by norm_num)]
    have h3 : (M / 2) ^ p * (c * b ^ 2) * (1 / 8) ≤
        M ^ p * b ^ 2 * L ^ (p * ((k : ℝ) - 2)) * (B * L ^ (2 * p - 1)) :=
      hlow.trans (hzero.trans_le hupper)
    rw [h2] at h3
    rw [h1]
    linear_combination h3
  have hb0 : 0 < b := by linarith
  have h := le_of_mul_le_mul_left hfinal (mul_pos (Real.rpow_pos_of_pos hM0 _) (pow_pos hb0 2))
  rw [hκ, div_le_iff₀ hB, mul_comm _ B]
  exact h

/-! ### Counting the zeros -/

/-- The order of a zero of an extremal function is at most `⌈1 / p⌉ + 1`. -/
private lemma IsExtremal.analyticOrderNatAt_le_ceil (hp : 0 < p) (hφ : IsExtremal p φ) {z : ℂ}
    (hz : φ z = 0) : analyticOrderNatAt φ z ≤ ⌈1 / p⌉₊ + 1 := by
  rcases le_or_gt (1 / 2) p with h | h
  · have h1 := (hφ.1.1.analyticAt z).analyticOrderAt_sub_eq_one_of_deriv_ne_zero
      (hφ.deriv_ne_zero h hz)
    rw [hz] at h1
    simp only [sub_zero] at h1
    rw [analyticOrderNatAt, h1]
    exact Nat.le_add_left 1 _
  · have h1 := hφ.analyticOrderNatAt_le hp h z
    have h2 : analyticOrderNatAt φ z ≤ ⌈1 / p⌉₊ := by
      exact_mod_cast h1.trans (Nat.le_ceil _)
    exact h2.trans (Nat.le_succ _)

/-- The number of zeros in the intervals of length `1` is bounded, with multiplicities. -/
theorem IsExtremal.exists_zeroCount_le (hp : 0 < p) (hφ : IsExtremal p φ) :
    ∃ d : ℕ, ∀ a : ℝ, zeroCount φ (Icc a (a + 1)) ≤ d := by
  set k : ℕ := max 2 ⌈4 / p⌉₊
  have hk : 2 ≤ k := le_max_left _ _
  obtain ⟨δ, hδ, h⟩ := exists_forall_zeros_spread hp hk
    ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _)))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  rw [div_lt_iff₀ hδ] at hN
  have hfin : ∀ a b : ℝ, (realZeros φ ∩ Icc a b).Finite :=
    finite_realZeros_inter_Icc hφ.1.1 (by rw [hφ.2.1]; exact one_ne_zero)
  set Z := (hfin (-1) 1).toFinset
  refine ⟨((k - 1) * (N + 1) + (k - 1) * (N + 1) + Z.card) * (⌈1 / p⌉₊ + 1), fun a ↦ ?_⟩
  set A := (hfin a (a + 1)).toFinset
  have hsum : zeroCount φ (Icc a (a + 1)) = ∑ x ∈ A, analyticOrderNatAt φ x := by
    have e : {t : ℝ | t ∈ Icc a (a + 1) ∧ φ t = 0} = realZeros φ ∩ Icc a (a + 1) := by
      ext x
      exact and_comm
    rw [zeroCount, e, finsum_mem_eq_finite_toFinset_sum _ (hfin a (a + 1))]
  have hAmem : ∀ x ∈ A, φ x = 0 ∧ x ∈ Icc a (a + 1) := fun x hx ↦
    (hfin a (a + 1)).mem_toFinset.1 hx
  -- the zeros of a solution in `[1, ∞)`
  have hside : ∀ ζ : ℂ → ℂ, IsExtremal p ζ → ∀ (B : Finset ℝ) (b : ℝ),
      (∀ x ∈ B, (1 ≤ x ∧ ζ x = 0) ∧ x ∈ Icc b (b + 1)) → B.card ≤ (k - 1) * (N + 1) :=
    fun ζ hζ B b hB ↦ card_le_of_spread hk hN (P := fun x ↦ 1 ≤ x ∧ ζ x = 0)
      (fun s hs h1 ↦ h ζ hζ s hs (fun i ↦ (h1 i).1) fun i ↦ (h1 i).2) B b hB
  have h1 : {x ∈ A | 1 ≤ x}.card ≤ (k - 1) * (N + 1) := by
    refine hside φ hφ _ (max a 1) fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx
    obtain ⟨h0, hxa⟩ := hAmem x hx.1
    exact ⟨⟨hx.2, h0⟩, max_le hxa.1 hx.2, hxa.2.trans (by linarith [le_max_left a 1])⟩
  have h2 : {x ∈ A | x ≤ -1}.card ≤ (k - 1) * (N + 1) := by
    rw [← Finset.card_image_of_injective _ neg_injective]
    refine hside _ hφ.comp_neg _ (max (-(a + 1)) 1) fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_filter] at hx
    obtain ⟨h0, hxa⟩ := hAmem x hx.1
    have h3 : 1 ≤ -x := by linarith [hx.2]
    refine ⟨⟨h3, by simpa using h0⟩, max_le (by linarith [hxa.2]) h3, ?_⟩
    linarith [le_max_left (-(a + 1)) 1, hxa.1]
  have h3 : A ⊆ {x ∈ A | 1 ≤ x} ∪ {x ∈ A | x ≤ -1} ∪ Z := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases le_or_gt 1 x with h4 | h4
    · exact Or.inl (Or.inl ⟨hx, h4⟩)
    rcases le_or_gt x (-1) with h5 | h5
    · exact Or.inl (Or.inr ⟨hx, h5⟩)
    exact Or.inr ((hfin (-1) 1).mem_toFinset.2 ⟨(hAmem x hx).1, h5.le, h4.le⟩)
  have h4 : A.card ≤ (k - 1) * (N + 1) + (k - 1) * (N + 1) + Z.card :=
    (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)) _))
  rw [hsum]
  refine (Finset.sum_le_card_nsmul A _ (⌈1 / p⌉₊ + 1) fun x hx ↦
    hφ.analyticOrderNatAt_le_ceil hp (hAmem x hx).1).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ h4

/-- The zeros `x ≥ 1` of `ζ` are split according to the number of zeros in `[1, x)` modulo
`k - 1`; each class is separated. -/
private def zeroClass (ζ : ℂ → ℂ) (k j : ℕ) : Set ℝ :=
  {x : ℝ | ζ x = 0 ∧ 1 ≤ x ∧ (realZeros ζ ∩ Ico 1 x).ncard % (k - 1) = j}

/-- If `k` zeros in `[1, ∞)` always have spread at least `δ`, then every `k`-th zero forms a
`δ`-separated set. -/
private lemma isSeparated_zeroClass {ζ : ℂ → ℂ} {k j : ℕ} (hk : 2 ≤ k) {δ : ℝ}
    (hfin : ∀ a b : ℝ, (realZeros ζ ∩ Icc a b).Finite)
    (h : ∀ s : Fin k → ℝ, StrictMono s → (∀ i, 1 ≤ s i ∧ ζ (s i) = 0) →
      ∀ i j, (∀ l, s i ≤ s l ∧ s l ≤ s j) → δ ≤ s j - s i) :
    IsSeparated δ (zeroClass ζ k j) := by
  have key : ∀ x ∈ zeroClass ζ k j, ∀ y ∈ zeroClass ζ k j, x < y → δ ≤ y - x := by
    intro x hx y hy hxy
    have hf1 : (realZeros ζ ∩ Ico 1 x).Finite :=
      (hfin 1 x).subset (inter_subset_inter_right _ Ico_subset_Icc_self)
    have hf2 : (realZeros ζ ∩ Ico x y).Finite :=
      (hfin x y).subset (inter_subset_inter_right _ Ico_subset_Icc_self)
    have hun : realZeros ζ ∩ Ico 1 y = (realZeros ζ ∩ Ico 1 x) ∪ (realZeros ζ ∩ Ico x y) := by
      rw [← inter_union_distrib_left, Ico_union_Ico_eq_Ico hx.2.1 hxy.le]
    have hdis : Disjoint (realZeros ζ ∩ Ico 1 x) (realZeros ζ ∩ Ico x y) :=
      (Ico_disjoint_Ico_same (a := (1 : ℝ)) (b := x) (c := y)).mono inter_subset_right
        inter_subset_right
    have hcard : (realZeros ζ ∩ Ico 1 y).ncard =
        (realZeros ζ ∩ Ico 1 x).ncard + (realZeros ζ ∩ Ico x y).ncard := by
      rw [hun, ncard_union_eq hdis hf1 hf2]
    have hpos : 0 < (realZeros ζ ∩ Ico x y).ncard :=
      (ncard_pos hf2).2 ⟨x, hx.1, le_rfl, hxy⟩
    have hmod : (k - 1) ∣ (realZeros ζ ∩ Ico x y).ncard := by
      have h1 : (realZeros ζ ∩ Ico 1 x).ncard ≡ (realZeros ζ ∩ Ico 1 y).ncard [MOD (k - 1)] :=
        hx.2.2.trans hy.2.2.symm
      rw [hcard] at h1
      exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' (realZeros ζ ∩ Ico 1 x).ncard
        (by rw [add_zero]; exact h1.symm))
    have hge : k - 1 ≤ (realZeros ζ ∩ Ico x y).ncard := Nat.le_of_dvd hpos hmod
    have hyn : y ∉ hf2.toFinset := by simp
    refine le_sub_of_le_card hk (P := fun x ↦ 1 ≤ x ∧ ζ x = 0) h (insert y hf2.toFinset)
      (fun z hz ↦ ?_) ?_
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨⟨hy.2.1, hy.1⟩, hxy.le, le_rfl⟩
      · rw [Finite.mem_toFinset] at hz
        exact ⟨⟨hx.2.1.trans hz.2.1, hz.1⟩, hz.2.1, hz.2.2.le⟩
    · rw [Finset.card_insert_of_notMem hyn, ← ncard_eq_toFinset_card _ hf2]
      lia
  intro x hx y hy hne
  rcases hne.lt_or_gt with hlt | hlt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)]
    exact key x hx y hy hlt
  · rw [abs_of_pos (sub_pos.2 hlt)]
    exact key y hy x hx hlt

/-- **Theorem 1.4 (a).** The zero set of an extremal function is a finite union of uniformly
discrete sets. (The zeros are real: `IsExtremal.im_eq_zero_of_apply_eq_zero`.) -/
theorem IsExtremal.exists_iUnion_uniformlyDiscrete (hp : 0 < p) (hφ : IsExtremal p φ) :
    ∃ (N : ℕ) (Λ : Fin N → Set ℝ), (∀ i, UniformlyDiscrete (Λ i)) ∧ realZeros φ = ⋃ i, Λ i := by
  set k : ℕ := max 2 ⌈4 / p⌉₊
  have hk : 2 ≤ k := le_max_left _ _
  obtain ⟨δ, hδ, h⟩ := exists_forall_zeros_spread hp hk
    ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _)))
  have hfin : ∀ ζ : ℂ → ℂ, IsExtremal p ζ → ∀ a b : ℝ, (realZeros ζ ∩ Icc a b).Finite :=
    fun ζ hζ ↦ finite_realZeros_inter_Icc hζ.1.1 (by rw [hζ.2.1]; exact one_ne_zero)
  have hsep : ∀ ζ : ℂ → ℂ, IsExtremal p ζ → ∀ j, IsSeparated δ (zeroClass ζ k j) :=
    fun ζ hζ j ↦ isSeparated_zeroClass hk (hfin ζ hζ)
      fun s hs h1 ↦ h ζ hζ s hs (fun i ↦ (h1 i).1) fun i ↦ (h1 i).2
  set Z : Set ℝ := realZeros φ ∩ Icc (-1) 1
  have : Finite Z := (hfin φ hφ (-1) 1).to_subtype
  set Λ : (Fin (k - 1) ⊕ Fin (k - 1)) ⊕ Z → Set ℝ :=
    Sum.elim (Sum.elim (fun j ↦ zeroClass φ k j)
      fun j ↦ {x | -x ∈ zeroClass (fun z ↦ φ (-z)) k j}) fun x ↦ {(x : ℝ)}
  have hud : ∀ i, UniformlyDiscrete (Λ i) := by
    rintro ((j | j) | x)
    · exact ⟨δ, hδ, hsep φ hφ j⟩
    · refine ⟨δ, hδ, fun a ha b hb hab ↦ ?_⟩
      have h' : δ ≤ |-a - -b| := hsep _ hφ.comp_neg j ha hb (neg_injective.ne hab)
      rwa [neg_sub_neg, abs_sub_comm] at h'
    · exact ⟨1, one_pos, pairwise_singleton _ _⟩
  have hU : realZeros φ = ⋃ i, Λ i := by
    refine Subset.antisymm (fun x hx ↦ mem_iUnion.2 ?_) (iUnion_subset ?_)
    · have hk1 : 0 < k - 1 := by lia
      rcases le_or_gt 1 x with h1 | h1
      · exact ⟨.inl (.inl ⟨_, Nat.mod_lt _ hk1⟩), hx, h1, rfl⟩
      rcases le_or_gt x (-1) with h2 | h2
      · refine ⟨.inl (.inr ⟨(realZeros (fun z ↦ φ (-z)) ∩ Ico 1 (-x)).ncard % (k - 1),
          Nat.mod_lt _ hk1⟩), ?_, by linarith, rfl⟩
        have h0 : φ x = 0 := hx
        simpa using h0
      exact ⟨.inr ⟨x, hx, h2.le, h1.le⟩, rfl⟩
    · rintro ((j | j) | x)
      · exact fun y hy ↦ hy.1
      · intro y hy
        have h0 := hy.1
        simpa [realZeros] using h0
      · exact singleton_subset_iff.2 x.property.1
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ((Fin (k - 1) ⊕ Fin (k - 1)) ⊕ Z)
  exact ⟨n, Λ ∘ e.symm, fun i ↦ hud _, hU.trans (e.symm.surjective.iUnion_comp Λ).symm⟩

/-! ### Theorem 1.4 (b) -/

/-- The two points `ξ ± y` together: by the arithmetic-geometric mean inequality and the lower bound
of the product of the values of `ψ`. -/
private lemma le_psiFun_add {φ ψ : ℂ → ℂ} {t s ξ y M c : ℝ} (hp : 0 < p)
    (heq : ∀ x : ℝ, ‖φ x‖ = |x - t| * |x - s| * ‖ψ x‖) (ht : 2 ≤ t) (hts : t < s)
    (hs : s - t ≤ 1 / 4) (hξ : ξ ∈ Icc t s) (hy : 2 * (s - t) ≤ y) (hy1 : y ≤ 1) (hM : 0 ≤ M)
    (hc : 0 ≤ c)
    (hg : c * M ^ 2 ≤ ‖ψ ((ξ - y : ℝ) : ℂ)‖ * ‖ψ ((ξ + y : ℝ) : ℂ)‖) :
    c ^ (p / 2) * min ((1 / 2 : ℝ) ^ (2 * (p - 1))) ((3 / 2) ^ (2 * (p - 1))) / 2 * M ^ p *
        s ^ 2 * y ^ (2 * p - 2) ≤
      psiFun p φ t s (ξ - y) + psiFun p φ t s (ξ + y) := by
  have hy0 : 0 < y := by linarith
  set c1 : ℝ := min ((1 / 2 : ℝ) ^ (2 * (p - 1))) ((3 / 2) ^ (2 * (p - 1)))
  have : 0 ≤ c1 := le_min (by positivity) (by positivity)
  have hΨ : ∀ x : ℝ, x ≠ t → x ≠ s →
      psiFun p φ t s x = ‖ψ x‖ ^ p * x ^ 2 * (|x - t| * |x - s|) ^ (p - 1) := by
    intro x hxt hxs
    have h0 : 0 < |x - t| * |x - s| :=
      mul_pos (abs_pos.2 (sub_ne_zero.2 hxt)) (abs_pos.2 (sub_ne_zero.2 hxs))
    rw [psiFun, heq, Real.mul_rpow h0.le (norm_nonneg _), Real.rpow_sub_one h0.ne']
    field_simp
  obtain ⟨hξ1, hξ2⟩ := hξ
  have hm1 : ξ - y < t := by linarith
  have hm2 : s < ξ + y := by linarith
  have hd : ∀ r ∈ Icc t s, (y / 2 ≤ |ξ - y - r| ∧ |ξ - y - r| ≤ 3 * y / 2) ∧
      (y / 2 ≤ |ξ + y - r| ∧ |ξ + y - r| ≤ 3 * y / 2) := by
    intro r hr
    rw [abs_of_neg (by linarith [hr.1] : ξ - y - r < 0),
      abs_of_pos (by linarith [hr.2] : 0 < ξ + y - r)]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hr.1, hr.2]
  have hdt := hd t (left_mem_Icc.2 hts.le)
  have hds := hd s (right_mem_Icc.2 hts.le)
  set P : ℝ := (|ξ - y - t| * |ξ - y - s|) * (|ξ + y - t| * |ξ + y - s|) with hP
  have hPl : (y / 2) ^ 4 ≤ P := by
    have h1 := mul_le_mul (mul_le_mul hdt.1.1 hds.1.1 (by positivity) (abs_nonneg _))
      (mul_le_mul hdt.2.1 hds.2.1 (by positivity) (abs_nonneg _)) (by positivity) (by positivity)
    exact le_trans (by ring_nf; exact le_rfl) h1
  have hPu : P ≤ (3 * y / 2) ^ 4 := by
    have h1 := mul_le_mul (mul_le_mul hdt.1.2 hds.1.2 (abs_nonneg _) (by positivity))
      (mul_le_mul hdt.2.2 hds.2.2 (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
    exact h1.trans (by ring_nf; exact le_rfl)
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hPl
  have hPp : (c1 * y ^ (2 * (p - 1))) ^ 2 ≤ P ^ (p - 1) := by
    have h4 : ∀ a : ℝ, 0 ≤ a → (a ^ 4) ^ (p - 1) = (a ^ (2 * (p - 1))) ^ 2 := by
      intro a ha
      rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha, ← Real.rpow_mul_natCast ha]
      ring_nf
    have key : ∀ a : ℝ, 0 < a → c1 ≤ a ^ (2 * (p - 1)) → (a * y) ^ 4 ^ 1 = (a * y) ^ 4 →
        (c1 * y ^ (2 * (p - 1))) ^ 2 ≤ ((a * y) ^ 4) ^ (p - 1) := by
      intro a ha h _
      rw [h4 _ (by positivity), Real.mul_rpow ha.le hy0.le]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right h (by positivity)) 2
    rcases le_total 1 p with h | h
    · refine (key (1 / 2) (by norm_num) (min_le_left _ _) (by rw [pow_one])).trans
        (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
      exact le_trans (by ring_nf; exact le_rfl) hPl
    · refine (key (3 / 2) (by norm_num) (min_le_right _ _) (by rw [pow_one])).trans
        (Real.rpow_le_rpow_of_nonpos hP0 ?_ (by linarith))
      exact hPu.trans (by ring_nf; exact le_rfl)
  have hx2 : s ^ 2 / 4 ≤ (ξ - y) * (ξ + y) := by
    have h1 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
    have h2 : s - 1 / 4 ≤ ξ := by linarith
    have h3 : (s - 1 / 4) ^ 2 ≤ ξ ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    nlinarith
  rw [hΨ (ξ - y) hm1.ne (by linarith), hΨ (ξ + y) (by linarith) hm2.ne']
  set A := ‖ψ ((ξ - y : ℝ) : ℂ)‖ ^ p * (ξ - y) ^ 2 * (|ξ - y - t| * |ξ - y - s|) ^ (p - 1)
    with hA
  set B := ‖ψ ((ξ + y : ℝ) : ℂ)‖ ^ p * (ξ + y) ^ 2 * (|ξ + y - t| * |ξ + y - s|) ^ (p - 1)
    with hB
  set Q : ℝ := (c ^ (p / 2) * M ^ p) * (s ^ 2 / 4) * (c1 * y ^ (2 * (p - 1))) with hQ
  have hAB : Q ^ 2 ≤ A * B := by
    have e : A * B = (‖ψ ((ξ - y : ℝ) : ℂ)‖ * ‖ψ ((ξ + y : ℝ) : ℂ)‖) ^ p *
        ((ξ - y) * (ξ + y)) ^ 2 * P ^ (p - 1) := by
      rw [hA, hB, hP, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
        Real.mul_rpow (by positivity : 0 ≤ |ξ - y - t| * |ξ - y - s|) (by positivity)]
      ring
    have e1 : (c ^ (p / 2) * M ^ p) ^ 2 = (c * M ^ 2) ^ p := by
      rw [mul_pow, ← Real.rpow_mul_natCast hc, Real.mul_rpow hc (sq_nonneg M),
        ← Real.rpow_natCast_mul hM, ← Real.rpow_mul_natCast hM, Nat.cast_ofNat,
        div_mul_cancel₀ p two_ne_zero, mul_comm p]
    rw [e, hQ, mul_pow, mul_pow, e1]
    exact mul_le_mul (mul_le_mul (Real.rpow_le_rpow (by positivity) hg hp.le)
      (pow_le_pow_left₀ (by positivity) hx2 2) (by positivity) (by positivity)) hPp
      (by positivity) (by positivity)
  have : 0 ≤ A := by rw [hA]; positivity
  have : 0 ≤ B := by rw [hB]; positivity
  have : 0 ≤ Q := by rw [hQ]; positivity
  have h2 : 2 * Q ≤ A + B := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    nlinarith [sq_nonneg (A - B)]
  refine le_trans (le_of_eq ?_) h2
  rw [hQ, show 2 * p - 2 = 2 * (p - 1) by ring]
  ring

/-- The upper bound of the integral of `Ψ` on `[t, s]` in the proof of Theorem 1.4 (b). -/
private lemma setIntegral_psiFun_Icc_le_of_two {t s ξ B : ℝ} (hp : 0 < p) (ht : 2 ≤ t)
    (hnorm : ∀ x : ℝ, ‖φ x‖ = |x - t| * |x - s| * ‖ψ x‖)
    (hmax : IsMaxOn (fun x : ℝ ↦ ‖ψ x‖) (Icc t s) ξ) (hint : Integrable (psiFun p φ t s))
    (hbi : IntegrableOn (fun x ↦ (x - t) ^ (p - 1) * (s - x) ^ (p - 1)) (Ioo t s))
    (hbv : ∫ x in Ioo t s, (x - t) ^ (p - 1) * (s - x) ^ (p - 1) = B * (s - t) ^ (2 * p - 1)) :
    ∫ x in Icc t s, psiFun p φ t s x ≤ ‖ψ ξ‖ ^ p * s ^ 2 * (B * (s - t) ^ (2 * p - 1)) := by
  rw [← hbv, ← integral_const_mul, integral_Icc_eq_integral_Ioo]
  refine setIntegral_mono_on hint.integrableOn (hbi.const_mul _) measurableSet_Ioo
    fun x hx ↦ ?_
  have hxt : 0 < x - t := sub_pos.2 hx.1
  have hxs : 0 < s - x := sub_pos.2 hx.2
  have hx2 : x ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith [hx.1]) hx.2.le 2
  have e : psiFun p φ t s x = ‖ψ x‖ ^ p * x ^ 2 * ((x - t) ^ (p - 1) * (s - x) ^ (p - 1)) := by
    rw [psiFun, hnorm, abs_of_pos hxt, abs_sub_comm x s, abs_of_pos hxs,
      Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow hxt.le hxs.le,
      Real.rpow_sub_one hxt.ne', Real.rpow_sub_one hxs.ne']
    field_simp
  rw [e]
  have h1 : ‖ψ x‖ ≤ ‖ψ ξ‖ := hmax (Ioo_subset_Icc_self hx)
  gcongr

/-- The lower bound of the integral of `Ψ` outside `[t, s]` in the proof of Theorem 1.4 (b):
away from the set `E` of values of `y` close to the distance from `ξ` to another zero, both points
`ξ ± y` contribute. -/
private lemma le_setIntegral_psiFun_compl_of_two {t s ξ θ τ : ℝ} {d : ℕ} {R : Finset ℝ}
    (hp : 0 < p) (ht : 2 ≤ t) (hts : t < s) (hst : s - t ≤ 1 / 4) (hξI : ξ ∈ Icc t s)
    (hnorm : ∀ x : ℝ, ‖φ x‖ = |x - t| * |x - s| * ‖ψ x‖) (hψd : Differentiable ℂ ψ)
    (hψt : AnalysisToolkit.IsExpTypeLE τ ψ) (hψz : ∀ z, ψ z = 0 → z.im = 0) (hξ0 : ψ ξ ≠ 0)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hRmem : ∀ r, r ∈ R ↔ r ∈ realZeros ψ ∧ r ∈ Icc (ξ - 2) (ξ + 2))
    (hcount : ∀ (F : Finset ℝ), ↑F ⊆ realZeros ψ → ∀ e : ℝ,
      ∑ r ∈ F with r ∈ Icc e (e + 1), analyticOrderNatAt ψ r ≤ d)
    (hint : Integrable (psiFun p φ t s)) :
    (θ ^ (4 * d) * (1 / 2) ^ (2 * d)) ^ (p / 2) *
        min ((1 / 2 : ℝ) ^ (2 * (p - 1))) ((3 / 2) ^ (2 * (p - 1))) / 2 * ‖ψ ξ‖ ^ p * s ^ 2 *
        ∫ y in Icc (2 * (s - t)) 1 \ ⋃ r ∈ R, Icc ((1 - θ) * |ξ - r|) ((1 + θ) * |ξ - r|),
          y ^ (2 * p - 2) ≤
      ∫ x in (Icc t s)ᶜ, psiFun p φ t s x := by
  set cg : ℝ := θ ^ (4 * d) * (1 / 2) ^ (2 * d)
  have hcg0 : 0 < cg := by positivity
  set M : ℝ := ‖ψ ξ‖
  have hM0 : 0 < M := norm_pos_iff.2 hξ0
  have hne : ∀ r ∈ realZeros ψ, r ≠ ξ := fun r hr h ↦ hξ0 (h ▸ hr)
  set G : Set ℝ := Icc (2 * (s - t)) 1 \
    ⋃ r ∈ R, Icc ((1 - θ) * |ξ - r|) ((1 + θ) * |ξ - r|)
  have hGm : MeasurableSet G :=
    measurableSet_Icc.diff (R.measurableSet_biUnion fun _ _ ↦ measurableSet_Icc)
  have : 0 < s - t := sub_pos.2 hts
  have hyi : IntegrableOn (fun y : ℝ ↦ y ^ (2 * p - 2)) G := by
    refine IntegrableOn.mono_set ?_ (sdiff_subset (s := Icc (2 * (s - t)) 1))
    refine (continuousOn_id.rpow_const fun y hy ↦ Or.inl ?_).integrableOn_Icc
    exact (lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * (s - t)) hy.1).ne'
  refine le_trans ?_ (setIntegral_add_reflect_le hint (fun x ↦ div_nonneg
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))) hts hξI hGm fun y hy ↦ hy.1.1)
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hyi.const_mul _)
    ((hint.comp_sub_left ξ).add (hint.comp_add_left ξ)).integrableOn hGm fun y hy ↦ ?_
  have hy0 : 0 ≤ y := le_trans (by positivity) hy.1.1
  have hg : cg * M ^ 2 ≤ ‖ψ ((ξ - y : ℝ) : ℂ)‖ * ‖ψ ((ξ + y : ℝ) : ℂ)‖ := by
    refine mul_sq_le_norm_mul_norm hψd hψt hψz hξ0 fun F hF ↦ ?_
    refine le_prod_zeros F _ hθ0 hθ1 hy0 hy.1.2 (fun r hr ↦ hne r (hF hr))
      (fun r hr h2r hyr ↦ hy.2 (mem_iUnion₂.2 ⟨r, (hRmem r).2 ⟨hF hr, ?_⟩, hyr⟩)) (hcount F hF)
    have h := abs_le.1 h2r
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  exact le_psiFun_add hp hnorm ht hts hst hξI hy.1.1 hy.1.2 hM0.le hcg0.le hg

/-- If every unit interval contains at most `d` zeros of `ψ`, then there are at most `4 d` of them
within distance `2` of a point. -/
private lemma card_le_of_sum_analyticOrderNatAt_le {ξ : ℝ} {d : ℕ} {R : Finset ℝ}
    (hψd : Differentiable ℂ ψ) (htop : ∀ z, analyticOrderAt ψ z ≠ ⊤) (hR : ↑R ⊆ realZeros ψ)
    (hRI : ∀ r ∈ R, r ∈ Icc (ξ - 2) (ξ + 2))
    (hcount : ∀ e : ℝ, ∑ r ∈ R with r ∈ Icc e (e + 1), analyticOrderNatAt ψ r ≤ d) :
    R.card ≤ 4 * d := by
  have h1 : ∀ r ∈ R, 1 ≤ analyticOrderNatAt ψ r := by
    intro r hr
    refine Nat.one_le_iff_ne_zero.2 fun h0 ↦ ?_
    have h2 := Nat.cast_analyticOrderNatAt (htop r)
    rw [h0, Nat.cast_zero, eq_comm, (hψd.analyticAt _).analyticOrderAt_eq_zero] at h2
    exact h2 (hR hr)
  rw [Finset.card_eq_sum_ones]
  exact (Finset.sum_le_sum h1).trans (sum_le_of_unit_intervals R _ hRI hcount)

/-- The common lower bound: the integral outside `[t, s]` compared with the one on `[t, s]`. -/
private lemma IsExtremal.exists_integral_le (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) :
    ∃ (D : ℕ) (θ c : ℝ), 0 < c ∧ 0 ≤ θ ∧ θ < 1 / 2 ∧ (D : ℝ) * θ ≤ 1 / 20 ∧
      ∀ t s : ℝ, φ t = 0 → φ s = 0 → 2 ≤ t → t < s → s - t ≤ 1 / 4 →
        ∃ (R : Finset ℝ) (ρ : ℝ → ℝ), R.card ≤ D ∧ (∀ r ∈ R, 0 < ρ r ∧ ρ r ≤ 2) ∧
          c * ∫ y in Icc (2 * (s - t)) 1 \ ⋃ r ∈ R, Icc ((1 - θ) * ρ r) ((1 + θ) * ρ r),
            y ^ (2 * p - 2) ≤ (s - t) ^ (2 * p - 1) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨d', hd'⟩ := hφ.exists_zeroCount_le hp0
  set d : ℕ := max d' 1
  have hd : ∀ a : ℝ, zeroCount φ (Icc a (a + 1)) ≤ d := fun a ↦ (hd' a).trans (le_max_left _ _)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast le_max_right d' 1
  obtain ⟨B, hB, hbeta⟩ := exists_beta_integral hp0
  set θ : ℝ := 1 / (80 * d) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 80 := by
    rw [hθ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  set cg : ℝ := θ ^ (4 * d) * (1 / 2) ^ (2 * d)
  have hcg0 : 0 < cg := by positivity
  set K : ℝ := cg ^ (p / 2) *
    min ((1 / 2 : ℝ) ^ (2 * (p - 1))) ((3 / 2) ^ (2 * (p - 1))) / 2
  have hK0 : 0 < K :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hcg0 _)
      (lt_min (by positivity) (by positivity))) two_pos
  refine ⟨4 * d, θ, K / B, div_pos hK0 hB, hθ0.le, by linarith, ?_,
    fun t s ht0 hs0 ht hts hst ↦ ?_⟩
  · rw [hθ]
    push_cast
    exact le_of_eq (by field_simp; ring)
  obtain ⟨ψ, hψ, heq, hψ0, -, hψz⟩ := hφ.exists_quotient hp0 {t, s} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl) <;> assumption)
  have hψd : Differentiable ℂ ψ := hψ.1
  have hψc : Continuous fun x : ℝ ↦ ‖ψ x‖ :=
    (hψd.continuous.comp Complex.continuous_ofReal).norm
  have heq' : ∀ z, φ z = (z - t) * (z - s) * ψ z := fun z ↦ by
    rw [heq, Finset.prod_pair hts.ne]
  have hnorm : ∀ x : ℝ, ‖φ x‖ = |x - t| * |x - s| * ‖ψ x‖ := fun x ↦ by
    rw [heq', norm_mul, norm_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hfinψ : ∀ a b : ℝ, (realZeros ψ ∩ Icc a b).Finite :=
    finite_realZeros_inter_Icc hψd hψ0
  have hφ00 : φ 0 ≠ 0 := by rw [hφ.2.1]; exact one_ne_zero
  -- the order of the zeros of `ψ`
  have horder : ∀ z : ℂ, analyticOrderNatAt ψ z ≤ analyticOrderNatAt φ z ∧
      analyticOrderAt ψ z ≠ ⊤ :=
    analyticOrderNatAt_le_of_eq_mul (P := fun z ↦ (z - t) * (z - s)) (by fun_prop) hψd
      (funext heq') hφ.1.1 hφ00 hψ0
  have hcount : ∀ (F : Finset ℝ), ↑F ⊆ realZeros ψ → ∀ e : ℝ,
      ∑ r ∈ F with r ∈ Icc e (e + 1), analyticOrderNatAt ψ r ≤ d := by
    intro F hF e
    refine (Finset.sum_le_sum (g := fun r : ℝ ↦ analyticOrderNatAt φ r)
      fun r _ ↦ (horder (r : ℂ)).1).trans (le_trans ?_ (hd e))
    refine sum_analyticOrderNatAt_le_zeroCount (finite_realZeros_inter_Icc hφ.1.1 hφ00 _ _) F
      fun r hr ↦ ?_
    have h : ψ r = 0 := hF hr
    change φ r = 0
    rw [heq', h, mul_zero]
  -- the maximum of `|ψ|` on `[t, s]`
  obtain ⟨ξ, hξI, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hts.le) hψc.continuousOn
  have hξ0 : ψ ξ ≠ 0 := by
    intro h0
    have hsub : Icc t s ⊆ realZeros ψ ∩ Icc t s := fun x hx ↦ by
      have h1 : ‖ψ x‖ ≤ ‖ψ ξ‖ := hmax hx
      rw [h0, norm_zero, norm_le_zero_iff] at h1
      exact ⟨h1, hx⟩
    exact Icc_infinite hts ((hfinψ t s).subset hsub)
  set M : ℝ := ‖ψ ξ‖
  have hM0 : 0 < M := norm_pos_iff.2 hξ0
  set R : Finset ℝ := (hfinψ (ξ - 2) (ξ + 2)).toFinset
  have hRmem : ∀ r, r ∈ R ↔ r ∈ realZeros ψ ∧ r ∈ Icc (ξ - 2) (ξ + 2) := fun r ↦
    (hfinψ (ξ - 2) (ξ + 2)).mem_toFinset
  have hRψ : (R : Set ℝ) ⊆ realZeros ψ := fun r hr ↦ ((hRmem r).1 hr).1
  have hne : ∀ r ∈ realZeros ψ, r ≠ ξ := fun r hr h ↦ hξ0 (h ▸ hr)
  have hRcard : R.card ≤ 4 * d :=
    card_le_of_sum_analyticOrderNatAt_le hψd (fun r ↦ (horder r).2) hRψ
      (fun r hr ↦ ((hRmem r).1 hr).2) (hcount R hRψ)
  have hρ : ∀ r ∈ R, 0 < |ξ - r| ∧ |ξ - r| ≤ 2 := fun r hr ↦ by
    refine ⟨abs_pos.2 (sub_ne_zero.2 (hne r (hRψ hr)).symm), ?_⟩
    have h := ((hRmem r).1 hr).2
    exact abs_sub_le_iff.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨R, fun r ↦ |ξ - r|, hRcard, hρ, ?_⟩
  set G : Set ℝ := Icc (2 * (s - t)) 1 \
    ⋃ r ∈ R, Icc ((1 - θ) * |ξ - r|) ((1 + θ) * |ξ - r|)
  obtain ⟨hint, hzero⟩ := integrable_psiFun_and_integral_compl hp0 hφ ht0 hs0 hts
  obtain ⟨hbi, hbv⟩ := hbeta t s hts
  have hupper := setIntegral_psiFun_Icc_le_of_two hp0 ht hnorm hmax hint hbi hbv
  -- the integral outside `[t, s]`
  have hlow : K * M ^ p * s ^ 2 * ∫ y in G, y ^ (2 * p - 2) ≤
      ∫ x in (Icc t s)ᶜ, psiFun p φ t s x :=
    le_setIntegral_psiFun_compl_of_two hp0 ht hts hst hξI hnorm hψd hψ.2.1 hψz hξ0 hθ0
      (by linarith) hRmem hcount hint
  have h := hlow.trans (hzero.trans_le hupper)
  have hs0' : 0 < s := by linarith
  have hfinal : (M ^ p * s ^ 2) * (K * ∫ y in G, y ^ (2 * p - 2)) ≤
      (M ^ p * s ^ 2) * (B * (s - t) ^ (2 * p - 1)) := by
    linear_combination h
  have h' := le_of_mul_le_mul_left hfinal (mul_pos (Real.rpow_pos_of_pos hM0 _) (pow_pos hs0' 2))
  rw [div_mul_eq_mul_div, div_le_iff₀ hB, mul_comm _ B]
  exact h'

/-- The case `p > 1/2` of Theorem 1.4 (b). -/
private lemma IsExtremal.exists_le_sub_of_half_lt (hp : 1 / 2 < p) (hφ : IsExtremal p φ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t s : ℝ, φ t = 0 → φ s = 0 → 2 ≤ t → t < s → s - t ≤ 1 / 4 → δ ≤ s - t := by
  obtain ⟨D, θ, c, hc, hθ0, -, hDθ, h⟩ := hφ.exists_integral_le hp.le
  set c3 : ℝ := min 1 ((1 / 2 : ℝ) ^ (2 * p - 2))
  have hc30 : 0 < c3 := lt_min one_pos (by positivity)
  have he : 0 < 2 * p - 1 := by linarith
  have hκ : 0 < c * (c3 * (3 / 10)) := by positivity
  refine ⟨(c * (c3 * (3 / 10))) ^ (2 * p - 1)⁻¹, Real.rpow_pos_of_pos hκ _,
    fun t s ht0 hs0 ht hts hst ↦ ?_⟩
  obtain ⟨R, ρ, hR, hρ, hle⟩ := h t s ht0 hs0 ht hts hst
  have hδ : 0 < s - t := sub_pos.2 hts
  rw [Real.rpow_inv_le_iff_of_pos hκ.le hδ.le he]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hle
  set E : Set ℝ := ⋃ r ∈ R, Icc ((1 - θ) * ρ r) ((1 + θ) * ρ r)
  have hEm : MeasurableSet E := R.measurableSet_biUnion fun _ _ ↦ measurableSet_Icc
  have hEfin : volume E < ∞ :=
    measure_biUnion_lt_top R.finite_toSet fun _ _ ↦ measure_Icc_lt_top
  have hEvol : volume.real E ≤ 1 / 5 := by
    refine (measureReal_biUnion_finset_le R _).trans ?_
    have h1 : ∀ r ∈ R, volume.real (Icc ((1 - θ) * ρ r) ((1 + θ) * ρ r)) ≤ 4 * θ := by
      intro r hr
      have h2 := mul_nonneg hθ0 (hρ r hr).1.le
      rw [Real.volume_real_Icc_of_le (by linarith)]
      have h3 := mul_le_mul_of_nonneg_left (hρ r hr).2 hθ0
      linarith
    refine (Finset.sum_le_card_nsmul R _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    have h2 : (R.card : ℝ) * θ ≤ D * θ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hR) hθ0
    linarith
  set G : Set ℝ := Icc (1 / 2) 1 \ E
  have hGvol : 3 / 10 ≤ volume.real G := by
    have h1 := le_measureReal_sdiff (μ := volume) (s₁ := Icc (1 / 2 : ℝ) 1) (s₂ := E) hEfin.ne
    rw [Real.volume_real_Icc_of_le (by norm_num)] at h1
    linarith
  have hint : IntegrableOn (fun y : ℝ ↦ y ^ (2 * p - 2)) (Icc (2 * (s - t)) 1) := by
    refine (continuousOn_id.rpow_const fun y hy ↦ Or.inl ?_).integrableOn_Icc
    exact (lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * (s - t)) hy.1).ne'
  have hsub : G ⊆ Icc (2 * (s - t)) 1 \ E :=
    sdiff_subset_sdiff_left (Icc_subset_Icc_left (by linarith))
  have h1 : c3 * volume.real G ≤ ∫ y in G, y ^ (2 * p - 2) := by
    refine setIntegral_ge_of_const_le_real (measurableSet_Icc.diff hEm)
      (measure_ne_top_of_subset sdiff_subset measure_Icc_lt_top.ne) (fun y hy ↦ ?_)
      (hint.mono_set (hsub.trans sdiff_subset))
    have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1.1
    rcases le_total (2 * p - 2) 0 with h2 | h2
    · exact (min_le_left _ _).trans
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 hy.1.2 h2)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by norm_num) hy.1.1 h2)
  refine (mul_le_mul_of_nonneg_left hGvol hc30.le).trans (h1.trans ?_)
  refine setIntegral_mono_set (hint.mono_set sdiff_subset) ?_ (Eventually.of_forall hsub)
  refine ae_restrict_of_forall_mem (measurableSet_Icc.diff hEm) fun y hy ↦ ?_
  exact Real.rpow_nonneg (le_trans (by positivity) hy.1.1) _

/-- The case `p = 1/2` of Theorem 1.4 (b). -/
private lemma IsExtremal.exists_le_sub_of_eq_half (hp : p = 1 / 2) (hφ : IsExtremal p φ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t s : ℝ, φ t = 0 → φ s = 0 → 2 ≤ t → t < s → s - t ≤ 1 / 4 → δ ≤ s - t := by
  obtain ⟨D, θ, c, hc, hθ0, hθ1, hDθ, h⟩ := hφ.exists_integral_le hp.ge
  refine ⟨Real.exp (-(1 / c + 1)) / 2, by positivity, fun t s ht0 hs0 ht hts hst ↦ ?_⟩
  obtain ⟨R, ρ, hR, hρ, hle⟩ := h t s ht0 hs0 ht hts hst
  have hδ : 0 < s - t := sub_pos.2 hts
  have hδ2 : 0 < 2 * (s - t) := by positivity
  have e1 : 2 * p - 2 = -1 := by rw [hp]; norm_num
  have e2 : 2 * p - 1 = 0 := by rw [hp]; norm_num
  rw [e1, e2, Real.rpow_zero] at hle
  simp only [Real.rpow_neg_one] at hle
  set I : ℝ → Set ℝ := fun r ↦ Icc ((1 - θ) * ρ r) ((1 + θ) * ρ r)
  set E : Set ℝ := ⋃ r ∈ R, I r
  have hEm : MeasurableSet E := R.measurableSet_biUnion fun _ _ ↦ measurableSet_Icc
  set S : Set ℝ := Icc (2 * (s - t)) 1 with hS
  have hSpos : ∀ y ∈ S, 0 < y := fun y hy ↦ hδ2.trans_le hy.1
  have hint : IntegrableOn (fun y : ℝ ↦ y⁻¹) S :=
    (continuousOn_id.inv₀ fun y hy ↦ (hSpos y hy).ne').integrableOn_Icc
  have hnn : ∀ y ∈ S, (0 : ℝ) ≤ y⁻¹ := fun y hy ↦ inv_nonneg.2 (hSpos y hy).le
  have htot : ∫ y in S, y⁻¹ = Real.log (1 / (2 * (s - t))) := by
    have h1 : 2 * (s - t) ≤ 1 := by linarith
    rw [hS, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1,
      integral_inv_of_pos hδ2 one_pos]
  -- the part of the integral in one of the intervals
  have hone : ∀ r ∈ R, ∫ y in S, (I r).indicator (fun y ↦ y⁻¹) y ≤ 4 * θ := by
    intro r hr
    have hρ0 := (hρ r hr).1
    have hlo : 0 < (1 - θ) * ρ r := mul_pos (by linarith) hρ0
    have hle' : (1 - θ) * ρ r ≤ (1 + θ) * ρ r :=
      mul_le_mul_of_nonneg_right (by linarith) hρ0.le
    rw [setIntegral_indicator measurableSet_Icc]
    have h1 : ∫ y in S ∩ I r, y⁻¹ ≤ ∫ _y in S ∩ I r, ((1 - θ) * ρ r)⁻¹ := by
      refine setIntegral_mono_on (hint.mono_set inter_subset_left)
        (integrableOn_const (measure_ne_top_of_subset inter_subset_right
          measure_Icc_lt_top.ne)) (measurableSet_Icc.inter measurableSet_Icc) fun y hy ↦ ?_
      exact inv_anti₀ hlo hy.2.1
    have h2 : volume.real (S ∩ I r) ≤ 2 * θ * ρ r := by
      refine (measureReal_mono inter_subset_right measure_Icc_lt_top.ne).trans_eq ?_
      rw [Real.volume_real_Icc_of_le hle']
      ring
    rw [setIntegral_const, smul_eq_mul] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hlo.le)).trans ?_)
    rw [← div_eq_mul_inv, div_le_iff₀ hlo]
    have h3 : 0 ≤ θ * ρ r * (1 - 2 * θ) :=
      mul_nonneg (mul_nonneg hθ0 hρ0.le) (by linarith)
    linear_combination 2 * h3
  have hE5 : ∫ y in S, E.indicator (fun y ↦ y⁻¹) y ≤ 1 / 5 := by
    have h1 : ∫ y in S, E.indicator (fun y ↦ y⁻¹) y ≤
        ∫ y in S, ∑ r ∈ R, (I r).indicator (fun y ↦ y⁻¹) y := by
      refine setIntegral_mono_on (hint.indicator hEm)
        (integrable_finsetSum _ fun r _ ↦ hint.indicator measurableSet_Icc) measurableSet_Icc
        fun y hy ↦ ?_
      have h2 : ∀ r ∈ R, 0 ≤ (I r).indicator (fun y ↦ y⁻¹) y := fun r _ ↦
        indicator_apply_nonneg fun _ ↦ hnn y hy
      by_cases hyE : y ∈ E
      · obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 hyE
        rw [indicator_of_mem hyE]
        refine le_trans ?_ (Finset.single_le_sum h2 hr)
        rw [indicator_of_mem hyr]
      · rw [indicator_of_notMem hyE]
        exact Finset.sum_nonneg h2
    rw [integral_finsetSum _ fun r _ ↦ hint.indicator measurableSet_Icc] at h1
    refine h1.trans ((Finset.sum_le_card_nsmul R _ _ hone).trans ?_)
    rw [nsmul_eq_mul]
    have h2 : (R.card : ℝ) * θ ≤ D * θ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hR) hθ0
    linarith
  have hsplit : ∫ y in S, y⁻¹ ≤ (∫ y in S \ E, y⁻¹) + 1 / 5 := by
    have h1 := integral_inter_add_sdiff (s := S) hEm hint
    rw [setIntegral_indicator hEm] at hE5
    linarith
  have h1 : ∫ y in S \ E, y⁻¹ ≤ 1 / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact hle
  have h2 : Real.log (1 / (2 * (s - t))) ≤ 1 / c + 1 := by linarith
  rw [one_div (2 * (s - t)), Real.log_inv, neg_le] at h2
  have h3 := (Real.le_log_iff_exp_le hδ2).1 h2
  linarith

/-- The zeros of an extremal function in `[2, ∞)` are uniformly separated, `1/2 ≤ p`. -/
private lemma IsExtremal.exists_le_sub (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) :
    ∃ δ : ℝ, 0 < δ ∧ IsSeparated δ {x : ℝ | φ x = 0 ∧ 2 ≤ x} := by
  obtain ⟨δ, hδ, h⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ t s : ℝ, φ t = 0 → φ s = 0 → 2 ≤ t → t < s → s - t ≤ 1 / 4 → δ ≤ s - t := by
    rcases hp.lt_or_eq with h | h
    · exact hφ.exists_le_sub_of_half_lt h
    · exact hφ.exists_le_sub_of_eq_half h.symm
  have key : ∀ t s : ℝ, φ t = 0 → φ s = 0 → 2 ≤ t → t < s → min δ (1 / 4) ≤ s - t := by
    intro t s ht0 hs0 ht hts
    rcases le_or_gt (s - t) (1 / 4) with h' | h'
    · exact (min_le_left _ _).trans (h t s ht0 hs0 ht hts h')
    · exact (min_le_right _ _).trans h'.le
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), fun x hx y hy hne ↦ ?_⟩
  rcases hne.lt_or_gt with hlt | hlt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)]
    exact key x y hx.1 hy.1 hx.2 hlt
  · rw [abs_of_pos (sub_pos.2 hlt)]
    exact key y x hy.1 hx.1 hy.2 hlt

/-- **Theorem 1.4 (b).** If `p ≥ 1/2`, the zero set is uniformly discrete. -/
theorem IsExtremal.uniformlyDiscrete (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) :
    UniformlyDiscrete (realZeros φ) := by
  obtain ⟨δ1, hδ1, h1⟩ := hφ.exists_le_sub hp
  obtain ⟨δ2, hδ2, h2⟩ := hφ.comp_neg.exists_le_sub hp
  obtain ⟨δ3, hδ3, h3⟩ := uniformlyDiscrete_of_finite (finite_realZeros_inter_Icc hφ.1.1
    (by rw [hφ.2.1]; exact one_ne_zero) (-3) 3)
  refine ⟨min (min δ1 δ2) (min δ3 1), lt_min (lt_min hδ1 hδ2) (lt_min hδ3 one_pos),
    fun x hx y hy hne ↦ ?_⟩
  -- two zeros at distance less than `1` are both in `[2, ∞)`, in `(-∞, -2]` or in `[-3, 3]`
  rcases le_or_gt 1 |x - y| with h | h
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans h
  have h' := abs_lt.1 h
  by_cases hpos : 2 ≤ x ∧ 2 ≤ y
  · exact ((min_le_left _ _).trans (min_le_left _ _)).trans
      (h1 ⟨hx, hpos.1⟩ ⟨hy, hpos.2⟩ hne)
  by_cases hneg : x ≤ -2 ∧ y ≤ -2
  · have h4 : δ2 ≤ |-x - -y| := h2 (x := -x) ⟨by simpa [realZeros] using hx, by linarith [hneg.1]⟩
      (y := -y) ⟨by simpa [realZeros] using hy, by linarith [hneg.2]⟩ (neg_injective.ne hne)
    rw [neg_sub_neg, abs_sub_comm] at h4
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans h4
  rw [not_and_or, not_le, not_le] at hpos hneg
  have hx3 : x ∈ Icc (-3 : ℝ) 3 := by
    constructor
    · rcases hpos with _ | _ <;> rcases hneg with _ | _ <;> linarith [h'.1, h'.2]
    · rcases hpos with _ | _ <;> linarith [h'.1, h'.2]
  have hy3 : y ∈ Icc (-3 : ℝ) 3 := by
    constructor
    · rcases hneg with _ | _ <;> linarith [h'.1, h'.2]
    · rcases hpos with _ | _ <;> linarith [h'.1, h'.2]
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans (h3 ⟨hx, hx3⟩ ⟨hy, hy3⟩ hne)

end PointEval
