/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Variation
public import AnalysisToolkit.PaleyWiener.Zeros

/-!
# Auxiliary lemmas for the separation of the zeros

Products over the zeros, division by finitely many zeros, the Beta integral on an interval and
counting arguments, used in `PointEvaluation.Separated`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ ψ : ℂ → ℂ}

/-! ### Zeros and products over zeros -/

/-- An entire function which is not zero at some real point has finitely many zeros in an
interval. -/
lemma finite_realZeros_inter_Icc_of_apply_ne_zero (hψ : Differentiable ℂ ψ) {ξ : ℝ}
    (hξ : ψ ξ ≠ 0) (a b : ℝ) :
    (realZeros ψ ∩ Icc a b).Finite := by
  have h := finite_realZeros_inter_Icc (f := fun z ↦ ψ (z + ξ))
    (hψ.comp (differentiable_id.add_const _)) (by simpa using hξ) (a - ξ) (b - ξ)
  refine (h.image (· + ξ)).subset fun x hx ↦ ⟨x - ξ, ⟨?_, ?_⟩, sub_add_cancel x ξ⟩
  · have h0 : ψ (x : ℂ) = 0 := hx.1
    simpa [realZeros] using h0
  · exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩

/-- The orders of finitely many zeros of `ψ` in `S` add up to at most `zeroCount ψ S`. -/
lemma sum_analyticOrderNatAt_le_zeroCount {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hfin : (realZeros ψ ∩ S).Finite) (F : Finset ℝ) (hF : ↑F ⊆ realZeros ψ) :
    ∑ s ∈ F with s ∈ S, analyticOrderNatAt ψ s ≤ zeroCount ψ S := by
  have e : {t : ℝ | t ∈ S ∧ ψ t = 0} = realZeros ψ ∩ S := by
    ext x
    exact and_comm
  rw [zeroCount, e, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
  rw [Finset.mem_filter] at hx
  exact hfin.mem_toFinset.2 ⟨hF hx.1, hx.2⟩

/-- A product over points `s` with weights `w s`: the points are put in classes according to the
side of `ξ` and to `⌊|ξ - s| / η⌋`, and a class has total weight at most `m`. -/
lemma pow_le_prod_of_classes (F : Finset ℝ) (w : ℝ → ℕ) {ξ η c : ℝ} {m : ℕ}
    (hη : 0 < η) (a : ℝ → ℝ) (b : ℕ → ℝ) (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1) (hc0 : 0 ≤ c)
    (hbc : ∀ n, c ≤ ∏ j ∈ Finset.range n, b j) (hab : ∀ s ∈ F, b ⌊|ξ - s| / η⌋₊ ≤ a s)
    (hw : ∀ e : ℝ, ∑ s ∈ F with s ∈ Icc e (e + η), w s ≤ m) :
    c ^ (2 * m) ≤ ∏ s ∈ F, a s ^ w s := by
  set κ : ℝ → Bool × ℕ := fun s ↦ (decide (ξ ≤ s), ⌊|ξ - s| / η⌋₊)
  set N : ℕ := F.sup (fun s ↦ ⌊|ξ - s| / η⌋₊) + 1
  set K : Finset (Bool × ℕ) := Finset.univ ×ˢ Finset.range N with hK
  have hmaps : ∀ s ∈ F, κ s ∈ K := fun s hs ↦
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun s ↦ ⌊|ξ - s| / η⌋₊) hs))⟩
  have hfib : ∀ k ∈ K, b k.2 ^ m ≤ ∏ s ∈ F with κ s = k, b (κ s).2 ^ w s := by
    intro k _
    have e1 : ∏ s ∈ F with κ s = k, b (κ s).2 ^ w s = b k.2 ^ ∑ s ∈ F with κ s = k, w s := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      rw [(Finset.mem_filter.1 hs).2]
    rw [e1]
    refine pow_le_pow_of_le_one (hb0 _) (hb1 _) ?_
    refine le_trans (Finset.sum_le_sum_of_subset fun s hs ↦ ?_)
      (hw (if k.1 then ξ + η * k.2 else ξ - η * (k.2 + 1)))
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨hs.1, ?_⟩
    have h1 : decide (ξ ≤ s) = k.1 := congrArg Prod.fst hs.2
    have h2 : ⌊|ξ - s| / η⌋₊ = k.2 := congrArg Prod.snd hs.2
    have h3 : (k.2 : ℝ) * η ≤ |ξ - s| := by
      rw [← h2, ← le_div_iff₀ hη]
      exact Nat.floor_le (by positivity)
    have h4 : |ξ - s| ≤ (k.2 + 1) * η := by
      rw [← h2, ← div_le_iff₀ hη]
      exact (Nat.lt_floor_add_one _).le
    rcases le_or_gt ξ s with h | h
    · have h5 : k.1 = true := by rw [← h1]; simpa using h
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)] at h3 h4
      simp only [h5, ite_true]
      exact ⟨by linarith, by linarith⟩
    · have h5 : k.1 = false := by rw [← h1]; simpa using h
      rw [abs_of_nonneg (sub_nonneg.2 h.le)] at h3 h4
      simp only [h5, Bool.false_eq_true, ite_false]
      exact ⟨by linarith, by linarith⟩
  calc c ^ (2 * m) ≤ (∏ j ∈ Finset.range N, b j) ^ (2 * m) := pow_le_pow_left₀ hc0 (hbc N) _
    _ = ∏ k ∈ K, b k.2 ^ m := by
      rw [hK, Finset.prod_product]
      simp only [Fintype.prod_bool, Finset.prod_pow, two_mul, pow_add]
      exact (mul_pow _ _ _).symm
    _ ≤ ∏ k ∈ K, ∏ s ∈ F with κ s = k, b (κ s).2 ^ w s :=
      Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg (hb0 _) _) hfib
    _ = ∏ s ∈ F, b (κ s).2 ^ w s := Finset.prod_fiberwise_of_maps_to hmaps _
    _ ≤ ∏ s ∈ F, a s ^ w s :=
      Finset.prod_le_prod₀ (fun s _ ↦ pow_nonneg (hb0 _) _)
        fun s hs ↦ pow_le_pow_left₀ (hb0 _) (hab s hs) _

/-- Wallis' product. -/
lemma two_div_pi_le_prod_one_sub (n : ℕ) :
    2 / Real.pi ≤ ∏ j ∈ Finset.range n, (1 - 1 / (4 * (j : ℝ) ^ 2)) := by
  set P : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.range n, (1 - (1 / 2 : ℝ) ^ 2 / ((j : ℝ) + 1) ^ 2)
  have hf : ∀ j : ℕ, 0 ≤ 1 - (1 / 2 : ℝ) ^ 2 / ((j : ℝ) + 1) ^ 2 ∧
      1 - (1 / 2 : ℝ) ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ 1 := by
    intro j
    have h1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 :=
      one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg j))
    refine ⟨?_, ?_⟩
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    · exact sub_le_self _ (by positivity)
  have hP : Antitone P := antitone_nat_of_succ_le fun n ↦ by
    simp only [P, Finset.prod_range_succ]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ ↦ (hf j).1) (hf n).2
  have hlim : Tendsto P atTop (𝓝 (2 / Real.pi)) := by
    have h := (Real.tendsto_euler_sin_prod (1 / 2)).const_mul (2 / Real.pi)
    have e : Real.sin (Real.pi * (1 / 2)) = 1 := by
      rw [mul_one_div, Real.sin_pi_div_two]
    rw [e, mul_one] at h
    refine h.congr fun n ↦ ?_
    simp only [P]
    field_simp
  rcases n with _ | n
  · rw [Finset.prod_range_zero, div_le_one Real.pi_pos]
    exact Real.two_le_pi
  have e : ∏ j ∈ Finset.range (n + 1), (1 - 1 / (4 * (j : ℝ) ^ 2)) = P n := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      div_zero, sub_zero, mul_one, P, Nat.cast_add, Nat.cast_one]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp
    ring
  rw [e]
  exact hP.le_of_tendsto hlim n

/-- The lower bound for the product `g(y)` follows from one for its finite subproducts. -/
lemma mul_sq_le_norm_mul_norm {c t ξ y : ℝ} (hψ : Differentiable ℂ ψ)
    (ht : AnalysisToolkit.IsExpTypeLE t ψ) (hz : ∀ z, ψ z = 0 → z.im = 0) (hξ : ψ ξ ≠ 0)
    (h : ∀ F : Finset ℝ, ↑F ⊆ realZeros ψ →
      c ≤ ∏ s ∈ F, |1 - y ^ 2 / (ξ - s) ^ 2| ^ analyticOrderNatAt ψ s) :
    c * ‖ψ ξ‖ ^ 2 ≤ ‖ψ ((ξ - y : ℝ) : ℂ)‖ * ‖ψ ((ξ + y : ℝ) : ℂ)‖ := by
  have hp := (hasProd_symmetrization hψ ht hz hξ (y : ℂ)).norm
  have e1 : (fun s : realZeros ψ ↦ ‖(1 - (y : ℂ) ^ 2 / ((ξ : ℂ) - ((s : ℝ) : ℂ)) ^ 2) ^
        analyticOrderNatAt ψ ((s : ℝ) : ℂ)‖) =
      fun s : realZeros ψ ↦ |1 - y ^ 2 / (ξ - s) ^ 2| ^ analyticOrderNatAt ψ ((s : ℝ) : ℂ) := by
    funext s
    rw [norm_pow, ← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  rw [e1, norm_div, norm_mul, norm_pow] at hp
  push_cast
  rw [← le_div_iff₀ (by positivity)]
  refine ge_of_tendsto' hp fun F ↦ ?_
  have h' := h (F.map (Function.Embedding.subtype _)) fun x hx ↦ by
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.1 hx
    exact s.property
  rwa [Finset.prod_map] at h'

/-! ### Division by the zeros -/

/-- A function of `PW^p` is divisible in `PW^p` by the factors of finitely many of its real
zeros. -/
private lemma exists_eq_prod_mul (hφ : φ ∈ PW p) (T : Finset ℝ) (hT : ∀ t ∈ T, φ t = 0) :
    ∃ ψ ∈ PW p, ∀ z, φ z = (∏ t ∈ T, (z - (t : ℂ))) * ψ z := by
  induction T using Finset.induction_on with
  | empty => exact ⟨φ, hφ, by simp⟩
  | insert a T ha ih =>
    obtain ⟨ψ, hψ, he⟩ := ih fun t ht ↦ hT t (Finset.mem_insert_of_mem ht)
    have hψa : ψ a = 0 := by
      have h := he a
      rw [hT a (Finset.mem_insert_self a T), eq_comm, mul_eq_zero] at h
      refine h.resolve_left (Finset.prod_ne_zero_iff.2 fun t ht ↦ sub_ne_zero.2 fun h' ↦ ?_)
      exact ha (Complex.ofReal_injective h' ▸ ht)
    refine ⟨dslope ψ a, AnalysisToolkit.dslope_mem_paleyWienerLp hψ hψa, fun z ↦ ?_⟩
    have h := sub_smul_dslope ψ (a : ℂ) z
    rw [hψa, sub_zero, smul_eq_mul] at h
    rw [he z, Finset.prod_insert ha, ← h]
    ring

/-- An extremal function divided by the factors of finitely many of its zeros. -/
lemma IsExtremal.exists_quotient (hp : 0 < p) (hφ : IsExtremal p φ) (T : Finset ℝ)
    (hT : ∀ t ∈ T, φ t = 0) :
    ∃ ψ : ℂ → ℂ, ψ ∈ PW p ∧ (∀ z, φ z = (∏ t ∈ T, (z - (t : ℂ))) * ψ z) ∧ ψ 0 ≠ 0 ∧
      (∀ x : ℝ, (ψ x).im = 0) ∧ ∀ z, ψ z = 0 → z.im = 0 := by
  obtain ⟨ψ, hψ, he⟩ := exists_eq_prod_mul hφ.1 T hT
  have hψd : Differentiable ℂ ψ := hψ.1
  refine ⟨ψ, hψ, he, fun h ↦ ?_, fun x ↦ ?_, fun z h ↦ ?_⟩
  · have h0 := he 0
    rw [hφ.2.1, h, mul_zero] at h0
    exact one_ne_zero h0
  · have hc : Continuous fun x : ℝ ↦ (ψ x).im :=
      Complex.continuous_im.comp (hψd.continuous.comp Complex.continuous_ofReal)
    refine congrFun (Continuous.ext_on (T.finite_toSet.countable.dense_compl ℝ) hc
      (continuous_const (y := (0 : ℝ))) fun y hy ↦ ?_) x
    have h := he y
    have e : ∏ t ∈ T, ((y : ℂ) - (t : ℂ)) = ((∏ t ∈ T, (y - t) : ℝ) : ℂ) := by push_cast; rfl
    rw [e] at h
    have h' := congrArg Complex.im h
    rw [hφ.im_ofReal_eq_zero hp, Complex.im_ofReal_mul, eq_comm, mul_eq_zero] at h'
    refine h'.resolve_left (Finset.prod_ne_zero_iff.2 fun t ht ↦ sub_ne_zero.2 fun hyt ↦ ?_)
    exact hy (hyt ▸ ht)
  · exact hφ.im_eq_zero_of_apply_eq_zero hp (by rw [he z, h, mul_zero])

/-- The Beta integral on an interval. -/
lemma exists_beta_integral (hp : 0 < p) : ∃ B : ℝ, 0 < B ∧ ∀ a b : ℝ, a < b →
    IntegrableOn (fun x ↦ (x - a) ^ (p - 1) * (b - x) ^ (p - 1)) (Ioo a b) ∧
      ∫ x in Ioo a b, (x - a) ^ (p - 1) * (b - x) ^ (p - 1) = B * (b - a) ^ (2 * p - 1) := by
  set g : ℝ → ℝ := fun u ↦ u ^ (p - 1) * (1 - u) ^ (p - 1) with hg
  have hgi : IntervalIntegrable g volume 0 1 := by
    have h := (Complex.betaIntegral_convergent (u := (p : ℂ)) (v := (p : ℂ)) (by simpa)
      (by simpa)).norm
    refine h.congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le zero_le_one] at hx
    have h1 : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
    simp only [hg]
    rw [norm_mul, h1, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
      Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.2 hx.2), Complex.sub_re, Complex.ofReal_re,
      Complex.one_re]
  have hpos : 0 < ∫ u in (0 : ℝ)..1, g u :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hgi (fun x hx ↦
      mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.2 hx.2) _)) one_pos
  refine ⟨_, hpos, fun a b hab ↦ ?_⟩
  set L : ℝ := b - a with hL
  have hL0 : 0 < L := sub_pos.2 hab
  set h : ℝ → ℝ := fun x ↦ L ^ (2 * p - 2) * g (x / L - a / L) with hh
  have heq : EqOn h (fun x ↦ (x - a) ^ (p - 1) * (b - x) ^ (p - 1)) (Ioo a b) := by
    intro x hx
    have h1 : x - a = L * (x / L - a / L) := by field_simp
    have h2 : b - x = L * (1 - (x / L - a / L)) := by rw [hL]; field_simp; ring
    have h3 : 0 ≤ x / L - a / L := by
      rw [div_sub_div_same]
      exact div_nonneg (by linarith [hx.1]) hL0.le
    have h4 : 0 ≤ 1 - (x / L - a / L) := by
      rw [div_sub_div_same, sub_nonneg, div_le_one hL0]
      linarith [hx.2]
    have h5 : L ^ (2 * p - 2) = L ^ (p - 1) * L ^ (p - 1) := by
      rw [← Real.rpow_add hL0]
      ring_nf
    simp only [hh, hg]
    conv_rhs => rw [h1, h2, Real.mul_rpow hL0.le h3, Real.mul_rpow hL0.le h4]
    rw [h5]
    ring
  have hi : IntervalIntegrable h volume a b := by
    have h1 := (hgi.comp_mul_right (c := L⁻¹)).comp_sub_right a
    have e1 : (0 : ℝ) / L⁻¹ + a = a := by simp
    have e2 : (1 : ℝ) / L⁻¹ + a = b := by rw [one_div, inv_inv, hL, sub_add_cancel]
    rw [e1, e2] at h1
    refine (h1.const_mul (L ^ (2 * p - 2))).congr fun x _ ↦ ?_
    simp only [hh]
    congr 2
    ring
  have hv : ∫ x in a..b, h x = (∫ u in (0 : ℝ)..1, g u) * L ^ (2 * p - 1) := by
    have e1 : a / L - a / L = 0 := sub_self _
    have e2 : b / L - a / L = 1 := by rw [div_sub_div_same, ← hL, div_self hL0.ne']
    have e3 : L ^ (2 * p - 1) = L ^ (2 * p - 2) * L := by
      rw [← Real.rpow_add_one hL0.ne']
      ring_nf
    simp only [hh]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div_sub g hL0.ne', e1,
      e2, smul_eq_mul, e3]
    ring
  have hi' : IntegrableOn h (Ioo a b) :=
    (hi.1).mono_set Ioo_subset_Ioc_self
  refine ⟨hi'.congr_fun heq measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo heq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le, hv]

/-! ### Counting the points of a spread set -/

/-- If every `k` points of a set have spread at least `δ`, then so has every finite subset with at
least `k` points. -/
lemma le_sub_of_le_card {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} {P : ℝ → Prop}
    (h : ∀ s : Fin k → ℝ, StrictMono s → (∀ i, P (s i)) →
      ∀ i j, (∀ l, s i ≤ s l ∧ s l ≤ s j) → δ ≤ s j - s i)
    (U : Finset ℝ) {u v : ℝ} (hU : ∀ x ∈ U, P x ∧ x ∈ Icc u v) (hc : k ≤ U.card) :
    δ ≤ v - u := by
  obtain ⟨V, hVU, hV⟩ := Finset.exists_subset_card_eq hc
  set s : Fin k → ℝ := fun i ↦ V.orderEmbOfFin hV i
  have hs : ∀ i, s i ∈ U := fun i ↦ hVU (V.orderEmbOfFin_mem hV i)
  have hsm : StrictMono s := (V.orderEmbOfFin hV).strictMono
  have h' := h s hsm (fun i ↦ (hU _ (hs i)).1) ⟨0, by lia⟩ ⟨k - 1, by lia⟩ fun l ↦
    ⟨hsm.monotone (Fin.mk_le_mk.2 (Nat.zero_le _)),
      hsm.monotone (Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt l.isLt))⟩
  exact h'.trans (sub_le_sub (hU _ (hs _)).2.2 (hU _ (hs _)).2.1)

/-- If every `k` points of `P` have spread at least `δ > 1/N`, a unit interval contains at most
`(k - 1)(N + 1)` points of `P`. -/
lemma card_le_of_spread {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} {N : ℕ} (hN : 1 < N * δ)
    {P : ℝ → Prop}
    (h : ∀ s : Fin k → ℝ, StrictMono s → (∀ i, P (s i)) →
      ∀ i j, (∀ l, s i ≤ s l ∧ s l ≤ s j) → δ ≤ s j - s i)
    (A : Finset ℝ) (b : ℝ) (hA : ∀ x ∈ A, P x ∧ x ∈ Icc b (b + 1)) :
    A.card ≤ (k - 1) * (N + 1) := by
  by_contra! hlt
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hN
      exact absurd hN (by norm_num)
    · exact_mod_cast h0
  have hmaps : ∀ x ∈ A, ⌊(x - b) * N⌋₊ ∈ Finset.range (N + 1) := fun x hx ↦ by
    refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_of_le ?_))
    exact mul_le_of_le_one_left hN0.le (by linarith [(hA x hx).2.2])
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
    (n := k - 1) (by rwa [Finset.card_range, mul_comm])
  have h' := le_sub_of_le_card hk h {x ∈ A | ⌊(x - b) * N⌋₊ = j} (u := b + j / N)
    (v := b + (j + 1) / N) (fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      have h0 : 0 ≤ (x - b) * N := mul_nonneg (by linarith [(hA x hx.1).2.1]) hN0.le
      refine ⟨(hA x hx.1).1, ?_, ?_⟩
      · have h1 : (j : ℝ) / N ≤ x - b := by
          rw [div_le_iff₀ hN0, ← hx.2]
          exact Nat.floor_le h0
        linarith
      · have h1 : x - b ≤ (j + 1) / N := by
          rw [le_div_iff₀ hN0, ← hx.2]
          exact (Nat.lt_floor_add_one _).le
        linarith) (by lia)
  have e : b + (j + 1) / N - (b + j / N) = 1 / (N : ℝ) := by ring
  rw [e, le_div_iff₀ hN0, mul_comm] at h'
  exact h'.not_gt hN

/-! ### Uniformly discrete sets and products over separated points -/

/-- A finite set is uniformly discrete. -/
lemma uniformlyDiscrete_of_finite {Λ : Set ℝ} (h : Λ.Finite) : UniformlyDiscrete Λ := by
  induction Λ, h using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, pairwise_empty _⟩
  | @insert a s ha hs ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    obtain ⟨ε, hε, h'⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ s, ε ≤ |a - b| := by
      rcases s.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, by simp [he]⟩
      obtain ⟨c, hc, hmin⟩ := s.exists_min_image (fun b ↦ |a - b|) hs hne
      have hac : a ≠ c := fun h ↦ ha (h ▸ hc)
      exact ⟨_, abs_pos.2 (sub_ne_zero.2 hac), hmin⟩
    refine ⟨min δ ε, lt_min hδ hε, pairwise_insert.2 ⟨h.mono' fun _ _ ↦ (min_le_left _ _).trans,
      fun b hb _ ↦ ⟨(min_le_right _ _).trans (h' b hb), ?_⟩⟩⟩
    rw [abs_sub_comm]
    exact (min_le_right _ _).trans (h' b hb)

/-- The total order of at most four unit intervals. -/
lemma sum_le_of_unit_intervals (F : Finset ℝ) (w : ℝ → ℕ) {ξ : ℝ} {d : ℕ}
    (hF : ∀ s ∈ F, s ∈ Icc (ξ - 2) (ξ + 2))
    (hw : ∀ e : ℝ, ∑ s ∈ F with s ∈ Icc e (e + 1), w s ≤ d) : ∑ s ∈ F, w s ≤ 4 * d := by
  have h1 : ∀ s ∈ F, w s ≤ ∑ i ∈ Finset.range 4,
      if s ∈ Icc (ξ - 2 + (i : ℕ)) (ξ - 2 + (i : ℕ) + 1) then w s else 0 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hF s hs
    set i : ℕ := min 3 ⌊s - (ξ - 2)⌋₊ with hi
    have hmem : s ∈ Icc (ξ - 2 + (i : ℕ)) (ξ - 2 + (i : ℕ) + 1) := by
      have h0 : 0 ≤ s - (ξ - 2) := by linarith
      have h3 : (i : ℝ) ≤ s - (ξ - 2) :=
        (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le h0)
      refine ⟨by linarith, ?_⟩
      rcases le_total 3 ⌊s - (ξ - 2)⌋₊ with h | h
      · rw [hi, min_eq_left h]
        push_cast
        linarith
      · rw [hi, min_eq_right h]
        linarith [Nat.lt_floor_add_one (s - (ξ - 2))]
    refine le_trans (by rw [ite_eq_left hmem]) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_left 3 _))))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ d fun i _ ↦ ?_).trans_eq (by simp)
  rw [← Finset.sum_filter]
  exact hw _

/-- The product of `1 - 1/j²`, `j ≥ 2`. -/
private lemma half_le_prod_one_sub (n : ℕ) :
    (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range n, if j < 2 then 1 else 1 - 1 / (j : ℝ) ^ 2 := by
  have h : ∀ n, 2 ≤ n → ∏ j ∈ Finset.range n, (if j < 2 then 1 else 1 - 1 / (j : ℝ) ^ 2) =
      (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [Finset.prod_range_succ]
    | succ n hn ih =>
      have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
      have h3 : (n : ℝ) ≠ 0 := by linarith
      rw [Finset.prod_range_succ, ih, ite_eq_right hn.not_gt, Nat.cast_add_one,
        add_sub_cancel_right]
      field_simp
      ring
  rcases le_or_gt 2 n with hn | hn
  · have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [h n hn, div_le_div_iff₀ two_pos (by linarith)]
    linarith
  · rw [Finset.prod_eq_one fun j hj ↦ ite_eq_left ((Finset.mem_range.1 hj).trans hn)]
    norm_num

/-- The lower bound of `g(y)`: the zeros near `ξ` are avoided by `y`, and the other ones are put in
classes. -/
lemma le_prod_zeros (F : Finset ℝ) (w : ℝ → ℕ) {ξ y θ : ℝ} {d : ℕ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hξ : ∀ s ∈ F, s ≠ ξ)
    (hE : ∀ s ∈ F, |ξ - s| ≤ 2 → y ∉ Icc ((1 - θ) * |ξ - s|) ((1 + θ) * |ξ - s|))
    (hw : ∀ e : ℝ, ∑ s ∈ F with s ∈ Icc e (e + 1), w s ≤ d) :
    θ ^ (4 * d) * (1 / 2) ^ (2 * d) ≤ ∏ s ∈ F, |1 - y ^ 2 / (ξ - s) ^ 2| ^ w s := by
  rw [← Finset.prod_filter_mul_prod_filter_not F (fun s ↦ |ξ - s| < 2)]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · have hsum : ∑ s ∈ F with |ξ - s| < 2, w s ≤ 4 * d := by
      refine sum_le_of_unit_intervals _ w (ξ := ξ) (fun s hs ↦ ?_) fun e ↦ ?_
      · have h := abs_lt.1 (Finset.mem_filter.1 hs).2
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
      · exact (Finset.sum_le_sum_of_subset
          (Finset.filter_subset_filter _ (Finset.filter_subset _ F))).trans (hw e)
    refine (pow_le_pow_of_le_one hθ.le hθ1 hsum).trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg hθ.le _)
      fun s hs ↦ pow_le_pow_left₀ hθ.le ?_ _
    rw [Finset.mem_filter] at hs
    have hρ : 0 < |ξ - s| := abs_pos.2 (sub_ne_zero.2 (hξ s hs.1).symm)
    set u : ℝ := y / |ξ - s| with hu
    have hu0 : 0 ≤ u := div_nonneg hy0 hρ.le
    have e : y ^ 2 / (ξ - s) ^ 2 = u ^ 2 := by rw [hu, div_pow, sq_abs]
    rw [e]
    have h := hE s hs.1 hs.2.le
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · have h1 : u < 1 - θ := by rwa [hu, div_lt_iff₀ hρ]
      refine le_trans ?_ (le_abs_self _)
      have h2 := pow_le_pow_left₀ hu0 h1.le 2
      nlinarith
    · have h1 : 1 + θ < u := by rwa [hu, lt_div_iff₀ hρ]
      refine le_trans ?_ (neg_le_abs _)
      have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + θ) h1.le 2
      nlinarith
  · have h := pow_le_prod_of_classes (F.filter fun s ↦ ¬ |ξ - s| < 2) w (ξ := ξ) (η := 1)
      (c := 1 / 2) (m := d) one_pos (fun s ↦ |1 - y ^ 2 / (ξ - s) ^ 2|)
      (fun j ↦ if j < 2 then 1 else 1 - 1 / (j : ℝ) ^ 2) ?_ ?_ (by norm_num) half_le_prod_one_sub
      (fun s hs ↦ ?_) fun e ↦ ?_
    · exact h
    · intro j
      split_ifs with h
      · exact zero_le_one
      have h1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by lia : 1 ≤ j))
      rw [sub_nonneg, div_le_one (by positivity)]
      exact h1
    · intro j
      split_ifs
      · exact le_rfl
      exact sub_le_self _ (by positivity)
    · rw [Finset.mem_filter, not_lt] at hs
      have hj : 2 ≤ ⌊|ξ - s|⌋₊ := Nat.le_floor (by simpa using hs.2)
      have hj0 : (0 : ℝ) < ⌊|ξ - s|⌋₊ := by exact_mod_cast (by lia : 0 < ⌊|ξ - s|⌋₊)
      simp only [div_one, ite_eq_right hj.not_gt]
      refine le_trans (sub_le_sub_left ?_ 1) (le_abs_self _)
      refine div_le_div₀ zero_le_one (pow_le_one₀ hy0 hy1) (pow_pos hj0 2) ?_
      rw [← sq_abs (ξ - s)]
      exact pow_le_pow_left₀ hj0.le (Nat.floor_le (abs_nonneg _)) 2
    · exact (Finset.sum_le_sum_of_subset
        (Finset.filter_subset_filter _ (Finset.filter_subset _ F))).trans (hw e)

/-- The orders of the zeros of a factor `ψ` of `φ = P ψ` are finite and at most those of `φ`. -/
lemma analyticOrderNatAt_le_of_eq_mul {P φ ψ : ℂ → ℂ} (hP : Differentiable ℂ P)
    (hψ : Differentiable ℂ ψ) (e : φ = P * ψ) (hφ : Differentiable ℂ φ) (hφ0 : φ 0 ≠ 0)
    (hψ0 : ψ 0 ≠ 0) (z : ℂ) :
    analyticOrderNatAt ψ z ≤ analyticOrderNatAt φ z ∧ analyticOrderAt ψ z ≠ ⊤ := by
  have hfin : ∀ g : ℂ → ℂ, Differentiable ℂ g → g 0 ≠ 0 → analyticOrderAt g z ≠ ⊤ := by
    intro g hg hg0
    have han : AnalyticOnNhd ℂ g univ := fun w _ ↦ hg.analyticAt w
    refine han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 0)
      (mem_univ z) ?_
    rw [(hg.analyticAt 0).analyticOrderAt_eq_zero.2 hg0]
    exact ENat.zero_ne_top
  refine ⟨?_, hfin ψ hψ hψ0⟩
  have h := analyticOrderAt_mul (hP.analyticAt z) (hψ.analyticAt z)
  rw [← e] at h
  exact ENat.toNat_le_toNat (h ▸ le_add_self) (hfin φ hφ hφ0)

/-! ### Integrals on two symmetric sets -/

/-- For `f ≥ 0`, `ξ ∈ [t, s]` and `G ⊆ [2 (s - t), ∞)`, the integral of `f (ξ - y) + f (ξ + y)`
over `G` is at most the integral of `f` outside `[t, s]`. -/
lemma setIntegral_add_reflect_le {f : ℝ → ℝ} (hf : Integrable f) (hf0 : ∀ x, 0 ≤ f x)
    {t s ξ : ℝ} (hts : t < s) (hξ : ξ ∈ Icc t s) {G : Set ℝ} (hG : MeasurableSet G)
    (hGsub : ∀ y ∈ G, 2 * (s - t) ≤ y) :
    ∫ y in G, (f (ξ - y) + f (ξ + y)) ≤ ∫ x in (Icc t s)ᶜ, f x := by
  set L : Set ℝ := (fun x ↦ ξ - x) ⁻¹' G
  set U : Set ℝ := (fun x ↦ x - ξ) ⁻¹' G
  have hUm : MeasurableSet U := hG.preimage (measurable_id.sub_const ξ)
  have h1 : ∫ x in L, f x = ∫ y in G, f (ξ - y) := by
    have h := (Measure.measurePreserving_sub_left volume ξ).setIntegral_preimage_emb
      (Homeomorph.subLeft ξ).measurableEmbedding (fun y ↦ f (ξ - y)) G
    simpa only [sub_sub_cancel] using h
  have h2 : ∫ x in U, f x = ∫ y in G, f (ξ + y) := by
    have h := (measurePreserving_sub_right volume ξ).setIntegral_preimage_emb
      (Homeomorph.subRight ξ).measurableEmbedding (fun y ↦ f (ξ + y)) G
    simpa only [add_sub_cancel] using h
  have hdis : Disjoint L U := by
    refine disjoint_left.2 fun x hxL hxU ↦ ?_
    have h3 : 2 * (s - t) ≤ ξ - x := hGsub _ hxL
    have h4 : 2 * (s - t) ≤ x - ξ := hGsub _ hxU
    linarith
  have hsub : L ∪ U ⊆ (Icc t s)ᶜ := by
    rintro x (hx | hx) h
    · have h3 : 2 * (s - t) ≤ ξ - x := hGsub _ hx
      linarith [h.1, hξ.2]
    · have h3 : 2 * (s - t) ≤ x - ξ := hGsub _ hx
      linarith [h.2, hξ.1]
  have hsum : ∫ x in L ∪ U, f x = ∫ y in G, (f (ξ - y) + f (ξ + y)) := by
    rw [setIntegral_union hdis hUm hf.integrableOn hf.integrableOn, h1, h2]
    exact (integral_add (hf.comp_sub_left ξ).integrableOn (hf.comp_add_left ξ).integrableOn).symm
  exact hsum ▸ setIntegral_mono_set hf.integrableOn (.of_forall hf0) (Eventually.of_forall hsub)

end PointEval
