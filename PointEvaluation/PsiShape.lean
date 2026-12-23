/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.WeightedProd
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The real analysis behind Lemmas 4.3 and 4.4

Functions `Ψ x = c |x - u| ^ q |x - v| ^ q Θ x`, where `Θ` is a weighted product whose points are
at distance at least `σ` from the interval `[u, v]`: the maximum point in `(u, v)`, its distance to
the ends, and the bound of the maximum by the value at the midpoint.
-/

public section

open MeasureTheory Set Filter Topology

namespace PointEval

variable {ι : Type*} {s β : ι → ℝ} {Ψ : ℝ → ℝ} {a c q u v w x σ A : ℝ}

/-- The hypotheses on the points of `Θ`: local finiteness, summability, nonnegative exponents. -/
structure WPData (s β : ι → ℝ) : Prop where
  /-- finitely many points in a bounded set -/
  finite : ∀ R : ℝ, {i | |s i| ≤ R}.Finite
  /-- convergence of the product -/
  summable : Summable fun i ↦ β i / (1 + s i ^ 2)
  /-- nonnegative exponents -/
  nonneg : ∀ i, 0 ≤ β i

namespace WPData

/-- The hypotheses are invariant under the reflection of the points. -/
lemma neg (h : WPData s β) : WPData (fun i ↦ -s i) β :=
  ⟨fun R ↦ by simpa only [abs_neg] using h.finite R, by simpa only [neg_sq] using h.summable,
    h.nonneg⟩

/-- `Θ` has no point in `(l, r)`. -/
lemma eq_zero_of_mem (l r : ℝ) (hfree : ∀ i, β i ≠ 0 → s i ∉ Ioo l r) (hx : x ∈ Ioo l r) :
    ∀ i, s i = x → β i = 0 := fun i e ↦ by_contra fun h0 ↦ hfree i h0 (e ▸ hx)

/-- Points outside `(l, r)`, in the form of two inequalities. -/
lemma free_of_far {l r : ℝ} (hfar : ∀ i, β i ≠ 0 → s i ≤ l ∨ r ≤ s i) :
    ∀ i, β i ≠ 0 → s i ∉ Ioo l r := fun i h0 h ↦ by
  rcases hfar i h0 with h' | h'
  exacts [h.1.not_ge h', h.2.not_ge h']

/-- The derivative of `Θ` on an interval without points. -/
lemma hasDerivAt (h : WPData s β) (a : ℝ) {l r : ℝ} (hfar : ∀ i, β i ≠ 0 → s i ≤ l ∨ r ≤ s i)
    (hx : x ∈ Ioo l r) :
    HasDerivAt (weightedProd a s β) (weightedProd a s β x * wpLogDeriv a s β x) x :=
  (hasDerivAt_weightedProd h.finite h.summable a
    (eq_zero_of_mem l r (free_of_far hfar) hx)).2

/-- `Θ` is positive on an interval without points. -/
lemma pos (h : WPData s β) (a : ℝ) {l r : ℝ} (hfar : ∀ i, β i ≠ 0 → s i ≤ l ∨ r ≤ s i)
    (hx : x ∈ Ioo l r) : 0 < weightedProd a s β x :=
  weightedProd_pos h.finite h.summable a (eq_zero_of_mem l r (free_of_far hfar) hx)

/-- The logarithmic derivative of `Θ` is antitone on an interval without points. -/
lemma antitoneOn (h : WPData s β) (a : ℝ) {l r : ℝ} (hfar : ∀ i, β i ≠ 0 → s i ≤ l ∨ r ≤ s i) :
    AntitoneOn (wpLogDeriv a s β) (Ioo l r) :=
  antitoneOn_wpLogDeriv h.finite h.summable h.nonneg a (free_of_far hfar)

end WPData

/-- The derivative of `|y - u| ^ q` off `u`. -/
lemma hasDerivAt_abs_sub_rpow (q : ℝ) (hx : x ≠ u) :
    HasDerivAt (fun y ↦ |y - u| ^ q) (|x - u| ^ q * (q / (x - u))) x := by
  have h0 : x - u ≠ 0 := sub_ne_zero.2 hx
  refine (((hasDerivAt_abs h0).comp x ((hasDerivAt_id x).sub_const u)).rpow_const (p := q)
    (Or.inl (by simpa using abs_ne_zero.2 h0))).congr_deriv ?_
  have hs : (SignType.sign (x - u) : ℝ) * (x - u) = |x - u| := sign_mul_self (x - u)
  have h1 : (SignType.sign (x - u) : ℝ) / |x - u| = 1 / (x - u) := by
    rw [div_eq_div_iff (abs_ne_zero.2 h0) h0, hs, one_mul]
  rw [Function.comp_apply, id_eq, Real.rpow_sub_one (abs_ne_zero.2 h0), mul_one,
    show q / (x - u) = q * (1 / (x - u)) by ring, ← h1]
  ring

/-! ### Real analysis -/

/-- The bound of an integral over `(u, v)` of a function at most `M` that decays at the rate `k`
after the point `y`. -/
private lemma setIntegral_Ioo_le_of_antitoneOn_mul_exp {f : ℝ → ℝ} {y k M : ℝ}
    (hint : Integrable f) (huy : u ≤ y) (hyv : y < v) (hk : 0 < k) (hM : 0 ≤ M)
    (hle : ∀ x ∈ Ioo u v, f x ≤ M) (hfy : f y ≤ M)
    (hdec : AntitoneOn (fun x ↦ f x * Real.exp (k * x)) (Ico y v)) :
    ∫ x in Ioo u v, f x ≤ (y - u + 1 / k) * M := by
  have hexp : ∀ x ∈ Ico y v, f x ≤ M * Real.exp (-k * (x - y)) := by
    intro x hx
    have h1 := hdec (left_mem_Ico.2 hyv) hx hx.1
    rw [show -k * (x - y) = k * y - k * x by ring, Real.exp_sub,
      mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]
    exact h1.trans (mul_le_mul_of_nonneg_right hfy (Real.exp_pos _).le)
  have hI1 : ∫ x in u..y, f x ≤ (y - u) * M := by
    refine (intervalIntegral.integral_mono_on_of_le_Ioo huy hint.intervalIntegrable
      (intervalIntegrable_const (c := M)) fun x hx ↦ hle x ⟨hx.1, hx.2.trans hyv⟩).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hI2 : ∫ x in y..v, f x ≤ M / k := by
    have hcont : Continuous fun x ↦ M * Real.exp (-k * (x - y)) := by fun_prop
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hyv.le hint.intervalIntegrable
      (hcont.intervalIntegrable _ _) fun x hx ↦ hexp x ⟨hx.1.le, hx.2⟩).trans ?_
    have hF : ∀ x, HasDerivAt (fun x ↦ -(M / k) * Real.exp (-k * (x - y)))
        (M * Real.exp (-k * (x - y))) x := fun x ↦ by
      refine ((((hasDerivAt_id x).sub_const _).const_mul (-k)).exp.const_mul
        (-(M / k))).congr_deriv ?_
      simp only [id_eq]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
      (hcont.intervalIntegrable _ _), sub_self, mul_zero, Real.exp_zero]
    have : 0 ≤ M / k * Real.exp (-k * (v - y)) :=
      mul_nonneg (div_nonneg hM hk.le) (Real.exp_pos _).le
    linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (huy.trans hyv.le),
    ← intervalIntegral.integral_add_adjacent_intervals (b := y)
      hint.intervalIntegrable hint.intervalIntegrable]
  refine (add_le_add hI1 hI2).trans_eq ?_
  ring

/-- A balance between a gap and its complement is preserved by the reflection `x ↦ -x`. -/
lemma setIntegral_balance_comp_neg {f : ℝ → ℝ} {u v : ℝ}
    (hbal : ∫ x in Ioo u v, f x = ∫ x in (Ioo u v)ᶜ, f x) :
    ∫ x in Ioo (-v) (-u), f (-x) = ∫ x in (Ioo (-v) (-u))ᶜ, f (-x) := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioo u v = Ioo (-v) (-u) := by
    rw [neg_preimage, neg_Ioo]
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hemb : MeasurableEmbedding (fun x : ℝ ↦ -x) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  rw [← hpre, ← preimage_compl, hmp.setIntegral_preimage_emb hemb f,
    hmp.setIntegral_preimage_emb hemb f, hbal]

/-- A monotonicity criterion for a function with a logarithmic derivative `L`. -/
private lemma monotoneOn_mul_exp {f L : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D) (k : ℝ)
    (hc : ContinuousOn f D) (hd : ∀ x ∈ interior D, HasDerivAt f (f x * L x) x)
    (hf : ∀ x ∈ interior D, 0 ≤ f x) (hL : ∀ x ∈ interior D, 0 ≤ L x + k) :
    MonotoneOn (fun x ↦ f x * Real.exp (k * x)) D := by
  have h : ∀ x ∈ interior D, HasDerivAt (fun x ↦ f x * Real.exp (k * x))
      (f x * (L x + k) * Real.exp (k * x)) x := fun x hx ↦ by
    refine ((hd x hx).mul ((hasDerivAt_id x).const_mul k).exp).congr_deriv ?_
    simp only [id_eq]
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg hD (hc.mul (by fun_prop))
    (fun x hx ↦ (h x hx).hasDerivWithinAt) fun x hx ↦ ?_
  exact mul_nonneg (mul_nonneg (hf x hx) (hL x hx)) (Real.exp_pos _).le

/-- The criterion for a function to decrease, with the logarithmic derivative `L`. -/
private lemma antitoneOn_mul_exp {f L : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D) (k : ℝ)
    (hc : ContinuousOn f D) (hd : ∀ x ∈ interior D, HasDerivAt f (f x * L x) x)
    (hf : ∀ x ∈ interior D, 0 ≤ f x) (hL : ∀ x ∈ interior D, L x + k ≤ 0) :
    AntitoneOn (fun x ↦ f x * Real.exp (k * x)) D := by
  have h : ∀ x ∈ interior D, HasDerivAt (fun x ↦ f x * Real.exp (k * x))
      (f x * (L x + k) * Real.exp (k * x)) x := fun x hx ↦ by
    refine ((hd x hx).mul ((hasDerivAt_id x).const_mul k).exp).congr_deriv ?_
    simp only [id_eq]
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos hD (hc.mul (by fun_prop))
    (fun x hx ↦ (h x hx).hasDerivWithinAt) fun x hx ↦ ?_
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hf x hx) (hL x hx))
    (Real.exp_pos _).le

/-! ### Two zeros -/

section Two

variable (h : WPData s β) (hσ : 0 < σ) (huv : u < v)
  (hfar : ∀ i, β i ≠ 0 → s i ≤ u - σ ∨ v + σ ≤ s i) (hc : 0 < c) (hq : 0 < q)
  (hΨ : ∀ x, Ψ x = c * |x - u| ^ q * |x - v| ^ q * weightedProd a s β x)

include h hσ hfar hΨ hq in
/-- `Ψ` is continuous on `[u, v]`. -/
private lemma continuousOn_two : ContinuousOn Ψ (Icc u v) := by
  have h1 : ContinuousOn (weightedProd a s β) (Icc u v) := fun x hx ↦
    (h.hasDerivAt a hfar (show x ∈ Ioo (u - σ) (v + σ) from
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)).continuousAt.continuousWithinAt
  have h2 : ∀ z : ℝ, Continuous fun y : ℝ ↦ |y - z| ^ q := fun z ↦
    (continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ ↦ Or.inr hq.le
  exact (((continuous_const.mul (h2 u)).mul (h2 v)).continuousOn.mul h1).congr fun x _ ↦ hΨ x

include h hσ hfar hΨ hc in
/-- `Ψ` is positive in `(u, v)`. -/
private lemma pos_two (hx : x ∈ Ioo u v) : 0 < Ψ x := by
  have h1 := h.pos a hfar (show x ∈ Ioo (u - σ) (v + σ) from
    ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rw [hΨ]
  have h2 : 0 < |x - u| := abs_pos.2 (sub_ne_zero.2 hx.1.ne')
  have h3 : 0 < |x - v| := abs_pos.2 (sub_ne_zero.2 hx.2.ne)
  positivity

include h hσ hfar hΨ in
/-- The logarithmic derivative of `Ψ` in `(u, v)`. -/
private lemma hasDerivAt_two (hx : x ∈ Ioo u v) :
    HasDerivAt Ψ (Ψ x * (q / (x - u) + q / (x - v) + wpLogDeriv a s β x)) x := by
  have h1 := h.hasDerivAt a hfar (show x ∈ Ioo (u - σ) (v + σ) from
    ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have h2 := hasDerivAt_abs_sub_rpow q hx.1.ne'
  have h3 := hasDerivAt_abs_sub_rpow q hx.2.ne
  refine (((h2.const_mul c).mul h3).mul h1).congr_of_eventuallyEq (.of_forall hΨ)
    |>.congr_deriv ?_
  rw [hΨ]
  simp only [Pi.mul_apply]
  ring

include h hσ hfar hc hΨ in
/-- The equation of a maximum point in `(u, v)`. -/
private lemma logDeriv_eq_zero_of_isMaxOn_two {ξ : ℝ} (hξ : ξ ∈ Ioo u v)
    (hmax : IsMaxOn Ψ (Ioo u v) ξ) :
    q / (ξ - u) + q / (ξ - v) + wpLogDeriv a s β ξ = 0 := by
  have h1 := (hmax.isLocalMax (Ioo_mem_nhds hξ.1 hξ.2)).hasDerivAt_eq_zero
    (hasDerivAt_two h hσ hfar hΨ hξ)
  exact (mul_eq_zero.1 h1).resolve_left (pos_two h hσ hfar hc hΨ hξ).ne'

include h hσ huv hfar hc hq hΨ in
/-- There is exactly one maximum point in `(u, v)`. -/
lemma existsUnique_isMaxOn_two :
    ∃! ξ, ξ ∈ Ioo u v ∧ IsMaxOn Ψ (Ioo u v) ξ := by
  have h0u : Ψ u = 0 := by rw [hΨ, sub_self, abs_zero, Real.zero_rpow hq.ne']; ring
  have h0v : Ψ v = 0 := by rw [hΨ v, sub_self v, abs_zero, Real.zero_rpow hq.ne']; ring
  obtain ⟨ξ, hξ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 huv.le)
    (continuousOn_two h hσ hfar hq hΨ)
  have hm : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have hpos := (pos_two h hσ hfar hc hΨ hm).trans_le (hmax (Ioo_subset_Icc_self hm))
  have hξI : ξ ∈ Ioo u v := by
    refine ⟨lt_of_le_of_ne hξ.1 fun e ↦ ?_, lt_of_le_of_ne hξ.2 fun e ↦ ?_⟩
    · rw [← e, h0u] at hpos
      exact lt_irrefl _ hpos
    · rw [e, h0v] at hpos
      exact lt_irrefl _ hpos
  refine ⟨ξ, ⟨hξI, hmax.of_subset Ioo_subset_Icc_self⟩, fun y ⟨hy, hymax⟩ ↦ ?_⟩
  have hanti : StrictAntiOn (fun z ↦ q / (z - u) + q / (z - v) + wpLogDeriv a s β z)
      (Ioo u v) := by
    intro x hx z hz hxz
    have h1 : q / (z - u) < q / (x - u) :=
      div_lt_div_of_pos_left hq (by linarith [hx.1]) (by linarith)
    have h2 : q / (z - v) < q / (x - v) := by
      rw [← neg_sub v z, ← neg_sub v x, div_neg, div_neg, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left hq (by linarith [hz.2]) (by linarith)
    have h3 := h.antitoneOn a hfar (show x ∈ Ioo (u - σ) (v + σ) from
      ⟨by linarith [hx.1], by linarith [hx.2]⟩) (show z ∈ Ioo (u - σ) (v + σ) from
      ⟨by linarith [hz.1], by linarith [hz.2]⟩) hxz.le
    exact add_lt_add_of_lt_of_le (add_lt_add h1 h2) h3
  exact hanti.injOn hy hξI
    ((logDeriv_eq_zero_of_isMaxOn_two h hσ hfar hc hΨ hy hymax).trans
      (logDeriv_eq_zero_of_isMaxOn_two h hσ hfar hc hΨ hξI
        (hmax.of_subset Ioo_subset_Icc_self)).symm)

end Two

/-! ### Lemma 4.3 -/

/-- The distance of the maximum point to the ends is at least this number. -/
noncomputable def wpEps (σ A q : ℝ) : ℝ :=
  min (σ / 4) (min (q / ((wpConst σ A (σ / 4) + 4 * q / σ ^ 2) * σ)) (σ * q / (4 * (q + 1))))

/-- The distance `wpEps` is positive. -/
lemma wpEps_pos (hσ : 0 < σ) (hA : 0 ≤ A) (hq : 0 < q) : 0 < wpEps σ A q := by
  have h := wpConst_nonneg (δ := σ) (ρ := σ / 4) hA
  refine lt_min (by positivity) (lt_min (div_pos hq (mul_pos ?_ hσ)) (by positivity))
  exact add_pos_of_nonneg_of_pos h (by positivity)

/-- The distance `wpEps` is at most `σ / 4`. -/
lemma wpEps_le (σ A q : ℝ) : wpEps σ A q ≤ σ / 4 := min_le_left _ _

/-- The upper bound of the integral over `(u, v)` in Lemma 4.3, when the maximum point `ξ` is
close to `u`. -/
private lemma setIntegral_Ioo_le_two (h : WPData s β) (hσ : 0 < σ) (huv : σ ≤ v - u)
    (hfar : ∀ i, β i ≠ 0 → s i ≤ u - σ ∨ v + σ ≤ s i) (hc : 0 < c) (hq : 0 < q)
    (hΨ : ∀ x, Ψ x = c * |x - u| ^ q * |x - v| ^ q * weightedProd a s β x)
    (hint : Integrable Ψ) {ξ : ℝ} (hξ : ξ ∈ Ioo u v)
    (hmax : IsMaxOn Ψ (Ioo u v) ξ) (hε4 : ξ - u < σ / 4) :
    ∫ x in Ioo u v, Ψ x ≤ 2 * (ξ - u) * (q + 1) / q * Ψ ξ := by
  have hEξ := logDeriv_eq_zero_of_isMaxOn_two h hσ hfar hc hΨ hξ hmax
  set ε := ξ - u
  have hε0 : 0 < ε := sub_pos.2 hξ.1
  have : ξ < v := hξ.2
  have h0 : ∀ x, 0 ≤ Ψ x := fun x ↦ by
    have := weightedProd_nonneg a s β x
    rw [hΨ]
    positivity
  have hξJ : ξ ∈ Ioo (u - σ) (v + σ) := ⟨by linarith [hξ.1], by linarith⟩
  set k := q / (2 * ε) with hk
  have hk0 : 0 < k := by positivity
  have h2ε : u + 2 * ε < v := by linarith
  have hdec : AntitoneOn (fun x ↦ Ψ x * Real.exp (k * x)) (Ico (u + 2 * ε) v) := by
    have hsub : Ico (u + 2 * ε) v ⊆ Ioo u v := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    refine antitoneOn_mul_exp (convex_Ico _ _) k
      (L := fun x ↦ q / (x - u) + q / (x - v) + wpLogDeriv a s β x)
      (fun x hx ↦ (hasDerivAt_two h hσ hfar hΨ (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hasDerivAt_two h hσ hfar hΨ (hsub (interior_subset hx)))
      (fun x _ ↦ h0 x) fun x hx ↦ ?_
    rw [interior_Ico] at hx
    have hxu : 2 * ε < x - u := by linarith [hx.1]
    have h1 : q / (x - u) ≤ k := div_le_div_of_nonneg_left hq.le (by positivity) hxu.le
    have h2 : q / (x - v) ≤ q / (ξ - v) := by
      rw [← neg_sub v x, ← neg_sub v ξ, div_neg, div_neg, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hq.le (by linarith [hx.2]) (by linarith [hx.1])
    have h3 : wpLogDeriv a s β x ≤ wpLogDeriv a s β ξ :=
      h.antitoneOn a hfar hξJ ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by linarith [hx.1])
    have h4 : q / ε = 2 * k := by
      rw [hk]
      field_simp
    linarith
  refine (setIntegral_Ioo_le_of_antitoneOn_mul_exp (y := u + 2 * ε) hint (by linarith) h2ε hk0
    (h0 ξ) (fun x hx ↦ hmax hx) (hmax ⟨by linarith, h2ε⟩) hdec).trans_eq ?_
  rw [hk]
  field_simp
  ring

/-- If the maximum point `ξ` is close to `u`, the logarithmic derivative of `|x - v|^q Θ x` is
nonpositive around `u`. -/
private lemma div_add_wpLogDeriv_nonpos (h : WPData s β) (hσ : 0 < σ) (huv : σ ≤ v - u)
    (hA : 0 ≤ A) (hβA : ∀ i, β i ≤ A) (hsep : ∀ i j, i ≠ j → σ ≤ |s i - s j|)
    (hfar : ∀ i, β i ≠ 0 → s i ≤ u - σ ∨ v + σ ≤ s i) (hc : 0 < c) (hq : 0 < q)
    (hΨ : ∀ x, Ψ x = c * |x - u| ^ q * |x - v| ^ q * weightedProd a s β x)
    {ξ : ℝ} (hξ : ξ ∈ Ioo u v) (hmax : IsMaxOn Ψ (Ioo u v) ξ) (hε4 : ξ - u < σ / 4)
    (hεC : (wpConst σ A (σ / 4) + 4 * q / σ ^ 2) * σ ≤ q / (ξ - u)) :
    ∀ x ∈ Icc (u - 3 * σ / 4) (u + σ / 4), q / (x - v) + wpLogDeriv a s β x ≤ 0 := by
  have h0 := logDeriv_eq_zero_of_isMaxOn_two h hσ hfar hc hΨ hξ hmax
  set l := u - 3 * σ / 4 with hl
  set r := u + σ / 4 with hr
  set C := wpConst σ A (σ / 4) + 4 * q / σ ^ 2 with hC
  have hC0 : 0 < C := add_pos_of_nonneg_of_pos (wpConst_nonneg hA) (by positivity)
  set E : ℝ → ℝ := fun x ↦ q / (x - v) + wpLogDeriv a s β x with hE
  have : E ξ = -(q / (ξ - u)) := by
    simp only [hE]
    linarith
  have hξv : ξ < v := hξ.2
  have hξI : ξ ∈ Icc l r := ⟨by linarith [hξ.1], by linarith⟩
  change ∀ x ∈ Icc l r, E x ≤ 0
  intro x hx
  have h1 := abs_wpLogDeriv_sub_le h.finite h.summable a hσ (show 0 < σ / 4 by positivity) hA
    h.nonneg hβA hsep (l := l) (r := r) (fun i hi ↦ by
      rcases hfar i hi with h' | h'
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)) hx hξI
  have hxv : σ / 2 ≤ v - x := by linarith [hx.2]
  have hξv' : σ / 2 ≤ v - ξ := by linarith
  have h2 : |q / (x - v) - q / (ξ - v)| ≤ 4 * q / σ ^ 2 * |x - ξ| := by
    have hx0 : 0 < v - x := lt_of_lt_of_le (by positivity) hxv
    have hξ0 : 0 < v - ξ := sub_pos.2 hξv
    have hx' : x - v ≠ 0 := by linarith
    have hξ' : ξ - v ≠ 0 := by linarith
    have e : q / (x - v) - q / (ξ - v) = q * (ξ - x) / ((v - x) * (v - ξ)) := by
      have h1 : v - x ≠ 0 := hx0.ne'
      have h2 : v - ξ ≠ 0 := hξ0.ne'
      field_simp
      ring
    rw [e, abs_div, abs_mul, abs_of_pos hq, abs_of_pos (mul_pos hx0 hξ0), abs_sub_comm ξ]
    have h3 : σ ^ 2 / 4 ≤ (v - x) * (v - ξ) := by
      nlinarith [mul_le_mul hxv hξv' (by positivity) hx0.le]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h3).trans_eq ?_
    field_simp
  have h3 : |E x - E ξ| ≤ C * |x - ξ| := by
    have e : E x - E ξ = (q / (x - v) - q / (ξ - v)) +
        (wpLogDeriv a s β x - wpLogDeriv a s β ξ) := by
      simp only [hE]
      ring
    rw [e, hC, add_mul, add_comm (wpConst σ A (σ / 4) * _)]
    exact (abs_add_le _ _).trans (add_le_add h2 h1)
  have h4 : |x - ξ| ≤ σ := by
    rw [abs_le]
    exact ⟨by linarith [hx.1, hξI.2], by linarith [hx.2, hξI.1]⟩
  have h5 := (le_abs_self _).trans (h3.trans (mul_le_mul_of_nonneg_left h4 hC0.le))
  linarith

/-- The lower bound of the integral off `(u, v)` in Lemma 4.3, when the maximum point `ξ` is
close to `u`: `Ψ ≥ Ψ ξ` on an interval of length `σ / 2` to the left of `u`. -/
private lemma le_setIntegral_compl_two (h : WPData s β) (hσ : 0 < σ) (huv : σ ≤ v - u)
    (hA : 0 ≤ A) (hβA : ∀ i, β i ≤ A) (hsep : ∀ i j, i ≠ j → σ ≤ |s i - s j|)
    (hfar : ∀ i, β i ≠ 0 → s i ≤ u - σ ∨ v + σ ≤ s i) (hc : 0 < c) (hq : 0 < q)
    (hΨ : ∀ x, Ψ x = c * |x - u| ^ q * |x - v| ^ q * weightedProd a s β x)
    (hint : Integrable Ψ) {ξ : ℝ} (hξ : ξ ∈ Ioo u v)
    (hmax : IsMaxOn Ψ (Ioo u v) ξ) (hε4 : ξ - u < σ / 4)
    (hεC : (wpConst σ A (σ / 4) + 4 * q / σ ^ 2) * σ ≤ q / (ξ - u)) :
    σ / 2 * Ψ ξ ≤ ∫ x in (Ioo u v)ᶜ, Ψ x := by
  have hEneg := div_add_wpLogDeriv_nonpos h hσ huv hA hβA hsep hfar hc hq hΨ hξ hmax hε4 hεC
  have h0 : ∀ x, 0 ≤ Ψ x := fun x ↦ by
    have := weightedProd_nonneg a s β x
    rw [hΨ]
    positivity
  have : ξ < v := hξ.2
  have hξJ : ξ ∈ Ioo (u - σ) (v + σ) := ⟨by linarith [hξ.1], by linarith⟩
  set l := u - 3 * σ / 4 with hl
  set r := u + σ / 4 with hr
  have hξI : ξ ∈ Icc l r := ⟨by linarith [hξ.1], by linarith⟩
  set E : ℝ → ℝ := fun x ↦ q / (x - v) + wpLogDeriv a s β x with hE
  set H : ℝ → ℝ := fun x ↦ |x - v| ^ q * weightedProd a s β x with hH
  have hJ : ∀ x ∈ Icc l r, x ∈ Ioo (u - σ) (v + σ) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd : ∀ x ∈ Icc l r, HasDerivAt H (H x * E x) x := by
    intro x hx
    have hxv : x ≠ v := by
      intro e
      linarith [hx.2]
    refine ((hasDerivAt_abs_sub_rpow q hxv).mul (h.hasDerivAt a hfar (hJ x hx))).congr_deriv ?_
    simp only [hH, hE]
    ring
  have hHanti : AntitoneOn H (Icc l r) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
    have hx' := interior_subset hx
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity)
      (h.pos a hfar (hJ x hx')).le) (hEneg x hx')
  have hΨH : ∀ x, Ψ x = c * |x - u| ^ q * H x := fun x ↦ by
    rw [hΨ]
    simp only [hH]
    ring
  have hle : ∀ x ∈ Icc l (u - σ / 4), Ψ ξ ≤ Ψ x := by
    intro x hx
    have hxI : x ∈ Icc l r := ⟨hx.1, by linarith [hx.2]⟩
    have h1 : H ξ ≤ H x := hHanti hxI hξI (by linarith [hx.2, hξ.1])
    have h2 : |ξ - u| ≤ |x - u| := by
      rw [abs_of_pos (sub_pos.2 hξ.1), abs_of_neg (by linarith [hx.2])]
      linarith [hx.2]
    have h3 : 0 ≤ H ξ := mul_nonneg (by positivity) (h.pos a hfar hξJ).le
    rw [hΨH ξ, hΨH x]
    gcongr
  have h1 : σ / 2 * Ψ ξ ≤ ∫ x in Icc l (u - σ / 4), Ψ x := by
    have h2 := setIntegral_ge_of_const_le_real (μ := volume) (c := Ψ ξ) measurableSet_Icc
      (by simp) hle hint.integrableOn
    rw [Real.volume_real_Icc_of_le (by linarith)] at h2
    refine le_of_eq_of_le ?_ h2
    rw [hl]
    ring
  refine h1.trans (setIntegral_mono_set hint.integrableOn (.of_forall h0)
    (.of_forall fun x hx hx' ↦ ?_))
  linarith [hx.2, hx'.1]
/-- **Lemma 4.3**, the left end. -/
private lemma wpEps_le_sub_left (h : WPData s β) (hσ : 0 < σ) (huv : σ ≤ v - u) (hA : 0 ≤ A)
    (hβA : ∀ i, β i ≤ A) (hsep : ∀ i j, i ≠ j → σ ≤ |s i - s j|)
    (hfar : ∀ i, β i ≠ 0 → s i ≤ u - σ ∨ v + σ ≤ s i) (hc : 0 < c) (hq : 0 < q)
    (hΨ : ∀ x, Ψ x = c * |x - u| ^ q * |x - v| ^ q * weightedProd a s β x)
    (hint : Integrable Ψ)
    (hbal : ∫ x in Ioo u v, Ψ x = ∫ x in (Ioo u v)ᶜ, Ψ x) {ξ : ℝ} (hξ : ξ ∈ Ioo u v)
    (hmax : IsMaxOn Ψ (Ioo u v) ξ) : wpEps σ A q ≤ ξ - u := by
  by_contra hcon
  rw [not_le] at hcon
  have hε0 : 0 < ξ - u := sub_pos.2 hξ.1
  have hε4 : ξ - u < σ / 4 := hcon.trans_le (wpEps_le _ _ _)
  have hC0 : 0 < wpConst σ A (σ / 4) + 4 * q / σ ^ 2 :=
    add_pos_of_nonneg_of_pos (wpConst_nonneg hA) (by positivity)
  have hεC : (wpConst σ A (σ / 4) + 4 * q / σ ^ 2) * σ ≤ q / (ξ - u) := by
    have h1 := (hcon.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    rw [le_div_iff₀ (mul_pos hC0 hσ)] at h1
    rw [le_div_iff₀ hε0, mul_comm]
    exact h1
  have h1 : σ / 2 ≤ 2 * (ξ - u) * (q + 1) / q :=
    le_of_mul_le_mul_right
      ((le_setIntegral_compl_two h hσ huv hA hβA hsep hfar hc hq hΨ hint hξ hmax hε4 hεC).trans
        (hbal ▸ setIntegral_Ioo_le_two h hσ huv hfar hc hq hΨ hint hξ hmax hε4))
      (pos_two h hσ hfar hc hΨ hξ)
  have h2 : ξ - u < σ * q / (4 * (q + 1)) :=
    hcon.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ hq] at h1
  rw [lt_div_iff₀ (by positivity)] at h2
  linarith

/-- **Lemma 4.3.** The maximum point stays away from both ends. -/
lemma wpEps_le_dist (h : WPData s β) (hσ : 0 < σ) (huv : σ ≤ v - u) (hA : 0 ≤ A)
    (hβA : ∀ i, β i ≤ A) (hsep : ∀ i j, i ≠ j → σ ≤ |s i - s j|)
    (hfar : ∀ i, β i ≠ 0 → s i ≤ u - σ ∨ v + σ ≤ s i) (hc : 0 < c) (hq : 0 < q)
    (hΨ : ∀ x, Ψ x = c * |x - u| ^ q * |x - v| ^ q * weightedProd a s β x)
    (hint : Integrable Ψ)
    (hbal : ∫ x in Ioo u v, Ψ x = ∫ x in (Ioo u v)ᶜ, Ψ x) {ξ : ℝ} (hξ : ξ ∈ Ioo u v)
    (hmax : IsMaxOn Ψ (Ioo u v) ξ) : wpEps σ A q ≤ ξ - u ∧ wpEps σ A q ≤ v - ξ := by
  refine ⟨wpEps_le_sub_left h hσ huv hA hβA hsep hfar hc hq hΨ hint hbal hξ hmax, ?_⟩
  -- the right end is the left end of the mirror image
  have h1 := wpEps_le_sub_left (s := fun i ↦ -s i) (β := β) (Ψ := fun x ↦ Ψ (-x)) (a := -a)
    (c := c) (q := q) (u := -v) (v := -u) (σ := σ) (A := A) (ξ := -ξ) h.neg hσ (by linarith) hA
    hβA (fun i j hij ↦ by rw [neg_sub_neg, abs_sub_comm]; exact hsep i j hij)
    (fun i hi ↦ by
      rcases hfar i hi with h' | h'
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)) hc hq
    (fun x ↦ by
      have e := weightedProd_neg a s β (-x)
      rw [neg_neg] at e
      rw [hΨ, e, show -x - u = -(x - -u) by ring, show -x - v = -(x - -v) by ring, abs_neg,
        abs_neg]
      ring)
    hint.comp_neg
    (setIntegral_balance_comp_neg hbal)
    ⟨neg_lt_neg hξ.2, neg_lt_neg hξ.1⟩
    (fun x hx ↦ by
      change Ψ (- -ξ) ≥ Ψ (-x)
      rw [neg_neg]
      exact hmax (a := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  linarith

/-- `Θ` grows at most exponentially, with the rate of its logarithmic derivative at the start. -/
private lemma weightedProd_le_mul_exp (h : WPData s β) (a : ℝ) {l r y z : ℝ}
    (hfar : ∀ i, β i ≠ 0 → s i ≤ l ∨ r ≤ s i) (hy : l < y) (hz : z < r) (hx : x ∈ Icc y z) :
    weightedProd a s β x ≤
      weightedProd a s β y * Real.exp (wpLogDeriv a s β y * (x - y)) := by
  have hyz : y ≤ z := hx.1.trans hx.2
  have hsub : Icc y z ⊆ Ioo l r := fun t ht ↦ ⟨hy.trans_le ht.1, ht.2.trans_lt hz⟩
  have hanti : AntitoneOn
      (fun t ↦ weightedProd a s β t * Real.exp (-wpLogDeriv a s β y * t)) (Icc y z) := by
    refine antitoneOn_mul_exp (convex_Icc _ _) _ (L := wpLogDeriv a s β)
      (fun t ht ↦ (h.hasDerivAt a hfar (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ h.hasDerivAt a hfar (hsub (interior_subset ht)))
      (fun t _ ↦ weightedProd_nonneg a s β t) fun t ht ↦ ?_
    have ht' := interior_subset ht
    have := h.antitoneOn a hfar (hsub (left_mem_Icc.2 hyz)) (hsub ht') ht'.1
    linarith
  have h1 := hanti (left_mem_Icc.2 hyz) hx hx.1
  have e : Real.exp (wpLogDeriv a s β y * (x - y)) =
      Real.exp (-wpLogDeriv a s β y * y) / Real.exp (-wpLogDeriv a s β y * x) := by
    rw [← Real.exp_sub]
    ring_nf
  rw [e, mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]
  exact h1

/-- A function whose logarithmic derivative is at most `k` in absolute value on `[y - d, y + d]`
is at least `e^{-kd}` times its value at `y` there. -/
private lemma exp_mul_le_of_abs_logDeriv_le {f L : ℝ → ℝ} {y d k x : ℝ} (hk : 0 ≤ k)
    (hd : ∀ t ∈ Icc (y - d) (y + d), HasDerivAt f (f t * L t) t)
    (hf : ∀ t, 0 ≤ f t) (hL : ∀ t ∈ Icc (y - d) (y + d), |L t| ≤ k)
    (hx : x ∈ Icc (y - d) (y + d)) : Real.exp (-(k * d)) * f y ≤ f x := by
  have hxy : |x - y| ≤ d := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hxy
  have hy : y ∈ Icc (y - d) (y + d) := ⟨by linarith, by linarith⟩
  refine (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hxy hk))) (hf y)).trans ?_
  rcases le_total y x with hle | hle
  · have hsub : Icc y x ⊆ Icc (y - d) (y + d) := Icc_subset_Icc hy.1 hx.2
    have hmono : MonotoneOn (fun t ↦ f t * Real.exp (k * t)) (Icc y x) := by
      refine monotoneOn_mul_exp (convex_Icc _ _) _ (L := L)
        (fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hd t (hsub (interior_subset ht)))
        (fun t _ ↦ hf t) fun t ht ↦ ?_
      have := (abs_le.1 (hL t (hsub (interior_subset ht)))).1
      linarith
    have h1 := hmono (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle
    have e : Real.exp (-(k * |x - y|)) = Real.exp (k * y) / Real.exp (k * x) := by
      rw [abs_of_nonneg (sub_nonneg.2 hle), ← Real.exp_sub]
      ring_nf
    rw [e, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _), mul_comm (Real.exp _)]
    exact h1
  · have hsub : Icc x y ⊆ Icc (y - d) (y + d) := Icc_subset_Icc hx.1 hy.2
    have hanti : AntitoneOn (fun t ↦ f t * Real.exp (-k * t)) (Icc x y) := by
      refine antitoneOn_mul_exp (convex_Icc _ _) _ (L := L)
        (fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hd t (hsub (interior_subset ht)))
        (fun t _ ↦ hf t) fun t ht ↦ ?_
      have := (abs_le.1 (hL t (hsub (interior_subset ht)))).2
      linarith
    have h1 := hanti (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle
    have e : Real.exp (-(k * |x - y|)) = Real.exp (-k * y) / Real.exp (-k * x) := by
      rw [abs_of_nonpos (sub_nonpos.2 hle), ← Real.exp_sub]
      ring_nf
    rw [e, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _), mul_comm (Real.exp _)]
    exact h1

/-- The Lipschitz bound of one of the terms of the logarithmic derivative. -/
private lemma abs_div_sub_div_le {b y z ξ ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε) (h1 : ε / 2 ≤ |y - z|)
    (h2 : ε ≤ |ξ - z|) :
    |b / (y - z) - b / (ξ - z)| ≤ b * (4 / ε ^ 2) * |y - ξ| := by
  have h3 : y - z ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) h1)
  have h4 : ξ - z ≠ 0 := abs_pos.1 (lt_of_lt_of_le hε h2)
  have e : b / (y - z) - b / (ξ - z) = b * (ξ - y) / ((y - z) * (ξ - z)) := by
    field_simp
    ring
  have h5 : ε ^ 2 / 4 ≤ |y - z| * |ξ - z| := by
    nlinarith [mul_le_mul h1 (show ε / 2 ≤ |ξ - z| by linarith) (by positivity) (abs_nonneg _)]
  rw [e, abs_div, abs_mul, abs_mul, abs_of_nonneg hb, abs_sub_comm ξ]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h5).trans_eq ?_
  field_simp

/-- The logarithmic derivative of `Θ` at the midpoint, when the maximum point is to its left. -/
private lemma wpLogDeriv_midpoint_le {ξ μ Dμ Dξ : ℝ} (hq : 0 ≤ q) (hξu : u < ξ) (hmid : ξ ≤ μ)
    (hμv : μ < v) (hvw : v < w) (hμ : μ = (u + v) / 2) (hD : Dμ ≤ Dξ)
    (hL : q / (ξ - u) + q / (ξ - v) + (q + 1) / (ξ - w) + Dξ = 0) : Dμ ≤ (q + 1) / (w - μ) := by
  have h1 : q / (μ - u) ≤ q / (ξ - u) :=
    div_le_div_of_nonneg_left hq (by linarith) (by linarith)
  have h2 : q / (μ - v) ≤ q / (ξ - v) := by
    rw [← neg_sub v μ, ← neg_sub v ξ, div_neg, div_neg, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hq (by linarith) (by linarith)
  have h3 : (q + 1) / (μ - w) ≤ (q + 1) / (ξ - w) := by
    rw [← neg_sub w μ, ← neg_sub w ξ, div_neg, div_neg, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have h6 : q / (μ - u) + q / (μ - v) = 0 := by
    rw [show μ - v = -(μ - u) by linarith, div_neg, add_neg_cancel]
  have h7 : (q + 1) / (μ - w) = -((q + 1) / (w - μ)) := by
    rw [← neg_sub w μ, div_neg]
  linarith

/-! ### Lemma 4.4 -/

/-- The constant of Lemma 4.4. -/
noncomputable def wpMidConst (σ A q K ε : ℝ) : ℝ :=
  2 * (1 + K) * (Real.exp (q + 1) * (2 * (1 + K)) ^ (q + 1) * (2 * K) ^ (2 * q)) * K /
    (Real.exp (-(wpConst σ A σ * ε ^ 2 / 4 + (3 * q + 1))) * ε ^ 2)

/-- The constant of Lemma 4.4 is positive. -/
lemma wpMidConst_pos {σ A q K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) : 0 < wpMidConst σ A q K ε := by
  have : 0 < K := by linarith
  unfold wpMidConst
  positivity

/-! The three zeros `u < v < w`: here `Ψ x = c |x - u|^q |x - v|^q |x - w|^(q+1) Θ x` is the
function of the gap `(u, v)`. -/

section Three

variable (h : WPData s β) (hσ : 0 < σ) (hvw : v < w)
  (hfar : ∀ i, β i ≠ 0 → s i ≤ u - σ ∨ w + σ ≤ s i) (hc : 0 < c) (hq : 0 < q)
  (hΨ : ∀ x, Ψ x = c * |x - u| ^ q * |x - v| ^ q * |x - w| ^ (q + 1) * weightedProd a s β x)

include h hσ hvw hfar hΨ in
/-- The logarithmic derivative of `Ψ` in `(u, v)`. -/
private lemma hasDerivAt_three (hx : x ∈ Ioo u v) :
    HasDerivAt Ψ
      (Ψ x * (q / (x - u) + q / (x - v) + (q + 1) / (x - w) + wpLogDeriv a s β x)) x := by
  have h1 := h.hasDerivAt a hfar (show x ∈ Ioo (u - σ) (w + σ) from
    ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have h2 := hasDerivAt_abs_sub_rpow q hx.1.ne'
  have h3 := hasDerivAt_abs_sub_rpow q hx.2.ne
  have h4 := hasDerivAt_abs_sub_rpow (q + 1) (hx.2.trans hvw).ne
  refine ((((h2.const_mul c).mul h3).mul h4).mul h1).congr_of_eventuallyEq (.of_forall hΨ)
    |>.congr_deriv ?_
  rw [hΨ]
  simp only [Pi.mul_apply]
  ring

include h hσ hvw hfar hc hΨ in
/-- The equation of a maximum point in `(u, v)`. -/
private lemma logDeriv_eq_zero_of_isMaxOn_three {ξ : ℝ} (hξ : ξ ∈ Ioo u v)
    (hmax : IsMaxOn Ψ (Ioo u v) ξ) :
    q / (ξ - u) + q / (ξ - v) + (q + 1) / (ξ - w) + wpLogDeriv a s β ξ = 0 := by
  have hpos : 0 < Ψ ξ := by
    have h1 := h.pos a hfar (show ξ ∈ Ioo (u - σ) (w + σ) from
      ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
    have h2 : 0 < |ξ - u| := abs_pos.2 (sub_ne_zero.2 hξ.1.ne')
    have h3 : 0 < |ξ - v| := abs_pos.2 (sub_ne_zero.2 hξ.2.ne)
    have h4 : 0 < |ξ - w| := abs_pos.2 (sub_ne_zero.2 (hξ.2.trans hvw).ne)
    rw [hΨ]
    positivity
  have h1 := (hmax.isLocalMax (Ioo_mem_nhds hξ.1 hξ.2)).hasDerivAt_eq_zero
    (hasDerivAt_three h hσ hvw hfar hΨ hξ)
  exact (mul_eq_zero.1 h1).resolve_left hpos.ne'

include h hσ hvw hfar hc hq hΨ in
/-- To the right of the midpoint `μ` of `(u, v)`, up to `w`, `Θ x ≤ e^(q+1) Θ μ`, when the
maximum point is to the left of `μ`. -/
private lemma weightedProd_le_exp_mul_midpoint {ξ : ℝ} (hξ : ξ ∈ Ioo u v)
    (hmax : IsMaxOn Ψ (Ioo u v) ξ) (hmid : ξ ≤ (u + v) / 2) :
    ∀ x ∈ Icc ((u + v) / 2) w,
      weightedProd a s β x ≤ Real.exp (q + 1) * weightedProd a s β ((u + v) / 2) := by
  set μ := (u + v) / 2 with hμ
  have huv : u < v := hξ.1.trans hξ.2
  have huμ : u < μ := by linarith
  have hμv : μ < v := by linarith
  have hJ : ∀ x ∈ Ioo u v, x ∈ Ioo (u - σ) (w + σ) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hDμ : wpLogDeriv a s β μ ≤ (q + 1) / (w - μ) :=
    wpLogDeriv_midpoint_le hq.le (hξ.1) hmid hμv hvw hμ
      (h.antitoneOn a hfar (hJ ξ hξ) (hJ μ ⟨huμ, hμv⟩) hmid)
      (logDeriv_eq_zero_of_isMaxOn_three h hσ hvw hfar hc hΨ hξ hmax)
  intro x hx
  have h1 := weightedProd_le_mul_exp h a hfar (y := μ) (z := w) (by linarith) (by linarith) hx
  have h2 : wpLogDeriv a s β μ * (x - μ) ≤ q + 1 := by
    have hwμ : 0 < w - μ := by linarith
    have h3 := mul_le_mul_of_nonneg_right hDμ (show 0 ≤ x - μ by linarith [hx.1])
    refine h3.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hwμ]
    exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)
  rw [mul_comm (Real.exp (q + 1))]
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2)
    (weightedProd_nonneg a s β μ))

include hvw hc hq hΨ in
/-- The function of the next gap `(v, w)` is bounded there by a constant times `Ψ` at the midpoint
of `(u, v)`. -/
private lemma le_mul_midpoint_three {Φ : ℝ → ℝ} {K : ℝ} (huv : u < v) (hK : 1 ≤ K)
    (hwv : w - v ≤ K * (v - u))
    (hΦ : ∀ x, Φ x = c * |x - u| ^ (q + 1) * |x - v| ^ q * |x - w| ^ q * weightedProd a s β x)
    (hΘ : ∀ x ∈ Icc ((u + v) / 2) w,
      weightedProd a s β x ≤ Real.exp (q + 1) * weightedProd a s β ((u + v) / 2)) :
    ∀ x ∈ Ioo v w, Φ x ≤
      Real.exp (q + 1) * (2 * (1 + K)) ^ (q + 1) * (2 * K) ^ (2 * q) * Ψ ((u + v) / 2) := by
  set τ := v - u
  set μ := (u + v) / 2 with hμ
  have : 0 < τ := sub_pos.2 huv
  have : 0 < K := by linarith
  have huμ : u < μ := by linarith
  have : μ < v := by linarith
  intro x hx
  have hwμ : τ / 2 ≤ w - μ := by linarith
  have h1 : |x - u| ≤ 2 * (1 + K) * (w - μ) := by
    rw [abs_of_pos (by linarith [hx.1])]
    nlinarith [hx.2, mul_le_mul_of_nonneg_left hwμ (show 0 ≤ 2 * (1 + K) by positivity)]
  have h2 : |x - v| ≤ 2 * K * (τ / 2) := by
    rw [abs_of_pos (by linarith [hx.1])]
    linarith [hx.2]
  have h3 : |x - w| ≤ 2 * K * (τ / 2) := by
    rw [abs_of_neg (by linarith [hx.2])]
    linarith [hx.1]
  have h4 := hΘ x ⟨by linarith [hx.1], hx.2.le⟩
  have eμu : |μ - u| = τ / 2 := by
    rw [abs_of_pos (by linarith)]
    linarith
  have eμv : |μ - v| = τ / 2 := by
    rw [abs_of_neg (by linarith)]
    linarith
  have eμw : |μ - w| = w - μ := by
    rw [abs_of_neg (by linarith), neg_sub]
  have hτ2 : 0 ≤ τ / 2 := by positivity
  have hwμ0 : 0 ≤ w - μ := by linarith
  have h5 : |x - u| ^ (q + 1) ≤ (2 * (1 + K)) ^ (q + 1) * (w - μ) ^ (q + 1) := by
    rw [← Real.mul_rpow (by positivity) hwμ0]
    exact Real.rpow_le_rpow (abs_nonneg _) h1 (by positivity)
  have h6 : ∀ y : ℝ, |y| ≤ 2 * K * (τ / 2) → |y| ^ q ≤ (2 * K) ^ q * (τ / 2) ^ q := by
    intro y hy
    rw [← Real.mul_rpow (by positivity) hτ2]
    exact Real.rpow_le_rpow (abs_nonneg _) hy hq.le
  have h7 : (2 * K) ^ (2 * q) = (2 * K) ^ q * (2 * K) ^ q := by
    rw [two_mul q, Real.rpow_add (by positivity)]
  have h8 := h6 _ h2
  have h9 := h6 _ h3
  have hΘx := weightedProd_nonneg a s β x
  calc Φ x = c * |x - u| ^ (q + 1) * |x - v| ^ q * |x - w| ^ q * weightedProd a s β x := hΦ x
    _ ≤ c * ((2 * (1 + K)) ^ (q + 1) * (w - μ) ^ (q + 1)) * ((2 * K) ^ q * (τ / 2) ^ q) *
          ((2 * K) ^ q * (τ / 2) ^ q) * (Real.exp (q + 1) * weightedProd a s β μ) := by
        gcongr
    _ = _ := by
        rw [hΨ μ, eμu, eμv, eμw, h7]
        ring

include h hσ hvw hfar hc hq hΨ in
/-- Near the maximum point `ξ`, at distance `ε / 2`, the function `Ψ` is comparable with `Ψ ξ`. -/
private lemma exp_mul_le_of_isMaxOn_three {ε ξ : ℝ} (hA : 0 ≤ A) (hβA : ∀ i, β i ≤ A)
    (hsep : ∀ i j, i ≠ j → σ ≤ |s i - s j|) (hξ : ξ ∈ Ioo u v) (hmax : IsMaxOn Ψ (Ioo u v) ξ)
    (hε : 0 < ε) (hεu : ε ≤ ξ - u) (hεv : ε ≤ v - ξ) :
    ∀ x ∈ Icc (ξ - ε / 2) (ξ + ε / 2),
      Real.exp (-(wpConst σ A σ * ε ^ 2 / 4 + (3 * q + 1))) * Ψ ξ ≤ Ψ x := by
  set L : ℝ → ℝ := fun x ↦ q / (x - u) + q / (x - v) + (q + 1) / (x - w) + wpLogDeriv a s β x
    with hL
  have hLξ : L ξ = 0 := logDeriv_eq_zero_of_isMaxOn_three h hσ hvw hfar hc hΨ hξ hmax
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x ↦ by
    have := weightedProd_nonneg a s β x
    rw [hΨ]
    positivity
  set M := wpConst σ A σ + (3 * q + 1) * (4 / ε ^ 2) with hM
  have hM0 : 0 ≤ M := add_nonneg (wpConst_nonneg hA) (by positivity)
  set J := Icc (ξ - ε / 2) (ξ + ε / 2)
  have hJuv : J ⊆ Ioo u v := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hLJ : ∀ x ∈ J, |L x| ≤ M * (ε / 2) := by
    intro x hx
    have hxξ : |x - ξ| ≤ ε / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx' := hJuv hx
    have h1 := abs_div_sub_div_le (y := x) (z := u) (ξ := ξ) hq.le hε
      (by rw [abs_of_pos (by linarith [hx'.1])]; linarith [hx.1])
      (by rw [abs_of_pos (by linarith)]; exact hεu)
    have h2 := abs_div_sub_div_le (y := x) (z := v) (ξ := ξ) hq.le hε
      (by rw [abs_of_neg (by linarith [hx'.2])]; linarith [hx.2])
      (by rw [abs_of_neg (by linarith)]; linarith)
    have h3 := abs_div_sub_div_le (y := x) (z := w) (ξ := ξ) (b := q + 1)
      (by positivity) hε
      (by rw [abs_of_neg (by linarith [hx'.2])]; linarith [hx.2])
      (by rw [abs_of_neg (by linarith)]; linarith)
    have h4 := abs_wpLogDeriv_sub_le h.finite h.summable a hσ hσ hA h.nonneg hβA hsep
      (l := u) (r := v) (x := x) (y := ξ) (fun i hi ↦ by
        rcases hfar i hi with h' | h'
        · exact Or.inl h'
        · exact Or.inr (by linarith))
      (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hξ)
    have h5 : |L x - L ξ| ≤ M * |x - ξ| := by
      have e : L x - L ξ = (q / (x - u) - q / (ξ - u)) + (q / (x - v) - q / (ξ - v)) +
          ((q + 1) / (x - w) - (q + 1) / (ξ - w)) +
          (wpLogDeriv a s β x - wpLogDeriv a s β ξ) := by
        simp only [hL]
        ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_three _ _ _) le_rfl).trans
        ((add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans_eq ?_))
      rw [hM]
      ring
    rw [hLξ, sub_zero] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left hxξ hM0)
  have hMε : M * (ε / 2) * (ε / 2) = wpConst σ A σ * ε ^ 2 / 4 + (3 * q + 1) := by
    rw [hM]
    field_simp
    ring
  intro x hx
  rw [← hMε]
  exact exp_mul_le_of_abs_logDeriv_le (L := L) (mul_nonneg hM0 (by positivity))
    (fun y hy ↦ hasDerivAt_three h hσ hvw hfar hΨ (hJuv hy)) hΨ0 hLJ hx

end Three

/-- **Lemma 4.4**, when the maximum point is to the left of the midpoint. The function `Ψ` belongs
to the zeros `u < v`, the function `Φ` to the zeros `v < w`. -/
lemma le_wpMidConst_mul {Φ : ℝ → ℝ} {K ε ξ : ℝ} (h : WPData s β) (hσ : 0 < σ)
    (huv : σ ≤ v - u) (hvw : σ ≤ w - v) (hK : 1 ≤ K) (hwv : w - v ≤ K * (v - u)) (hA : 0 ≤ A)
    (hβA : ∀ i, β i ≤ A) (hsep : ∀ i j, i ≠ j → σ ≤ |s i - s j|)
    (hfar : ∀ i, β i ≠ 0 → s i ≤ u - σ ∨ w + σ ≤ s i) (hc : 0 < c) (hq : 0 < q)
    (hΨ : ∀ x, Ψ x = c * |x - u| ^ q * |x - v| ^ q * |x - w| ^ (q + 1) * weightedProd a s β x)
    (hΦ : ∀ x, Φ x = c * |x - u| ^ (q + 1) * |x - v| ^ q * |x - w| ^ q * weightedProd a s β x)
    (hint : Integrable Φ)
    (hbal : ∫ x in Ioo v w, Φ x = ∫ x in (Ioo v w)ᶜ, Φ x) (hξ : ξ ∈ Ioo u v)
    (hmax : IsMaxOn Ψ (Ioo u v) ξ) (hmid : ξ ≤ (u + v) / 2) (hε : 0 < ε) (hεu : ε ≤ ξ - u)
    (hεv : ε ≤ v - ξ) (hεσ : ε ≤ σ / 2) :
    Ψ ξ ≤ wpMidConst σ A q K ε * (v - u) ^ 2 * Ψ ((u + v) / 2) := by
  set τ := v - u
  set μ := (u + v) / 2
  have : 0 < τ := hσ.trans_le huv
  have : 0 < K := by linarith
  have huv' : u < v := by linarith
  have hvw' : v < w := by linarith
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x ↦ by
    have := weightedProd_nonneg a s β x
    rw [hΨ]
    positivity
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x ↦ by
    have := weightedProd_nonneg a s β x
    rw [hΦ]
    positivity
  -- the upper bound of `Φ` on `(v, w)`
  set C₁ := Real.exp (q + 1) * (2 * (1 + K)) ^ (q + 1) * (2 * K) ^ (2 * q) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have hup : ∀ x ∈ Ioo v w, Φ x ≤ C₁ * Ψ μ :=
    le_mul_midpoint_three hvw' hc hq hΨ huv' hK hwv hΦ
      (weightedProd_le_exp_mul_midpoint h hσ hvw' hfar hc hq hΨ hξ hmax hmid)
  have hupint : ∫ x in Ioo v w, Φ x ≤ C₁ * Ψ μ * (K * τ) := by
    have h1 := setIntegral_mono_on (μ := volume) hint.integrableOn
      (integrableOn_const (by simp) (C := C₁ * Ψ μ)) measurableSet_Ioo hup
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hvw'.le, smul_eq_mul, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hwv (mul_nonneg hC₁0.le (hΨ0 μ)))
  -- the lower bound of `Φ` near the maximum point
  set κ := Real.exp (-(wpConst σ A σ * ε ^ 2 / 4 + (3 * q + 1))) with hκ
  set J := Icc (ξ - ε / 2) (ξ + ε / 2) with hJdef
  have hJuv : J ⊆ Ioo u v := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hΨJ : ∀ x ∈ J, κ * Ψ ξ ≤ Ψ x :=
    exp_mul_le_of_isMaxOn_three h hσ hvw' hfar hc hq hΨ hA hβA hsep hξ hmax hε hεu hεv
  have hlowx : ∀ x ∈ J, κ * Ψ ξ * (ε / 2) / ((1 + K) * τ) ≤ Φ x := by
    intro x hx
    have hx' := hJuv hx
    have h1 : ε / 2 ≤ |x - u| := by
      rw [abs_of_pos (by linarith [hx'.1])]
      linarith [hx.1]
    have h2 : |x - w| ≤ (1 + K) * τ := by
      rw [abs_of_neg (by linarith [hx'.2])]
      linarith [hx'.1]
    have h3 : Φ x * |x - w| = Ψ x * |x - u| := by
      have e : ∀ y : ℝ, y ≠ 0 → |y| ^ (q + 1) = |y| ^ q * |y| := fun y hy ↦
        Real.rpow_add_one (abs_ne_zero.2 hy) q
      rw [hΦ, hΨ, e _ (sub_ne_zero.2 hx'.1.ne'), e _ (sub_ne_zero.2 (hx'.2.trans hvw').ne)]
      ring
    rw [div_le_iff₀ (by positivity)]
    calc κ * Ψ ξ * (ε / 2) ≤ Ψ x * |x - u| :=
          mul_le_mul (hΨJ x hx) h1 (by positivity) (hΨ0 x)
      _ = Φ x * |x - w| := h3.symm
      _ ≤ Φ x * ((1 + K) * τ) := mul_le_mul_of_nonneg_left h2 (hΦ0 x)
  have hlowint : κ * Ψ ξ * (ε / 2) / ((1 + K) * τ) * ε ≤ ∫ x in (Ioo v w)ᶜ, Φ x := by
    have h1 := setIntegral_ge_of_const_le_real (μ := volume)
      (c := κ * Ψ ξ * (ε / 2) / ((1 + K) * τ)) (s := J) measurableSet_Icc
      (by simp [hJdef]) hlowx hint.integrableOn
    rw [hJdef, Real.volume_real_Icc_of_le (by linarith),
      show ξ + ε / 2 - (ξ - ε / 2) = ε by ring] at h1
    refine h1.trans (setIntegral_mono_set hint.integrableOn (.of_forall hΦ0)
      (.of_forall fun x hx hx' ↦ ?_))
    linarith [(hJuv hx).2, hx'.1]
  have hfin := hlowint.trans (hbal ▸ hupint)
  rw [wpMidConst, ← hC₁, ← hκ, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hfin
  linear_combination 2 * hfin

end PointEval
