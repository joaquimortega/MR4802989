/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Duality
public import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Quotients by an extremal function

The tools of Section 8.2: a lower bound of an extremal function `φ` off the real axis, and the fact
that an entire function `ω` such that `|ω| |φ|^k` grows at most like `(1 + |z|)^N e^{kπ|Im z|}` is a
polynomial.
-/

public section

open MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ ω : ℂ → ℂ}

/-- The norm of the factor `1 - z² / t²` at `z = x + iy`. -/
private lemma norm_one_sub_sq_div_sq {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖1 - ((x : ℂ) + y * Complex.I) ^ 2 / (t : ℂ) ^ 2‖ =
      Real.sqrt ((t - x) ^ 2 + y ^ 2) * Real.sqrt ((t + x) ^ 2 + y ^ 2) / t ^ 2 := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have e : 1 - ((x : ℂ) + y * Complex.I) ^ 2 / (t : ℂ) ^ 2 =
      (((t - x : ℝ) : ℂ) + (-y : ℝ) * Complex.I) * (((t + x : ℝ) : ℂ) + (y : ℝ) * Complex.I) /
        (t : ℂ) ^ 2 := by
    push_cast
    field_simp
    ring
  rw [e, norm_div, norm_mul, Complex.norm_add_mul_I, Complex.norm_add_mul_I, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg ht.le, neg_sq]

/-- An extremal function grows with `|y|`, and it is bounded below in terms of the distance to
any of its zeros. -/
private lemma norm_bounds_of_zero (hp : 1 ≤ p) (hφ : IsExtremal p φ) (x y : ℝ) :
    (∀ y' : ℝ, |y| ≤ |y'| → ‖φ (x + y * Complex.I)‖ ≤ ‖φ (x + y' * Complex.I)‖) ∧
      ∀ s : ℝ, φ s = 0 →
        ‖φ x‖ * Real.sqrt ((x - s) ^ 2 + y ^ 2) ≤ ‖φ (x + y * Complex.I)‖ * |x - s| := by
  obtain ⟨t, ht, hprod⟩ := hφ.exists_zeros hp
  have htpos : ∀ n, 0 < t n := fun n ↦ ht.2.1.trans_le (ht.1.monotone (Nat.zero_le n))
  set a : ℝ → ℕ → ℝ := fun v n ↦
    Real.sqrt ((t n - x) ^ 2 + v ^ 2) * Real.sqrt ((t n + x) ^ 2 + v ^ 2) / t n ^ 2 with ha
  have ha0 : ∀ v n, 0 ≤ a v n := fun v n ↦ by positivity
  have hlim : ∀ v : ℝ, Tendsto (fun N ↦ ∏ n ∈ Finset.range N, a v n) atTop
      (𝓝 ‖φ (x + v * Complex.I)‖) := by
    intro v
    refine ((hprod (x + v * Complex.I)).tendsto_prod_nat.norm).congr fun N ↦ ?_
    rw [norm_prod]
    exact Finset.prod_congr rfl fun n _ ↦ norm_one_sub_sq_div_sq (htpos n) x v
  refine ⟨fun y' hy ↦ ?_, fun s hs ↦ ?_⟩
  · refine le_of_tendsto_of_tendsto' (hlim y) (hlim y') fun N ↦ ?_
    refine Finset.prod_le_prod₀ (fun n _ ↦ ha0 y n) fun n _ ↦ ?_
    have h := sq_le_sq.2 hy
    simp only [ha]
    gcongr
  · have hx : ‖φ x‖ = ‖φ (x + (0 : ℝ) * Complex.I)‖ := by simp
    obtain ⟨k, hk⟩ := (ht.2.2.2 s).1 hs
    have hk' : s = t k ∨ s = -t k := by exact_mod_cast hk
    have hfac : a 0 k * Real.sqrt ((x - s) ^ 2 + y ^ 2) ≤ a y k * |x - s| := by
      have h1 : ∀ u : ℝ, |u| ≤ Real.sqrt (u ^ 2 + y ^ 2) := fun u ↦
        Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      have h0 : ∀ u : ℝ, Real.sqrt (u ^ 2 + 0 ^ 2) = |u| := fun u ↦ by
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
      simp only [ha, h0, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      rcases hk' with rfl | rfl
      · rw [abs_sub_comm x, show (x - t k) ^ 2 = (t k - x) ^ 2 by ring]
        calc |t k - x| * |t k + x| * Real.sqrt ((t k - x) ^ 2 + y ^ 2)
            = Real.sqrt ((t k - x) ^ 2 + y ^ 2) * |t k + x| * |t k - x| := by ring
          _ ≤ Real.sqrt ((t k - x) ^ 2 + y ^ 2) * Real.sqrt ((t k + x) ^ 2 + y ^ 2) *
              |t k - x| := by
            gcongr
            exact h1 _
      · rw [sub_neg_eq_add, add_comm x]
        calc |t k - x| * |t k + x| * Real.sqrt ((t k + x) ^ 2 + y ^ 2)
            = |t k - x| * Real.sqrt ((t k + x) ^ 2 + y ^ 2) * |t k + x| := by ring
          _ ≤ Real.sqrt ((t k - x) ^ 2 + y ^ 2) * Real.sqrt ((t k + x) ^ 2 + y ^ 2) *
              |t k + x| := by
            gcongr
            exact h1 _
    rw [hx]
    refine le_of_tendsto_of_tendsto ((hlim 0).mul_const _) ((hlim y).mul_const _) ?_
    filter_upwards [eventually_gt_atTop k] with N hN
    have hmem : k ∈ Finset.range N := Finset.mem_range.2 hN
    rw [← Finset.mul_prod_erase _ (a 0) hmem, ← Finset.mul_prod_erase _ (a y) hmem]
    have h2 : ∏ n ∈ (Finset.range N).erase k, a 0 n ≤ ∏ n ∈ (Finset.range N).erase k, a y n := by
      refine Finset.prod_le_prod₀ (fun n _ ↦ ha0 0 n) fun n _ ↦ ?_
      simp only [ha, zero_pow two_ne_zero]
      refine div_le_div_of_nonneg_right (mul_le_mul (Real.sqrt_le_sqrt ?_)
        (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (sq_nonneg _)
      · exact add_le_add le_rfl (sq_nonneg y)
      · exact add_le_add le_rfl (sq_nonneg y)
    calc a 0 k * (∏ n ∈ (Finset.range N).erase k, a 0 n) * Real.sqrt ((x - s) ^ 2 + y ^ 2)
        = (a 0 k * Real.sqrt ((x - s) ^ 2 + y ^ 2)) *
            ∏ n ∈ (Finset.range N).erase k, a 0 n := by ring
      _ ≤ (a y k * |x - s|) * ∏ n ∈ (Finset.range N).erase k, a y n :=
          mul_le_mul hfac h2 (Finset.prod_nonneg fun n _ ↦ ha0 0 n)
            (mul_nonneg (ha0 y k) (abs_nonneg _))
      _ = a y k * (∏ n ∈ (Finset.range N).erase k, a y n) * |x - s| := by ring

/-- **The lower bound off the axis**: `|φ(x + iy)| ≥ c (1 + |x|)^{-4}` for `|y| ≥ 1`. -/
private lemma exists_le_norm_mul (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ, 1 ≤ |y| → c ≤ ‖φ (x + y * Complex.I)‖ * (1 + |x|) ^ 4 := by
  obtain ⟨c, hc, h84⟩ := hφ.exists_infDist_le_of_one_le hp
  obtain ⟨t, ht, -⟩ := hφ.exists_zeros hp
  have hφc : Continuous φ := hφ.1.1.continuous
  have hZc : IsClosed (realZeros φ) :=
    isClosed_eq (hφc.comp Complex.continuous_ofReal) continuous_const
  have hZne : (realZeros φ).Nonempty := ⟨t 0, (ht.2.2.2 _).2 ⟨0, Or.inl rfl⟩⟩
  have hZcount : (realZeros φ).Countable := by
    refine ((countable_range t).union (countable_range fun n ↦ -t n)).mono fun s hs ↦ ?_
    obtain ⟨n, hn | hn⟩ := (ht.2.2.2 s).1 hs
    · exact Or.inl ⟨n, (Complex.ofReal_inj.1 hn).symm⟩
    · exact Or.inr ⟨n, by exact_mod_cast hn.symm⟩
  have hone : ∀ x : ℝ, c ≤ ‖φ (x + (1 : ℝ) * Complex.I)‖ * (1 + |x|) ^ 4 := by
    have hcont : Continuous fun x : ℝ ↦ ‖φ (x + (1 : ℝ) * Complex.I)‖ * (1 + |x|) ^ 4 :=
      (hφc.comp (Complex.continuous_ofReal.add continuous_const)).norm.mul
        ((continuous_const.add continuous_abs).pow 4)
    have hdense : Dense (realZeros φ)ᶜ := hZcount.dense_compl ℝ
    have hsub : (realZeros φ)ᶜ ⊆
        {x : ℝ | c ≤ ‖φ (x + (1 : ℝ) * Complex.I)‖ * (1 + |x|) ^ 4} := by
      intro x hx
      have hd : 0 < Metric.infDist x (realZeros φ) := (hZc.notMem_iff_infDist_pos hZne).1 hx
      have hx0 : 0 < ‖φ x‖ := norm_pos_iff.2 hx
      have hs : ∀ s ∈ realZeros φ, ‖φ x‖ ≤ ‖φ (x + (1 : ℝ) * Complex.I)‖ * |x - s| := by
        intro s hs
        refine le_trans ?_ ((norm_bounds_of_zero hp hφ x 1).2 s hs)
        refine le_mul_of_one_le_right hx0.le (Real.one_le_sqrt.2 ?_)
        nlinarith [sq_nonneg (x - s)]
      have hφ1 : 0 < ‖φ (x + (1 : ℝ) * Complex.I)‖ := by
        obtain ⟨s, hs'⟩ := hZne
        exact pos_of_mul_pos_left (hx0.trans_le (hs s hs')) (abs_nonneg _)
      have h1 : ‖φ x‖ / ‖φ (x + (1 : ℝ) * Complex.I)‖ ≤ Metric.infDist x (realZeros φ) := by
        refine (Metric.le_infDist hZne).2 fun s hs' ↦ ?_
        rw [div_le_iff₀' hφ1, Real.dist_eq]
        exact hs s hs'
      rw [div_le_iff₀' hφ1] at h1
      have hB : (0 : ℝ) < (1 + |x|) ^ (4 / p) := Real.rpow_pos_of_pos (by positivity) _
      have h2 := (h84 x).trans h1
      rw [div_le_iff₀ hB] at h2
      have h3 : c ≤ ‖φ (x + (1 : ℝ) * Complex.I)‖ * (1 + |x|) ^ (4 / p) := by
        refine le_of_mul_le_mul_right (h2.trans_eq ?_) hd
        ring
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have h4 : 4 / p ≤ ((4 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        push_cast
        linarith
      refine (Real.rpow_le_rpow_of_exponent_le ?_ h4).trans_eq (Real.rpow_natCast _ _)
      exact le_add_of_nonneg_right (abs_nonneg _)
    intro x
    exact (isClosed_le continuous_const hcont).closure_subset_iff.2 hsub (hdense x)
  refine ⟨c, hc, fun x y hy ↦ (hone x).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (norm_bounds_of_zero hp hφ x 1).1 y (by rwa [abs_one])

/-- An entire function of polynomial growth is a polynomial. -/
private lemma exists_polynomial_of_norm_le (N : ℕ) (hω : Differentiable ℂ ω) {C : ℝ}
    (h : ∀ z, ‖ω z‖ ≤ C * (1 + ‖z‖) ^ N) : ∃ P : ℂ[X], ∀ z, ω z = P.eval z := by
  induction N generalizing ω C with
  | zero =>
    have hb : Bornology.IsBounded (range ω) := by
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := C)).subset ?_
      rintro _ ⟨z, rfl⟩
      simpa using h z
    obtain ⟨c, hc⟩ := hω.exists_const_forall_eq_of_bounded hb
    exact ⟨Polynomial.C c, fun z ↦ by simp [hc z]⟩
  | succ N ih =>
    have hg : Differentiable ℂ (dslope ω 0) := differentiableOn_univ.1
      ((Complex.differentiableOn_dslope univ_mem).2 hω.differentiableOn)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
    have hbound : ∀ z, ‖dslope ω 0 z‖ ≤ (M + 2 * (C + ‖ω 0‖)) * (1 + ‖z‖) ^ N := by
      intro z
      have hpow : (1 : ℝ) ≤ (1 + ‖z‖) ^ N :=
        one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
      rcases le_or_gt ‖z‖ 1 with hz | hz
      · refine (hM z (by simpa using hz)).trans ?_
        refine (le_mul_of_one_le_right hM0 hpow).trans ?_
        gcongr
        exact le_add_of_nonneg_right (by positivity)
      have hz0 : 0 < ‖z‖ := one_pos.trans hz
      have h1 := sub_smul_dslope ω 0 z
      rw [sub_zero, smul_eq_mul] at h1
      have h2 : ‖z‖ * ‖dslope ω 0 z‖ ≤ (C + ‖ω 0‖) * (1 + ‖z‖) ^ (N + 1) := by
        rw [← norm_mul, h1]
        refine (norm_sub_le _ _).trans ?_
        rw [add_mul]
        refine add_le_add (h z) (le_mul_of_one_le_right (norm_nonneg _) ?_)
        exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
      have h3 : (C + ‖ω 0‖) * (1 + ‖z‖) ^ (N + 1) ≤
          ‖z‖ * (2 * (C + ‖ω 0‖) * (1 + ‖z‖) ^ N) := by
        have h4 : 1 + ‖z‖ ≤ 2 * ‖z‖ := by linarith
        calc (C + ‖ω 0‖) * (1 + ‖z‖) ^ (N + 1)
            = (C + ‖ω 0‖) * (1 + ‖z‖) ^ N * (1 + ‖z‖) := by ring
          _ ≤ (C + ‖ω 0‖) * (1 + ‖z‖) ^ N * (2 * ‖z‖) := by gcongr
          _ = ‖z‖ * (2 * (C + ‖ω 0‖) * (1 + ‖z‖) ^ N) := by ring
      refine (le_of_mul_le_mul_left (h2.trans h3) hz0).trans ?_
      gcongr
      exact le_add_of_nonneg_left hM0
    obtain ⟨Q, hQ⟩ := ih hg hbound
    refine ⟨Polynomial.C (ω 0) + X * Q, fun z ↦ ?_⟩
    have h1 := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hQ] at h1
    rw [eval_add, eval_C, eval_mul, eval_X, h1]
    ring

/-- Phragmén–Lindelöf in the half-plane `Im z ≥ 1`. -/
private lemma exists_norm_le_of_halfPlane (hω : Differentiable ℂ ω) (M : ℕ) {C B : ℝ} (hC : 0 ≤ C)
    (hgrow : ∀ z : ℂ, 1 ≤ z.im → ‖ω z‖ ≤ C * (1 + ‖z‖) ^ M * Real.exp (B * |z.im|))
    (hline : ∀ x : ℝ, ‖ω (x + Complex.I)‖ ≤ C * (1 + |x|) ^ M)
    (himag : ∀ ε : ℝ, 0 < ε → ∃ A R : ℝ, ∀ y : ℝ, R ≤ y →
      ‖ω (y * Complex.I)‖ ≤ A * (1 + y) ^ M * Real.exp (ε * y)) :
    ∀ z : ℂ, 1 ≤ z.im → ‖ω z‖ ≤ C * 2 ^ M * (1 + ‖z‖) ^ M := by
  intro z hz
  set w : ℂ := -Complex.I * z - 1 with hw
  have hwre : w.re = z.im - 1 := by simp [hw]
  have hwz : Complex.I * (1 + w) = z := by
    rw [hw, add_sub_cancel, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hmain : ∀ ε : ℝ, 0 < ε → ‖ω z‖ ≤ C * 2 ^ M * (1 + ‖z‖) ^ M * Real.exp (ε * z.im) := by
    intro ε hε
    set g : ℂ → ℂ := fun v ↦
      ω (Complex.I * (1 + v)) * Complex.exp (-ε * (1 + v)) / (v + 2) ^ M with hg
    have hne : ∀ v : ℂ, 0 ≤ v.re → 1 ≤ ‖v + 2‖ := by
      intro v hv
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, Complex.re_ofNat]
      linarith
    have hne0 : ∀ v : ℂ, 0 ≤ v.re → (v + 2) ^ M ≠ 0 := fun v hv ↦
      pow_ne_zero _ (norm_pos_iff.1 (one_pos.trans_le (hne v hv)))
    have hnorm : ∀ v : ℂ, ‖g v‖ =
        ‖ω (Complex.I * (1 + v))‖ * Real.exp (-ε * (1 + v.re)) / ‖v + 2‖ ^ M := by
      intro v
      have e : (-ε * (1 + v) : ℂ).re = -ε * (1 + v.re) := by simp
      simp only [hg, norm_div, norm_mul, norm_pow, Complex.norm_exp, e]
    have hexp1 : ∀ v : ℂ, 0 ≤ v.re → Real.exp (-ε * (1 + v.re)) ≤ 1 := fun v hv ↦
      Real.exp_le_one_iff.2 (by nlinarith)
    have h1 : DiffContOnCl ℂ g {v : ℂ | 0 < v.re} := by
      refine DifferentiableOn.diffContOnCl fun v hv ↦ ?_
      rw [Complex.closure_setOfPred_lt_re] at hv
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.div ?_ (by fun_prop) (hne0 v hv)
      exact ((hω _).comp v (by fun_prop)).mul (by fun_prop)
    have h2 : ∃ c < (2 : ℝ), ∃ B', g =O[Bornology.cobounded ℂ ⊓ 𝓟 {v : ℂ | 0 < v.re}]
        fun v ↦ Real.exp (B' * ‖v‖ ^ c) := by
      refine ⟨1, one_lt_two, M + |B|, Asymptotics.IsBigO.of_bound (C * Real.exp (M + |B|)) ?_⟩
      refine eventually_inf_principal.2 (.of_forall fun v (hv : 0 < v.re) ↦ ?_)
      have him : (Complex.I * (1 + v)).im = 1 + v.re := by simp
      have h3 := hgrow (Complex.I * (1 + v)) (by rw [him]; linarith)
      have h4 : ‖Complex.I * (1 + v)‖ ≤ 1 + ‖v‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact (norm_add_le _ _).trans_eq (by rw [norm_one])
      have h5 : |(Complex.I * (1 + v)).im| ≤ 1 + ‖v‖ :=
        (Complex.abs_im_le_norm _).trans h4
      have h6 : (1 + ‖Complex.I * (1 + v)‖) ^ M ≤ Real.exp (M * (1 + ‖v‖)) := by
        rw [Real.exp_natCast_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have h7 := Real.add_one_le_exp (1 + ‖v‖)
        linarith
      have h8 : Real.exp (B * |(Complex.I * (1 + v)).im|) ≤ Real.exp (|B| * (1 + ‖v‖)) :=
        Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)))
      have h9 : ‖g v‖ ≤ ‖ω (Complex.I * (1 + v))‖ := by
        rw [hnorm]
        refine (div_le_self (by positivity) (one_le_pow₀ (hne v hv.le))).trans ?_
        exact mul_le_of_le_one_right (norm_nonneg _) (hexp1 v hv.le)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one, mul_assoc, ← Real.exp_add]
      refine h9.trans (h3.trans ?_)
      calc C * (1 + ‖Complex.I * (1 + v)‖) ^ M * Real.exp (B * |(Complex.I * (1 + v)).im|)
          ≤ C * Real.exp (M * (1 + ‖v‖)) * Real.exp (|B| * (1 + ‖v‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h6 hC) h8 (Real.exp_pos _).le (by positivity)
        _ = C * Real.exp (M + |B| + (M + |B|) * ‖v‖) := by
            rw [mul_assoc, ← Real.exp_add]
            ring_nf
    have h3 : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ ↦ ‖g x‖ := by
      obtain ⟨A, R, hA⟩ := himag ε hε
      refine ⟨A, eventually_map.2 ?_⟩
      filter_upwards [eventually_ge_atTop (max R 0)] with x hx
      have hx0 : 0 ≤ x := (le_max_right _ _).trans hx
      have h4 := hA (1 + x) (by linarith [le_max_left R 0])
      have e : ((1 + x : ℝ) : ℂ) * Complex.I = Complex.I * (1 + x) := by
        push_cast
        ring
      have e2 : ‖(x : ℂ) + 2‖ = 1 + (1 + x) := by
        rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        ring
      rw [e] at h4
      rw [hnorm, Complex.ofReal_re, e2, div_le_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
    have h4 : ∀ x : ℝ, ‖g (x * Complex.I)‖ ≤ C * 2 ^ M := by
      intro x
      have hre : ((x : ℂ) * Complex.I).re = 0 := by simp
      have e : Complex.I * (1 + x * Complex.I) = ((-x : ℝ) : ℂ) + Complex.I := by
        rw [mul_add, mul_one, mul_left_comm, Complex.I_mul_I]
        push_cast
        ring
      have h5 := hline (-x)
      rw [abs_neg] at h5
      have h6 : 1 + |x| ≤ 2 * ‖(x : ℂ) * Complex.I + 2‖ := by
        have e' : (x : ℂ) * Complex.I + 2 = ((2 : ℝ) : ℂ) + x * Complex.I := by
          rw [Complex.ofReal_ofNat, add_comm]
        rw [e', Complex.norm_add_mul_I]
        have h7 : (1 + |x|) / 2 ≤ Real.sqrt (2 ^ 2 + x ^ 2) := by
          refine Real.le_sqrt_of_sq_le ?_
          nlinarith [sq_abs x, abs_nonneg x, sq_nonneg (|x| - 1)]
        exact (div_le_iff₀' two_pos).1 h7
      rw [hnorm, e, hre,
        div_le_iff₀ (pow_pos (one_pos.trans_le (hne _ hre.ge)) _), mul_assoc, ← mul_pow]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h5.trans ?_)
      · simpa [hre] using hexp1 _ hre.ge
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h6 _) hC
    have h5 := PhragmenLindelof.right_half_plane_of_bounded_on_real h1 h2 h3 h4
      (z := w) (by rw [hwre]; linarith)
    have h6 : ‖w + 2‖ ≤ 1 + ‖z‖ := by
      have e : w + 2 = 1 - Complex.I * z := by
        rw [hw]
        ring
      rw [e]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_one, norm_mul, Complex.norm_I, one_mul])
    have h7 : -ε * (1 + w.re) = -(ε * z.im) := by
      rw [hwre]
      ring
    rw [hnorm, hwz, h7, div_le_iff₀ (pow_pos (one_pos.trans_le (hne _ (by rw [hwre]; linarith))) _),
      Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h5
    refine h5.trans ?_
    gcongr
  have hlim : Tendsto (fun ε : ℝ ↦ C * 2 ^ M * (1 + ‖z‖) ^ M * Real.exp (ε * z.im))
      (𝓝[>] 0) (𝓝 (C * 2 ^ M * (1 + ‖z‖) ^ M)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ hmain ε hε)

/-- In every interval of length `σ` there is a point at distance at least `σ / 4` from a
`σ`-separated set. -/
private lemma exists_le_infDist {Z : Set ℝ} {σ : ℝ} (hσ : 0 < σ) (hsep : IsSeparated σ Z)
    (hZ : Z.Nonempty) (a : ℝ) : ∃ x ∈ Icc a (a + σ), σ / 4 ≤ Metric.infDist x Z := by
  by_contra! h
  obtain ⟨s, hs, hs'⟩ := (Metric.infDist_lt_iff hZ).1
    (h (a + σ / 4) ⟨by linarith, by linarith⟩)
  obtain ⟨u, hu, hu'⟩ := (Metric.infDist_lt_iff hZ).1
    (h (a + 3 * σ / 4) ⟨by linarith, by linarith⟩)
  rw [Real.dist_eq, abs_lt] at hs' hu'
  have h1 : σ ≤ |s - u| := hsep hs hu (by linarith : s < u).ne
  rw [abs_sub_comm, abs_of_pos (by linarith)] at h1
  linarith

/-- The bound of a quotient in the half-planes `|Im z| ≥ 1`. -/
private lemma exists_norm_le_off_strip (hp : 1 ≤ p) (hφ : IsExtremal p φ) (k N : ℕ) {C : ℝ}
    (hC : 0 ≤ C) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ω : ℂ → ℂ, Differentiable ℂ ω →
      (∀ z, ‖ω z‖ * ‖φ z‖ ^ k ≤ C * (1 + ‖z‖) ^ N * Real.exp (k * Real.pi * |z.im|)) →
      ∀ z : ℂ, 1 ≤ |z.im| → ‖ω z‖ ≤ K * (1 + ‖z‖) ^ (N + 4 * k) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  obtain ⟨c, hc, hlow⟩ := exists_le_norm_mul hp hφ
  set M := N + 4 * k with hM
  set D : ℝ := C / c ^ k with hD
  have hD0 : 0 ≤ D := by positivity
  have hoff : ∀ ω' : ℂ → ℂ, (∀ z, ‖ω' z‖ * ‖φ z‖ ^ k ≤
        C * (1 + ‖z‖) ^ N * Real.exp (k * Real.pi * |z.im|)) → ∀ z : ℂ, 1 ≤ |z.im| →
      ‖ω' z‖ ≤ D * (1 + ‖z‖) ^ M * Real.exp (k * Real.pi * |z.im|) := by
    intro ω' h' z hz
    have h1 := hlow z.re z.im hz
    rw [Complex.re_add_im] at h1
    have h2 : (1 + |z.re|) ^ 4 ≤ (1 + ‖z‖) ^ 4 := by
      gcongr
      exact Complex.abs_re_le_norm z
    have h3 : c ^ k ≤ ‖φ z‖ ^ k * (1 + ‖z‖) ^ (4 * k) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ hc.le (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) _
    have h4 : ‖ω' z‖ * c ^ k ≤
        C * (1 + ‖z‖) ^ M * Real.exp (k * Real.pi * |z.im|) := by
      refine (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans ?_
      rw [← mul_assoc, hM, pow_add]
      refine (mul_le_mul_of_nonneg_right (h' z) (by positivity)).trans_eq ?_
      ring
    rw [hD, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc _)]
    exact h4
  have hup : ∀ ω' : ℂ → ℂ, Differentiable ℂ ω' → (∀ z, ‖ω' z‖ * ‖φ z‖ ^ k ≤
        C * (1 + ‖z‖) ^ N * Real.exp (k * Real.pi * |z.im|)) → ∀ z : ℂ, 1 ≤ z.im →
      ‖ω' z‖ ≤ D * Real.exp (k * Real.pi) * 2 ^ M * 2 ^ M * (1 + ‖z‖) ^ M := by
    intro ω' hω' h'
    have hDE : D ≤ D * Real.exp (k * Real.pi) * 2 ^ M :=
      (le_mul_of_one_le_right hD0 (Real.one_le_exp (by positivity))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))
    refine exists_norm_le_of_halfPlane hω' M (B := k * Real.pi)
      (C := D * Real.exp (k * Real.pi) * 2 ^ M) (by positivity) ?_ ?_ ?_
    · intro z hz
      refine (hoff ω' h' z (hz.trans (le_abs_self _))).trans ?_
      gcongr
    · intro x
      have e : ((x : ℂ) + Complex.I).im = 1 := by simp
      refine (hoff ω' h' _ (by rw [e, abs_one])).trans ?_
      rw [e, abs_one, mul_one]
      have h1 : 1 + ‖(x : ℂ) + Complex.I‖ ≤ 2 * (1 + |x|) := by
        have h2 := norm_add_le (x : ℂ) Complex.I
        rw [Complex.norm_real, Complex.norm_I, Real.norm_eq_abs] at h2
        linarith [abs_nonneg x]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h1 M) hD0) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_pow]
      ring
    · intro ε hε
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      obtain ⟨R, hR⟩ := hφ.le_log_norm_of_mul_norm_le hp0 (θ := 1) (ε := ε / (k + 1)) one_pos
        (div_pos hε hk1)
      refine ⟨C, max R 1, fun y hy ↦ ?_⟩
      have hy1 : 1 ≤ y := (le_max_right _ _).trans hy
      have hy0 : 0 ≤ y := zero_le_one.trans hy1
      have him : ((y : ℂ) * Complex.I).im = y := by simp
      have hn : ‖(y : ℂ) * Complex.I‖ = y := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy0]
      have hpos : 0 < ‖φ (y * Complex.I)‖ := by
        have h1 := hlow 0 y (hy1.trans (le_abs_self _))
        rw [Complex.ofReal_zero, zero_add, abs_zero, add_zero, one_pow, mul_one] at h1
        exact hc.trans_le h1
      have h1 := hR (y * Complex.I) (by rw [hn]; exact (le_max_left _ _).trans hy)
        (by rw [hn, him, one_mul, abs_of_nonneg hy0])
      rw [him, abs_of_nonneg hy0, Real.le_log_iff_exp_le hpos] at h1
      have h2 := h' (y * Complex.I)
      rw [hn, him, abs_of_nonneg hy0] at h2
      have h3 : ‖ω' (y * Complex.I)‖ * Real.exp ((Real.pi - ε / (k + 1)) * y) ^ k ≤
          C * (1 + y) ^ N * Real.exp (k * Real.pi * y) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le h1 _)
          (norm_nonneg _)).trans h2
      rw [← Real.exp_natCast_mul] at h3
      have h4 : k * (ε / (k + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hk1]
        nlinarith
      have h5 : Real.exp (k * Real.pi * y) ≤
          Real.exp (ε * y) * Real.exp (k * ((Real.pi - ε / (k + 1)) * y)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_right h4 hy0]
      have h6 : (1 + y) ^ N ≤ (1 + y) ^ M :=
        pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)
      refine le_of_mul_le_mul_right (h3.trans ?_)
        (Real.exp_pos (k * ((Real.pi - ε / (k + 1)) * y)))
      calc C * (1 + y) ^ N * Real.exp (k * Real.pi * y)
          ≤ C * (1 + y) ^ M *
              (Real.exp (ε * y) * Real.exp (k * ((Real.pi - ε / (k + 1)) * y))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h6 hC) h5 (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
  refine ⟨D * Real.exp (k * Real.pi) * 2 ^ M * 2 ^ M, by positivity, fun ω hω h z hz ↦ ?_⟩
  have hnegim : ∀ z : ℂ, |(-z).im| = |z.im| := fun z ↦ by rw [Complex.neg_im, abs_neg]
  rcases le_abs.1 hz with hz | hz
  · exact hup ω hω h z hz
  have h' : ∀ w, ‖ω (-w)‖ * ‖φ w‖ ^ k ≤
      C * (1 + ‖w‖) ^ N * Real.exp (k * Real.pi * |w.im|) := fun w ↦ by
    have h1 := h (-w)
    rwa [hφ.even hp, norm_neg, hnegim] at h1
  have h1 := hup (fun w ↦ ω (-w)) (hω.comp differentiable_neg) h' (-z)
    (by rwa [Complex.neg_im])
  rwa [neg_neg, norm_neg] at h1

/-- The bound of a quotient in the strip `|Im z| ≤ 1`, from its bound on the boundary. -/
private lemma exists_norm_le_strip (hp : 1 ≤ p) (hφ : IsExtremal p φ) (hω : Differentiable ℂ ω)
    (k N : ℕ) {C K : ℝ} (hC : 0 ≤ C) (hK0 : 0 ≤ K)
    (h : ∀ z, ‖ω z‖ * ‖φ z‖ ^ k ≤ C * (1 + ‖z‖) ^ N * Real.exp (k * Real.pi * |z.im|))
    (hhalf : ∀ z : ℂ, 1 ≤ |z.im| → ‖ω z‖ ≤ K * (1 + ‖z‖) ^ (N + 4 * k)) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ z : ℂ, |z.im| ≤ 1 → ‖ω z‖ ≤ K' * (1 + ‖z‖) ^ (N + 4 * k) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  set M := N + 4 * k with hM
  obtain ⟨σ, hσ, hsep⟩ := hφ.uniformlyDiscrete (by linarith)
  obtain ⟨t, ht, -⟩ := hφ.exists_zeros hp
  have hZne : (realZeros φ).Nonempty := ⟨t 0, (ht.2.2.2 _).2 ⟨0, Or.inl rfl⟩⟩
  obtain ⟨c', hc', h84⟩ := hφ.exists_infDist_le_of_one_le hp
  set d : ℝ := c' * (σ / 4)
  have hd0 : 0 < d := by positivity
  have hside : ∀ x : ℝ, σ / 4 ≤ Metric.infDist x (realZeros φ) → ∀ y : ℝ,
      d ≤ ‖φ (x + y * Complex.I)‖ * (1 + |x|) ^ 4 := by
    intro x hx y
    have h1 : ‖φ x‖ ≤ ‖φ (x + y * Complex.I)‖ := by
      have h2 := (norm_bounds_of_zero hp hφ x 0).1 y (by rw [abs_zero]; exact abs_nonneg _)
      simpa using h2
    have hB : (0 : ℝ) < (1 + |x|) ^ (4 / p) := Real.rpow_pos_of_pos (by positivity) _
    have h2 := (h84 x).trans h1
    rw [div_le_iff₀ hB] at h2
    refine (mul_le_mul_of_nonneg_left hx hc'.le).trans (h2.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h4 : 4 / p ≤ ((4 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hp0]
      push_cast
      linarith
    refine (Real.rpow_le_rpow_of_exponent_le ?_ h4).trans_eq (Real.rpow_natCast _ _)
    exact le_add_of_nonneg_right (abs_nonneg _)
  set E : ℝ := C * Real.exp (k * Real.pi) / d ^ k with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨(K + E) * (3 + 2 * σ) ^ M, by positivity, fun z hz ↦ ?_⟩
  obtain ⟨x₁, hx₁, hd₁⟩ := exists_le_infDist hσ hsep hZne (z.re - 2 * σ)
  obtain ⟨x₂, hx₂, hd₂⟩ := exists_le_infDist hσ hsep hZne (z.re + σ)
  have h12 : x₁ < x₂ := by linarith [hx₁.2, hx₂.1]
  set U : Set ℂ := Ioo x₁ x₂ ×ℂ Ioo (-1) 1 with hU
  have hUb : Bornology.IsBounded U :=
    (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
  have hzU : z ∈ closure U := by
    rw [hU, Complex.closure_reProdIm, closure_Ioo h12.ne, closure_Ioo (by norm_num)]
    exact ⟨⟨by linarith [hx₁.2], by linarith [hx₂.1]⟩, abs_le.1 hz⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hUb hω.diffContOnCl (fun w hw ↦ ?_) hzU
  rw [hU, Complex.frontier_reProdIm, closure_Ioo h12.ne, closure_Ioo (by norm_num),
    frontier_Ioo h12, frontier_Ioo (by norm_num)] at hw
  have hwre : w.re ∈ Icc x₁ x₂ := by
    rcases hw with hw | hw
    · exact hw.1
    · rcases hw.1 with h1 | h1
      · rw [h1]
        exact left_mem_Icc.2 h12.le
      · rw [mem_singleton_iff.1 h1]
        exact right_mem_Icc.2 h12.le
  have hwim : |w.im| ≤ 1 := by
    rcases hw with hw | hw
    · rcases hw.2 with h1 | h1
      · rw [h1, abs_neg, abs_one]
      · rw [mem_singleton_iff.1 h1, abs_one]
    · exact abs_le.2 hw.2
  have hre : ∀ x ∈ Icc x₁ x₂, |x| ≤ ‖z‖ + 2 * σ := by
    intro x hx
    have h1 := abs_le.1 (Complex.abs_re_le_norm z)
    exact abs_le.2 ⟨by linarith [hx.1, hx₁.1, h1.1], by linarith [hx.2, hx₂.2, h1.2]⟩
  have hwn : 1 + ‖w‖ ≤ (3 + 2 * σ) * (1 + ‖z‖) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im w
    have h2 := hre _ hwre
    nlinarith [mul_nonneg hσ.le (norm_nonneg z), norm_nonneg z]
  have hwM : (1 + ‖w‖) ^ M ≤ (3 + 2 * σ) ^ M * (1 + ‖z‖) ^ M := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hwn _
  have hmain : ‖ω w‖ ≤ (K + E) * (1 + ‖w‖) ^ M := by
    rcases hw with hw | hw
    · have h1 : 1 ≤ |w.im| := by
        rcases hw.2 with h1 | h1
        · rw [h1, abs_neg, abs_one]
        · rw [mem_singleton_iff.1 h1, abs_one]
      refine (hhalf w h1).trans ?_
      gcongr
      exact le_add_of_nonneg_right hE0
    have hx : σ / 4 ≤ Metric.infDist w.re (realZeros φ) := by
      rcases hw.1 with h1 | h1
      · rwa [h1]
      · rwa [mem_singleton_iff.1 h1]
    have h1 := hside _ hx w.im
    rw [Complex.re_add_im] at h1
    have h2 : (1 + |w.re|) ^ 4 ≤ (1 + ‖w‖) ^ 4 := by
      gcongr
      exact Complex.abs_re_le_norm w
    have h3 : d ^ k ≤ ‖φ w‖ ^ k * (1 + ‖w‖) ^ (4 * k) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ hd0.le (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) _
    have h4 : ‖ω w‖ * d ^ k ≤ C * Real.exp (k * Real.pi) * (1 + ‖w‖) ^ M := by
      refine (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans ?_
      rw [← mul_assoc, hM, pow_add]
      refine (mul_le_mul_of_nonneg_right ((h w).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity) hwim))
        (by positivity))) (by positivity)).trans_eq ?_
      ring
    have h5 : ‖ω w‖ ≤ E * (1 + ‖w‖) ^ M := by
      rw [hE, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hd0 _)]
      exact h4
    exact h5.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK0) (by positivity))
  refine hmain.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hwM (by positivity)

/-- **Quotients.** If `ω` is entire and `|ω| |φ|^k ≤ C (1 + |z|)^N e^{kπ|Im z|}`, then `ω` is a
polynomial. -/
theorem IsExtremal.exists_polynomial_of_norm_mul_le (hp : 1 ≤ p) (hφ : IsExtremal p φ)
    (hω : Differentiable ℂ ω) (k N : ℕ) {C : ℝ}
    (h : ∀ z, ‖ω z‖ * ‖φ z‖ ^ k ≤ C * (1 + ‖z‖) ^ N * Real.exp (k * Real.pi * |z.im|)) :
    ∃ P : ℂ[X], ∀ z, ω z = P.eval z := by
  have hC : 0 ≤ C := by
    have h0 := h 0
    simp only [hφ.2.1, norm_one, one_pow, mul_one, norm_zero, add_zero, Complex.zero_im,
      abs_zero, mul_zero, Real.exp_zero] at h0
    exact (norm_nonneg _).trans h0
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_off_strip hp hφ k N hC
  have hhalf := hK ω hω h
  obtain ⟨K', hK'0, hK'⟩ := exists_norm_le_strip hp hφ hω k N hC hK0 h hhalf
  refine exists_polynomial_of_norm_le (N + 4 * k) hω (C := K' + K) fun z ↦ ?_
  rcases le_total |z.im| 1 with hz | hz
  · refine (hK' z hz).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_add_of_nonneg_right hK0
  · refine (hhalf z hz).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_add_of_nonneg_left hK'0

/-- An entire function that vanishes at the zeros of `ψ`, which are simple, is `ψ` times an entire
function. -/
theorem exists_eq_mul_of_simple_zeros {F ψ : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hψ : Differentiable ℂ ψ) (h : ∀ z, ψ z = 0 → F z = 0 ∧ deriv ψ z ≠ 0) :
    ∃ ω : ℂ → ℂ, Differentiable ℂ ω ∧ ∀ z, F z = ψ z * ω z := by
  classical
  set ω : ℂ → ℂ := fun z ↦ if ψ z = 0 then deriv F z / deriv ψ z else F z / ψ z with hω
  refine ⟨ω, fun a ↦ ?_, fun z ↦ ?_⟩
  swap
  · by_cases hz : ψ z = 0
    · rw [(h z hz).1, hz, zero_mul]
    · simp only [hω, ite_eq_right hz, mul_div_cancel₀ _ hz]
  have hds : ∀ g : ℂ → ℂ, Differentiable ℂ g → Differentiable ℂ (dslope g a) := fun g hg ↦
    differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hg.differentiableOn)
  by_cases ha : ψ a = 0
  · have hne : ∀ᶠ z in 𝓝 a, dslope ψ a z ≠ 0 :=
      (hds ψ hψ).continuous.continuousAt.eventually_ne (by rw [dslope_same]; exact (h a ha).2)
    have heq : ω =ᶠ[𝓝 a] fun z ↦ dslope F a z / dslope ψ a z := by
      filter_upwards [hne] with z hz
      rcases eq_or_ne z a with rfl | hza
      · simp only [hω, ite_eq_left ha, dslope_same]
      have h1 := sub_smul_dslope ψ a z
      have h2 := sub_smul_dslope F a z
      rw [ha, sub_zero, smul_eq_mul] at h1
      rw [(h a ha).1, sub_zero, smul_eq_mul] at h2
      have h3 : ψ z ≠ 0 := by
        rw [← h1]
        exact mul_ne_zero (sub_ne_zero.2 hza) hz
      simp only [hω, ite_eq_right h3, ← h1, ← h2, mul_div_mul_left _ _ (sub_ne_zero.2 hza)]
    exact (((hds F hF) a).div ((hds ψ hψ) a) hne.self_of_nhds).congr_of_eventuallyEq heq
  · have heq : ω =ᶠ[𝓝 a] fun z ↦ F z / ψ z := by
      filter_upwards [hψ.continuous.continuousAt.eventually_ne ha] with z hz
      simp only [hω, ite_eq_right hz]
    exact ((hF a).div (hψ a) ha).congr_of_eventuallyEq heq

/-- If `|w(x)|² ≥ c x²` for large `|x|`, then `∫ |w|² |φ|^p = ∞` (from Corollary 3.7). -/
theorem IsExtremal.lintegral_normSq_mul_eq_top_of_le (hp : 1 ≤ p) (hφ : IsExtremal p φ)
    {w : ℝ → ℂ} {c R : ℝ} (hc : 0 < c) (h : ∀ x : ℝ, R ≤ |x| → c * x ^ 2 ≤ ‖w x‖ ^ 2) :
    ∫⁻ x : ℝ, ENNReal.ofReal (‖w x‖ ^ 2 * ‖φ x‖ ^ p) = ∞ := by
  have hp0 : 0 < p := one_pos.trans_le hp
  by_contra hfin
  refine (lt_top_iff_ne_top.2 (?_ : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2 * ‖φ x‖ ^ p) ≠ ∞)).ne
    (hφ.lintegral_sq_mul_eq_top hp)
  set S : Set ℝ := Icc (-max R 0) (max R 0)
  have hle : ∀ x : ℝ, ENNReal.ofReal (x ^ 2 * ‖φ x‖ ^ p) ≤
      ENNReal.ofReal c⁻¹ * ENNReal.ofReal (‖w x‖ ^ 2 * ‖φ x‖ ^ p) +
        S.indicator (fun _ ↦ ENNReal.ofReal (max R 0 ^ 2)) x := by
    intro x
    have hφp : 0 ≤ ‖φ x‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
    have hφ1 : ‖φ x‖ ^ p ≤ 1 :=
      Real.rpow_le_one (norm_nonneg _) (hφ.norm_ofReal_le_one hp0 x) hp0.le
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      refine le_add_of_nonneg_of_le zero_le (ENNReal.ofReal_le_ofReal ?_)
      exact (mul_le_of_le_one_right (sq_nonneg _) hφ1).trans (sq_le_sq' hx.1 hx.2)
    · have hx' : R ≤ |x| := by
        by_contra! h'
        exact hx (abs_le.1 (h'.le.trans (le_max_left _ _)))
      rw [indicator_of_notMem hx, add_zero, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hφp
      rw [le_inv_mul_iff₀ hc]
      exact h x hx'
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Icc),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_const measurableSet_Icc]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Icc_lt_top.ne⟩

/-- A nonzero polynomial is bounded away from zero near infinity. -/
theorem exists_le_norm_eval_of_ne_zero {Q : ℂ[X]} (hQ : Q ≠ 0) :
    ∃ c R : ℝ, 0 < c ∧ ∀ z : ℂ, R ≤ ‖z‖ → c ≤ ‖Q.eval z‖ := by
  rcases le_or_gt Q.degree 0 with h | h
  · have e := eq_C_of_degree_le_zero h
    have h0 : Q.coeff 0 ≠ 0 := fun h0 ↦ hQ (by rw [e, h0, C_0])
    refine ⟨‖Q.coeff 0‖, 0, norm_pos_iff.2 h0, fun z _ ↦ ?_⟩
    rw [e, eval_C, coeff_C_zero]
  · have h0 := Q.tendsto_norm_atTop h (tendsto_norm_cobounded_atTop (E := ℂ))
    have h1 := h0.eventually_ge_atTop 1
    rw [← comap_norm_atTop, eventually_comap, eventually_atTop] at h1
    obtain ⟨R, hR⟩ := h1
    exact ⟨1, R, one_pos, fun z hz ↦ hR ‖z‖ hz z rfl⟩

end PointEval
