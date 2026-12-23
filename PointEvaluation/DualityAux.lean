/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Convex
public import AnalysisToolkit.PaleyWiener.Zeros
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Auxiliary estimates for Section 8.1

Elementary integrals and inequalities used in `PointEvaluation.Duality`, and basic facts on the
zeros of an extremal function that the modules of Section 8 share.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ComplexConjugate

namespace PointEval

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-! ### The restriction to `ℝ` and the zeros -/

/-- An entire function is continuous on the real line. -/
lemma _root_.Differentiable.continuous_comp_ofReal (hφ : Differentiable ℂ φ) :
    Continuous fun x : ℝ ↦ φ x :=
  hφ.continuous.comp Complex.continuous_ofReal

/-- The set of real zeros of a function that is continuous on `ℝ` is closed. -/
lemma isClosed_realZeros (hφ : Differentiable ℂ φ) : IsClosed (realZeros φ) :=
  isClosed_eq hφ.continuous_comp_ofReal continuous_const

/-- An entire function with `φ 0 ≠ 0` has countably many real zeros. -/
lemma countable_realZeros (hφ : Differentiable ℂ φ) (h0 : φ 0 ≠ 0) : (realZeros φ).Countable := by
  refine (countable_iUnion fun n : ℕ ↦
    (finite_realZeros_inter_Icc hφ h0 (-n) n).countable).mono fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  exact mem_iUnion.2 ⟨n, hx, abs_le.1 hn⟩

/-- On the whole plane an extremal function is at most `e^{π|Im z|}`. -/
lemma IsExtremal.norm_le_exp_abs_im (hp : 0 < p) (hφ : IsExtremal p φ) (z : ℂ) :
    ‖φ z‖ ≤ Real.exp (Real.pi * |z.im|) := by
  simpa using hφ.1.2.1.norm_le_mul_exp_abs_im hφ.1.1 (hφ.norm_ofReal_le_one hp) z

/-- The terms of the sequence of positive zeros are positive. -/
lemma IsZeroSeq.pos (ht : IsZeroSeq φ t) (n : ℕ) : 0 < t n :=
  ht.2.1.trans_le (ht.1.monotone (Nat.zero_le n))

/-- The terms of the sequence of positive zeros are zeros. -/
lemma IsZeroSeq.apply_eq_zero (ht : IsZeroSeq φ t) (n : ℕ) : φ (t n) = 0 :=
  (ht.2.2.2 _).2 ⟨n, Or.inl rfl⟩

/-- There is no zero strictly between two consecutive positive zeros. -/
lemma IsZeroSeq.apply_ne_zero_of_mem_Ioo (ht : IsZeroSeq φ t) {n : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (t n) (t (n + 1))) : φ x ≠ 0 := by
  intro h0
  obtain ⟨m, hm | hm⟩ := (ht.2.2.2 _).1 h0
  · have hm' : x = t m := by exact_mod_cast hm
    rw [hm'] at hx
    have h1 := ht.1.lt_iff_lt.1 hx.1
    have h2 := ht.1.lt_iff_lt.1 hx.2
    omega
  · have hm' : x = -t m := by exact_mod_cast hm
    linarith [hx.1, ht.pos m, ht.pos n]

namespace Duality

/-! ### Elementary integrals and inequalities -/

/-- `|x|^r` is integrable on every bounded interval if `-1 < r`. -/
lemma intervalIntegrable_abs_rpow {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ r) volume a b := by
  have hpos : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun x : ℝ ↦ |x| ^ r) volume 0 c := by
    intro c hc
    refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) hr).congr fun x hx ↦ ?_
    rw [uIoc_of_le hc] at hx
    rw [abs_of_pos hx.1]
  have h : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ ↦ |x| ^ r) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact hpos c hc
    have h1 := (IntervalIntegrable.iff_comp_neg).1 (hpos (-c) (by linarith))
    simpa only [abs_neg, neg_zero, neg_neg] using h1
  exact (h a).symm.trans (h b)

/-- The integral of `|sin|` over a period. -/
lemma integral_abs_sin : ∫ x in (0 : ℝ)..2 * Real.pi, |Real.sin x| = 4 := by
  have hc : Continuous fun x ↦ |Real.sin x| := Real.continuous_sin.abs
  have h1 : ∫ x in (0 : ℝ)..Real.pi, |Real.sin x| = 2 := by
    rw [intervalIntegral.integral_congr (g := Real.sin), integral_sin, Real.cos_zero,
      Real.cos_pi]
    · norm_num
    · intro x hx
      rw [uIcc_of_le Real.pi_pos.le] at hx
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
  have h2 : ∫ x in Real.pi..2 * Real.pi, |Real.sin x| = 2 := by
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi)
      (fun x ↦ |Real.sin x|) Real.pi
    simp only [Real.sin_add_pi, abs_neg, zero_add, ← two_mul] at h
    rw [← h, h1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), h1, h2]
  norm_num

/-- `sin` is at least `sin a` on `[a, π - a]`. -/
private lemma sin_le_sin_of_mem {a x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Icc a (Real.pi - a)) :
    Real.sin a ≤ Real.sin x := by
  have hpi := Real.pi_pos
  rcases le_total x (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hx.1
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hx.2])

/-- A continuous function on `[0, 2π]` that is at most `B` everywhere and at most `b` where
`|sin| ≥ sin a` has a small integral. -/
lemma integral_le_of_sin {u : ℝ → ℝ} (hu : Continuous u) {a b B : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hb : 0 ≤ b) (hB : ∀ x, u x ≤ B)
    (h : ∀ x, Real.sin a ≤ |Real.sin x| → u x ≤ b) :
    ∫ x in (0 : ℝ)..2 * Real.pi, u x ≤ 4 * a * B + 2 * Real.pi * b := by
  have hpi := Real.pi_gt_three
  have hi : ∀ c d : ℝ, IntervalIntegrable u volume c d := fun c d ↦ hu.intervalIntegrable c d
  have hle : ∀ c d C : ℝ, c ≤ d → (∀ x ∈ Icc c d, u x ≤ C) → ∫ x in c..d, u x ≤ (d - c) * C := by
    intro c d C hcd hC
    have := intervalIntegral.integral_mono_on hcd (hi c d) intervalIntegrable_const hC
    simpa using this
  have h1 := hle 0 a B ha fun x _ ↦ hB x
  have h2 := hle a (Real.pi - a) b (by linarith) fun x hx ↦
    h x ((sin_le_sin_of_mem ha hx).trans (le_abs_self _))
  have h3 := hle (Real.pi - a) (Real.pi + a) B (by linarith) fun x _ ↦ hB x
  have h4 := hle (Real.pi + a) (2 * Real.pi - a) b (by linarith) fun x hx ↦ by
    refine h x ?_
    have := sin_le_sin_of_mem ha (x := x - Real.pi)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [Real.sin_sub_pi] at this
    exact this.trans (neg_le_abs _)
  have h5 := hle (2 * Real.pi - a) (2 * Real.pi) B (by linarith) fun x _ ↦ hB x
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (2 * Real.pi - a)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.pi + a)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.pi - a)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi _ _)]
  nlinarith [mul_nonneg ha hb]

/-- The product of the distances to three separated zeros controls the distance to the zeros. -/
lemma infDist_mul_le {Z : Set ℝ} {a b c x δ : ℝ} (ha : a ∈ Z) (hb : b ∈ Z) (hc : c ∈ Z)
    (hδ : 0 ≤ δ) (hab : δ ≤ b - a) (hbc : δ ≤ c - b) :
    infDist x Z * (δ ^ 2 / 4) ≤ |x - a| * |x - b| * |x - c| := by
  have key : ∀ u v w : ℝ, u ∈ Z → |x - u| ≤ |x - v| → |x - u| ≤ |x - w| → δ ≤ |u - v| →
      δ ≤ |u - w| → infDist x Z * (δ ^ 2 / 4) ≤ |x - u| * |x - v| * |x - w| := by
    intro u v w hu huv huw h1 h2
    have half : ∀ y : ℝ, |x - u| ≤ |x - y| → δ ≤ |u - y| → δ / 2 ≤ |x - y| := by
      intro y hy h
      have := abs_sub_le u x y
      rw [abs_sub_comm u x] at this
      linarith
    have h3 := mul_le_mul (half v huv h1) (half w huw h2) (by positivity) (abs_nonneg _)
    have h4 : infDist x Z ≤ |x - u| := by
      rw [← Real.dist_eq]
      exact infDist_le_dist_of_mem hu
    refine (mul_le_mul h4 (le_of_eq_of_le (by ring) h3) (by positivity)
      (abs_nonneg _)).trans_eq ?_
    ring
  have d1 : δ ≤ |a - b| := by
    rw [abs_sub_comm]; exact hab.trans (le_abs_self _)
  have d2 : δ ≤ |b - c| := by
    rw [abs_sub_comm]; exact hbc.trans (le_abs_self _)
  have d3 : δ ≤ |a - c| := by
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  rcases le_total |x - a| |x - b| with h1 | h1
  · rcases le_total |x - a| |x - c| with h2 | h2
    · exact key a b c ha h1 h2 d1 d3
    · refine (key c a b hc h2 (h2.trans h1) (by rwa [abs_sub_comm])
        (by rwa [abs_sub_comm])).trans_eq (by ring)
  · rcases le_total |x - b| |x - c| with h2 | h2
    · refine (key b a c hb h1 h2 (by rwa [abs_sub_comm]) d2).trans_eq (by ring)
    · refine (key c a b hc (h2.trans h1) h2 (by rwa [abs_sub_comm])
        (by rwa [abs_sub_comm])).trans_eq (by ring)

/-- A positive function with `h (x - y) h (x + y) ≤ h x ^ 2` takes its minimum at an end. -/
lemma min_le_of_midpoint {h : ℝ → ℝ} {u v : ℝ} (hc : ContinuousOn h (Icc u v))
    (hpos : ∀ x ∈ Icc u v, 0 < h x)
    (hmid : ∀ x y : ℝ, x - y ∈ Icc u v → x + y ∈ Icc u v → h (x - y) * h (x + y) ≤ h x ^ 2)
    {x : ℝ} (hx : x ∈ Icc u v) : min (h u) (h v) ≤ h x := by
  have huv : u ≤ v := hx.1.trans hx.2
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 huv) hc
  refine le_trans ?_ (hmin hx)
  set K := Icc u v ∩ h ⁻¹' {h m}
  have hKc : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨z, hz, hzmin⟩ := hKc.exists_isLeast ⟨m, hm, rfl⟩
  have hzm : h z = h m := hz.2
  rcases eq_or_lt_of_le hz.1.1 with h1 | h1
  · rw [← hzm, ← h1]; exact min_le_left _ _
  rcases eq_or_lt_of_le hz.1.2 with h2 | h2
  · rw [← hzm, h2]; exact min_le_right _ _
  exfalso
  set y := min (z - u) (v - z)
  have hy0 : 0 < y := lt_min (by linarith) (by linarith)
  have hy1 : y ≤ z - u := min_le_left _ _
  have hy2 : y ≤ v - z := min_le_right _ _
  have m1 : z - y ∈ Icc u v := ⟨by linarith, by linarith⟩
  have m2 : z + y ∈ Icc u v := ⟨by linarith, by linarith⟩
  have h3 : h m < h (z - y) := by
    refine lt_of_le_of_ne (hmin m1) fun e ↦ ?_
    have := hzmin ⟨m1, e.symm⟩
    linarith
  have h4 : h m ≤ h (z + y) := hmin m2
  have h5 := hmid z y m1 m2
  have h6 : 0 < h m := hpos m hm
  rw [hzm, sq] at h5
  exact h5.not_gt (mul_lt_mul_of_pos_of_nonneg' h3 h4 h6 (h6.trans h3).le)

/-- The function `φ` divided by `(z - a) (z - b)` for two zeros `a`, `b`. -/
lemma eq_mul_dslope_dslope (φ : ℂ → ℂ) {a b : ℂ} (hab : a ≠ b) (ha : φ a = 0)
    (hb : φ b = 0) (z : ℂ) : φ z = (z - a) * (z - b) * dslope (dslope φ a) b z := by
  have h1 : ∀ w, (w - a) * dslope φ a w = φ w := fun w ↦ by
    simpa [ha] using sub_smul_dslope φ a w
  have h2 : dslope φ a b = 0 := by
    have := h1 b
    rw [hb] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab.symm)
  have h3 : (z - b) * dslope (dslope φ a) b z = dslope φ a z := by
    simpa [h2] using sub_smul_dslope (dslope φ a) b z
  rw [mul_assoc, h3, h1]

/-- The difference quotient of an entire function is entire. -/
lemma differentiable_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    Differentiable ℂ (dslope f a) :=
  differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn)

/-- The local symmetrization inequality for `φ` divided by three of its zeros, on an interval that
contains no other zero. -/
lemma norm_mul_norm_le_sq (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) {χ : ℂ → ℂ}
    (hχd : Differentiable ℂ χ) (hχt : AnalysisToolkit.IsExpTypeLE Real.pi χ) {a b c l r : ℝ}
    (hχ : ∀ z : ℂ, φ z = (z - a) * (z - b) * (z - c) * χ z)
    (hZ : ∀ s : ℝ, φ s = 0 → l < s → s < r → s = a ∨ s = b ∨ s = c) :
    (∀ x ∈ Ioo l r, χ x ≠ 0) ∧ ∀ x y : ℝ, x - y ∈ Ioo l r → x + y ∈ Ioo l r →
      ‖χ (x - y : ℝ)‖ * ‖χ (x + y : ℝ)‖ ≤ ‖χ x‖ ^ 2 := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hzero : ∀ z, χ z = 0 → φ z = 0 := fun z h ↦ by rw [hχ, h, mul_zero]
  have hreal : ∀ z, χ z = 0 → z.im = 0 := fun z h ↦
    hφ.im_eq_zero_of_apply_eq_zero hp0 (hzero z h)
  -- the three zeros are simple
  have hsimple : ∀ u v w : ℂ, (∀ z, φ z = (z - u) * ((z - v) * (z - w) * χ z)) → χ u ≠ 0 := by
    intro u v w h h0
    have hu : φ u = 0 := by rw [h, sub_self, zero_mul]
    refine hφ.deriv_ne_zero hp hu ?_
    have hd : HasDerivAt φ (1 * ((u - v) * (u - w) * χ u) +
        (u - u) * deriv (fun z ↦ (z - v) * (z - w) * χ z) u) u := by
      rw [funext h]
      refine ((hasDerivAt_id u).sub_const u).mul (DifferentiableAt.hasDerivAt ?_)
      exact ((differentiableAt_id.sub_const v).mul (differentiableAt_id.sub_const w)).mul (hχd u)
    rw [hd.deriv, h0]
    ring
  have ha : χ a ≠ 0 := hsimple a b c fun z ↦ by rw [hχ]; ring
  have hb : χ b ≠ 0 := hsimple b a c fun z ↦ by rw [hχ]; ring
  have hc : χ c ≠ 0 := hsimple c a b fun z ↦ by rw [hχ]; ring
  have hout : ∀ s : ℝ, χ s = 0 → s ∉ Ioo l r := by
    intro s h hs
    rcases hZ s (hzero _ h) hs.1 hs.2 with rfl | rfl | rfl
    exacts [ha h, hb h, hc h]
  have hne : ∀ x ∈ Ioo l r, χ x ≠ 0 := fun x hx h ↦ hout x h hx
  refine ⟨hne, fun x y h1 h2 ↦ ?_⟩
  have hx : x ∈ Ioo l r := ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hprod := (hasProd_symmetrization hχd hχt hreal (hne x hx) (y : ℂ)).norm
  have hle : ‖χ (x - y) * χ (x + y) / χ x ^ 2‖ ≤ 1 := by
    refine le_of_tendsto' hprod fun s ↦ Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      fun i _ ↦ ?_
    have hs : χ ((i : ℝ) : ℂ) = 0 := i.property
    have hsx : |y| < |x - i| := by
      have := hout _ hs
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at this
      rw [abs_lt]
      rcases this with h | h
      · have h3 : 0 ≤ x - i := by linarith [hx.1]
        rw [abs_of_nonneg h3]
        exact ⟨by linarith [h2.1], by linarith [h1.1]⟩
      · have h3 : x - i ≤ 0 := by linarith [hx.2]
        rw [abs_of_nonpos h3]
        exact ⟨by linarith [h1.2], by linarith [h2.2]⟩
    have h0 : 0 < (x - i) ^ 2 := by
      have := (abs_nonneg y).trans_lt hsx
      exact pow_two_pos_of_ne_zero (abs_pos.1 this)
    have h1' : y ^ 2 / (x - i) ^ 2 ≤ 1 := (div_le_one h0).2 (sq_le_sq.2 hsx.le)
    have h2' : 0 ≤ y ^ 2 / (x - i) ^ 2 := by positivity
    have e : (1 - (y : ℂ) ^ 2 / ((x : ℂ) - ((i : ℝ) : ℂ)) ^ 2)
        = ((1 - y ^ 2 / (x - i) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact pow_le_one₀ (by linarith) (by linarith)
  rw [norm_div, norm_mul, norm_pow,
    div_le_one (pow_pos (norm_pos_iff.2 (hne x hx)) 2)] at hle
  simpa only [Complex.ofReal_sub, Complex.ofReal_add] using hle

/-- The integral of `((x - a) (b - x))^(p-1)` over `(a, b)`. -/
private lemma integrableOn_and_setIntegral_le (hp : 1 / 2 ≤ p) {a b : ℝ} (hab : a < b) :
    IntegrableOn (fun x ↦ ((x - a) * (b - x)) ^ (p - 1)) (Ioo a b) ∧
      ∫ x in Ioo a b, ((x - a) * (b - x)) ^ (p - 1) ≤ (4 / p + 1) * (b - a) ^ (2 * p - 1) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hL : 0 < b - a := sub_pos.2 hab
  have hm : AEStronglyMeasurable (fun x ↦ ((x - a) * (b - x)) ^ (p - 1))
      (volume.restrict (Ioo a b)) := by
    exact (Measurable.pow_const (by fun_prop) _).aestronglyMeasurable
  have hnn : ∀ x ∈ Ioo a b, 0 ≤ ((x - a) * (b - x)) ^ (p - 1) := fun x hx ↦
    Real.rpow_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])) _
  suffices h : ∃ g : ℝ → ℝ, IntegrableOn g (Ioo a b) ∧
      (∀ x ∈ Ioo a b, ((x - a) * (b - x)) ^ (p - 1) ≤ g x) ∧
      ∫ x in Ioo a b, g x ≤ (4 / p + 1) * (b - a) ^ (2 * p - 1) by
    obtain ⟨g, hg, hle, hint⟩ := h
    have hf : IntegrableOn (fun x ↦ ((x - a) * (b - x)) ^ (p - 1)) (Ioo a b) :=
      hg.mono' hm ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun x hx ↦ by
        rw [Real.norm_of_nonneg (hnn x hx)]
        exact hle x hx))
    exact ⟨hf, (setIntegral_mono_on hf hg measurableSet_Ioo hle).trans hint⟩
  rcases le_or_gt p 1 with hp1 | hp1
  · set h := (b - a) / 2 with hh
    have h0 : 0 < h := half_pos hL
    have hI : ∀ c : ℝ, IntegrableOn (fun x ↦ (x - a) ^ (p - 1)) (Ioo a b) ∧
        IntegrableOn (fun x ↦ (b - x) ^ (p - 1)) (Ioo a b) := by
      intro _
      have h1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (p - 1)) volume 0 (b - a) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h2 := h1.comp_sub_right a
      have h3 := h1.comp_sub_left b
      rw [zero_add, sub_add_cancel] at h2
      rw [sub_zero, sub_sub_cancel] at h3
      exact ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 h2,
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 h3.symm⟩
    have hbase : ∫ x in (0 : ℝ)..(b - a), x ^ (p - 1) = (b - a) ^ p / p := by
      rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hp0.ne', sub_zero]
    have e1 : ∫ x in Ioo a b, (x - a) ^ (p - 1) = (b - a) ^ p / p := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (p - 1)), sub_self, hbase]
    have e2 : ∫ x in Ioo a b, (b - x) ^ (p - 1) = (b - a) ^ p / p := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (p - 1)), sub_self, hbase]
    refine ⟨fun x ↦ h ^ (p - 1) * ((x - a) ^ (p - 1) + (b - x) ^ (p - 1)),
      ((hI 0).1.add (hI 0).2).const_mul _, fun x hx ↦ ?_, ?_⟩
    · have hxa : 0 < x - a := by linarith [hx.1]
      have hxb : 0 < b - x := by linarith [hx.2]
      have hq : p - 1 ≤ 0 := by linarith
      simp only
      rw [Real.mul_rpow hxa.le hxb.le, mul_add]
      have n1 : 0 ≤ h ^ (p - 1) * (x - a) ^ (p - 1) := by positivity
      have n2 : 0 ≤ h ^ (p - 1) * (b - x) ^ (p - 1) := by positivity
      rcases le_total h (x - a) with hc | hc
      · have := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos h0 hc hq)
          (Real.rpow_nonneg hxb.le (p - 1))
        linarith
      · have hc' : h ≤ b - x := by linarith
        have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h0 hc' hq)
          (Real.rpow_nonneg hxa.le (p - 1))
        linarith [mul_comm ((x - a) ^ (p - 1)) (h ^ (p - 1))]
    · rw [integral_const_mul, integral_add (hI 0).1 (hI 0).2, e1, e2]
      have e : h ^ (p - 1) = (2 : ℝ) ^ (1 - p) * (b - a) ^ (p - 1) := by
        rw [hh, Real.div_rpow hL.le zero_le_two, div_eq_inv_mul, ← Real.rpow_neg zero_le_two,
          neg_sub]
      have e' : (b - a) ^ (2 * p - 1) = (b - a) ^ (p - 1) * (b - a) ^ p := by
        rw [← Real.rpow_add hL]
        congr 1
        ring
      have h2 : (2 : ℝ) ^ (1 - p) ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one 2]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have hX : 0 ≤ (b - a) ^ (2 * p - 1) := by positivity
      calc h ^ (p - 1) * ((b - a) ^ p / p + (b - a) ^ p / p)
          = (2 : ℝ) ^ (1 - p) * (2 / p) * (b - a) ^ (2 * p - 1) := by rw [e, e']; ring
        _ ≤ 2 * (2 / p) * (b - a) ^ (2 * p - 1) := by gcongr
        _ ≤ (4 / p + 1) * (b - a) ^ (2 * p - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ hX
          have : 2 * (2 / p) = 4 / p := by ring
          linarith
  · refine ⟨fun _ ↦ ((b - a) * (b - a)) ^ (p - 1), integrableOn_const (by simp),
      fun x hx ↦ ?_, ?_⟩
    · have hxa : 0 < x - a := by linarith [hx.1]
      have hxb : 0 < b - x := by linarith [hx.2]
      exact Real.rpow_le_rpow (mul_nonneg hxa.le hxb.le)
        (mul_le_mul (by linarith) (by linarith) hxb.le hL.le) (by linarith)
    · rw [setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul,
        Real.mul_rpow hL.le hL.le]
      have e : (b - a) * ((b - a) ^ (p - 1) * (b - a) ^ (p - 1)) = (b - a) ^ (2 * p - 1) := by
        rw [← Real.rpow_add hL]
        nth_rw 1 [← Real.rpow_one (b - a)]
        rw [← Real.rpow_add hL]
        congr 1
        ring
      rw [e]
      refine le_mul_of_one_le_left (by positivity) ?_
      have : 0 ≤ 4 / p := by positivity
      linarith

/-- By Lemma 3.3 (b) the integral of `Ψ` outside `[a, b]` is the integral over `[a, b]`, which is
bounded by the maximum of `|φ / ((x - a) (x - b))|`. -/
lemma exists_setIntegral_psiFun_le (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (ha : φ a = 0) (hb : φ b = 0) :
    IntegrableOn (psiFun p φ a b) (Icc a b)ᶜ ∧
      ∃ ξ ∈ Icc a b, ∫ x in (Icc a b)ᶜ, psiFun p φ a b x ≤
        (4 / p + 1) * (‖dslope (dslope φ a) b ξ‖ ^ p * b ^ 2 * (b - a) ^ (2 * p - 1)) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  set ψ : ℂ → ℂ := dslope (dslope φ a) b with hψ
  have hψd : Differentiable ℂ ψ := differentiable_dslope (differentiable_dslope hφ.1.1 _) _
  have hφψ : ∀ x : ℝ, ‖φ x‖ = |x - a| * |x - b| * ‖ψ x‖ := by
    intro x
    rw [eq_mul_dslope_dslope φ (a := a) (b := b) (by exact_mod_cast hab.ne) ha hb x, norm_mul,
      norm_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ← hψ]
  obtain ⟨hint, h0⟩ := hφ.integral_mul_sq_div_eq_zero hp0 ha hb hab.ne
  set g : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ p * (x ^ 2 / ((x - a) * (x - b))) with hg
  have habs : ∀ x, psiFun p φ a b x = |g x| := by
    intro x
    rw [hg, psiFun, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), abs_div,
      abs_mul, abs_of_nonneg (sq_nonneg x), mul_div_assoc]
  have hΨ : Integrable (psiFun p φ a b) := by
    rw [funext habs]
    exact hint.abs
  refine ⟨hΨ.integrableOn, ?_⟩
  have h1 : ∫ x in (Icc a b)ᶜ, psiFun p φ a b x = ∫ x in (Icc a b)ᶜ, g x := by
    refine setIntegral_congr_fun measurableSet_Icc.compl fun x hx ↦ ?_
    simp only [habs]
    refine abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (div_nonneg (sq_nonneg _) ?_))
    rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  have h2 : ∫ x in Icc a b, psiFun p φ a b x = -∫ x in Icc a b, g x := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    simp only [habs]
    refine abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg _) p)
      (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_))
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
  have h3 : ∫ x in (Icc a b)ᶜ, psiFun p φ a b x = ∫ x in Icc a b, psiFun p φ a b x := by
    have := integral_add_compl (μ := volume) (measurableSet_Icc (a := a) (b := b)) hint
    rw [h0] at this
    rw [h1, h2]
    linarith
  obtain ⟨ξ, hξ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le)
    (f := fun x : ℝ ↦ ‖ψ x‖) hψd.continuous_comp_ofReal.norm.continuousOn
  refine ⟨ξ, hξ, ?_⟩
  obtain ⟨hi, hle⟩ := integrableOn_and_setIntegral_le hp hab
  set M := ‖ψ ξ‖ ^ p * b ^ 2 with hM
  have hM0 : 0 ≤ M := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (sq_nonneg _)
  rw [h3, integral_Icc_eq_integral_Ioo]
  have hpt : ∀ x ∈ Ioo a b, psiFun p φ a b x ≤ M * ((x - a) * (b - x)) ^ (p - 1) := by
    intro x hx
    have hxa : 0 < x - a := by linarith [hx.1]
    have hxb : 0 < b - x := by linarith [hx.2]
    have hD : 0 < (x - a) * (b - x) := mul_pos hxa hxb
    have e : psiFun p φ a b x = ‖ψ x‖ ^ p * x ^ 2 * ((x - a) * (b - x)) ^ (p - 1) := by
      rw [psiFun, hφψ, abs_of_pos hxa, abs_sub_comm x b, abs_of_pos hxb,
        Real.mul_rpow hD.le (norm_nonneg _), Real.rpow_sub_one hD.ne']
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (sq_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) p)) (Real.rpow_nonneg hD.le _)
    · exact Real.rpow_le_rpow (norm_nonneg _) (hmax (Ioo_subset_Icc_self hx)) hp0.le
    · exact pow_le_pow_left₀ (by linarith [hx.1]) hx.2.le 2
  calc ∫ x in Ioo a b, psiFun p φ a b x
      ≤ ∫ x in Ioo a b, M * ((x - a) * (b - x)) ^ (p - 1) :=
        setIntegral_mono_on hΨ.integrableOn (hi.const_mul M) measurableSet_Ioo hpt
    _ = M * ∫ x in Ioo a b, ((x - a) * (b - x)) ^ (p - 1) := integral_const_mul _ _
    _ ≤ M * ((4 / p + 1) * (b - a) ^ (2 * p - 1)) := mul_le_mul_of_nonneg_left hle hM0
    _ = _ := by rw [hM]; ring

/-- The integral `∫ x² |φ|^p` over `[-R, R]`. -/
@[expose] noncomputable def sqInt (p : ℝ) (φ : ℂ → ℂ) (R : ℝ) : ℝ :=
  ∫ x in Icc (-R) R, x ^ 2 * ‖φ x‖ ^ p

/-- The function `x² |φ(x)|^p` is continuous. -/
lemma continuous_sq_mul (hp : 0 < p) (hφ : IsExtremal p φ) :
    Continuous fun x : ℝ ↦ x ^ 2 * ‖φ x‖ ^ p :=
  (continuous_pow 2).mul (hφ.1.1.continuous_comp_ofReal.norm.rpow_const
    fun _ ↦ Or.inr hp.le)

/-- The first lower bound for the integral of `Ψ` outside `[a, b]`: from `[1/6, 1/3]`. -/
lemma le_setIntegral_psiFun_one (hp : 0 < p) (hφ : IsExtremal p φ) {a b : ℝ}
    (ha : 1 / 3 < a) (hab : a < b) (hi : IntegrableOn (psiFun p φ a b) (Icc a b)ᶜ) :
    (1 / 2) ^ p / 216 / b ^ 2 ≤ ∫ x in (Icc a b)ᶜ, psiFun p φ a b x := by
  have hsub : Icc (1 / 6 : ℝ) (1 / 3) ⊆ (Icc a b)ᶜ := fun x hx h ↦ by
    linarith [hx.2, h.1]
  have hnn : ∀ x, 0 ≤ psiFun p φ a b x := fun x ↦
    div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (sq_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  refine le_trans ?_ (setIntegral_mono_set hi (.of_forall hnn) (.of_forall hsub))
  have hb : 0 < b := by linarith
  have hpt : ∀ x ∈ Icc (1 / 6 : ℝ) (1 / 3), (1 / 2) ^ p / 36 / b ^ 2 ≤ psiFun p φ a b x := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans (by norm_num) hx.1
    have h0 : ∀ y : ℝ, ‖φ y‖ ≤ ‖φ (0 : ℝ)‖ := fun y ↦ by
      rw [Complex.ofReal_zero, hφ.2.1, norm_one]
      exact hφ.norm_ofReal_le_one hp y
    have h := norm_mul_cos_le_norm hφ.1.1 hφ.1.2.1 (hφ.im_ofReal_eq_zero hp) h0 (x := x)
      (by rw [sub_zero, abs_of_nonneg hx0]; linarith [hx.2])
    rw [Complex.ofReal_zero, hφ.2.1, norm_one, one_mul, sub_zero] at h
    have hcos : 1 / 2 ≤ Real.cos (Real.pi * x) := by
      rw [← Real.cos_pi_div_three]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · linarith [Real.pi_pos]
      · have := mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le
        linarith
    have hφx : (1 / 2) ^ p ≤ ‖φ x‖ ^ p := Real.rpow_le_rpow (by norm_num) (hcos.trans h) hp.le
    have h1 : |x - a| = a - x := by
      rw [abs_sub_comm]; exact abs_of_pos (by linarith [hx.2])
    have h2 : |x - b| = b - x := by
      rw [abs_sub_comm]; exact abs_of_pos (by linarith [hx.2])
    have h3 : 0 < (a - x) * (b - x) := mul_pos (by linarith [hx.2]) (by linarith [hx.2])
    have h4 : (a - x) * (b - x) ≤ b ^ 2 := by
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) (by linarith [hx.2]) hb.le
    have h5 : 1 / 36 ≤ x ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hx.1 2
      linarith
    rw [psiFun, h1, h2]
    refine le_trans (le_of_eq (by ring)) (div_le_div₀
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (sq_nonneg _))
      (mul_le_mul hφx h5 (by norm_num) (Real.rpow_nonneg (norm_nonneg _) p)) h3 h4)
  have h := setIntegral_mono_on (integrableOn_const (μ := volume) (s := Icc (1 / 6 : ℝ) (1 / 3))
    (C := (1 / 2) ^ p / 36 / b ^ 2) (by simp)) (hi.mono_set hsub) measurableSet_Icc hpt
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at h
  exact le_of_eq_of_le (by ring) h

/-- The second lower bound for the integral of `Ψ` outside `[a, b]`: from `[-a/2, a/2]`. -/
lemma le_setIntegral_psiFun_two (hp : 0 < p) (hφ : IsExtremal p φ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hi : IntegrableOn (psiFun p φ a b) (Icc a b)ᶜ) :
    sqInt p φ (a / 2) / 4 / b ^ 2 ≤ ∫ x in (Icc a b)ᶜ, psiFun p φ a b x := by
  have hsub : Icc (-(a / 2)) (a / 2) ⊆ (Icc a b)ᶜ := fun x hx h ↦ by
    linarith [hx.2, h.1]
  have hnn : ∀ x, 0 ≤ psiFun p φ a b x := fun x ↦
    div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (sq_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  refine le_trans ?_ (setIntegral_mono_set hi (.of_forall hnn) (.of_forall hsub))
  have hpt : ∀ x ∈ Icc (-(a / 2)) (a / 2),
      x ^ 2 * ‖φ x‖ ^ p * (4 * b ^ 2)⁻¹ ≤ psiFun p φ a b x := by
    intro x hx
    have h1 : |x - a| = a - x := by
      rw [abs_sub_comm]; exact abs_of_pos (by linarith [hx.2])
    have h2 : |x - b| = b - x := by
      rw [abs_sub_comm]; exact abs_of_pos (by linarith [hx.2])
    have h3 : 0 < (a - x) * (b - x) := mul_pos (by linarith [hx.2]) (by linarith [hx.2])
    have h4 : (a - x) * (b - x) ≤ 4 * b ^ 2 := by
      have := mul_le_mul (show a - x ≤ 2 * b by linarith [hx.1])
        (show b - x ≤ 2 * b by linarith [hx.1]) (by linarith [hx.2]) (by linarith)
      linarith
    rw [psiFun, h1, h2, ← div_eq_mul_inv, mul_comm (x ^ 2)]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (sq_nonneg _)) h3 h4
  have h := setIntegral_mono_on (μ := volume) (s := Icc (-(a / 2)) (a / 2))
    (((continuous_sq_mul hp hφ).integrableOn_Icc).mul_const _) (hi.mono_set hsub)
    measurableSet_Icc hpt
  rw [integral_mul_const] at h
  exact le_of_eq_of_le (by rw [sqInt]; ring) h

/-- From `E / b^q ≤ M^p` to `E^{1/p} b^{-q/p} ≤ M`. -/
lemma rpow_mul_rpow_le (hp : 0 < p) {E b q M : ℝ} (hE : 0 ≤ E) (hb : 0 < b) (hM : 0 ≤ M)
    (h : E / b ^ q ≤ M ^ p) : E ^ p⁻¹ * b ^ (-(q / p)) ≤ M := by
  have h1 := Real.rpow_le_rpow (div_nonneg hE (Real.rpow_nonneg hb.le _)) h (inv_nonneg.2 hp.le)
  rw [Real.rpow_rpow_inv hM hp.ne', Real.div_rpow hE (Real.rpow_nonneg hb.le _),
    ← Real.rpow_mul hb.le, div_eq_mul_inv, ← Real.rpow_neg hb.le] at h1
  rwa [div_eq_mul_inv]

/-- The distance to the zeros of `z ↦ φ (-z)`. -/
lemma infDist_realZeros_comp_neg (φ : ℂ → ℂ) (x : ℝ) :
    infDist x (realZeros fun z ↦ φ (-z)) = infDist (-x) (realZeros φ) := by
  have e : realZeros (fun z ↦ φ (-z)) = Neg.neg '' realZeros φ := by
    rw [Set.image_neg_eq_neg]
    ext s
    simp [realZeros]
  have h := infDist_image (x := -x) (t := realZeros φ) (isometry_neg (G := ℝ))
  rwa [neg_neg, ← e] at h

/-- The sum of `(1 + |s|)^{-2}` over a separated set converges. -/
private lemma summable_of_separated {Z : Set ℝ} {δ : ℝ} (hδ : 0 < δ) (hZ : IsSeparated δ Z) :
    Summable fun s : Z ↦ ((1 + |(s : ℝ)|) ^ 2)⁻¹ := by
  have hinj : Function.Injective fun s : Z ↦ ⌊(s : ℝ) / δ⌋ := by
    intro s u h
    by_contra hne
    have h1 := hZ s.property u.property (Subtype.coe_ne_coe.2 hne)
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h2
    linarith
  have hsum : Summable fun k : ℤ ↦ (2 + 1 / δ) ^ 2 * ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
    refine Summable.mul_left _ ?_
    have h : Summable fun n : ℕ ↦ ((1 + (n : ℝ)) ^ 2)⁻¹ := by
      have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
      simpa only [Nat.cast_add_one, add_comm (1 : ℝ)] using this
    exact .of_nat_of_neg (by simpa using h) (by simpa using h)
  refine .of_nonneg_of_le (fun s ↦ by positivity) (fun s ↦ ?_) (hsum.comp_injective hinj)
  set k := ⌊(s : ℝ) / δ⌋ with hk
  have hk' : |(k : ℝ)| ≤ |(s : ℝ)| / δ + 1 := by
    have h1 := Int.floor_le ((s : ℝ) / δ)
    have h2 := Int.lt_floor_add_one ((s : ℝ) / δ)
    rw [← hk] at h1 h2
    have h3 : |(s : ℝ) / δ| = |(s : ℝ)| / δ := by rw [abs_div, abs_of_pos hδ]
    have h4 := le_abs_self ((s : ℝ) / δ)
    have h5 := neg_abs_le ((s : ℝ) / δ)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have h : 1 + |(k : ℝ)| ≤ (2 + 1 / δ) * (1 + |(s : ℝ)|) := by
    have e : (2 + 1 / δ) * (1 + |(s : ℝ)|)
        = 2 + 1 / δ + 2 * |(s : ℝ)| + |(s : ℝ)| / δ := by ring
    have : 0 ≤ 1 / δ := by positivity
    have := abs_nonneg (s : ℝ)
    linarith
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow] at h2
  simp only [Function.comp_apply, ← hk]
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h2

/-- The integral of `|x - s|^{p-1} (1 + |x|)^{-2}` over `(s - 1, s + 1)`. -/
private lemma lintegral_rpow_indicator_lt {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (s : ℝ) :
    ∫⁻ x : ℝ, (Ioo (s - 1) (s + 1)).indicator
        (fun x ↦ ENNReal.ofReal (|x - s| ^ (p - 1) * ((1 + |x|) ^ 2)⁻¹)) x ≤
      ENNReal.ofReal (8 / p * ((1 + |s|) ^ 2)⁻¹) := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ |x| ^ (p - 1)) volume (-1) 1 :=
    intervalIntegrable_abs_rpow (by linarith) _ _
  have hval : ∫ x in (-1 : ℝ)..1, |x| ^ (p - 1) = 2 / p := by
    have h0 : ∫ x in (0 : ℝ)..1, |x| ^ (p - 1) = 1 / p := by
      rw [intervalIntegral.integral_congr (g := fun x : ℝ ↦ x ^ (p - 1)),
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
        Real.zero_rpow hp.ne', sub_zero]
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      simp only [abs_of_nonneg hx.1]
    have h2 : ∫ x in (-1 : ℝ)..0, |x| ^ (p - 1) = 1 / p := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
        (fun x : ℝ ↦ |x| ^ (p - 1))
      simp only [abs_neg, neg_zero] at h
      rw [← h, h0]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (intervalIntegrable_abs_rpow (by linarith) _ _)
      (intervalIntegrable_abs_rpow (by linarith) _ _), h0, h2]
    ring
  have h3 : IntervalIntegrable (fun x : ℝ ↦ |x - s| ^ (p - 1)) volume (s - 1) (s + 1) := by
    have := h1.comp_sub_right s
    rwa [neg_add_eq_sub, add_comm 1 s] at this
  have h4 : IntegrableOn (fun x : ℝ ↦ |x - s| ^ (p - 1)) (Ioo (s - 1) (s + 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1 h3
  have h5 : ∫ x in Ioo (s - 1) (s + 1), |x - s| ^ (p - 1) = 2 / p := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ |x| ^ (p - 1)),
      sub_sub_cancel_left, add_sub_cancel_left, hval]
  rw [lintegral_indicator measurableSet_Ioo]
  set w := 4 * ((1 + |s|) ^ 2)⁻¹ with hw
  have hle : ∀ x ∈ Ioo (s - 1) (s + 1),
      |x - s| ^ (p - 1) * ((1 + |x|) ^ 2)⁻¹ ≤ |x - s| ^ (p - 1) * w := by
    intro x hx
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
    have h : 1 + |s| ≤ 2 * (1 + |x|) := by
      have h1 : |s - x| < 1 := abs_lt.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h2 := abs_sub_abs_le_abs_sub s x
      linarith [abs_nonneg x]
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    rw [hw, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul]
    exact h2.trans_eq (by ring)
  calc ∫⁻ x in Ioo (s - 1) (s + 1), ENNReal.ofReal (|x - s| ^ (p - 1) * ((1 + |x|) ^ 2)⁻¹)
      ≤ ∫⁻ x in Ioo (s - 1) (s + 1), ENNReal.ofReal (|x - s| ^ (p - 1) * w) :=
        setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ENNReal.ofReal_le_ofReal (hle x hx)
    _ = ENNReal.ofReal (∫ x in Ioo (s - 1) (s + 1), |x - s| ^ (p - 1) * w) :=
        (ofReal_integral_eq_lintegral_ofReal (h4.mul_const w) (.of_forall fun x ↦
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by positivity))).symm
    _ = ENNReal.ofReal (8 / p * ((1 + |s|) ^ 2)⁻¹) := by
        rw [integral_mul_const, h5, hw]
        ring_nf

/-- `dist(x, Z)^{p-1}` is integrable with the weight `(1 + |x|)^{-2}`. -/
lemma integrable_infDist_rpow {Z : Set ℝ} {p δ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hδ : 0 < δ) (hZ : IsSeparated δ Z) (hne : Z.Nonempty) (hZc : IsClosed Z) :
    Integrable fun x : ℝ ↦ infDist x Z ^ (p - 1) * ((1 + |x|) ^ 2)⁻¹ := by
  have hsum := summable_of_separated hδ hZ
  have hZn : Countable Z := by
    have h := hsum.countable_support
    have e : Function.support (fun s : Z ↦ ((1 + |(s : ℝ)|) ^ 2)⁻¹) = univ := by
      refine eq_univ_of_forall fun s ↦ ?_
      have : (0 : ℝ) < ((1 + |(s : ℝ)|) ^ 2)⁻¹ := by positivity
      exact this.ne'
    rw [e] at h
    exact countable_univ_iff.1 h
  have hm : Measurable fun x : ℝ ↦ infDist x Z ^ (p - 1) * ((1 + |x|) ^ 2)⁻¹ :=
    ((continuous_infDist_pt Z).measurable.pow_const _).mul (by fun_prop)
  have hnn : ∀ x : ℝ, 0 ≤ infDist x Z ^ (p - 1) * ((1 + |x|) ^ 2)⁻¹ := fun x ↦
    mul_nonneg (Real.rpow_nonneg infDist_nonneg _) (by positivity)
  have hbase : Integrable fun x : ℝ ↦ ((1 + |x|) ^ 2)⁻¹ := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    refine h.congr (.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  set F : Z → ℝ → ℝ≥0∞ := fun s ↦ (Ioo ((s : ℝ) - 1) (s + 1)).indicator
    fun x ↦ ENNReal.ofReal (|x - s| ^ (p - 1) * ((1 + |x|) ^ 2)⁻¹) with hF
  have hFm : ∀ s : Z, Measurable (F s) := fun s ↦
    (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Ioo
  have hpt : ∀ x : ℝ, ENNReal.ofReal (infDist x Z ^ (p - 1) * ((1 + |x|) ^ 2)⁻¹) ≤
      ENNReal.ofReal (((1 + |x|) ^ 2)⁻¹) + ∑' s : Z, F s x := by
    intro x
    obtain ⟨s, hs, hsx⟩ := hZc.exists_infDist_eq_dist hne x
    rw [hsx, Real.dist_eq]
    rcases lt_or_ge |x - s| 1 with h | h
    · refine le_add_left (le_trans (le_of_eq ?_) (le_tsum (F · x) ⟨s, hs⟩))
      have hmem : x ∈ Ioo (s - 1) (s + 1) := by
        rw [abs_lt] at h
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      simp only [hF, indicator_of_mem hmem]
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith))
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hnn)).2 ?_⟩
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_add_left (Measurable.ennreal_ofReal (by fun_prop)),
    lintegral_tsum fun s ↦ (hFm s).aemeasurable]
  refine ENNReal.add_lt_top.2 ⟨hbase.lintegral_lt_top, ?_⟩
  refine (tsum_le_tsum fun s : Z ↦ lintegral_rpow_indicator_lt hp hp1 s).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ by positivity) (hsum.mul_left _)]
  exact ENNReal.ofReal_lt_top

/-- `| |1 + u|^p - 1 | ≤ |u|` for `0 < p ≤ 1`, in homogeneous form. -/
lemma abs_norm_add_rpow_sub_le (hp : 0 < p) (hp1 : p ≤ 1) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    |‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ‖b‖ * ‖a‖ ^ (p - 1) := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  set x := ‖a + b‖ / ‖a‖ with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : |x ^ p - 1| ≤ |x - 1| := by
    rcases le_total 1 x with h | h
    · have h2 := Real.rpow_le_rpow_of_exponent_le h hp1
      rw [Real.rpow_one] at h2
      have h3 := Real.one_le_rpow h hp.le
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have h2 := Real.self_le_rpow_of_le_one hx0 h hp1
      have h3 := Real.rpow_le_one hx0 h hp.le
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  have h2 : |‖a + b‖ - ‖a‖| ≤ ‖b‖ := by
    have := abs_norm_sub_norm_le (a + b) a
    rwa [add_sub_cancel_left] at this
  have e1 : ‖a + b‖ ^ p - ‖a‖ ^ p = ‖a‖ ^ p * (x ^ p - 1) := by
    rw [hx, Real.div_rpow (norm_nonneg _) ha0.le]
    have := (Real.rpow_pos_of_pos ha0 p).ne'
    field_simp
  have e2 : x - 1 = (‖a + b‖ - ‖a‖) / ‖a‖ := by
    rw [hx]
    field_simp
  rw [e1, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ha0 p)]
  refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha0.le _)).trans ?_
  rw [e2, abs_div, abs_of_pos ha0, Real.rpow_sub_one ha0.ne']
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 ha0.le)
    (Real.rpow_nonneg ha0.le _)).trans_eq ?_
  ring

/-- The derivative of `ε ↦ |a + ε b|^p` at `0`. -/
lemma hasDerivAt_norm_add_rpow {a : ℂ} (ha : a ≠ 0) (b : ℂ) (p : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ ‖a + ε * b‖ ^ p) (p * ‖a‖ ^ (p - 2) * (conj a * b).re) 0 := by
  have : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 : HasDerivAt (fun ε : ℝ ↦ a + ε * b) b 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const b).const_add a
  have h2 := (h1.norm_sq).rpow_const (p := p / 2) (Or.inl (by simp [ha]))
  have e : (fun ε : ℝ ↦ (‖a + ε * b‖ ^ 2) ^ (p / 2)) = fun ε : ℝ ↦ ‖a + ε * b‖ ^ p := by
    funext ε
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  rw [e] at h2
  refine h2.congr_deriv ?_
  have e2 : (‖a‖ ^ 2) ^ (p / 2 - 1) = ‖a‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  simp only [Complex.ofReal_zero, zero_mul, add_zero, e2, Complex.inner, mul_comm b]
  ring

end Duality

end PointEval
