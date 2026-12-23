/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.PowerFormula
public import PointEvaluation.Gaps
public import PointEvaluation.Combinatorics

/-!
# The upper bound of `C_p` for `2 ≤ p ≤ 4` (Section 6, Theorem 1.1)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-- The number of the points `t 0 < t 1 < …` in `(0, x]`. -/
noncomputable def level (t : ℕ → ℝ) (x : ℝ) : ℕ := {n | t n ≤ x}.ncard

/-- The function `K` of (6.1) for the sequence `t`; `K_+ = max(K, 0)`. -/
noncomputable def kernelK (p : ℝ) (t : ℕ → ℝ) (x : ℝ) : ℝ :=
  Real.sin (p / 2 * Real.pi * (x - level t x)) / (Real.pi * x)

/-! ### The level and the kernel -/

/-- A sequence which tends to infinity has finitely many terms below any bound. -/
private lemma finite_setOf_le (ht : Tendsto t atTop atTop) (x : ℝ) : {n | t n ≤ x}.Finite := by
  rw [← Nat.cofinite_eq_atTop] at ht
  simpa using ht.eventually_gt_atTop x

/-- The level is a measurable function. -/
private lemma measurable_level (ht : Tendsto t atTop atTop) : Measurable (level t) :=
  Monotone.measurable fun _ b hab ↦
    ncard_le_ncard (fun _ hn ↦ le_trans hn hab) (finite_setOf_le ht b)

/-- The level on the interval between two consecutive points of the sequence. -/
private lemma level_eq (ht : StrictMono t) {x : ℝ} {n : ℕ} (h1 : ∀ m < n, t m ≤ x)
    (h2 : x < t n) : level t x = n := by
  have e : {m | t m ≤ x} = Iio n := by
    ext m
    refine ⟨fun hm ↦ ?_, h1 m⟩
    exact ht.lt_iff_lt.1 (lt_of_le_of_lt hm h2)
  rw [level, e, ncard_Iio_nat]

/-- The kernel `K` is measurable. -/
private lemma measurable_kernelK (ht : Tendsto t atTop atTop) : Measurable (kernelK p t) := by
  have : Measurable fun x ↦ (level t x : ℝ) :=
    measurable_from_nat.comp (measurable_level ht)
  unfold kernelK
  fun_prop

/-- `K` is square integrable on `(0, ∞)`. -/
private lemma integrableOn_sq_kernelK (ht : StrictMono t) (ht0 : 0 < t 0)
    (htop : Tendsto t atTop atTop) : IntegrableOn (fun x ↦ kernelK p t x ^ 2) (Ioi 0) := by
  set C := max ((p / 2) ^ 2 * (1 + t 0 ^ 2)) (1 + 1 / t 0 ^ 2)
  have hi : Integrable fun y : ℝ ↦ C / (1 + y ^ 2) := by
    simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C
  refine Integrable.mono' hi.integrableOn
    ((measurable_kernelK htop).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (sq_nonneg _), le_div_iff₀ (by positivity)]
  have hπ := Real.pi_gt_three
  rcases lt_or_ge x (t 0) with h | h
  · have hl : level t x = 0 := level_eq ht (by simp) h
    have hs : kernelK p t x ^ 2 ≤ (p / 2) ^ 2 := by
      have e : (p / 2) ^ 2 = (p / 2 * Real.pi * x) ^ 2 / (Real.pi * x) ^ 2 := by
        field_simp
      rw [kernelK, hl, Nat.cast_zero, sub_zero, div_pow, e]
      gcongr ?_ / _
      exact sq_le_sq.2 Real.abs_sin_le_abs
    refine le_trans (mul_le_mul hs (show 1 + x ^ 2 ≤ 1 + t 0 ^ 2 by gcongr) (by positivity)
      (sq_nonneg _)) (le_max_left _ _)
  · have hs : kernelK p t x ^ 2 ≤ 1 / x ^ 2 := by
      rw [kernelK, div_pow]
      refine div_le_div₀ zero_le_one (Real.sin_sq_le_one _) (by positivity) ?_
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
    refine le_trans (mul_le_mul_of_nonneg_right hs (by positivity)) (le_trans ?_ (le_max_right _ _))
    have : 1 / x ^ 2 ≤ 1 / t 0 ^ 2 := by gcongr
    have e : 1 / x ^ 2 * (1 + x ^ 2) = 1 / x ^ 2 + 1 := by field_simp
    linarith

/-- `K_+` is square integrable on `(0, ∞)`. -/
private lemma integrableOn_sq_max_kernelK (ht : StrictMono t) (ht0 : 0 < t 0)
    (htop : Tendsto t atTop atTop) :
    IntegrableOn (fun x ↦ max (kernelK p t x) 0 ^ 2) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_sq_kernelK (p := p) ht ht0 htop)
    (((measurable_kernelK htop).max measurable_const).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_total (kernelK p t x) 0 with h | h
  · simpa [max_eq_right h] using sq_nonneg _
  · rw [max_eq_left h]

/-! ### Corollary 6.1 -/

/-- The zeros of the extremal function between `0` and `x` are counted by the level of `|x|`. -/
private lemma zerosBetween_eq_level (hp : 1 ≤ p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t)
    {x : ℝ} (hx : φ x ≠ 0) : zerosBetween φ x = level t |x| := by
  obtain ⟨hmono, ht0, htop, hz⟩ := ht
  have hd : Differentiable ℂ φ := (AnalysisToolkit.mem_paleyWienerLp_iff.1 hφ.1).1
  have hpos : ∀ n, 0 < t n := fun n ↦ ht0.trans_le (hmono.monotone (Nat.zero_le n))
  have hzero : ∀ s : ℝ, φ s = 0 ↔ ∃ n, s = t n ∨ s = -t n := fun s ↦ by
    rw [hz]
    refine exists_congr fun n ↦ or_congr Complex.ofReal_inj ?_
    rw [← Complex.ofReal_neg, Complex.ofReal_inj]
  have horder : ∀ s : ℝ, φ s = 0 → analyticOrderNatAt φ s = 1 := fun s hs ↦ by
    have h1 := (hd.analyticAt (s : ℂ)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hs
      (hφ.deriv_ne_zero (by linarith) hs)
    simp [analyticOrderNatAt, h1]
  have key : ∀ e : ℕ → ℝ, Function.Injective e →
      {s : ℝ | s ∈ uIoc 0 x ∧ φ s = 0} = e '' {n | t n ≤ |x|} →
      zerosBetween φ x = level t |x| := by
    intro e he hset
    have hfin : {s : ℝ | s ∈ uIoc 0 x ∧ φ s = 0}.Finite :=
      hset ▸ (finite_setOf_le htop |x|).image e
    have h1 : zerosBetween φ x = {s : ℝ | s ∈ uIoc 0 x ∧ φ s = 0}.ncard := by
      unfold zerosBetween zeroCount
      rw [finsum_mem_congr rfl fun s
          (hs : s ∈ uIoc 0 x ∧ φ s = 0) ↦ horder s hs.2, finsum_mem_eq_finite_toFinset_sum _ hfin,
        ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_ones]
    rw [h1, hset, ncard_image_of_injective _ he]
    rfl
  rcases le_or_gt 0 x with h0 | h0
  · refine key t hmono.injective ?_
    rw [uIoc_of_le h0, abs_of_nonneg h0]
    ext s
    constructor
    · rintro ⟨⟨hs0, hsx⟩, hs⟩
      obtain ⟨n, rfl | rfl⟩ := (hzero s).1 hs
      · exact ⟨n, hsx, rfl⟩
      · linarith [hpos n]
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨hpos n, hn⟩, (hzero _).2 ⟨n, Or.inl rfl⟩⟩
  · refine key (fun n ↦ -t n) (neg_injective.comp hmono.injective) ?_
    rw [uIoc_of_ge h0.le, abs_of_neg h0]
    ext s
    constructor
    · rintro ⟨⟨hsx, hs0⟩, hs⟩
      obtain ⟨n, rfl | rfl⟩ := (hzero s).1 hs
      · linarith [hpos n]
      · exact ⟨n, show t n ≤ -x by linarith, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      change t n ≤ -x at hn
      have hne : t n ≠ -x := fun h ↦
        hx ((hzero x).2 ⟨n, Or.inr (by linarith)⟩)
      have := lt_of_le_of_ne hn hne
      exact ⟨⟨by linarith, by linarith [hpos n]⟩, (hzero _).2 ⟨n, Or.inr rfl⟩⟩

/-- **Corollary 6.1.** `C_p ≤ 2 ∫_0^∞ K_+²` for `1 ≤ p < ∞`. -/
theorem IsExtremal.pointConst_le_integral_kernelK (hp : 1 ≤ p) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) :
    pointConst p ≤ 2 * ∫ x in Ioi (0 : ℝ), max (kernelK p t x) 0 ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hmem := hφ.1
  have h1 : φ 0 = 1 := hφ.2.1
  have hreal : ∀ z, φ z = 0 → z.im = 0 := fun z hz ↦ hφ.im_eq_zero_of_apply_eq_zero hp0 hz
  have heven : ∀ x : ℝ, ‖φ (|x| : ℝ)‖ = ‖φ x‖ := fun x ↦ by
    rcases abs_choice x with h | h
    · rw [h]
    · rw [h, Complex.ofReal_neg, hφ.even hp]
  set u : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ (p / 2) with hu
  have hrep := norm_rpow_eq_integral_zerosBetween (q := p / 2) hp0 (by linarith) hmem
    (by rw [h1]; exact one_ne_zero) hreal
  have hint : ∀ x : ℝ, ‖φ x‖ ^ (p / 2)
        * (Real.sin (Real.pi * (p / 2) * (|x| - zerosBetween φ x)) / (Real.pi * |x|))
      = (fun y ↦ u y * kernelK p t y) |x| := by
    intro x
    change _ = ‖φ (|x| : ℝ)‖ ^ (p / 2) * kernelK p t |x|
    rw [heven]
    by_cases h : φ x = 0
    · rw [h, norm_zero, Real.zero_rpow (by positivity), zero_mul, zero_mul]
    · rw [zerosBetween_eq_level hp hφ ht h, kernelK]
      ring_nf
  rw [integral_congr_ae (ae_of_all _ hint), integral_comp_abs (f := fun y ↦ u y * kernelK p t y),
    h1, norm_one, Real.one_rpow] at hrep
  obtain ⟨hmono, ht0, htop, -⟩ := ht
  set v : ℝ → ℝ := fun x ↦ max (kernelK p t x) 0
  have hNi : Integrable fun x : ℝ ↦ ‖φ x‖ ^ p := integrable_norm_rpow_of_mem_PW hp0 hmem
  have hsq : ∀ x, u x ^ (2 : ℝ) = ‖φ x‖ ^ p := fun x ↦ by
    rw [hu, ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ p two_ne_zero]
  have humeas : Measurable u := by
    have hc : Continuous φ := (AnalysisToolkit.mem_paleyWienerLp_iff.1 hmem).1.continuous
    exact (hc.comp Complex.continuous_ofReal).norm.measurable.pow_const _
  have hvmeas : Measurable v := (measurable_kernelK htop).max measurable_const
  have hmemLp : ∀ f : ℝ → ℝ, Measurable f → IntegrableOn (fun x ↦ f x ^ 2) (Ioi 0) →
      MemLp f (ENNReal.ofReal 2) (volume.restrict (Ioi 0)) := fun f hf hi ↦ by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hi
  have huL : MemLp u (ENNReal.ofReal 2) (volume.restrict (Ioi 0)) := by
    refine hmemLp u humeas (hNi.integrableOn.congr (ae_of_all _ fun x ↦ ?_))
    simp only [← hsq, Real.rpow_two]
  have hvL : MemLp v (ENNReal.ofReal 2) (volume.restrict (Ioi 0)) :=
    hmemLp v hvmeas (integrableOn_sq_max_kernelK hmono ht0 htop)
  have hKL : MemLp (kernelK p t) (ENNReal.ofReal 2) (volume.restrict (Ioi 0)) :=
    hmemLp _ (measurable_kernelK htop) (integrableOn_sq_kernelK hmono ht0 htop)
  have htwo : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  rw [htwo] at huL hvL hKL
  have hle : ∫ x in Ioi (0 : ℝ), u x * kernelK p t x ≤ ∫ x in Ioi (0 : ℝ), u x * v x :=
    integral_mono (huL.integrable_mul hKL) (huL.integrable_mul hvL) fun x ↦
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioi (0 : ℝ)))
    (p := 2) (q := 2) (f := u) (g := v) Real.HolderConjugate.two_two
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (ae_of_all _ fun x ↦ le_max_right _ _) (by rwa [htwo]) (by rwa [htwo])
  simp only [hsq, Real.rpow_two] at hholder
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hholder
  set A := ∫ x in Ioi (0 : ℝ), ‖φ x‖ ^ p with hA
  set B := ∫ x in Ioi (0 : ℝ), v x ^ 2
  have hA0 : 0 ≤ A := integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hB0 : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg _
  have hN : normPow p φ = 2 * A := by
    rw [normPow, hA, ← integral_comp_abs (f := fun y : ℝ ↦ ‖φ y‖ ^ p)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [heven])
  have hNpos : 0 < normPow p φ := normPow_pos hp0 hmem (by rw [h1]; exact one_ne_zero)
  have hhalf : 1 / 2 ≤ √A * √B := by linarith
  have h4 : 1 / 4 ≤ A * B := by
    have h := mul_self_le_mul_self (by norm_num) hhalf
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hA0, Real.mul_self_sqrt hB0] at h
    linarith
  rw [hφ.pointConst_eq hp0, inv_le_iff_one_le_mul₀ hNpos, hN]
  change 1 ≤ 2 * B * (2 * A)
  linarith

/-- **Example 6.2.** For `p = 2`, `K = (-1)^n sinc πx` on `(t_n, t_{n+1})`. -/
theorem kernelK_two {x : ℝ} (hx : x ≠ 0) (t : ℕ → ℝ) :
    kernelK 2 t x = (-1) ^ level t x * Real.sinc (Real.pi * x) := by
  have e : 2 / 2 * Real.pi * (x - level t x) = Real.pi * x - level t x * Real.pi := by ring
  rw [kernelK, e, Real.sin_sub_nat_mul_pi, Real.sinc_of_ne_zero (by positivity), mul_div_assoc]

/-- **Example 6.2.** For `p = 2` and `t_n = n`, `K = K_+ = |sinc πx|` on `(0, ∞)`. -/
theorem kernelK_two_natCast {x : ℝ} (hx : 0 < x) :
    kernelK 2 (fun n ↦ (n : ℝ) + 1) x = |Real.sinc (Real.pi * x)| := by
  have hl : level (fun n ↦ (n : ℝ) + 1) x = ⌊x⌋₊ := by
    refine level_eq (fun a b h ↦ by simpa using h) (fun m hm ↦ ?_) (Nat.lt_floor_add_one x)
    exact_mod_cast (Nat.le_floor_iff hx.le).1 (Nat.succ_le_of_lt hm)
  have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx.le
  have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hs : 0 ≤ Real.sin (Real.pi * (x - ⌊x⌋₊)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith))
      (mul_le_of_le_one_right Real.pi_pos.le (by linarith))
  have e : Real.sin (Real.pi * (x - ⌊x⌋₊)) = |Real.sin (Real.pi * x)| := by
    rw [← abs_of_nonneg hs,
      show Real.pi * (x - ⌊x⌋₊) = Real.pi * x - ⌊x⌋₊ * Real.pi by ring,
      Real.sin_sub_nat_mul_pi, abs_mul, abs_neg_one_pow, one_mul]
  rw [kernelK, hl, div_self two_ne_zero, one_mul, e,
    Real.sinc_of_ne_zero (by positivity), abs_div, abs_of_pos (mul_pos Real.pi_pos hx)]

/-- **Example 6.3.** For `p = 4`, `K = 2 sinc 2πx` for every sequence `t`. -/
theorem kernelK_four {x : ℝ} (hx : x ≠ 0) (t : ℕ → ℝ) :
    kernelK 4 t x = 2 * Real.sinc (2 * Real.pi * x) := by
  have e : 4 / 2 * Real.pi * (x - level t x) = 2 * Real.pi * x - level t x * (2 * Real.pi) := by
    ring
  rw [kernelK, e, Real.sin_sub_nat_mul_two_pi, Real.sinc_of_ne_zero (by positivity)]
  field_simp

/-- The combinatorial part of Section 6 (Lemma 6.4 and the choice of the sets `I_k`): for every
sequence with `t_1 ≥ 2/π` and gaps at least `2/3`. -/
theorem integral_kernelK_le (hp : p ∈ Ioc (2 : ℝ) 4)
    (h0 : 2 / Real.pi ≤ t 0) (h1 : ∀ n, 2 / 3 ≤ t (n + 1) - t n) :
    ∫ x in Ioi (0 : ℝ), max (kernelK p t x) 0 ^ 2 ≤
      (∫ x in Ioc (0 : ℝ) (2 / p), Real.sin (p / 2 * Real.pi * x) ^ 2 / (Real.pi * x) ^ 2) +
        ∫ x in Ioi (1 : ℝ), Real.sin (p / 2 * Real.pi * (x - 1)) ^ 2 / (Real.pi * x) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by linarith [hp.1]
  have hmono : StrictMono t := strictMono_nat_of_lt_succ fun n ↦ by linarith [h1 n]
  have ht0 : 0 < t 0 := lt_of_lt_of_le (by positivity) h0
  have htop : Tendsto t atTop atTop := by
    have h : ∀ n : ℕ, (n : ℝ) * (2 / 3) ≤ t n := by
      intro n
      induction n with
      | zero => simpa using ht0.le
      | succ n ih => push_cast; linarith [h1 n]
    exact tendsto_atTop_mono h
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num))
  have hsin : ∀ y : ℝ, p / 2 * Real.pi * y = Real.pi * y / (2 / p) := fun y ↦ by field_simp
  let D : Comb.Data :=
    { h := 2 / p
      τ := fun n ↦ Nat.casesOn n 0 t
      g := fun x ↦ max (kernelK p t x) 0 ^ 2
      half_le := by
        rw [div_le_div_iff₀ two_pos hp0]; linarith [hp.2]
      lt_one := by
        rw [div_lt_one hp0]; exact hp.1
      τ_zero := rfl
      le_τ_one := h0
      gap := fun n hn ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        exact h1 m
      g_nonneg := fun _ ↦ sq_nonneg _
      g_integrable := integrableOn_sq_max_kernelK hmono ht0 htop
      g_eq := fun n y _ hn1 hn2 ↦ by
        have hl : level t y = n := by
          refine level_eq hmono (fun m hm ↦ ?_) hn2
          cases n with
          | zero => simp at hm
          | succ k => exact (hmono.monotone (Nat.le_of_lt_succ hm)).trans hn1.le
        rw [kernelK, hl, hsin] }
  have H := D.integral_le
  have eF : ∀ ξ y : ℝ, D.F ξ y
      = Real.sin (p / 2 * Real.pi * (y - ξ)) ^ 2 / (Real.pi * y) ^ 2 := fun ξ y ↦ by
    rw [hsin]; rfl
  have eJ : D.J 0 = ∫ x in Ioc (0 : ℝ) (2 / p),
      Real.sin (p / 2 * Real.pi * x) ^ 2 / (Real.pi * x) ^ 2 := by
    unfold Comb.Data.J Comb.Data.P
    rw [zero_add, intervalIntegral.integral_of_le D.h_pos.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by rw [eF, sub_zero]
  have eV : D.V 1 = ∫ x in Ioi (1 : ℝ),
      Real.sin (p / 2 * Real.pi * (x - 1)) ^ 2 / (Real.pi * x) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ eF 1 y
  rwa [eJ, eV] at H

/-! ### Theorem 1.1 -/

/-- `∫_0^∞ sinc² (π u) du = 1 / 2`, from the extremal function for `p = 2`. -/
private lemma integrable_sq_sinc_and_integral :
    IntegrableOn (fun u ↦ Real.sinc (Real.pi * u) ^ 2) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), Real.sinc (Real.pi * u) ^ 2 = 1 / 2 := by
  obtain ⟨φ, hφ⟩ := exists_isExtremal (p := 2) two_pos
  have hr := (isExtremal_two_iff.1 hφ).2
  have e : ∀ x : ℝ, ‖φ x‖ ^ (2 : ℝ) = Real.sinc (Real.pi * x) ^ 2 := fun x ↦ by
    rw [hr, Complex.norm_real, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hi : Integrable fun x : ℝ ↦ Real.sinc (Real.pi * x) ^ 2 := by
    simpa only [e] using integrable_norm_rpow_of_mem_PW two_pos hφ.1
  have h1 : normPow 2 φ = 1 := by
    have h := hφ.pointConst_eq two_pos
    rw [pointConst_two] at h
    exact inv_eq_one.1 h.symm
  have h2 := integral_comp_abs (f := fun u ↦ Real.sinc (Real.pi * u) ^ 2)
  have h3 : ∫ x : ℝ, Real.sinc (Real.pi * |x|) ^ 2 = 1 := by
    rw [← h1, normPow]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rcases abs_choice x with h | h <;> simp only [e, h, mul_neg, Real.sinc_neg]
  rw [h3] at h2
  exact ⟨hi.integrableOn, by linarith⟩

/-- `sinc² (π u)` times a bounded measurable function is integrable on `(1, ∞)`. -/
private lemma integrableOn_sq_sinc_mul {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ u, 1 < u → |f u| ≤ 1) :
    IntegrableOn (fun u ↦ Real.sinc (Real.pi * u) ^ 2 * f u) (Ioi 1) := by
  have hi := integrable_sq_sinc_and_integral.1.mono_set (Ioi_subset_Ioi zero_le_one)
  have hc : Continuous fun u ↦ Real.sinc (Real.pi * u) ^ 2 :=
    (Real.continuous_sinc.comp (continuous_const_mul _)).pow 2
  refine Integrable.mono' hi (hc.measurable.mul hf).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (sq_nonneg _) (hb u hu)

/-- The integrability of the integrand of Theorem 1.1. -/
private lemma integrableOn_sq_sinc_mul_weight (hp : 2 ≤ p) :
    IntegrableOn (fun u ↦ Real.sinc (Real.pi * u) ^ 2 * ((4 * u + p - 2) / (2 * u + p - 2) ^ 2))
      (Ioi 1) := by
  refine integrableOn_sq_sinc_mul (by fun_prop) fun u hu ↦ ?_
  have hD : 0 < 2 * u + p - 2 := by linarith
  rw [abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg _)), div_le_one (by positivity)]
  nlinarith

/-- The two integrals of `integral_kernelK_le`, rewritten as in Theorem 1.1. -/
private lemma two_mul_integrals_eq (hp : 2 < p) :
    2 * ((∫ x in Ioc (0 : ℝ) (2 / p), Real.sin (p / 2 * Real.pi * x) ^ 2 / (Real.pi * x) ^ 2) +
        ∫ x in Ioi (1 : ℝ), Real.sin (p / 2 * Real.pi * (x - 1)) ^ 2 / (Real.pi * x) ^ 2) =
      p / 2 * (1 - 2 * (p - 2) * ∫ x in Ioi (1 : ℝ),
        Real.sinc (Real.pi * x) ^ 2 * ((4 * x + p - 2) / (2 * x + p - 2) ^ 2)) := by
  set h := 2 / p with hh
  have h0 : 0 < h := by positivity
  set I1 := ∫ u in Ioi (1 : ℝ), Real.sinc (Real.pi * u) ^ 2 with hI1
  obtain ⟨hsi, hsint⟩ := integrable_sq_sinc_and_integral
  -- the first integral
  have hJ : ∫ x in Ioc (0 : ℝ) h, Real.sin (p / 2 * Real.pi * x) ^ 2 / (Real.pi * x) ^ 2
      = p / 2 * (1 / 2 - I1) := by
    set f := fun x ↦ Real.sin (p / 2 * Real.pi * x) ^ 2 / (Real.pi * x) ^ 2 with hf
    have hfu : ∀ u, 0 < u → f (h * u) = (p / 2) ^ 2 * Real.sinc (Real.pi * u) ^ 2 := by
      intro u hu
      have e : p / 2 * Real.pi * (h * u) = Real.pi * u := by rw [hh]; field_simp
      simp only [hf, e]
      rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hu.ne'), hh]
      field_simp
    have hsplit : ∫ u in (0 : ℝ)..1, Real.sinc (Real.pi * u) ^ 2 = 1 / 2 - I1 := by
      have := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := 1) hsi
        (hsi.mono_set (Ioi_subset_Ioi zero_le_one))
      rw [hsint, ← hI1] at this
      linarith
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (f := f) h
    rw [mul_zero, mul_one] at this
    rw [← intervalIntegral.integral_of_le h0.le, ← this]
    have hcongr : ∫ u in (0 : ℝ)..1, f (h * u)
        = ∫ u in (0 : ℝ)..1, (p / 2) ^ 2 * Real.sinc (Real.pi * u) ^ 2 :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ by
        rw [uIoc_of_le zero_le_one] at hu
        exact hfu u hu.1)
    rw [hcongr, intervalIntegral.integral_const_mul, hsplit, hh]
    field_simp
  -- the second integral
  set I3 := ∫ u in Ioi (1 : ℝ), Real.sinc (Real.pi * u) ^ 2 * (u ^ 2 / (2 * u + p - 2) ^ 2)
    with hI3
  have hV : ∫ x in Ioi (1 : ℝ), Real.sin (p / 2 * Real.pi * (x - 1)) ^ 2 / (Real.pi * x) ^ 2
      = 2 * p * I3 := by
    set f := fun x ↦ Real.sin (p / 2 * Real.pi * (x - 1)) ^ 2 / (Real.pi * x) ^ 2 with hf
    have hshift : ∫ x in Ioi (1 : ℝ), f x = ∫ y in Ioi h, f (y + (1 - h)) := by
      have := (measurePreserving_add_right volume (1 - h)).setIntegral_preimage_emb
        (MeasurableEquiv.addRight (1 - h)).measurableEmbedding f (Ioi 1)
      rw [preimage_add_const_Ioi, sub_sub_cancel] at this
      exact this.symm
    have hscale := integral_comp_mul_left_Ioi (fun y ↦ f (y + (1 - h))) 1 h0
    rw [mul_one, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ h0.ne'] at hscale
    have hfu : ∀ u ∈ Ioi (1 : ℝ), f (h * u + (1 - h))
        = p ^ 2 * (Real.sinc (Real.pi * u) ^ 2 * (u ^ 2 / (2 * u + p - 2) ^ 2)) := by
      intro u (hu : 1 < u)
      have hu0 : u ≠ 0 := by linarith
      have e : p / 2 * Real.pi * (h * u + (1 - h) - 1) = Real.pi * u - Real.pi := by
        rw [hh]; field_simp; ring
      have e' : h * u + (1 - h) = (2 * u + p - 2) / p := by rw [hh]; field_simp; ring
      simp only [hf, e]
      rw [Real.sin_sub_pi, neg_sq, e', Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hu0)]
      field_simp
    rw [hshift, ← hscale, setIntegral_congr_fun measurableSet_Ioi hfu, integral_const_mul,
      ← hI3, hh]
    field_simp
  have hrel : p ^ 2 * 0 + 4 * p * I3 = p * I1 - p * (p - 2) * ∫ x in Ioi (1 : ℝ),
      Real.sinc (Real.pi * x) ^ 2 * ((4 * x + p - 2) / (2 * x + p - 2) ^ 2) := by
    rw [mul_zero, zero_add, hI3, hI1, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_sub
        ((hsi.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul p)
          ((integrableOn_sq_sinc_mul_weight hp.le).const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
    have hD : 2 * u + p - 2 ≠ 0 := by linarith
    have key : 4 * p * (u ^ 2 / (2 * u + p - 2) ^ 2)
        = p - p * (p - 2) * ((4 * u + p - 2) / (2 * u + p - 2) ^ 2) := by
      rw [mul_div_assoc', mul_div_assoc', eq_sub_iff_add_eq, ← add_div,
        div_eq_iff (pow_ne_zero 2 hD)]
      ring
    linear_combination Real.sinc (Real.pi * u) ^ 2 * key
  rw [hJ, hV]
  linear_combination hrel

/-- **Theorem 1.1.** The upper bound of `C_p` for `2 ≤ p ≤ 4`. -/
theorem pointConst_le_of_mem_Icc (hp : p ∈ Icc (2 : ℝ) 4) :
    pointConst p ≤ p / 2 * (1 - 2 * (p - 2) * ∫ x in Ioi (1 : ℝ),
      Real.sinc (Real.pi * x) ^ 2 * ((4 * x + p - 2) / (2 * x + p - 2) ^ 2)) := by
  rcases hp.1.eq_or_lt with rfl | h2
  · rw [pointConst_two]; norm_num
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨φ, hφ⟩ := exists_isExtremal (p := p) (by linarith)
  obtain ⟨t, ht, -⟩ := hφ.exists_zeros hp1
  refine (hφ.pointConst_le_integral_kernelK hp1 ht).trans ?_
  rw [← two_mul_integrals_eq h2]
  exact mul_le_mul_of_nonneg_left (integral_kernelK_le ⟨h2, hp.2⟩ (hφ.two_div_pi_le hp ht)
    (hφ.two_thirds_le_sub hp ht)) zero_le_two

/-- `C_p < p/2` for every `p > 2` (after Theorem 1.1 in the paper). -/
theorem pointConst_lt_half (hp : 2 < p) : pointConst p < p / 2 := by
  have small : ∀ q : ℝ, q ∈ Ioc (2 : ℝ) 4 → pointConst q < q / 2 := by
    intro q hq
    refine (pointConst_le_of_mem_Icc ⟨hq.1.le, hq.2⟩).trans_lt ?_
    set f := fun x ↦ Real.sinc (Real.pi * x) ^ 2 * ((4 * x + q - 2) / (2 * x + q - 2) ^ 2)
    have hfpos : ∀ x : ℝ, 1 < x → 0 ≤ f x := fun x hx ↦
      mul_nonneg (sq_nonneg _) (div_nonneg (by linarith [hq.1]) (sq_nonneg _))
    have hfi : IntegrableOn f (Ioi 1) := integrableOn_sq_sinc_mul_weight hq.1.le
    have hpos : 0 < ∫ x in Ioi (1 : ℝ), f x := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioi).mono hfpos) hfi]
      have hsub : Ioo (1 : ℝ) 2 ⊆ Function.support f ∩ Ioi 1 := by
        intro x hx
        refine ⟨?_, hx.1⟩
        have hs : Real.sin (Real.pi * x) ≠ 0 := by
          have : 0 < Real.sin (Real.pi * x - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hx.1, Real.pi_pos])
              (by nlinarith [hx.2, Real.pi_pos])
          rw [Real.sin_sub_pi] at this
          exact (neg_pos.1 this).ne
        have hx0 : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero (by linarith [hx.1])
        have hn : 0 < 4 * x + q - 2 := by linarith [hx.1, hq.1]
        have hd : 0 < 2 * x + q - 2 := by linarith [hx.1, hq.1]
        refine mul_ne_zero (pow_ne_zero 2 ?_) (div_ne_zero hn.ne' (pow_ne_zero 2 hd.ne'))
        rw [Real.sinc_of_ne_zero hx0]
        exact div_ne_zero hs hx0
      exact lt_of_lt_of_le (by norm_num) (measure_mono hsub)
    have : 0 < q / 2 * (2 * (q - 2) * ∫ x in Ioi (1 : ℝ), f x) :=
      mul_pos (by linarith [hq.1]) (mul_pos (by linarith [hq.1]) hpos)
    linarith
  rcases le_or_gt p 4 with h4 | h4
  · exact small p ⟨hp, h4⟩
  have hp0 : 0 < p := by linarith
  set k := ⌈p / 4⌉₊
  have hk0 : 0 < k := Nat.ceil_pos.2 (by positivity)
  have hk0' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  have hk1 : p / 4 ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < p / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hq : p / k ∈ Ioc (2 : ℝ) 4 := by
    constructor
    · rw [lt_div_iff₀ hk0']; linarith
    · rw [div_le_iff₀ hk0']; linarith
  have h1 := pointConst_nat_mul_le (p := p / k) (by positivity) hk0
  rw [mul_div_cancel₀ p hk0'.ne'] at h1
  have h2 := small _ hq
  have h3 : pointConst (p / k) / (p / k) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have := (div_lt_iff₀ hp0).1 (h1.trans_lt h3)
  linarith

end PointEval
