/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.GammaFun
public import PointEvaluation.Convex
public import PointEvaluation.Variation
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The constant `C_p` as `p → ∞` (Section 7.2, Theorem 1.2)
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

/-! ### The two integrals, in terms of the Gamma function -/

/-- The Beta integral `B (q + 1, q + 1)`. -/
private lemma integral_rpow_mul_one_sub_rpow {q : ℝ} (hq : 0 ≤ q) :
    ∫ t in (0 : ℝ)..1, t ^ q * (1 - t) ^ q = Real.Gamma (q + 1) ^ 2 / Real.Gamma (2 * q + 2) := by
  have hre : 0 < ((q : ℂ) + 1).re := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.one_re]
    linarith
  have h := Complex.betaIntegral_eq_Gamma_mul_div ((q : ℂ) + 1) (q + 1) hre hre
  have e : Complex.betaIntegral ((q : ℂ) + 1) (q + 1) =
      ((∫ t in (0 : ℝ)..1, t ^ q * (1 - t) ^ q : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [add_sub_cancel_right]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1, Complex.ofReal_cpow (sub_nonneg.2 ht.2),
      Complex.ofReal_sub, Complex.ofReal_one]
  rw [e, show (q : ℂ) + 1 + (q + 1) = ((2 * q + 2 : ℝ) : ℂ) by push_cast; ring,
    show (q : ℂ) + 1 = ((q + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← sq] at h
  exact_mod_cast h

/-- The integral of `(1 - u²) ^ q` over `[-1, 1]`, by the duplication formula. -/
private lemma integral_one_sub_sq_rpow {q : ℝ} (hq : 0 ≤ q) :
    ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ q =
      √Real.pi * Real.Gamma (q + 1) / Real.Gamma (q + 3 / 2) := by
  have h1 : ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ q =
      2 * ∫ t in (0 : ℝ)..1, (1 - (2 * t - 1) ^ 2) ^ q := by
    have h := intervalIntegral.mul_integral_comp_mul_sub (f := fun u : ℝ ↦ (1 - u ^ 2) ^ q)
      (a := 0) (b := 1) 2 1
    rw [h]
    norm_num
  have h2 : ∫ t in (0 : ℝ)..1, (1 - (2 * t - 1) ^ 2) ^ q =
      (2 : ℝ) ^ (2 * q) * ∫ t in (0 : ℝ)..1, t ^ q * (1 - t) ^ q := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have h4 : (4 : ℝ) ^ q = 2 ^ (2 * q) := by
      rw [Real.rpow_mul zero_le_two]
      norm_num
    rw [show 1 - (2 * t - 1) ^ 2 = 4 * (t * (1 - t)) by ring,
      Real.mul_rpow (by norm_num) (mul_nonneg ht.1 (sub_nonneg.2 ht.2)),
      Real.mul_rpow ht.1 (sub_nonneg.2 ht.2), h4]
  have hdup := Real.Gamma_mul_Gamma_add_half (q + 1)
  rw [show q + 1 + 1 / 2 = q + 3 / 2 by ring, show 2 * (q + 1) = 2 * q + 2 by ring,
    show 1 - (2 * q + 2) = -(2 * q + 1) by ring, Real.rpow_neg zero_le_two,
    Real.rpow_add two_pos, Real.rpow_one] at hdup
  have hG1 : 0 < Real.Gamma (q + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [h1, h2, integral_rpow_mul_one_sub_rpow hq, eq_div_iff hG1.ne']
  field_simp at hdup ⊢
  linear_combination hdup

/-- `Γ (s + 1/2)² ≤ s Γ (s)²`, by the log-convexity of `Γ`. -/
private lemma Gamma_add_half_sq_le {s : ℝ} (hs : 0 < s) :
    Real.Gamma (s + 1 / 2) ^ 2 ≤ s * Real.Gamma s ^ 2 := by
  have h := Real.convexOn_log_Gamma.2 (show s ∈ Ioi 0 from hs)
    (show s + 1 ∈ Ioi 0 from mem_Ioi.2 (by linarith))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • (s + 1) = s + 1 / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [e] at h
  simp only [Function.comp_apply, smul_eq_mul] at h
  have hG := Real.Gamma_pos_of_pos hs
  have hsG : 0 < s * Real.Gamma s ^ 2 := by positivity
  rw [Real.Gamma_add_one hs.ne', Real.log_mul hs.ne' hG.ne'] at h
  rw [← Real.log_le_log_iff (by positivity) hsG, Real.log_pow,
    Real.log_mul hs.ne' (by positivity), Real.log_pow]
  push_cast
  linarith

/-- Lower bound for `∫_{-1}^1 (1 - u²)^q du`. -/
private lemma sqrt_le_integral_one_sub_sq_rpow {q : ℝ} (hq : 0 ≤ q) :
    √(Real.pi / (q + 1)) ≤ ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ q := by
  have h := Gamma_add_half_sq_le (show 0 < q + 1 by linarith)
  rw [show q + 1 + 1 / 2 = q + 3 / 2 by ring] at h
  rw [integral_one_sub_sq_rpow hq, Real.sqrt_le_left (by positivity), div_pow, mul_pow,
    Real.sq_sqrt Real.pi_pos.le, div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

/-- Upper bound for `∫_{-1}^1 (1 - u²)^q du`. -/
private lemma integral_one_sub_sq_rpow_le {q : ℝ} (hq : 0 ≤ q) :
    ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ q ≤ √(Real.pi / (q + 1 / 2)) := by
  have hq2 : 0 < q + 1 / 2 := by linarith
  have h := Gamma_add_half_sq_le hq2
  rw [show q + 1 / 2 + 1 / 2 = q + 1 by ring] at h
  have h1 : Real.Gamma (q + 3 / 2) = (q + 1 / 2) * Real.Gamma (q + 1 / 2) := by
    rw [← Real.Gamma_add_one hq2.ne']
    ring_nf
  rw [integral_one_sub_sq_rpow hq]
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, div_le_div_iff₀ (by positivity) hq2, h1]
  have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg Real.pi_pos.le hq2.le)
  nlinarith [h2]

/-- `cos π x` is nonnegative on `[-1/2, 1/2]`. -/
private lemma cos_pi_mul_nonneg {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    0 ≤ Real.cos (Real.pi * x) := by
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · nlinarith [Real.pi_pos, hx.1]
  · nlinarith [Real.pi_pos, hx.2]

/-- The powers of `cos π x` are continuous. -/
private lemma continuous_cos_rpow {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun x : ℝ ↦ Real.cos (Real.pi * x) ^ p :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).rpow_const fun _ ↦ Or.inr hp

/-- The substitution `u = sin π x`. -/
private lemma integral_cos_rpow {p : ℝ} (hp : 1 ≤ p) :
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.cos (Real.pi * x) ^ p =
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ ((p - 1) / 2)) / Real.pi := by
  have hm : 0 ≤ (p - 1) / 2 := by linarith
  have h := intervalIntegral.integral_comp_mul_deriv (a := -(1 / 2)) (b := 1 / 2)
    (f := fun x ↦ Real.sin (Real.pi * x)) (f' := fun x ↦ Real.cos (Real.pi * x) * Real.pi)
    (g := fun u : ℝ ↦ (1 - u ^ 2) ^ ((p - 1) / 2))
    (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul Real.pi).sin)
    (by fun_prop) ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hm)
  have e1 : Real.pi * -(1 / 2) = -(Real.pi / 2) := by ring
  have e2 : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  simp only [e1, e2, Real.sin_neg, Real.sin_pi_div_two, Function.comp_apply] at h
  rw [← h, eq_div_iff Real.pi_ne_zero, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le (by norm_num)] at hx
  have hc : 0 ≤ Real.cos (Real.pi * x) := cos_pi_mul_nonneg hx
  have hpow : (1 - Real.sin (Real.pi * x) ^ 2) ^ ((p - 1) / 2) * Real.cos (Real.pi * x) =
      Real.cos (Real.pi * x) ^ p := by
    have h1 := Real.rpow_add_one' hc (y := p - 1) (by linarith)
    rw [sub_add_cancel] at h1
    rw [← Real.cos_sq', ← Real.rpow_natCast_mul hc, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero,
      h1]
  rw [← hpow, mul_assoc]

/-- Lower bound for `∫_{-1/2}^{1/2} cos^p (π x) dx`. -/
private lemma sqrt_le_integral_cos_rpow {p : ℝ} (hp : 1 ≤ p) :
    √(2 / (Real.pi * (p + 1))) ≤ ∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.cos (Real.pi * x) ^ p := by
  have h := sqrt_le_integral_one_sub_sq_rpow (q := (p - 1) / 2) (by linarith)
  rw [integral_cos_rpow hp, le_div_iff₀ Real.pi_pos]
  refine le_trans (le_of_eq ?_) h
  have : p + 1 ≠ 0 := by positivity
  have e : Real.pi / ((p - 1) / 2 + 1) = 2 / (Real.pi * (p + 1)) * Real.pi ^ 2 := by
    rw [show (p - 1) / 2 + 1 = (p + 1) / 2 by ring]
    field_simp
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq Real.pi_pos.le]

/-- Upper bound for `∫_{-1/2}^{1/2} cos^p (π x) dx`. -/
private lemma integral_cos_rpow_le {p : ℝ} (hp : 1 ≤ p) :
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.cos (Real.pi * x) ^ p ≤ √(2 / (Real.pi * p)) := by
  have h := integral_one_sub_sq_rpow_le (q := (p - 1) / 2) (by linarith)
  rw [integral_cos_rpow hp, div_le_iff₀ Real.pi_pos]
  refine h.trans (le_of_eq ?_)
  have : p ≠ 0 := by positivity
  have e : Real.pi / ((p - 1) / 2 + 1 / 2) = 2 / (Real.pi * p) * Real.pi ^ 2 := by
    rw [show (p - 1) / 2 + 1 / 2 = p / 2 by ring]
    field_simp
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq Real.pi_pos.le]

/-! ### The upper bound for `C_p` -/

/-- Taylor's inequality with a bound on the second derivative. -/
private lemma taylor_two_lower {f f' f'' : ℝ → ℝ} {K : ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (hK : ∀ x, |f'' x| ≤ K) (x y : ℝ) :
    f y + f' y * (x - y) - K * (x - y) ^ 2 / 2 ≤ f x := by
  set g : ℝ → ℝ := fun t ↦ f t + K * (t - y) ^ 2 / 2 - f' y * (t - y) with hg
  set g' : ℝ → ℝ := fun t ↦ f' t + K * (t - y) - f' y with hg'
  have d1 : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have hs := (hasDerivAt_id t).sub_const y
    refine (((h1 t).add (((hs.pow 2).const_mul K).div_const 2)).sub
      (hs.const_mul (f' y))).congr_deriv ?_
    simp only [hg', id_eq]
    push_cast
    ring
  have d2 : ∀ t, HasDerivAt g' (f'' t + K) t := by
    intro t
    have hs := (hasDerivAt_id t).sub_const y
    refine (((h2 t).add (hs.const_mul K)).sub_const (f' y)).congr_deriv ?_
    rw [mul_one]
  have mono : Monotone g' := monotone_of_hasDerivAt_nonneg d2 fun t ↦ by
    have := (abs_le.1 (hK t)).1
    simp only [Pi.zero_apply]
    linarith
  have g'y : g' y = 0 := by simp [hg']
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (d1 t).continuousAt
  have key : g y ≤ g x := by
    rcases le_total y x with h | h
    · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici y) hgc.continuousOn
        (fun t _ ↦ (d1 t).hasDerivWithinAt) (fun t ht ↦ ?_) self_mem_Ici h h
      rw [interior_Ici] at ht
      exact g'y ▸ mono ht.le
    · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic y) hgc.continuousOn
        (fun t _ ↦ (d1 t).hasDerivWithinAt) (fun t ht ↦ ?_) h self_mem_Iic h
      rw [interior_Iic] at ht
      exact g'y ▸ mono ht.le
  simp only [hg, sub_self] at key
  linarith

/-- The inverse squares of the odd integers, by M. Riesz's formula for `sin π z`. -/
private lemma hasSum_inv_sq_odd :
    HasSum (fun n : ℤ ↦ 4 / Real.pi * (1 / (2 * (n : ℝ) + 1) ^ 2)) Real.pi := by
  have hd : Differentiable ℂ fun z : ℂ ↦ Complex.sin (Real.pi * z) :=
    (differentiable_id.const_mul _).csin
  have ht : AnalysisToolkit.IsExpTypeLE Real.pi fun z : ℂ ↦ Complex.sin (Real.pi * z) := by
    refine AnalysisToolkit.isExpTypeLE_of_norm_le (C := 1) fun z ↦ ?_
    have hz : ‖(Real.pi : ℂ) * z‖ = Real.pi * ‖z‖ := by
      rw [norm_mul, Complex.norm_of_nonneg Real.pi_pos.le]
    have key : ∀ w : ℂ, ‖w‖ = Real.pi * ‖z‖ → ‖Complex.exp w‖ ≤ Real.exp (Real.pi * ‖z‖) :=
      fun w hw ↦ hw ▸ Complex.norm_exp_le_exp_norm w
    have h1 := key (-(Real.pi * z) * Complex.I) (by
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one, hz])
    have h2 := key (Real.pi * z * Complex.I) (by rw [norm_mul, Complex.norm_I, mul_one, hz])
    have h3 := (norm_sub_le _ _).trans (add_le_add h1 h2)
    rw [one_mul, Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, RCLike.norm_ofNat,
      div_le_iff₀ two_pos]
    linarith
  have hM : ∀ x : ℝ, ‖Complex.sin (Real.pi * (x : ℂ))‖ ≤ 1 := by
    intro x
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.norm_real]
    exact Real.abs_sin_le_one _
  have h := hasSum_riesz hd ht hM 0
  have hder : deriv (fun z : ℂ ↦ Complex.sin (Real.pi * z)) ((0 : ℝ) : ℂ) = (Real.pi : ℂ) := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).csin
    simpa using this.deriv
  rw [hder] at h
  rw [← Complex.hasSum_ofReal]
  refine h.congr_fun fun n ↦ ?_
  have hs : Complex.sin (Real.pi * ((0 + n + 1 / 2 : ℝ) : ℂ)) = (((-1) ^ n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin,
      show Real.pi * (0 + n + 1 / 2) = n * Real.pi + Real.pi / 2 by ring, Real.sin_add,
      Real.sin_int_mul_pi, Real.cos_int_mul_pi, Real.sin_pi_div_two, zero_mul, zero_add, mul_one]
  have h1 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_zpow]
    norm_num
  rw [hs, ← Complex.ofReal_mul]
  congr 1
  linear_combination (-(4 / Real.pi / (2 * (n : ℝ) + 1) ^ 2)) * h1

/-- The step of Case 2: if `|f'(x₀)|` is close to `π`, then `|f|` is close to `1` at a point
`x₀ + n + 1/2` outside `(-1, 1)`. -/
private lemma exists_far_point {f : ℝ → ℝ} {x₀ d η : ℝ}
    (hf : HasSum (fun n : ℤ ↦ 4 / Real.pi * (-1) ^ n / (2 * n + 1) ^ 2 * f (x₀ + n + 1 / 2)) d)
    (hb : ∀ x, |f x| ≤ 1) (hη : 0 < η) (hd : Real.pi - η ≤ |d|) :
    ∃ y : ℝ, 1 ≤ |y| ∧ 1 - 2 * η ≤ |f y| := by
  by_contra hcon
  push Not at hcon
  set m : ℤ := ⌊-x₀ - 3 / 2⌋ + 1 with hm
  set w : ℤ → ℝ := fun n ↦ 4 / Real.pi * (1 / (2 * (n : ℝ) + 1) ^ 2) with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n ↦ by positivity
  have hw1 : ∀ n, w n ≤ 4 / Real.pi := by
    intro n
    have h1 : (1 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ 2 := by
      have h2 : (1 : ℤ) ≤ (2 * n + 1) ^ 2 :=
        Int.add_one_le_of_lt (sq_pos_of_ne_zero (by lia))
      exact_mod_cast h2
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 h1)
  set W : ℤ → ℝ := fun n ↦ w n * (1 - 2 * η) +
    ((if n = m then 2 * η * w m else 0) + (if n = m + 1 then 2 * η * w (m + 1) else 0))
  have hWs : HasSum W
      (Real.pi * (1 - 2 * η) + (2 * η * w m + 2 * η * w (m + 1))) :=
    (hasSum_inv_sq_odd.mul_right _).add ((hasSum_ite_eq m _).add (hasSum_ite_eq (m + 1) _))
  have hle : ∀ n : ℤ, ‖4 / Real.pi * (-1) ^ n / (2 * n + 1) ^ 2 * f (x₀ + n + 1 / 2)‖ ≤ W n := by
    intro n
    have e : ‖4 / Real.pi * (-1) ^ n / (2 * n + 1) ^ 2 * f (x₀ + n + 1 / 2)‖ =
        w n * |f (x₀ + n + 1 / 2)| := by
      have h1 : |(-1 : ℝ) ^ n| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, h1, mul_one,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / Real.pi),
        abs_of_nonneg (sq_nonneg (2 * (n : ℝ) + 1)), hw]
      simp only
      ring
    rw [e]
    have hite : ∀ k : ℤ, 0 ≤ (if n = k then 2 * η * w k else 0) := by
      intro k
      split_ifs <;> positivity
    by_cases hfn : |f (x₀ + n + 1 / 2)| < 1 - 2 * η
    · exact (mul_le_mul_of_nonneg_left hfn.le (hw0 n)).trans
        (le_add_of_nonneg_right (add_nonneg (hite _) (hite _)))
    have hy : |x₀ + n + 1 / 2| < 1 := by
      by_contra h
      exact hfn (hcon _ (not_lt.1 h))
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    have hmn : m ≤ n := by
      have : ⌊-x₀ - 3 / 2⌋ < n := Int.floor_lt.2 (by linarith)
      lia
    have hnm : n < m + 2 := by
      have h1 := Int.lt_floor_add_one (-x₀ - 3 / 2)
      have h2 : (n : ℝ) < (m : ℝ) + 2 := by
        rw [hm]
        push_cast
        linarith
      exact_mod_cast h2
    have hbig : w n * |f (x₀ + n + 1 / 2)| ≤ w n * (1 - 2 * η) + 2 * η * w n := by
      have := mul_le_mul_of_nonneg_left (hb (x₀ + n + 1 / 2)) (hw0 n)
      linarith
    refine hbig.trans (add_le_add le_rfl ?_)
    rcases (by lia : n = m ∨ n = m + 1) with h | h
    · have e : (if n = m then 2 * η * w m else 0) = 2 * η * w n := by simp [h]
      rw [e]
      exact le_add_of_nonneg_right (hite _)
    · have e : (if n = m + 1 then 2 * η * w (m + 1) else 0) = 2 * η * w n := by simp [h]
      rw [e]
      exact le_add_of_nonneg_left (hite _)
  have h1 : |d| ≤ Real.pi * (1 - 2 * η) + (2 * η * w m + 2 * η * w (m + 1)) := by
    rw [← Real.norm_eq_abs, ← hf.tsum_eq]
    exact tsum_of_norm_bounded hWs hle
  have h2 : 2 * η * w m + 2 * η * w (m + 1) ≤ 2 * η * (4 / Real.pi) + 2 * η * (4 / Real.pi) := by
    have := hw1 m
    have := hw1 (m + 1)
    gcongr
  have h3 : 2 * η * (4 / Real.pi) + 2 * η * (4 / Real.pi) < η * (2 * Real.pi - 1) := by
    have e : 2 * η * (4 / Real.pi) + 2 * η * (4 / Real.pi) = η * (16 / Real.pi) := by ring
    rw [e]
    refine mul_lt_mul_of_pos_left ?_ hη
    rw [div_lt_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_d2]
  linarith

/-- The majorant `u(p)` of `1 - |f|` near the far point of Case 2. -/
private noncomputable def defect (p : ℝ) : ℝ :=
  2 * (Real.log p / (16 * p) + 1 / p) + 2 * Real.pi * √(Real.log p / (16 * p) + 1 / p) * (1 / √p)
    + Real.pi ^ 2 * (1 / √p) ^ 2 / 2

/-- `log p / p → 0`. -/
private lemma tendsto_log_div_self : Tendsto (fun p : ℝ ↦ Real.log p / p) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

/-- The majorant `defect p` tends to `0`. -/
private lemma tendsto_defect : Tendsto defect atTop (𝓝 0) := by
  have h1 : Tendsto (fun p : ℝ ↦ 1 / p) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have h2 : Tendsto (fun p : ℝ ↦ 1 / √p) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have h3 : Tendsto (fun p : ℝ ↦ Real.log p / (16 * p) + 1 / p) atTop (𝓝 0) := by
    have := (tendsto_log_div_self.div_const 16).add h1
    rw [zero_div, add_zero] at this
    exact this.congr fun p ↦ by rw [div_div, mul_comm]
  have := ((h3.const_mul 2).add ((h3.sqrt.const_mul (2 * Real.pi)).mul h2)).add
    (((h2.pow 2).const_mul (Real.pi ^ 2)).div_const 2)
  rw [Real.sqrt_zero] at this
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero] at this
  exact this

/-- `p` times the majorant is at most `log p / 6` for large `p`. -/
private lemma eventually_mul_defect_le :
    ∀ᶠ p : ℝ in atTop, 2 * (p * defect p) ≤ Real.log p / 3 := by
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 20000] with p hp ht
  have hp0 : 0 < p := by linarith
  set t := Real.log p with htdef
  have hη : (t / (16 * p) + 1 / p) * p = t / 16 + 1 := by field_simp
  have hsq : √(t / (16 * p) + 1 / p) * (1 / √p) * p = √(t / 16 + 1) := by
    have h1 : √p * √p = p := Real.mul_self_sqrt hp0.le
    have h2 : √p ≠ 0 := by positivity
    rw [← hη, Real.sqrt_mul' _ hp0.le, mul_assoc]
    congr 1
    field_simp
    linear_combination -h1
  have hr : (1 / √p) ^ 2 * p = 1 := by
    rw [div_pow, Real.sq_sqrt hp0.le]
    field_simp
  have e : p * defect p = 2 * (t / 16 + 1) + 2 * Real.pi * √(t / 16 + 1) + Real.pi ^ 2 / 2 := by
    rw [defect, ← htdef]
    linear_combination 2 * hη + 2 * Real.pi * hsq + Real.pi ^ 2 / 2 * hr
  have hs : √(t / 16 + 1) ≤ t / 320 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h5 : Real.pi * √(t / 16 + 1) ≤ 3.15 * (t / 320) :=
    mul_le_mul hpi.le hs (Real.sqrt_nonneg _) (by norm_num)
  have h6 : Real.pi ^ 2 ≤ 10 := by nlinarith
  rw [e]
  linarith

/-- Replacing `p + 1` by `p` costs a factor `1 - 1 / (2 p)`. -/
private lemma sqrt_two_div_mul_le {p : ℝ} (hp1 : 1 ≤ p) :
    √(2 / (Real.pi * p)) * (1 - 1 / (2 * p)) ≤ √(2 / (Real.pi * (p + 1))) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (1 - 1 / (2 * p)) ^ 2 * (p + 1) ≤ p := by
    have e : p - (1 - 1 / (2 * p)) ^ 2 * (p + 1) = (3 * p - 1) / (4 * p ^ 2) := by
      field_simp
      ring
    have : 0 ≤ (3 * p - 1) / (4 * p ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left key (show 0 ≤ 2 * Real.pi by positivity)]

/-- A function with `f 0 = 1`, `f' 0 = 0` and `|f''| ≤ K` stays above the parabola `1 - K x² /
2`. -/
private lemma one_sub_mul_sq_le_abs {f f' f'' : ℝ → ℝ} {K : ℝ} (D1 : ∀ x, HasDerivAt f (f' x) x)
    (D2 : ∀ x, HasDerivAt f' (f'' x) x) (hK : ∀ x, |f'' x| ≤ K) (hf0 : f 0 = 1)
    (hf'0 : f' 0 = 0) (x : ℝ) : 1 - K * x ^ 2 / 2 ≤ |f x| := by
  have h := taylor_two_lower D1 D2 hK x 0
  rw [hf0, hf'0, zero_mul, add_zero, sub_zero] at h
  exact h.trans (le_abs_self _)

/-- If moreover `|f| ^ p` is integrable, then the bound `K` on `f''` is positive. -/
private lemma pos_of_integrable_abs_rpow {f f' f'' : ℝ → ℝ} {p K : ℝ}
    (D1 : ∀ x, HasDerivAt f (f' x) x) (D2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hK : ∀ x, |f'' x| ≤ K) (hf0 : f 0 = 1) (hf'0 : f' 0 = 0) (hp : 0 ≤ p)
    (hFi : Integrable fun x ↦ |f x| ^ p) : 0 < K := by
  refine ((abs_nonneg _).trans (hK 0)).lt_of_ne fun h ↦ ?_
  have h1 : ∀ x, 1 ≤ |f x| ^ p := fun x ↦ by
    have h2 := one_sub_mul_sq_le_abs D1 D2 hK hf0 hf'0 x
    rw [← h, zero_mul, zero_div, sub_zero] at h2
    exact Real.one_le_rpow h2 hp
  have hFc : Continuous fun x ↦ |f x| ^ p :=
    (continuous_iff_continuousAt.2 fun x ↦ (D1 x).continuousAt).abs.rpow_const
      fun _ ↦ Or.inr hp
  set I := ∫ x, |f x| ^ p
  have hF0 : ∀ x, 0 ≤ |f x| ^ p := fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hI0 : 0 ≤ I := integral_nonneg hF0
  have h3 : ∫ _ in (0 : ℝ)..(I + 1), (1 : ℝ) ≤ ∫ x in (0 : ℝ)..(I + 1), |f x| ^ p :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hFc.intervalIntegrable _ _) fun x _ ↦ h1 x
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
    intervalIntegral.integral_of_le (by linarith)] at h3
  have h4 := setIntegral_le_integral (s := Ioc 0 (I + 1)) hFi (.of_forall hF0)
  linarith

/-- The lower bound for `∫ |f| ^ p` when `|f|` stays above the parabola `1 - (a x)²`. -/
private lemma inv_mul_sqrt_le_integral_abs_rpow {f : ℝ → ℝ} {p a : ℝ} (hf : Continuous f)
    (hp : 0 ≤ p) (ha : 0 < a) (hle : ∀ x, 1 - (a * x) ^ 2 ≤ |f x|)
    (hFi : Integrable fun x ↦ |f x| ^ p) :
    a⁻¹ * √(Real.pi / (p + 1)) ≤ ∫ x, |f x| ^ p := by
  have hF0 : ∀ x, 0 ≤ |f x| ^ p := fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hFc : Continuous fun x ↦ |f x| ^ p := hf.abs.rpow_const fun _ ↦ Or.inr hp
  have hle' : -a⁻¹ ≤ a⁻¹ := neg_le_self (by positivity)
  have h1 : ∫ x in (-a⁻¹)..a⁻¹, (1 - (a * x) ^ 2) ^ p =
      a⁻¹ * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ p := by
    rw [intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ (1 - u ^ 2) ^ p) ha.ne',
      smul_eq_mul, mul_neg, mul_inv_cancel₀ ha.ne']
  have h2 : ∫ x in (-a⁻¹)..a⁻¹, (1 - (a * x) ^ 2) ^ p ≤ ∫ x in (-a⁻¹)..a⁻¹, |f x| ^ p := by
    refine intervalIntegral.integral_mono_on hle' ?_ (hFc.intervalIntegrable _ _) fun x hx ↦ ?_
    · exact ((continuous_const.sub ((continuous_const.mul continuous_id).pow 2)).rpow_const
        fun _ ↦ Or.inr hp).intervalIntegrable _ _
    have hax : (a * x) ^ 2 ≤ 1 := by
      have h3 : |a * x| ≤ 1 := by
        rw [abs_mul, abs_of_pos ha]
        calc a * |x| ≤ a * a⁻¹ := mul_le_mul_of_nonneg_left (abs_le.2 hx) ha.le
          _ = 1 := mul_inv_cancel₀ ha.ne'
      exact (sq_le_one_iff_abs_le_one _).2 h3
    exact Real.rpow_le_rpow (sub_nonneg.2 hax) (hle x) hp
  rw [intervalIntegral.integral_of_le hle' (f := fun x ↦ |f x| ^ p)] at h2
  refine le_trans ?_ (h2.trans (setIntegral_le_integral hFi (.of_forall hF0)))
  rw [h1]
  exact mul_le_mul_of_nonneg_left (sqrt_le_integral_one_sub_sq_rpow hp) (by positivity)

/-- The lower bound for the half-width `√(2 / K)` of the parabola when `K < π² - π L / 16`. -/
private lemma sqrt_two_div_pi_mul_le_inv_sqrt {K L : ℝ} (hK : 0 < K) (hL : 0 ≤ L)
    (hcase : K < Real.pi ^ 2 - Real.pi * (L / 16)) :
    √2 / Real.pi * (1 + L / (32 * Real.pi)) ≤ (√(K / 2))⁻¹ := by
  have ha : 0 < √(K / 2) := Real.sqrt_pos.2 (by positivity)
  have ha2 : √(K / 2) ^ 2 = K / 2 := Real.sq_sqrt (by positivity)
  set a := √(K / 2)
  set s := 1 - K / Real.pi ^ 2 with hsdef
  have hsL : L / (16 * Real.pi) ≤ s := by
    have h1 : K / Real.pi ^ 2 ≤ 1 - L / (16 * Real.pi) := by
      rw [div_le_iff₀ (by positivity)]
      have e : (1 - L / (16 * Real.pi)) * Real.pi ^ 2 = Real.pi ^ 2 - Real.pi * (L / 16) := by
        field_simp
      rw [e]
      exact hcase.le
    rw [hsdef]
    linarith
  have hs0 : 0 ≤ s := le_trans (by positivity) hsL
  have h2 : √2 / Real.pi * (1 + s / 2) ≤ a⁻¹ := by
    have h3 : 0 ≤ √2 / Real.pi * (1 + s / 2) := by positivity
    have h4 : (√2 / Real.pi * (1 + s / 2)) ^ 2 * a ^ 2 ≤ 1 := by
      have e : (√2 / Real.pi * (1 + s / 2)) ^ 2 * a ^ 2 = (1 + s / 2) ^ 2 * (1 - s) := by
        rw [ha2, mul_pow, div_pow, Real.sq_sqrt zero_le_two, hsdef]
        field_simp
        ring
      rw [e]
      nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 3 + s by linarith)]
    rw [← mul_pow, sq_le_one_iff₀ (mul_nonneg h3 ha.le)] at h4
    rwa [← one_div, le_div_iff₀ ha]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h2
  have e : L / (32 * Real.pi) = L / (16 * Real.pi) / 2 := by ring
  rw [e]
  linarith

/-- The loss `1 - 1 / (2 p)` of the Beta integral is absorbed by the gain of the parabola. -/
private lemma one_add_le_one_sub_mul_one_add {p : ℝ} (hp4 : 4 ≤ p) (hlog : 200 ≤ Real.log p) :
    1 + 1 / (64 * Real.pi) * (Real.log p / p) ≤
      (1 - 1 / (2 * p)) * (1 + Real.log p / p / (32 * Real.pi)) := by
  have hp0 : 0 < p := by linarith
  set L := Real.log p / p with hLdef
  have hL1 : L ≤ 1 := (div_le_one hp0).2 (Real.log_le_self hp0.le)
  set c := L / (64 * Real.pi) with hcdef
  have e1 : 1 / (64 * Real.pi) * L = c := by ring
  have e2 : L / (32 * Real.pi) = 2 * c := by ring
  have hc1 : c ≤ 1 / 100 := by
    rw [hcdef, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hcp : 1 / (2 * p) * (1 + 2 * c) ≤ c := by
    have h1 : c * p = Real.log p / (64 * Real.pi) := by
      rw [hcdef, hLdef]
      field_simp
    have h2 : (51 / 100 : ℝ) ≤ c * p := by
      rw [h1, le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_lt_d2]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  rw [e1, e2]
  linarith

/-- **Case 1** of the upper bound: the second derivative is at most `π² - π log p / (16 p)`. -/
private lemma le_integral_case_one {f f' f'' : ℝ → ℝ} {p K2 : ℝ}
    (D1 : ∀ x, HasDerivAt f (f' x) x) (D2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hK2 : ∀ x, |f'' x| ≤ K2) (hf0 : f 0 = 1) (hf'0 : f' 0 = 0) (hp4 : 4 ≤ p)
    (hlog : 200 ≤ Real.log p) (hFi : Integrable fun x ↦ |f x| ^ p)
    (hcase : K2 < Real.pi ^ 2 - Real.pi * (Real.log p / p / 16)) :
    √(2 / (Real.pi * p)) * (1 + 1 / (64 * Real.pi) * (Real.log p / p)) ≤ ∫ x, |f x| ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hpi := Real.pi_pos
  have hsqrt := sqrt_two_div_mul_le hp1
  have hprod := one_add_le_one_sub_mul_one_add hp4 hlog
  set L := Real.log p / p
  have hL0 : 0 ≤ L := div_nonneg (Real.log_nonneg hp1) hp0.le
  have hK2pos := pos_of_integrable_abs_rpow D1 D2 hK2 hf0 hf'0 hp0.le hFi
  set a := √(K2 / 2)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = K2 / 2 := Real.sq_sqrt (by positivity)
  have hlow : a⁻¹ * √(Real.pi / (p + 1)) ≤ ∫ x, |f x| ^ p := by
    refine inv_mul_sqrt_le_integral_abs_rpow
      (continuous_iff_continuousAt.2 fun x ↦ (D1 x).continuousAt) hp0.le ha (fun x ↦ ?_) hFi
    have e : (a * x) ^ 2 = K2 * x ^ 2 / 2 := by rw [mul_pow, ha2]; ring
    rw [e]
    exact one_sub_mul_sq_le_abs D1 D2 hK2 hf0 hf'0 x
  have hainv : √2 / Real.pi * (1 + L / (32 * Real.pi)) ≤ a⁻¹ :=
    sqrt_two_div_pi_mul_le_inv_sqrt hK2pos hL0 hcase
  refine le_trans ?_ hlow
  have hsq : √2 / Real.pi * √(Real.pi / (p + 1)) = √(2 / (Real.pi * (p + 1))) := by
    have e : 2 / (Real.pi * (p + 1)) = 2 / Real.pi ^ 2 * (Real.pi / (p + 1)) := by
      field_simp
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_two, Real.sqrt_sq hpi.le]
  calc √(2 / (Real.pi * p)) * (1 + 1 / (64 * Real.pi) * L)
      ≤ √(2 / (Real.pi * p)) * ((1 - 1 / (2 * p)) * (1 + L / (32 * Real.pi))) :=
        mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _)
    _ ≤ √(2 / (Real.pi * (p + 1))) * (1 + L / (32 * Real.pi)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hsqrt (by positivity)
    _ = √2 / Real.pi * (1 + L / (32 * Real.pi)) * √(Real.pi / (p + 1)) := by
        rw [← hsq]
        ring
    _ ≤ a⁻¹ * √(Real.pi / (p + 1)) :=
        mul_le_mul_of_nonneg_right hainv (Real.sqrt_nonneg _)

/-- The majorant of `1 - |f|` is nonnegative. -/
private lemma defect_nonneg {p : ℝ} (hp : 1 ≤ p) : 0 ≤ defect p := by
  have := Real.log_nonneg hp
  unfold defect
  positivity

/-- Near a point `y` where `|f|` is close to `1` it stays close to `1`: Bernstein's inequality
`f'² + π² f² ≤ π²` shows that `f' y` is small, and then Taylor's inequality applies. -/
private lemma one_sub_le_abs_of_near {f f' f'' : ℝ → ℝ} {x y η r : ℝ}
    (D1 : ∀ x, HasDerivAt f (f' x) x) (D2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hK2 : ∀ x, |f'' x| ≤ Real.pi ^ 2)
    (hDS : ∀ x, |f' x| ^ 2 + Real.pi ^ 2 * |f x| ^ 2 ≤ Real.pi ^ 2)
    (hη : 0 < η) (h2η : 2 * η ≤ 1) (hr0 : 0 < r) (hy2 : 1 - 2 * η ≤ |f y|) (hxy : |x - y| ≤ r) :
    1 - (2 * η + 2 * Real.pi * √η * r + Real.pi ^ 2 * r ^ 2 / 2) ≤ |f x| := by
  have hf'y : |f' y| ≤ 2 * Real.pi * √η := by
    have h := hDS y
    have h1 : 1 - |f y| ^ 2 ≤ 4 * η := by
      have h2 : (1 - 2 * η) ^ 2 ≤ |f y| ^ 2 := pow_le_pow_left₀ (by linarith) hy2 2
      nlinarith [sq_nonneg η]
    have h3 : |f' y| ^ 2 ≤ (2 * Real.pi * √η) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hη.le]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)]
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h3
  -- reduce to `f y ≥ 0`
  obtain ⟨σ, hσ, hσy⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * f y = |f y| := by
    rcases le_total 0 (f y) with h | h
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by rw [abs_neg, abs_one], by rw [neg_one_mul, abs_of_nonpos h]⟩
  have h := taylor_two_lower (f := fun t ↦ σ * f t) (f' := fun t ↦ σ * f' t)
    (f'' := fun t ↦ σ * f'' t) (K := Real.pi ^ 2) (fun t ↦ (D1 t).const_mul σ)
    (fun t ↦ (D2 t).const_mul σ)
    (fun t ↦ by rw [abs_mul, hσ, one_mul]; exact hK2 t) x y
  have h1 : σ * f x ≤ |f x| := (le_abs_self _).trans_eq (by rw [abs_mul, hσ, one_mul])
  have h2 : -(2 * Real.pi * √η * r) ≤ σ * f' y * (x - y) := by
    refine (abs_le.1 ?_).1
    rw [abs_mul, abs_mul, hσ, one_mul]
    exact mul_le_mul hf'y hxy (abs_nonneg _) (by positivity)
  have h3 : Real.pi ^ 2 * (x - y) ^ 2 ≤ Real.pi ^ 2 * r ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact sq_le_sq.2 (by rwa [abs_of_pos hr0])
  linarith

/-- The contribution of an interval of length `2 / √p` on which `|f| ≥ 1 - defect p`. -/
private lemma rpow_le_setIntegral_of_near {f : ℝ → ℝ} {p y : ℝ} (hf : Continuous f) (hp4 : 4 ≤ p)
    (hu : defect p ≤ 1 / 2) (hpu : 2 * (p * defect p) ≤ Real.log p / 3)
    (hnear : ∀ x ∈ Icc (y - 1 / √p) (y + 1 / √p), 1 - defect p ≤ |f x|) :
    p ^ (-(5 / 6 : ℝ)) ≤ ∫ x in Ioc (y - 1 / √p) (y + 1 / √p), |f x| ^ p := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < 1 / √p := by positivity
  have hFc : Continuous fun x ↦ |f x| ^ p := hf.abs.rpow_const fun _ ↦ Or.inr hp0.le
  have hFnear : ∀ x ∈ Icc (y - 1 / √p) (y + 1 / √p), p ^ (-(1 / 3 : ℝ)) ≤ |f x| ^ p := by
    intro x hx
    have hu0 : 0 ≤ defect p := defect_nonneg (by linarith)
    have h1u : 0 < 1 - defect p := by linarith
    refine le_trans ?_ (Real.rpow_le_rpow h1u.le (hnear x hx) hp0.le)
    rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos h1u, Real.exp_le_exp]
    have h2 := Real.one_sub_inv_le_log_of_pos h1u
    have h3 : -(2 * defect p) ≤ 1 - (1 - defect p)⁻¹ := by
      have e : 1 - (1 - defect p)⁻¹ = -(defect p / (1 - defect p)) := by
        field_simp
        ring
      rw [e, neg_le_neg_iff, div_le_iff₀ h1u]
      nlinarith [mul_nonneg hu0 (show 0 ≤ 1 - 2 * defect p by linarith)]
    have h4 := mul_le_mul_of_nonneg_right (h3.trans h2) hp0.le
    linarith
  have h1 : ∫ _ in (y - 1 / √p)..(y + 1 / √p), p ^ (-(1 / 3 : ℝ)) ≤
      ∫ x in (y - 1 / √p)..(y + 1 / √p), |f x| ^ p :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hFc.intervalIntegrable _ _) hFnear
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_of_le (by linarith)] at h1
  refine le_trans ?_ h1
  have e : p ^ (-(5 / 6 : ℝ)) = 1 / √p * p ^ (-(1 / 3 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, one_div (p ^ (1 / 2 : ℝ)), ← Real.rpow_neg hp0.le,
      ← Real.rpow_add hp0]
    norm_num
  have h2 : 0 ≤ p ^ (-(1 / 3 : ℝ)) := by positivity
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) h2

/-- The contribution of the central interval when `|f| ≥ cos π x` there. -/
private lemma sqrt_le_setIntegral_of_cos_le {f : ℝ → ℝ} {p : ℝ} (hf : Continuous f) (hp : 1 ≤ p)
    (hcos : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), Real.cos (Real.pi * x) ≤ |f x|) :
    √(2 / (Real.pi * (p + 1))) ≤ ∫ x in Ioc (-(1 / 2)) (1 / 2), |f x| ^ p := by
  have hp0 : 0 ≤ p := by linarith
  refine (sqrt_le_integral_cos_rpow hp).trans ?_
  rw [← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_cos_rpow hp0).intervalIntegrable _ _)
    ((hf.abs.rpow_const fun _ ↦ Or.inr hp0).intervalIntegrable _ _) fun x hx ↦ ?_
  exact Real.rpow_le_rpow (cos_pi_mul_nonneg hx) (hcos x hx) hp0

/-- The far interval pays for the loss of the central one and gives the gain `log p / p`. -/
private lemma sqrt_two_div_mul_add_le_rpow {p : ℝ} (hp : 1 ≤ p)
    (hpow : Real.log p + 1 / 2 ≤ p ^ (2 / 3 : ℝ)) :
    √(2 / (Real.pi * p)) * (1 / (2 * p) + Real.log p / p) ≤ p ^ (-(5 / 6 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have hpi := Real.pi_pos
  have h1 : √(2 / (Real.pi * p)) ≤ p ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hp0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [← one_div, div_le_div_iff₀ (by positivity) hp0]
    nlinarith [Real.pi_gt_three]
  have h2 : 1 / (2 * p) + Real.log p / p = (Real.log p + 1 / 2) * p⁻¹ := by
    field_simp
    ring
  have h3 : p ^ (-(5 / 6 : ℝ)) = p ^ (-(1 / 2 : ℝ)) * (p ^ (2 / 3 : ℝ) * p⁻¹) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hp0, ← Real.rpow_add hp0]
    norm_num
  rw [h2, h3]
  have h4 : 0 ≤ (Real.log p + 1 / 2) * p⁻¹ := by
    have := Real.log_nonneg hp
    positivity
  exact mul_le_mul h1 (mul_le_mul_of_nonneg_right hpow (by positivity)) h4 (by positivity)

/-- **Case 2** of the upper bound: `|f'|` is almost `π` somewhere. -/
private lemma le_integral_case_two {f f' f'' : ℝ → ℝ} {p x₀ : ℝ}
    (D1 : ∀ x, HasDerivAt f (f' x) x) (D2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hK2 : ∀ x, |f'' x| ≤ Real.pi ^ 2) (hfb : ∀ x, |f x| ≤ 1)
    (hDS : ∀ x, |f' x| ^ 2 + Real.pi ^ 2 * |f x| ^ 2 ≤ Real.pi ^ 2)
    (hsum : HasSum (fun n : ℤ ↦ 4 / Real.pi * (-1) ^ n / (2 * n + 1) ^ 2 *
      f (x₀ + n + 1 / 2)) (f' x₀))
    (hcos : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), Real.cos (Real.pi * x) ≤ |f x|)
    (hx₀ : Real.pi - (Real.log p / (16 * p) + 1 / p) ≤ |f' x₀|) (hp4 : 4 ≤ p)
    (hpow : Real.log p + 1 / 2 ≤ p ^ (2 / 3 : ℝ)) (hu : defect p ≤ 1 / 2)
    (hpu : 2 * (p * defect p) ≤ Real.log p / 3) (hFi : Integrable fun x ↦ |f x| ^ p) :
    √(2 / (Real.pi * p)) * (1 + 1 / (64 * Real.pi) * (Real.log p / p)) ≤ ∫ x, |f x| ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hpi := Real.pi_pos
  have hF0 : ∀ x, 0 ≤ |f x| ^ p := fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (D1 x).continuousAt
  set L := Real.log p / p
  have hL0 : 0 ≤ L := div_nonneg (Real.log_nonneg hp1) hp0.le
  have hsqrt := sqrt_two_div_mul_le hp1
  set η := Real.log p / (16 * p) + 1 / p
  have hη0 : 0 < η := by
    have := Real.log_nonneg hp1
    positivity
  obtain ⟨y, hy1, hy2⟩ := exists_far_point hsum hfb hη0 hx₀
  set r := 1 / √p
  have hr0 : 0 < r := by positivity
  have hr2 : r ≤ 1 / 2 := by
    have h1 : 2 ≤ √p := Real.le_sqrt_of_sq_le (by linarith)
    exact one_div_le_one_div_of_le two_pos h1
  have hu_def : defect p = 2 * η + 2 * Real.pi * √η * r + Real.pi ^ 2 * r ^ 2 / 2 := rfl
  have h2η : 2 * η ≤ 1 / 2 := by
    have h1 : 0 ≤ 2 * Real.pi * √η * r := by positivity
    have h2 : 0 ≤ Real.pi ^ 2 * r ^ 2 / 2 := by positivity
    linarith
  have hnear : ∀ x ∈ Icc (y - r) (y + r), 1 - defect p ≤ |f x| := by
    intro x hx
    have hxy : |x - y| ≤ r := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    rw [hu_def]
    exact one_sub_le_abs_of_near D1 D2 hK2 hDS hη0 (by linarith) hr0 hy2 hxy
  have hfar : p ^ (-(5 / 6 : ℝ)) ≤ ∫ x in Ioc (y - r) (y + r), |f x| ^ p :=
    rpow_le_setIntegral_of_near hfc hp4 hu hpu hnear
  have hcentral := sqrt_le_setIntegral_of_cos_le hfc hp1 hcos
  have hdisj : Disjoint (Ioc (-(1 / 2) : ℝ) (1 / 2)) (Ioc (y - r) (y + r)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rcases le_abs.1 hy1 with h | h
    · linarith [hx.2, hx'.1]
    · linarith [hx.1, hx'.2]
  have htotal : √(2 / (Real.pi * (p + 1))) + p ^ (-(5 / 6 : ℝ)) ≤ ∫ x, |f x| ^ p := by
    refine (add_le_add hcentral hfar).trans ?_
    rw [← setIntegral_union hdisj measurableSet_Ioc hFi.integrableOn hFi.integrableOn]
    exact setIntegral_le_integral hFi (.of_forall hF0)
  refine le_trans ?_ htotal
  have hgain : √(2 / (Real.pi * p)) * (1 / (2 * p) + L) ≤ p ^ (-(5 / 6 : ℝ)) :=
    sqrt_two_div_mul_add_le_rpow hp1 hpow
  have h5 : 1 / (64 * Real.pi) * L ≤ L := by
    refine mul_le_of_le_one_left hL0 ?_
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have h6 := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg (2 / (Real.pi * p)))
  linear_combination h6 + hsqrt + hgain

/-- The elementary inequality between `log p` and a power of `p` used in Case 2. -/
private lemma eventually_log_add_half_le_rpow :
    ∀ᶠ p : ℝ in atTop, Real.log p + 1 / 2 ≤ p ^ (2 / 3 : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).def
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [h, eventually_ge_atTop 1] with p hp h1
  have h2 : (1 : ℝ) ≤ p ^ (2 / 3 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  rw [Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (by positivity)] at hp
  linarith

/-- The two cases of the upper bound together, for a real function with the properties of the
extremal function: Bernstein's inequalities, M. Riesz's formula and `|f x| ≥ cos π x`. -/
private lemma le_integral_of_bernstein {f f' f'' : ℝ → ℝ} {p : ℝ}
    (D1 : ∀ x, HasDerivAt f (f' x) x) (D2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hfb : ∀ x, |f x| ≤ 1) (hf0 : f 0 = 1) (hf'0 : f' 0 = 0) (hf'b : ∀ x, |f' x| ≤ Real.pi)
    (hf''b : ∀ K : ℝ, (∀ x, |f' x| ≤ K) → ∀ x, |f'' x| ≤ Real.pi * K)
    (hDS : ∀ x, |f' x| ^ 2 + Real.pi ^ 2 * |f x| ^ 2 ≤ Real.pi ^ 2)
    (hsum : ∀ x₀, HasSum (fun n : ℤ ↦ 4 / Real.pi * (-1) ^ n / (2 * n + 1) ^ 2 *
      f (x₀ + n + 1 / 2)) (f' x₀))
    (hcos : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), Real.cos (Real.pi * x) ≤ |f x|)
    (hp4 : 4 ≤ p) (hlog : 200 ≤ Real.log p)
    (hpow : Real.log p + 1 / 2 ≤ p ^ (2 / 3 : ℝ)) (hu : defect p ≤ 1 / 2)
    (hpu : 2 * (p * defect p) ≤ Real.log p / 3) (hFi : Integrable fun x ↦ |f x| ^ p) :
    √(2 / (Real.pi * p)) * (1 + 1 / (64 * Real.pi) * (Real.log p / p)) ≤ ∫ x, |f x| ^ p := by
  have hpi := Real.pi_pos
  set L := Real.log p / p with hLdef
  have hbdd1 : BddAbove (range fun x ↦ |f' x|) := ⟨Real.pi, forall_mem_range.2 hf'b⟩
  set K1 := ⨆ x, |f' x|
  have hK1 : ∀ x, |f' x| ≤ K1 := le_ciSup hbdd1
  have hbdd2 : BddAbove (range fun x ↦ |f'' x|) := ⟨_, forall_mem_range.2 (hf''b K1 hK1)⟩
  set K2 := ⨆ x, |f'' x|
  have hK2 : ∀ x, |f'' x| ≤ K2 := le_ciSup hbdd2
  have hK21 : K2 ≤ Real.pi * K1 := ciSup_le (hf''b K1 hK1)
  have hK1pi : K1 ≤ Real.pi := ciSup_le hf'b
  have hK2pi : K2 ≤ Real.pi ^ 2 := by
    rw [sq]
    exact hK21.trans (mul_le_mul_of_nonneg_left hK1pi hpi.le)
  by_cases hcase : K2 < Real.pi ^ 2 - Real.pi * (L / 16)
  · exact le_integral_case_one D1 D2 hK2 hf0 hf'0 hp4 hlog hFi hcase
  -- Case 2: find a point where `|f'|` is almost `π`
  rw [not_lt] at hcase
  have hK1low : Real.pi - (Real.log p / (16 * p) + 1 / p) < K1 := by
    have h1 : Real.pi * (Real.pi - L / 16) ≤ Real.pi * K1 := by
      refine le_trans (le_of_eq ?_) (hcase.trans hK21)
      ring
    have h2 := le_of_mul_le_mul_left h1 hpi
    have h3 : 0 < 1 / p := by positivity
    have h4 : Real.log p / (16 * p) = L / 16 := by
      rw [hLdef]
      ring
    linarith
  obtain ⟨x₀, hx₀⟩ := exists_lt_of_lt_ciSup hK1low
  exact le_integral_case_two D1 D2 (fun x ↦ (hK2 x).trans hK2pi) hfb hDS (hsum x₀) hcos hx₀.le
    hp4 hpow hu hpu hFi

/-- The lower bound for the norm of the extremal function, which gives the upper bound for `C_p`. -/
private lemma eventually_le_normPow :
    ∀ᶠ p : ℝ in atTop, ∀ φ : ℂ → ℂ, IsExtremal p φ →
      √(2 / (Real.pi * p)) * (1 + 1 / (64 * Real.pi) * (Real.log p / p)) ≤ normPow p φ := by
  filter_upwards [eventually_log_add_half_le_rpow, eventually_ge_atTop 4,
    Real.tendsto_log_atTop.eventually_ge_atTop 200,
    tendsto_defect.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_defect_le] with p hpow hp4 hlog hu hpu φ hφ
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hmem := AnalysisToolkit.mem_paleyWienerLp_iff.1 hφ.1
  obtain ⟨hd, ht, -⟩ := hmem
  have hd1 : Differentiable ℂ (deriv φ) := hd.deriv
  have ht1 := ht.deriv hd
  -- `f = φ` on the real line, with its two derivatives
  set f : ℝ → ℝ := fun x ↦ (φ x).re with hfdef
  set f' : ℝ → ℝ := fun x ↦ (deriv φ x).re
  set f'' : ℝ → ℝ := fun x ↦ (deriv (deriv φ) x).re
  have him : ∀ x : ℝ, (φ x).im = 0 := hφ.im_ofReal_eq_zero hp0
  have hφf : ∀ x : ℝ, φ x = (f x : ℂ) := fun x ↦
    Complex.ext (by simp [hfdef]) (by simp [him x])
  have D1 : ∀ x, HasDerivAt f (f' x) x := fun x ↦ (hd x).hasDerivAt.real_of_complex
  have D2 : ∀ x, HasDerivAt f' (f'' x) x := fun x ↦ (hd1 x).hasDerivAt.real_of_complex
  have hφ' : ∀ x : ℝ, deriv φ x = (f' x : ℂ) := by
    intro x
    have h1 := (hd x).hasDerivAt.comp_ofReal
    have h2 := (D1 x).ofReal_comp
    simp only [← hφf] at h2
    exact h1.unique h2
  have hφ'' : ∀ x : ℝ, deriv (deriv φ) x = (f'' x : ℂ) := by
    intro x
    have h1 := (hd1 x).hasDerivAt.comp_ofReal
    have h2 := (D2 x).ofReal_comp
    simp only [← hφ'] at h2
    exact h1.unique h2
  have hn0 : ∀ x : ℝ, ‖φ x‖ = |f x| := fun x ↦ by rw [hφf, Complex.norm_real, Real.norm_eq_abs]
  have hn1 : ∀ x : ℝ, ‖deriv φ x‖ = |f' x| := fun x ↦ by
    rw [hφ', Complex.norm_real, Real.norm_eq_abs]
  have hn2 : ∀ x : ℝ, ‖deriv (deriv φ) x‖ = |f'' x| := fun x ↦ by
    rw [hφ'', Complex.norm_real, Real.norm_eq_abs]
  have hb : ∀ x : ℝ, ‖φ x‖ ≤ 1 := hφ.norm_ofReal_le_one hp0
  have hfb : ∀ x, |f x| ≤ 1 := fun x ↦ hn0 x ▸ hb x
  have hf0 : f 0 = 1 := by simp [hfdef, hφ.2.1]
  have hf'0 : f' 0 = 0 := by
    have heven : f = fun x ↦ f (-x) := by
      funext x
      simp only [hfdef, Complex.ofReal_neg, hφ.even hp1]
    have h1 : HasDerivAt f (-f' 0) 0 := by
      have h := (D1 (-0)).comp (0 : ℝ) (hasDerivAt_neg 0)
      rw [neg_zero, mul_neg_one] at h
      rw [heven]
      exact h
    have := (D1 0).unique h1
    linarith
  have hFn : (fun x ↦ |f x| ^ p) = fun x : ℝ ↦ ‖φ x‖ ^ p := by
    funext x
    simp only [hn0]
  have hFi : Integrable fun x ↦ |f x| ^ p := hFn ▸ integrable_norm_rpow_of_mem_PW hp0 hφ.1
  have hnorm : normPow p φ = ∫ x, |f x| ^ p := by rw [normPow, hFn]
  rw [hnorm]
  have hf'b : ∀ x, |f' x| ≤ Real.pi := fun x ↦ by
    have := norm_deriv_le hd ht hb x
    rwa [mul_one, hn1] at this
  have hf''b : ∀ K : ℝ, (∀ x, |f' x| ≤ K) → ∀ x, |f'' x| ≤ Real.pi * K := fun K hK x ↦ by
    have := norm_deriv_le hd1 ht1 (fun y ↦ (hn1 y).le.trans (hK y)) x
    rwa [hn2] at this
  have hsum : ∀ x₀, HasSum (fun n : ℤ ↦ 4 / Real.pi * (-1) ^ n / (2 * n + 1) ^ 2 *
      f (x₀ + n + 1 / 2)) (f' x₀) := fun x₀ ↦ by
    have h := Complex.hasSum_re (hasSum_riesz hd ht hb x₀)
    simp only [Complex.re_ofReal_mul] at h
    exact h
  have hDS : ∀ x, |f' x| ^ 2 + Real.pi ^ 2 * |f x| ^ 2 ≤ Real.pi ^ 2 := by
    intro x
    have h := sq_deriv_add_sq_le hd ht him hb x
    rwa [hn1, hn0, one_pow, mul_one] at h
  have hcos : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), Real.cos (Real.pi * x) ≤ |f x| := by
    intro x hx
    have h := norm_mul_cos_le_norm hd ht him (ξ := 0) (x := x)
      (fun t ↦ by rw [Complex.ofReal_zero, hφ.2.1, norm_one]; exact hb t)
      (by rw [sub_zero]; exact abs_le.2 hx)
    rwa [Complex.ofReal_zero, hφ.2.1, norm_one, one_mul, sub_zero, hn0] at h
  exact le_integral_of_bernstein D1 D2 hfb hf0 hf'0 hf'b hf''b hDS hsum hcos hp4 hlog hpow hu
    hpu hFi

/-! ### The lower bound for `C_p` -/

/-- The integral of `|sin|^p` over an interval of length `1`. -/
private lemma integral_abs_sin_rpow {p : ℝ} (α : ℝ) (j : ℕ) :
    ∫ x in (α + j)..(α + j + 1), |Real.sin (Real.pi * (α - x))| ^ p =
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.cos (Real.pi * x) ^ p := by
  have hper : Function.Periodic (fun t : ℝ ↦ |Real.sin (Real.pi * t)| ^ p) 1 := by
    intro t
    simp only [mul_add, mul_one, Real.sin_add_pi, abs_neg]
  have h1 : ∫ x in (α + j)..(α + j + 1), |Real.sin (Real.pi * (α - x))| ^ p =
      ∫ t in (-(j : ℝ) - 1)..(-(j : ℝ) - 1 + 1), |Real.sin (Real.pi * t)| ^ p := by
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ |Real.sin (Real.pi * t)| ^ p)]
    congr 1 <;> ring
  have h2 : ∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + 1), |Real.sin (Real.pi * x)| ^ p =
      ∫ t in (0 : ℝ)..1, |Real.sin (Real.pi * t)| ^ p := by
    rw [hper.intervalIntegral_add_eq (-(1 / 2)) 0, zero_add]
  have h3 : ∫ t in (0 : ℝ)..1, |Real.sin (Real.pi * t)| ^ p =
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.cos (Real.pi * x) ^ p := by
    have h := intervalIntegral.integral_comp_add_right (a := -(1 / 2)) (b := 1 / 2)
      (fun t : ℝ ↦ |Real.sin (Real.pi * t)| ^ p) (1 / 2)
    rw [show (-(1 / 2) : ℝ) + 1 / 2 = 0 by norm_num,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hx
    rw [mul_add, mul_one_div, Real.sin_add_pi_div_two, abs_of_nonneg (cos_pi_mul_nonneg hx)]
  rw [h1, hper.intervalIntegral_add_eq _ (-(1 / 2)), h2, h3]

/-- A bound for the partial sums of `∑_{j ≥ 2} j ^ (-s)`, `s ≥ 2`, by telescoping. -/
private lemma sum_add_two_rpow_neg_le {s : ℝ} (hs2 : 2 ≤ s) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 2) ^ (-s) ≤ 4 * (2 : ℝ) ^ (-s) := by
  have hterm : ∀ j : ℕ, ((j : ℝ) + 2) ^ (-s) ≤
      4 * (2 : ℝ) ^ (-s) * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
    intro j
    have h1 : ((j : ℝ) + 2) ^ (-s) = ((j : ℝ) + 2) ^ (-(s - 2)) * (((j : ℝ) + 2) ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]
      congr 1
      push_cast
      ring
    have h2 : ((j : ℝ) + 2) ^ (-(s - 2)) ≤ 4 * (2 : ℝ) ^ (-s) := by
      refine (Real.rpow_le_rpow_of_nonpos two_pos (by linarith) (by linarith)).trans_eq ?_
      rw [show -(s - 2) = -s + 2 by ring, Real.rpow_add two_pos, Real.rpow_two]
      ring
    have h3 : (((j : ℝ) + 2) ^ 2)⁻¹ ≤ 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
      have e : 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) = (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ := by
        field_simp
        ring
      rw [e]
      refine inv_anti₀ (by positivity) ?_
      nlinarith
    rw [h1]
    exact mul_le_mul h2 h3 (by positivity) (by positivity)
  have htel := Finset.sum_range_sub' (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) N
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, div_one, add_assoc,
    one_add_one_eq_two] at htel
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
  rw [← Finset.mul_sum, htel]
  refine mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

/-- The integral of `|g_α| ^ p` over `[0, α]`, by Lemma 7.1 (c). -/
private lemma integral_norm_gammaFun_rpow_le_near {α p : ℝ} (hα : 1 / 2 ≤ α) (hp : 0 ≤ p) :
    ∫ x in (0 : ℝ)..α, ‖gammaFun α x‖ ^ p ≤
      α * ∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.cos (Real.pi * x) ^ p := by
  have hα0 : 0 < α := by linarith
  have hFc : Continuous fun x : ℝ ↦ ‖gammaFun α x‖ ^ p :=
    ((differentiable_gammaFun α).continuous.comp Complex.continuous_ofReal).norm.rpow_const
      fun _ ↦ Or.inr hp
  have hcos : Continuous fun x : ℝ ↦ Real.cos (Real.pi * x / (2 * α)) ^ p :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const _)).rpow_const
      fun _ ↦ Or.inr hp
  have h1 : ∫ x in (0 : ℝ)..α, ‖gammaFun α x‖ ^ p ≤
      ∫ x in (0 : ℝ)..α, Real.cos (Real.pi * x / (2 * α)) ^ p :=
    intervalIntegral.integral_mono_on hα0.le (hFc.intervalIntegrable _ _)
      (hcos.intervalIntegrable _ _) fun x hx ↦
        Real.rpow_le_rpow (norm_nonneg _) (norm_gammaFun_le_cos hα hx.1 hx.2) hp
  have h2 : ∫ x in (0 : ℝ)..α, Real.cos (Real.pi * x / (2 * α)) ^ p =
      2 * α * ∫ u in (0 : ℝ)..(1 / 2), Real.cos (Real.pi * u) ^ p := by
    have h := intervalIntegral.integral_comp_div (a := 0) (b := α)
      (fun u : ℝ ↦ Real.cos (Real.pi * u) ^ p) (c := 2 * α) (by positivity)
    rw [zero_div, show α / (2 * α) = 1 / 2 by field_simp, smul_eq_mul] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [mul_div_assoc]
  have h3 : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.cos (Real.pi * x) ^ p =
      2 * ∫ u in (0 : ℝ)..(1 / 2), Real.cos (Real.pi * u) ^ p := by
    have hc := continuous_cos_rpow hp
    have h4 : ∫ u in (-(1 / 2) : ℝ)..0, Real.cos (Real.pi * u) ^ p =
        ∫ u in (0 : ℝ)..(1 / 2), Real.cos (Real.pi * u) ^ p := by
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1 / 2)
        (fun u : ℝ ↦ Real.cos (Real.pi * u) ^ p)
      rw [neg_zero] at h
      rw [← h]
      simp only [mul_neg, Real.cos_neg]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), h4, two_mul]
  refine h1.trans_eq ?_
  rw [h2, h3]
  ring

/-- The integral of `|g_α| ^ p` over `[α + j, α + j + 1]`, by Lemma 7.1 (b). -/
private lemma integral_norm_gammaFun_rpow_le_piece {α p : ℝ} (hα : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hp : 0 ≤ p) (j : ℕ) :
    ∫ x in (α + j)..(α + j + 1), ‖gammaFun α x‖ ^ p ≤ ((j : ℝ) + 2) ^ (-((2 * α - 1) * p)) *
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.cos (Real.pi * x) ^ p := by
  have hα0 : 0 < α := by linarith
  have hFc : Continuous fun x : ℝ ↦ ‖gammaFun α x‖ ^ p :=
    ((differentiable_gammaFun α).continuous.comp Complex.continuous_ofReal).norm.rpow_const
      fun _ ↦ Or.inr hp
  have hsc : Continuous fun x : ℝ ↦ |Real.sin (Real.pi * (α - x))| ^ p :=
    (Real.continuous_sin.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).abs.rpow_const fun _ ↦ Or.inr hp
  rw [← integral_abs_sin_rpow α j, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith) (hFc.intervalIntegrable _ _)
    ((hsc.const_mul _).intervalIntegrable _ _) fun x hx ↦ ?_
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have hxα : α ≤ x := by linarith [hx.1]
  have hα2 : α ^ (2 * α - 1) * (α + x) ^ (-(2 * α - 1)) ≤ ((j : ℝ) + 2) ^ (-(2 * α - 1)) := by
    have h3 : α * ((j : ℝ) + 2) ≤ α + x := by
      have := mul_le_mul_of_nonneg_right hα1 hj
      linarith [hx.1]
    have h4 := Real.rpow_le_rpow_of_nonpos (by positivity) h3
      (show -(2 * α - 1) ≤ 0 by linarith)
    rw [Real.mul_rpow hα0.le (by positivity)] at h4
    have h5 : α ^ (2 * α - 1) * α ^ (-(2 * α - 1)) = 1 := by
      rw [← Real.rpow_add hα0, add_neg_cancel, Real.rpow_zero]
    calc α ^ (2 * α - 1) * (α + x) ^ (-(2 * α - 1))
        ≤ α ^ (2 * α - 1) * (α ^ (-(2 * α - 1)) * ((j : ℝ) + 2) ^ (-(2 * α - 1))) :=
          mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hα0.le _)
      _ = ((j : ℝ) + 2) ^ (-(2 * α - 1)) := by rw [← mul_assoc, h5, one_mul]
  have hgx : ‖gammaFun α x‖ ≤
      ((j : ℝ) + 2) ^ (-(2 * α - 1)) * |Real.sin (Real.pi * (α - x))| :=
    (norm_gammaFun_le_rpow_mul_abs_sin hα hxα).trans
      (mul_le_mul_of_nonneg_right hα2 (abs_nonneg _))
  refine (Real.rpow_le_rpow (norm_nonneg _) hgx hp).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (abs_nonneg _), ← Real.rpow_mul (by positivity), neg_mul]

/-- The integral of `|g_α| ^ p` over `(α, ∞)`, summing the previous bound over `j`. -/
private lemma integral_Ioi_norm_gammaFun_rpow_le {α p : ℝ} (hα : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hp : 0 ≤ p) (hs : 2 ≤ (2 * α - 1) * p)
    (hFi : Integrable fun x : ℝ ↦ ‖gammaFun α x‖ ^ p) :
    ∫ x in Ioi α, ‖gammaFun α x‖ ^ p ≤ 4 * (2 : ℝ) ^ (-((2 * α - 1) * p)) *
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.cos (Real.pi * x) ^ p := by
  have hFc : Continuous fun x : ℝ ↦ ‖gammaFun α x‖ ^ p :=
    ((differentiable_gammaFun α).continuous.comp Complex.continuous_ofReal).norm.rpow_const
      fun _ ↦ Or.inr hp
  have hlim : Tendsto (fun N : ℕ ↦ ∫ x in α..(α + N), ‖gammaFun α x‖ ^ p) atTop
      (𝓝 (∫ x in Ioi α, ‖gammaFun α x‖ ^ p)) :=
    intervalIntegral_tendsto_integral_Ioi α hFi.integrableOn
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  refine le_of_tendsto' hlim fun N ↦ ?_
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x : ℝ ↦ ‖gammaFun α x‖ ^ p) (μ := volume)
    (a := fun k : ℕ ↦ α + k) (n := N) fun k _ ↦ hFc.intervalIntegrable _ _
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, ← add_assoc] at h
  rw [← h]
  refine (Finset.sum_le_sum fun j _ ↦
    integral_norm_gammaFun_rpow_le_piece hα hα1 hp j).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_add_two_rpow_neg_le hs N)
    (intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
      Real.rpow_nonneg (cos_pi_mul_nonneg hx) _)

/-- The norm of `g_α`, `α = 1/2 + log p / (p log 4)`, which gives the lower bound for `C_p`. -/
private lemma eventually_normPow_gammaFun_le :
    ∀ᶠ p : ℝ in atTop, ∃ g ∈ PW p, g 0 = 1 ∧
      normPow p g ≤ √(2 / (Real.pi * p)) * (1 + 3 * (Real.log p / p)) := by
  filter_upwards [eventually_ge_atTop 4, Real.tendsto_log_atTop.eventually_ge_atTop 8,
    tendsto_log_div_self.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)]
    with p hp4 hlog hsmall
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2' : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set α : ℝ := 1 / 2 + Real.log p / (p * Real.log 4) with hαdef
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_two]
  have hs : (2 * α - 1) * p = Real.log p / Real.log 2 := by
    rw [hαdef, hlog4]
    field_simp
    ring
  have hs2 : 2 ≤ (2 * α - 1) * p := by
    rw [hs, le_div_iff₀ hlog2, ← hlog4]
    exact Real.log_le_log (by norm_num) hp4
  have h2s : (2 : ℝ) ^ (-((2 * α - 1) * p)) = p⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_def_of_pos two_pos, hs,
      mul_div_cancel₀ _ hlog2.ne', Real.exp_log hp0]
  have h2α : 2 * α - 1 = Real.log p / p / Real.log 2 := by
    rw [hαdef, hlog4]
    field_simp
    ring
  have hL0 : 0 ≤ Real.log p / p := div_nonneg (Real.log_nonneg hp1) hp0.le
  have hαhalf : 1 / 2 ≤ α := by
    have : 0 ≤ Real.log p / p / Real.log 2 := by positivity
    linarith
  have hα0 : 0 < α := by linarith
  have h2α2 : 2 * α - 1 ≤ 2 * (Real.log p / p) := by
    rw [h2α, div_le_iff₀ hlog2]
    nlinarith [mul_le_mul_of_nonneg_left hlog2' hL0]
  have hα1 : α ≤ 1 := by linarith
  have hg : gammaFun α ∈ PW p := gammaFun_mem_PW hp0 (by linarith)
  refine ⟨gammaFun α, hg, gammaFun_zero hα0, ?_⟩
  set F : ℝ → ℝ := fun x ↦ ‖gammaFun α x‖ ^ p with hFdef
  have hFi : Integrable F := integrable_norm_rpow_of_mem_PW hp0 hg
  have heven : ∀ x : ℝ, F |x| = F x := by
    intro x
    rcases abs_choice x with h | h
    · rw [h]
    · simp only [hFdef, h, Complex.ofReal_neg, gammaFun_neg]
  have hnorm : normPow p (gammaFun α) = 2 * ∫ x in Ioi (0 : ℝ), F x := by
    rw [normPow, ← integral_comp_abs]
    exact integral_congr_ae (.of_forall fun x ↦ (heven x).symm)
  set I : ℝ := ∫ x in (-(1 / 2) : ℝ)..(1 / 2), Real.cos (Real.pi * x) ^ p
  have hnear : ∫ x in (0 : ℝ)..α, F x ≤ α * I :=
    integral_norm_gammaFun_rpow_le_near hαhalf hp0.le
  have htail : ∫ x in Ioi α, F x ≤ 4 * p⁻¹ * I :=
    h2s ▸ integral_Ioi_norm_gammaFun_rpow_le hαhalf hα1 hp0.le hs2 hFi
  have hsplit : ∫ x in Ioi (0 : ℝ), F x = (∫ x in (0 : ℝ)..α, F x) + ∫ x in Ioi α, F x :=
    (intervalIntegral.integral_interval_add_Ioi hFi.integrableOn hFi.integrableOn).symm
  have hcoef : 2 * α + 8 * p⁻¹ ≤ 1 + 3 * (Real.log p / p) := by
    have h1 : 8 * p⁻¹ ≤ Real.log p / p := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hlog (by positivity)
    linarith
  have hI1 : I ≤ √(2 / (Real.pi * p)) := integral_cos_rpow_le hp1
  have hc0 : 0 ≤ 2 * α + 8 * p⁻¹ := by positivity
  calc normPow p (gammaFun α) ≤ I * (2 * α + 8 * p⁻¹) := by
        rw [hnorm, hsplit]
        linarith
    _ ≤ √(2 / (Real.pi * p)) * (1 + 3 * (Real.log p / p)) :=
        mul_le_mul hI1 hcoef hc0 (Real.sqrt_nonneg _)

/-- **Theorem 1.2.** `-A log p/√p ≤ C_p - √(πp/2) ≤ -B log p/√p` for large `p`. -/
theorem exists_pointConst_sub_sqrt_bounds :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ p : ℝ in atTop,
      -(A * (Real.log p / √p)) ≤ pointConst p - √(Real.pi * p / 2) ∧
        pointConst p - √(Real.pi * p / 2) ≤ -(B * (Real.log p / √p)) := by
  have hpi := Real.pi_pos
  set c : ℝ := 1 / (64 * Real.pi) with hc
  refine ⟨3 * √(Real.pi / 2), √(Real.pi / 2) * (c / 2), by positivity, by positivity, ?_⟩
  filter_upwards [eventually_le_normPow, eventually_normPow_gammaFun_le, eventually_ge_atTop 1]
    with p hup hlow hp1
  have hp0 : 0 < p := by linarith
  set L := Real.log p / p with hL
  have hL0 : 0 ≤ L := div_nonneg (Real.log_nonneg hp1) hp0.le
  have hL1 : L ≤ 1 := (div_le_one hp0).2 (Real.log_le_self hp0.le)
  set S := √(2 / (Real.pi * p)) with hS
  set T := √(Real.pi * p / 2) with hT
  have hS0 : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hST : S⁻¹ = T := by rw [hS, hT, ← Real.sqrt_inv, inv_div]
  have hTS : T * S = 1 := by rw [← hST, inv_mul_cancel₀ hS0.ne']
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hTL : T * L = √(Real.pi / 2) * (Real.log p / √p) := by
    have h1 : T = √(Real.pi / 2) * √p := by
      rw [hT, ← Real.sqrt_mul (by positivity)]
      ring_nf
    have h2 : √p * √p = p := Real.mul_self_sqrt hp0.le
    have h3 : √p ≠ 0 := by positivity
    have h4 : √p * L = Real.log p / √p := by
      rw [hL]
      field_simp
      linear_combination Real.log p * h2
    rw [h1, mul_assoc, h4]
  have hC0 := pointConst_pos hp0
  constructor
  · obtain ⟨g, hg, hg0, hgn⟩ := hlow
    have h1 := norm_rpow_le_pointConst_mul hp0 hg
    rw [hg0, norm_one, Real.one_rpow] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hgn hC0.le)
    have h3 : T ≤ pointConst p * (1 + 3 * L) := by
      have h4 := mul_le_mul_of_nonneg_left h2 hT0
      have e : T * (pointConst p * (S * (1 + 3 * L))) = pointConst p * (1 + 3 * L) := by
        linear_combination pointConst p * (1 + 3 * L) * hTS
      rwa [mul_one, e] at h4
    have h5 : T * (1 - 3 * L) ≤ pointConst p := by
      rcases le_total (1 - 3 * L) 0 with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos hT0 h).trans hC0.le
      have h6 := mul_le_mul_of_nonneg_right h3 h
      have h7 : pointConst p * (1 + 3 * L) * (1 - 3 * L) ≤ pointConst p := by
        nlinarith [mul_nonneg hC0.le (sq_nonneg L)]
      exact h6.trans h7
    linear_combination h5 + 3 * hTL
  · obtain ⟨φ, hφ⟩ := exists_isExtremal hp0
    have h1 := hup φ hφ
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 := by
      rw [hc, div_le_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    have hcL : c * L ≤ 1 := by
      have := mul_le_mul hc1 hL1 hL0 zero_le_one
      rwa [one_mul] at this
    have hcL0 : 0 ≤ c * L := mul_nonneg hc0.le hL0
    have h2 : pointConst p ≤ (S * (1 + c * L))⁻¹ := by
      rw [hφ.pointConst_eq hp0]
      exact inv_anti₀ (mul_pos hS0 (by linarith)) h1
    have h3 : (S * (1 + c * L))⁻¹ ≤ T * (1 - c * L / 2) := by
      rw [mul_inv, hST]
      refine mul_le_mul_of_nonneg_left ?_ hT0
      rw [← one_div, div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg hcL0 (sub_nonneg.2 hcL)]
    linear_combination h2 + h3 + (-(c / 2)) * hTL

end PointEval
