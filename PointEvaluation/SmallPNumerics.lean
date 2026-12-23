/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The numerical inequalities of Theorem 1.3 (b)

The integrals of Theorems 7.5 (with `q = 9/5`) and 7.6 (with `γ = 1`) are bounded by integrals of
polynomials with rational coefficients.
-/

public section

open MeasureTheory Set
open scoped Nat

namespace PointEval

/-! ### Taylor bounds -/

/-- A function with `f 0 = 0` and nonnegative derivative on `[0, ∞)` is nonnegative there. -/
private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : f 0 = 0) (h : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ ↦ (hf y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hf y).hasDerivWithinAt) fun y hy ↦ h y (interior_subset hy)
  exact h0 ▸ hm self_mem_Ici hx hx

/-- The Taylor polynomial of degree `< n` of `exp (-y)`. -/
private noncomputable def expNegT (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * (y ^ k / k !)

/-- The derivative of `y ^ (k + 1) / (k + 1)!`. -/
private lemma hasDerivAt_pow_div_factorial (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ (k + 1) / (k + 1) !) (x ^ k / k !) x := by
  refine ((hasDerivAt_pow (k + 1) x).div_const _).congr_deriv ?_
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

/-- The derivative of the Taylor polynomial of `exp (-y)`. -/
private lemma hasDerivAt_expNegT (n : ℕ) (x : ℝ) :
    HasDerivAt (expNegT (n + 1)) (-expNegT n x) x := by
  have e : expNegT (n + 1) = fun y : ℝ ↦
      (∑ k ∈ Finset.range n, (-1) ^ (k + 1) * (y ^ (k + 1) / (k + 1) !)) + 1 := by
    funext y
    simp [expNegT, Finset.sum_range_succ']
  rw [e]
  refine ((HasDerivAt.fun_sum fun k _ ↦
    (hasDerivAt_pow_div_factorial k x).const_mul _).add_const 1).congr_deriv ?_
  simp [expNegT, pow_succ, Finset.sum_neg_distrib]

/-- The Taylor polynomials of `exp (-x)` lie alternately below and above it for `x ≥ 0`. -/
private lemma expNeg_taylor (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1) ^ n * (Real.exp (-x) - expNegT n x) := by
  induction n generalizing x with
  | zero => simpa [expNegT] using (Real.exp_pos _).le
  | succ n ih =>
    refine nonneg_of_hasDerivAt_nonneg
      (f := fun y ↦ (-1) ^ (n + 1) * (Real.exp (-y) - expNegT (n + 1) y))
      (f' := fun y ↦ (-1) ^ n * (Real.exp (-y) - expNegT n y))
      (fun y ↦ ?_) ?_ (fun y hy ↦ ih hy) hx
    · refine (((hasDerivAt_neg y).exp.sub (hasDerivAt_expNegT n y)).const_mul _).congr_deriv ?_
      rw [pow_succ]
      ring
    · simp [expNegT, Finset.sum_range_succ']

/-- The Taylor polynomial of the cosine with `n` terms. -/
private noncomputable def cosT (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * (x ^ (2 * k) / (2 * k) !)

/-- The Taylor polynomial of the sine with `n` terms. -/
private noncomputable def sinT (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * (x ^ (2 * k + 1) / (2 * k + 1) !)

/-- The derivative of the Taylor polynomial of the sine. -/
private lemma hasDerivAt_sinT (n : ℕ) (x : ℝ) : HasDerivAt (sinT n) (cosT n x) x :=
  HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow_div_factorial (2 * k) x).const_mul _

/-- The derivative of the Taylor polynomial of the cosine. -/
private lemma hasDerivAt_cosT (n : ℕ) (x : ℝ) : HasDerivAt (cosT (n + 1)) (-sinT n x) x := by
  have e : cosT (n + 1) = fun y : ℝ ↦
      (∑ k ∈ Finset.range n, (-1) ^ (k + 1) * (y ^ (2 * k + 1 + 1) / (2 * k + 1 + 1) !)) + 1 := by
    funext y
    simp [cosT, Finset.sum_range_succ', mul_add]
  rw [e]
  refine ((HasDerivAt.fun_sum fun k _ ↦
    (hasDerivAt_pow_div_factorial (2 * k + 1) x).const_mul _).add_const 1).congr_deriv ?_
  simp [sinT, pow_succ, Finset.sum_neg_distrib]

/-- The Taylor polynomials of `cos` and `sin` bound them alternately on `[0, ∞)`. -/
private lemma cos_sin_taylor (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1) ^ (n + 1) * (Real.cos x - cosT (n + 1) x) ∧
      0 ≤ (-1) ^ (n + 1) * (Real.sin x - sinT (n + 1) x) := by
  have hsin : ∀ m : ℕ, (∀ y : ℝ, 0 ≤ y → 0 ≤ (-1) ^ m * (Real.cos y - cosT m y)) →
      ∀ y : ℝ, 0 ≤ y → 0 ≤ (-1) ^ m * (Real.sin y - sinT m y) := fun m h y hy ↦
    nonneg_of_hasDerivAt_nonneg (f := fun z ↦ (-1) ^ m * (Real.sin z - sinT m z))
      (fun z ↦ ((Real.hasDerivAt_sin z).sub (hasDerivAt_sinT m z)).const_mul _)
      (by simp [sinT]) h hy
  have hcos : ∀ m : ℕ, ∀ y : ℝ, 0 ≤ y → 0 ≤ (-1) ^ (m + 1) * (Real.cos y - cosT (m + 1) y) := by
    intro m
    induction m with
    | zero =>
      intro y _
      simpa [cosT] using Real.cos_le_one y
    | succ m ih =>
      intro y hy
      refine nonneg_of_hasDerivAt_nonneg
        (f := fun z ↦ (-1) ^ (m + 2) * (Real.cos z - cosT (m + 2) z))
        (f' := fun z ↦ (-1) ^ (m + 1) * (Real.sin z - sinT (m + 1) z))
        (fun z ↦ ?_) ?_ (hsin _ ih) hy
      · refine (((Real.hasDerivAt_cos z).sub (hasDerivAt_cosT (m + 1) z)).const_mul _).congr_deriv
          ?_
        rw [pow_succ _ (m + 1)]
        ring
      · simp [cosT, Finset.sum_range_succ']
  exact ⟨hcos n x hx, hsin _ (hcos n) x hx⟩

/-! ### The upper bound for `sinc` -/

/-- The sign of the derivative of `log (sinc t) + t² / 6 + t ^ 4 / 180 + t ^ 6 / 2835`. -/
private lemma mul_cos_sub_sin_mul_nonpos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1.5708) :
    t * Real.cos t - Real.sin t * (1 - t ^ 2 / 3 - t ^ 4 / 45 - 2 * t ^ 6 / 945) ≤ 0 := by
  have hA : 0 ≤ 1 - t ^ 2 / 3 - t ^ 4 / 45 - 2 * t ^ 6 / 945 := by
    have h2 : t ^ 2 ≤ 1.5708 ^ 2 := by gcongr
    have h4 : t ^ 4 ≤ 1.5708 ^ 4 := by gcongr
    have h6 : t ^ 6 ≤ 1.5708 ^ 6 := by gcongr
    norm_num at h2 h4 h6
    linarith
  have hc : Real.cos t ≤ cosT 5 t := by
    have h := (cos_sin_taylor 4 h0).1
    norm_num at h
    linarith
  have hs : sinT 4 t ≤ Real.sin t := by
    have h := (cos_sin_taylor 3 h0).2
    norm_num at h
    linarith
  have key : t * cosT 5 t - sinT 4 t * (1 - t ^ 2 / 3 - t ^ 4 / 45 - 2 * t ^ 6 / 945) =
      -(t ^ 9 * (379 / 1814400 - t ^ 2 / 75600 + t ^ 4 / 2381400)) := by
    simp only [cosT, sinT, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  have hpos : 0 ≤ 379 / 1814400 - t ^ 2 / 75600 + t ^ 4 / 2381400 := by
    have h2 : t ^ 2 ≤ 1.5708 ^ 2 := by gcongr
    have h4 : 0 ≤ t ^ 4 := by positivity
    norm_num at h2
    linarith
  have := mul_nonneg (pow_nonneg h0 9) hpos
  nlinarith [mul_le_mul_of_nonneg_left hc h0, mul_le_mul_of_nonneg_right hs hA]

/-- `sinc t ≤ exp (-(t² / 6 + t ^ 4 / 180 + t ^ 6 / 2835))` on `[0, π / 2]`. -/
private lemma sinc_le_exp {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi / 2) :
    0 < Real.sinc t ∧
      Real.sinc t ≤ Real.exp (-(t ^ 2 / 6 + t ^ 4 / 180 + t ^ 6 / 2835)) := by
  have hpi := Real.pi_lt_d6
  have hpos : ∀ u ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < Real.sinc u := fun u hu ↦
    Real.sinc_pos (by rw [abs_of_nonneg hu.1]; linarith [hu.2, Real.pi_pos])
  refine ⟨hpos t ⟨h0, h1⟩, ?_⟩
  set F : ℝ → ℝ := fun u ↦ Real.log (Real.sinc u) + (u ^ 2 / 6 + u ^ 4 / 180 + u ^ 6 / 2835)
    with hF
  have hanti : AntitoneOn F (Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun u ↦ (Real.cos u * u - Real.sin u) / u ^ 2 / (Real.sin u / u) +
        (u / 3 + u ^ 3 / 45 + 2 * u ^ 5 / 945))
      ((Real.continuous_sinc.continuousOn.log fun u hu ↦ (hpos u hu).ne').add
        (Continuous.continuousOn (by fun_prop))) (fun u hu ↦ ?_) fun u hu ↦ ?_
    all_goals
      rw [interior_Icc] at hu
      have hu0 : 0 < u := hu.1
      have hsin : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [hu.2, Real.pi_pos])
    · have hd : HasDerivAt (fun v ↦ Real.sin v / v)
          ((Real.cos u * u - Real.sin u) / u ^ 2) u := by
        simpa using (Real.hasDerivAt_sin u).fun_div (hasDerivAt_id' u) hu0.ne'
      have hs : HasDerivAt Real.sinc ((Real.cos u * u - Real.sin u) / u ^ 2) u := by
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds hu0.ne'] with v hv
        exact Real.sinc_of_ne_zero hv
      have h := hs.log (hpos u ⟨hu0.le, hu.2.le⟩).ne'
      rw [Real.sinc_of_ne_zero hu0.ne'] at h
      have hP := (((hasDerivAt_pow 2 u).div_const 6).fun_add
        ((hasDerivAt_pow 4 u).div_const 180)).fun_add ((hasDerivAt_pow 6 u).div_const 2835)
      refine ((h.fun_add hP).congr_deriv ?_).hasDerivWithinAt
      push_cast
      ring
    · have h := mul_cos_sub_sin_mul_nonpos hu0.le (by
        have := hu.2
        norm_num
        linarith)
      have e : (Real.cos u * u - Real.sin u) / u ^ 2 / (Real.sin u / u) +
          (u / 3 + u ^ 3 / 45 + 2 * u ^ 5 / 945) =
          (u * Real.cos u - Real.sin u * (1 - u ^ 2 / 3 - u ^ 4 / 45 - 2 * u ^ 6 / 945)) /
            (u * Real.sin u) := by
        field_simp
        ring
      rw [e]
      exact div_nonpos_of_nonpos_of_nonneg h (by positivity)
  have h := hanti (left_mem_Icc.2 (by positivity)) ⟨h0, h1⟩ h0
  have h00 : F 0 = 0 := by simp [hF]
  rw [h00] at h
  rw [← Real.log_le_iff_le_exp (hpos t ⟨h0, h1⟩)]
  simp only [hF] at h
  linarith

/-! ### Integrals of even polynomials -/

/-- The polynomial with the coefficients `l`. -/
private noncomputable def hornerEval : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: l, u => a + u * hornerEval l u

/-- The integral of `x ^ (2 k) * hornerEval l (x ^ 2)` over `[0, b]`. -/
private noncomputable def hornerInt (b : ℝ) : ℕ → List ℝ → ℝ
  | _, [] => 0
  | k, a :: l => a * b ^ (2 * k + 1) / (2 * k + 1) + hornerInt b (k + 1) l

/-- Polynomials are continuous. -/
private lemma continuous_hornerEval (l : List ℝ) : Continuous (hornerEval l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact continuous_const.add (continuous_id.mul ih)

/-- The integral of an even monomial times an even polynomial. -/
private lemma integral_pow_mul_hornerEval (b : ℝ) (l : List ℝ) (k : ℕ) :
    ∫ x in (0 : ℝ)..b, x ^ (2 * k) * hornerEval l (x ^ 2) = hornerInt b k l := by
  induction l generalizing k with
  | nil => simp [hornerEval, hornerInt]
  | cons a l ih =>
    have e : ∀ x : ℝ, x ^ (2 * k) * hornerEval (a :: l) (x ^ 2) =
        a * x ^ (2 * k) + x ^ (2 * (k + 1)) * hornerEval l (x ^ 2) := fun x ↦ by
      rw [hornerEval]
      ring
    have hc := continuous_hornerEval l
    simp only [e]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ih, intervalIntegral.integral_const_mul,
      integral_pow, hornerInt, zero_pow (Nat.succ_ne_zero _), sub_zero, mul_div_assoc]
    push_cast
    ring

/-- The integral of an even polynomial over `[0, b]`. -/
private lemma integral_hornerEval (b : ℝ) (l : List ℝ) :
    ∫ x in (0 : ℝ)..b, hornerEval l (x ^ 2) = hornerInt b 0 l := by
  rw [← integral_pow_mul_hornerEval]
  simp

/-! ### The upper bound -/

/-- The polynomial in `x²` that bounds `sinc^(9/4) (π x)` on `[0, 1/2]`. -/
private noncomputable def sincPoly : List ℝ :=
  [1,
    -14804397 / 4000000,
    180206578533609 / 32000000000000,
    -602360253865059159591 / 128000000000000000000,
    6232233397251620863543521627 / 2048000000000000000000000000,
    -103947552787473234884714677456193919 / 40960000000000000000000000000000000,
    696339643702794562951411140733474655287281 / 327680000000000000000000000000000000000000,
    106826135806035687435728237516909856599631 / 163840000000000000000000000000000000000000,
    270275447479491606113896487391414460292427 / 65536000000000000000000000000000000000000,
    75370822856299833189935999161078650216753 / 16384000000000000000000000000000000000000,
    319224545680971931440759819522136284964803 / 65536000000000000000000000000000000000000,
    550946989184949043535581453993297500507951 / 163840000000000000000000000000000000000000,
    641663488705385567481774184680442724386089 / 327680000000000000000000000000000000000000,
    139378525099552182845122690361938822233 / 163840000000000000000000000000000000000,
    20249186840713311350100340284633267 / 65536000000000000000000000000000000,
    1370632748745250730891657329911 / 16384000000000000000000000000000,
    1206993627678080719225005867 / 65536000000000000000000000000,
    429199081177293825814233 / 163840000000000000000000000,
    89621196230020645089 / 327680000000000000000000]

/-- The expansion that gives the coefficients of `sincPoly`. -/
private lemma expNegT_eq_sincPoly (x : ℝ) :
    expNegT 7 (9 / 4 * (1644933 / 1000000 * x ^ 2 + 541161 / 1000000 * x ^ 4 +
      339 / 1000 * x ^ 6)) = hornerEval sincPoly (x ^ 2) := by
  simp only [expNegT, sincPoly, hornerEval, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.factorial]
  push_cast
  ring

/-- The bound of the integral of Theorem 7.5 for `q = 9/5`. -/
private lemma integral_sinc_rpow_le :
    ∫ x in (0 : ℝ)..(1 / 2), Real.sinc (Real.pi * x) ^ (9 / 4 : ℝ) ≤ 37631 / 100000 := by
  have hb : ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      Real.sinc (Real.pi * x) ^ (9 / 4 : ℝ) ≤ hornerEval sincPoly (x ^ 2) := fun x hx ↦ by
    have hx0 := hx.1
    have h := sinc_le_exp (t := Real.pi * x) (by positivity)
      (by nlinarith [hx.2, Real.pi_pos])
    have hpi := Real.pi_gt_d6
    have h2 : 1644933 / 1000000 ≤ Real.pi ^ 2 / 6 := by
      have : (3.141592 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by gcongr
      norm_num at this
      linarith
    have h4 : 541161 / 1000000 ≤ Real.pi ^ 4 / 180 := by
      have : (3.141592 : ℝ) ^ 4 ≤ Real.pi ^ 4 := by gcongr
      norm_num at this
      linarith
    have h6 : 339 / 1000 ≤ Real.pi ^ 6 / 2835 := by
      have : (3.141592 : ℝ) ^ 6 ≤ Real.pi ^ 6 := by gcongr
      norm_num at this
      linarith
    set y : ℝ := 1644933 / 1000000 * x ^ 2 + 541161 / 1000000 * x ^ 4 + 339 / 1000 * x ^ 6
      with hy
    have hy0 : 0 ≤ 9 / 4 * y := by positivity
    have hle : y ≤ (Real.pi * x) ^ 2 / 6 + (Real.pi * x) ^ 4 / 180 +
        (Real.pi * x) ^ 6 / 2835 := by
      have e : (Real.pi * x) ^ 2 / 6 + (Real.pi * x) ^ 4 / 180 + (Real.pi * x) ^ 6 / 2835 =
          Real.pi ^ 2 / 6 * x ^ 2 + Real.pi ^ 4 / 180 * x ^ 4 + Real.pi ^ 6 / 2835 * x ^ 6 := by
        ring
      rw [e, hy]
      gcongr
    have hT : Real.exp (-(9 / 4 * y)) ≤ expNegT 7 (9 / 4 * y) := by
      have h := expNeg_taylor 7 hy0
      norm_num at h ⊢
      linarith
    rw [← expNegT_eq_sincPoly, ← hy]
    refine le_trans ?_ hT
    refine (Real.rpow_le_rpow h.1.le h.2 (by norm_num)).trans ?_
    rw [← Real.exp_mul, Real.exp_le_exp]
    linarith
  have hc : Continuous fun x : ℝ ↦ Real.sinc (Real.pi * x) ^ (9 / 4 : ℝ) :=
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inr (by norm_num)
  refine (intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
    (((continuous_hornerEval _).comp (continuous_pow 2)).intervalIntegrable _ _) hb).trans ?_
  simp only [Function.comp_def]
  rw [integral_hornerEval]
  norm_num [sincPoly, hornerInt]

/-- The numerical value of the bound of Theorem 7.5 for `q = 9/5`. -/
theorem smallP_upper_numeric :
    2 ^ (9 / 5 : ℝ) / (9 / 5) *
      ((∫ x in (0 : ℝ)..(1 / 2), Real.sinc (Real.pi * x) ^ (9 / 4 : ℝ)) +
        2 ^ ((9 / 4 : ℝ) - 1) / (Real.pi ^ (9 / 4 : ℝ) * ((9 / 4 : ℝ) - 1))) ^
          ((9 / 5 : ℝ) - 1) ≤ 1.149 := by
  have hpi := Real.pi_gt_d6
  have hpow4 : ∀ (a r : ℝ), 0 ≤ a → (a ^ (r / 4)) ^ 4 = a ^ r := fun a r ha ↦ by
    rw [← Real.rpow_mul_natCast ha]
    norm_num
  have hβ : (2 : ℝ) ^ (5 / 4 : ℝ) / Real.pi ^ (9 / 4 : ℝ) ≤ 18101 / 100000 := by
    refine le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) ?_
    rw [div_pow, hpow4 2 5 zero_le_two, hpow4 _ 9 Real.pi_nonneg, Real.rpow_ofNat,
      Real.rpow_ofNat, div_le_iff₀ (by positivity)]
    have : (3.141592 : ℝ) ^ 9 ≤ Real.pi ^ 9 := by gcongr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))
    norm_num
  have hI := integral_sinc_rpow_le
  have hI0 : 0 ≤ ∫ x in (0 : ℝ)..(1 / 2), Real.sinc (Real.pi * x) ^ (9 / 4 : ℝ) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ Real.rpow_nonneg ?_ _
    exact (sinc_le_exp (by have := hx.1; positivity)
      (by nlinarith [hx.2, Real.pi_pos])).1.le
  set I := ∫ x in (0 : ℝ)..(1 / 2), Real.sinc (Real.pi * x) ^ (9 / 4 : ℝ)
  rw [show (9 / 4 : ℝ) - 1 = 5 / 4 by norm_num, show (9 / 5 : ℝ) - 1 = 4 / 5 by norm_num,
    ← div_div]
  set β := (2 : ℝ) ^ (5 / 4 : ℝ) / Real.pi ^ (9 / 4 : ℝ)
  set X := I + β / (5 / 4) with hX
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X ≤ 521118 / 1000000 := by
    rw [hX]
    linarith
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
  have e1 : ((2 : ℝ) ^ (9 / 5 : ℝ)) ^ 5 = 2 ^ 9 := by
    rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_natCast 2 9]
    norm_num
  have e2 : (X ^ (4 / 5 : ℝ)) ^ 5 = X ^ 4 := by
    rw [← Real.rpow_mul_natCast hX0, ← Real.rpow_natCast X 4]
    norm_num
  rw [mul_pow, div_pow, e1, e2]
  have h4 : X ^ 4 ≤ (521118 / 1000000) ^ 4 := by gcongr
  refine le_trans (mul_le_mul_of_nonneg_left h4 (by positivity)) ?_
  norm_num

/-! ### The series of `(1 - x) log (1 - x) + (1 + x) log (1 + x)` -/

/-- The series of `(1 - x) log (1 - x) + (1 + x) log (1 + x)`. -/
private lemma hasSum_mul_log_add {x : ℝ} (h : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ (2 * n + 2) / ((n + 1) * (2 * n + 1)))
      ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x)) := by
  have hx := abs_lt.1 h
  have h2 : |x ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) h two_ne_zero
  have e : (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) =
      x * (Real.log (1 + x) - Real.log (1 - x)) - -Real.log (1 - x ^ 2) := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
      Real.log_mul (by linarith [hx.2]) (by linarith [hx.1])]
    ring
  rw [e]
  refine (((Real.hasSum_log_sub_log_of_abs_lt_one h).mul_left x).sub
    (Real.hasSum_pow_div_log_of_abs_lt_one h2)).congr_fun fun n ↦ ?_
  have : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The series of `((1 - x) log (1 - x) - (1 + x) log (1 + x)) / x + 2`. -/
private lemma hasSum_mul_log_sub {x : ℝ} (h : |x| < 1) (h0 : x ≠ 0) :
    HasSum (fun n : ℕ ↦ x ^ (2 * n + 2) / ((n + 1) * (2 * n + 3)))
      (((1 - x) * Real.log (1 - x) - (1 + x) * Real.log (1 + x)) / x + 2) := by
  have hx := abs_lt.1 h
  have h2 : |x ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) h two_ne_zero
  have hA := (Real.hasSum_log_sub_log_of_abs_lt_one h).mul_left x⁻¹
  have hB := Real.hasSum_pow_div_log_of_abs_lt_one h2
  have hA' := (hasSum_nat_add_iff' 1).2 hA
  have e : ((1 - x) * Real.log (1 - x) - (1 + x) * Real.log (1 + x)) / x + 2 =
      -Real.log (1 - x ^ 2) - (x⁻¹ * (Real.log (1 + x) - Real.log (1 - x)) -
        ∑ i ∈ Finset.range 1, x⁻¹ * (2 * (1 / (2 * (i : ℝ) + 1)) * x ^ (2 * i + 1))) := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
      Real.log_mul (by linarith [hx.2]) (by linarith [hx.1])]
    simp
    field_simp
    ring
  rw [e]
  refine (hB.sub hA').congr_fun fun n ↦ ?_
  have : (n + 1 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-! ### The first integral -/

/-- The polynomial in `x²` that bounds the integrand on `(0, 1)`. -/
private noncomputable def aPoly : List ℝ :=
  [1,
    -1,
    1 / 3,
    -1 / 15,
    1 / 315,
    2 / 105,
    -257 / 28350,
    421 / 226800,
    -5933 / 38102400,
    10667 / 190512000,
    152209 / 571536000,
    74159 / 1143072000,
    76574933 / 1440270720000,
    5828117 / 240045120000,
    4550347 / 480090240000,
    40189141 / 9001692000000,
    510984511 / 336063168000000,
    83951153 / 168031584000000,
    191733289 / 1260236880000000,
    4068779 / 112021056000000,
    347677 / 41821194240000,
    6743 / 4182119424000,
    43 / 185871974400,
    1 / 30978662400,
    1 / 346961018880]

/-- The expansion that gives the coefficients of `aPoly`. -/
private lemma expNegT_eq_aPoly (x : ℝ) :
    expNegT 7 (x ^ 2 + x ^ 4 / 6 + x ^ 6 / 15 + x ^ 8 / 28) = hornerEval aPoly (x ^ 2) := by
  simp only [expNegT, aPoly, hornerEval, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.factorial]
  push_cast
  ring

/-- The bound of the integral of Theorem 7.6 over `(0, 1)`. -/
private lemma integral_first_le :
    ∫ x in Ioo (0 : ℝ) 1, ((1 - x) ^ (1 * (1 - x)) * (1 + x) ^ (1 * (1 + x)))⁻¹ ≤
      hornerInt 1 0 aPoly := by
  rw [← integral_hornerEval, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have hc : Continuous fun x : ℝ ↦ hornerEval aPoly (x ^ 2) :=
    (continuous_hornerEval _).comp (continuous_pow 2)
  refine integral_mono_of_nonneg ?_ (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_
  all_goals refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
  all_goals
    have h1 : 0 < 1 - x := by linarith [hx.2]
    have h2 : 0 < 1 + x := by linarith [hx.1]
  · exact inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _))
  have hs := sum_le_hasSum (Finset.range 4) (fun n _ ↦ by
    have : (0 : ℝ) ≤ x ^ (2 * n + 2) := by rw [pow_add, pow_mul]; positivity
    positivity) (hasSum_mul_log_add (x := x) (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩))
  have e : ∑ n ∈ Finset.range 4, x ^ (2 * n + 2) / ((n + 1) * (2 * n + 1) : ℝ) =
      x ^ 2 + x ^ 4 / 6 + x ^ 6 / 15 + x ^ 8 / 28 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  rw [e] at hs
  set y := x ^ 2 + x ^ 4 / 6 + x ^ 6 / 15 + x ^ 8 / 28 with hy
  have hy0 : 0 ≤ y := by positivity
  have hT : Real.exp (-y) ≤ expNegT 7 y := by
    have h := expNeg_taylor 7 hy0
    norm_num at h
    linarith
  dsimp only
  rw [← expNegT_eq_aPoly, ← hy]
  refine le_trans ?_ hT
  rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, ← Real.exp_add, ← Real.exp_neg,
    Real.exp_le_exp]
  linarith

/-! ### The second integral -/

/-- The polynomial in `s²` that bounds the integrand on `(1, ∞)` after `x = 1 / s`. -/
private noncomputable def bPoly : List ℝ :=
  [1,
    1 / 3,
    7 / 45,
    247 / 2835,
    74639 / 1360800,
    76561 / 615600,
    77844269 / 1809864000,
    21559213 / 1085918400,
    52068857 / 4826304000,
    10706009 / 1689206400,
    560075587 / 72213573600,
    529641481 / 192569529600,
    12604717267 / 9705504291840,
    1312087309 / 2079750919680,
    466045199 / 1386500613120,
    339745733 / 1129007642112,
    5990060999 / 54192366821376,
    912059 / 26881134336,
    3545 / 248899392,
    5 / 740772,
    5 / 781926]

/-- The polynomial that bounds the exponent in the second integral. -/
private noncomputable def bExp (x : ℝ) : ℝ :=
  x ^ 2 / 3 + x ^ 4 / 10 + x ^ 6 / 21 + x ^ 8 / 36 + 2 / 19 * x ^ 10

/-- The expansion that gives the coefficients of `bPoly`. -/
private lemma expT_eq_bPoly (x : ℝ) :
    (∑ m ∈ Finset.range 4, bExp x ^ m / m !) + bExp x ^ 4 * ((4 : ℕ) + 1) / ((4 : ℕ) ! * (4 : ℕ)) =
      hornerEval bPoly (x ^ 2) := by
  simp only [bExp, bPoly, hornerEval, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.factorial]
  push_cast
  ring

/-- A telescoping bound for the tail of the second series. -/
private lemma sum_tail_le (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 5) * (2 * n + 11)) ≤
      2 / 19 - 2 / (4 * N + 19) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h : (1 : ℝ) / ((N + 5) * (2 * N + 11)) ≤
        2 / (4 * N + 19) - 2 / (4 * (N + 1 : ℕ) + 19) := by
      have e : 2 / (4 * (N : ℝ) + 19) - 2 / (4 * (N + 1 : ℕ) + 19) =
          8 / ((4 * N + 19) * (4 * N + 23)) := by
        push_cast
        rw [show 4 * ((N : ℝ) + 1) + 19 = 4 * N + 23 by ring]
        field_simp
        ring
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    linarith

/-- The second series is at most the polynomial `bExp`. -/
private lemma odd_sum_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ((1 - x) * Real.log (1 - x) - (1 + x) * Real.log (1 + x)) / x + 2 ≤ bExp x := by
  have h := hasSum_mul_log_sub (x := x) (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩) hx.1.ne'
  have h' := (hasSum_nat_add_iff' 4).2 h
  have e : ∑ n ∈ Finset.range 4, x ^ (2 * n + 2) / ((n + 1) * (2 * n + 3) : ℝ) =
      x ^ 2 / 3 + x ^ 4 / 10 + x ^ 6 / 21 + x ^ 8 / 36 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  rw [e] at h'
  have hx0 := hx.1.le
  have htail := Real.tsum_le_of_sum_range_le (c := 2 / 19 * x ^ 10)
    (f := fun n : ℕ ↦ x ^ (2 * (n + 4) + 2) / (((n + 4 : ℕ) + 1) * (2 * (n + 4 : ℕ) + 3)))
    (fun n ↦ by positivity) fun N ↦ by
      have hle : ∀ n : ℕ, x ^ (2 * (n + 4) + 2) / (((n + 4 : ℕ) + 1) * (2 * (n + 4 : ℕ) + 3)) ≤
          x ^ 10 * (1 / ((n + 5) * (2 * n + 11))) := fun n ↦ by
        rw [mul_one_div]
        push_cast
        rw [show ((n : ℝ) + 4 + 1) * (2 * ((n : ℝ) + 4) + 3) = (n + 5) * (2 * n + 11) by ring]
        gcongr ?_ / _
        exact pow_le_pow_of_le_one hx0 hx.2.le (by omega)
      refine (Finset.sum_le_sum fun n _ ↦ hle n).trans ?_
      rw [← Finset.mul_sum, mul_comm (2 / 19 : ℝ)]
      refine mul_le_mul_of_nonneg_left ((sum_tail_le N).trans ?_) (by positivity)
      exact sub_le_self _ (by positivity)
  rw [h'.tsum_eq] at htail
  unfold bExp
  linarith

/-- The bound of the integral of Theorem 7.6 over `(1, ∞)`, by `x = 1 / s`. -/
private lemma integral_second_le :
    ∫ x in Ioi (1 : ℝ), ((x - 1) ^ (1 * (1 - x)) * (1 + x) ^ (1 * (1 + x)))⁻¹ ≤
      (2.7182818283 ^ 2)⁻¹ * hornerInt 1 0 bPoly := by
  have himage : (fun s : ℝ ↦ s⁻¹) '' Ioo 0 1 = Ioi 1 := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (one_lt_inv₀ hs.1).2 hs.2
    · intro hx
      have hx0 : (0 : ℝ) < x := zero_lt_one.trans hx
      exact ⟨x⁻¹, ⟨inv_pos.2 hx0, inv_lt_one_of_one_lt₀ hx⟩, inv_inv x⟩
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (f' := fun s ↦ -(s ^ 2)⁻¹) (fun s hs ↦ (hasDerivAt_inv hs.1.ne').hasDerivWithinAt)
    inv_injective.injOn, ← integral_hornerEval, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  have hc : Continuous fun x : ℝ ↦ (2.7182818283 ^ 2)⁻¹ * hornerEval bPoly (x ^ 2) :=
    continuous_const.mul ((continuous_hornerEval _).comp (continuous_pow 2))
  refine integral_mono_of_nonneg ?_ (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_
  all_goals refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
  all_goals
    have hs0 := hs.1
    have h1 : 0 < s⁻¹ - 1 := by linarith [(one_lt_inv₀ hs.1).2 hs.2]
    have h2 : 0 < 1 + s⁻¹ := by positivity
  · exact smul_nonneg (abs_nonneg _)
      (inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _)))
  dsimp only
  set F := ((1 - s) * Real.log (1 - s) - (1 + s) * Real.log (1 + s)) / s with hF
  have e : |(-(s ^ 2)⁻¹)| • ((s⁻¹ - 1) ^ (1 * (1 - s⁻¹)) * (1 + s⁻¹) ^ (1 * (1 + s⁻¹)))⁻¹ =
      Real.exp (-2) * Real.exp (F + 2) := by
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hs2 : 0 < 1 + s := by linarith
    have l1 : Real.log (s⁻¹ - 1) = Real.log (1 - s) - Real.log s := by
      rw [← Real.log_div hs1.ne' hs0.ne']
      congr 1
      field_simp
    have l2 : Real.log (1 + s⁻¹) = Real.log (1 + s) - Real.log s := by
      rw [← Real.log_div hs2.ne' hs0.ne']
      congr 1
      field_simp
      ring
    have l3 : (s ^ 2)⁻¹ = Real.exp (-(2 * Real.log s)) := by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hs0, sq]
    rw [abs_neg, abs_of_nonneg (by positivity), smul_eq_mul, Real.rpow_def_of_pos h1,
      Real.rpow_def_of_pos h2, ← Real.exp_add, ← Real.exp_neg, l1, l2, l3, ← Real.exp_add,
      ← Real.exp_add, Real.exp_eq_exp, hF]
    field_simp
    ring
  rw [e]
  have hb0 : 0 ≤ bExp s := by
    unfold bExp
    positivity
  have hb1 : bExp s ≤ 1 := by
    have h : ∀ n : ℕ, s ^ n ≤ 1 := fun n ↦ pow_le_one₀ hs0.le hs.2.le
    unfold bExp
    linarith [h 2, h 4, h 6, h 8, h 10]
  have hexp : Real.exp (F + 2) ≤ hornerEval bPoly (s ^ 2) := by
    rw [← expT_eq_bPoly]
    exact (Real.exp_le_exp.2 (odd_sum_le hs)).trans (Real.exp_bound' hb0 hb1 four_pos)
  have he : Real.exp (-2) ≤ (2.7182818283 ^ 2)⁻¹ := by
    rw [Real.exp_neg, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
    have := Real.exp_one_gt_d9
    gcongr
  exact mul_le_mul he hexp (Real.exp_pos _).le (by positivity)

/-- The numerical value of the bound of Theorem 7.6 for `γ = 1`. -/
theorem smallP_lower_numeric :
    1 * ((∫ x in Ioo (0 : ℝ) 1, ((1 - x) ^ (1 * (1 - x)) * (1 + x) ^ (1 * (1 + x)))⁻¹) +
      ∫ x in Ioi (1 : ℝ), ((x - 1) ^ (1 * (1 - x)) * (1 + x) ^ (1 * (1 + x)))⁻¹) ≤
        (1.13 : ℝ)⁻¹ := by
  rw [one_mul]
  refine (add_le_add integral_first_le integral_second_le).trans ?_
  norm_num [aPoly, bPoly, hornerInt]

end PointEval
