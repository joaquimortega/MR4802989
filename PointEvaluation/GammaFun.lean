/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.PSeries
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.EulerCosineProd

/-!
# The functions `g_α(z) = Γ(α)² / (Γ(α - z) Γ(α + z))` (Section 7.1)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {α x p : ℝ}

/-- The function `g_α` of (7.1). At the poles of the denominator the value is `0`. -/
noncomputable def gammaFun (α : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma α ^ 2 / (Complex.Gamma (α - z) * Complex.Gamma (α + z))

/-!
### The function `μ`

`μ(x) = log Γ(x) - (x - 1/2) log x + x - (1/2) log 2π` is the remainder in Stirling's formula. It
replaces Binet's formula (7.2): `μ` is the sum of the translates of an explicit function `ν`.
-/

/-- The remainder in Stirling's formula for `log Γ`. -/
private noncomputable def stirlingRem (x : ℝ) : ℝ :=
  Real.log (Real.Gamma x) - (x - 1 / 2) * Real.log x + x - Real.log (2 * Real.pi) / 2

/-- The difference `μ(x) - μ(x + 1)`. -/
private noncomputable def stirlingStep (x : ℝ) : ℝ := (x + 1 / 2) * Real.log (1 + 1 / x) - 1

/-- The recurrence `μ x - μ (x + 1) = ν x`. -/
private lemma stirlingRem_sub_add_one (hx : 0 < x) :
    stirlingRem x - stirlingRem (x + 1) = stirlingStep x := by
  have h1 : Real.log (1 + 1 / x) = Real.log (x + 1) - Real.log x := by
    rw [← Real.log_div (by positivity) hx.ne']
    congr 1
    field_simp
  have h2 : Real.log (Real.Gamma (x + 1)) = Real.log x + Real.log (Real.Gamma x) := by
    rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
  simp only [stirlingRem, stirlingStep, h1, h2]
  ring

/-- `ν` is nonnegative on `(0, ∞)`. -/
private lemma stirlingStep_nonneg (hx : 0 < x) : 0 ≤ stirlingStep x := by
  have h := Real.le_log_one_add_of_nonneg (x := 1 / x) (by positivity)
  have e : 2 * (1 / x) / (1 / x + 2) = 1 / (x + 1 / 2) := by
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)] at h
  unfold stirlingStep
  linarith

/-- The first derivative of `ν`. -/
private lemma hasDerivAt_stirlingStep (hx : 0 < x) :
    HasDerivAt stirlingStep (Real.log (1 + 1 / x) - (x + 1 / 2) / (x * (x + 1))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + 1 / y) (-(x ^ 2)⁻¹) x := by
    simpa only [one_div] using (hasDerivAt_inv hx.ne').const_add 1
  have h2 := (((hasDerivAt_id x).add_const (1 / 2 : ℝ)).mul
    (h1.log (by positivity))).sub_const 1
  refine h2.congr_deriv ?_
  have : x + 1 ≠ 0 := by positivity
  simp only [id_eq]
  field_simp
  ring

/-- The second derivative of `ν`. -/
private lemma hasDerivAt_deriv_stirlingStep (hx : 0 < x) :
    HasDerivAt (fun y ↦ Real.log (1 + 1 / y) - (y + 1 / 2) / (y * (y + 1)))
      (1 / (2 * (x * (x + 1)) ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + 1 / y) (-(x ^ 2)⁻¹) x := by
    simpa only [one_div] using (hasDerivAt_inv hx.ne').const_add 1
  have h2 := (hasDerivAt_id x).add_const (1 / 2 : ℝ)
  have h3 := (hasDerivAt_id x).mul ((hasDerivAt_id x).add_const (1 : ℝ))
  have : x + 1 ≠ 0 := by positivity
  have h4 := (h1.log (by positivity)).sub (h2.div h3 (by simp [hx.ne', this]))
  refine h4.congr_deriv ?_
  simp only [id_eq, Pi.mul_apply]
  field_simp
  ring

/-- `ν` is decreasing on `(0, ∞)`. -/
private lemma antitoneOn_stirlingStep : AntitoneOn stirlingStep (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun y hy ↦ (hasDerivAt_stirlingStep hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hasDerivAt_stirlingStep (interior_subset hy)).hasDerivWithinAt) fun y hy ↦ ?_
  replace hy : 0 < y := interior_subset hy
  have hy1 : (1 : ℝ) ≤ 1 + 1 / y := le_add_of_nonneg_right (by positivity)
  have h := Real.self_le_sinh_iff.2 (Real.log_nonneg hy1)
  rw [Real.sinh_log (by positivity)] at h
  have e : (1 + 1 / y - (1 + 1 / y)⁻¹) / 2 = (y + 1 / 2) / (y * (y + 1)) := by
    have : y + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [e] at h
  linarith

/-- `ν` is convex on `(0, ∞)`. -/
private lemma convexOn_stirlingStep : ConvexOn ℝ (Ioi 0) stirlingStep := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (f' := fun y ↦ Real.log (1 + 1 / y) - (y + 1 / 2) / (y * (y + 1)))
    (f'' := fun y ↦ 1 / (2 * (y * (y + 1)) ^ 2))
    (fun y hy ↦ (hasDerivAt_stirlingStep hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hasDerivAt_stirlingStep (interior_subset hy)).hasDerivWithinAt)
    (fun y hy ↦ (hasDerivAt_deriv_stirlingStep (interior_subset hy)).hasDerivWithinAt)
    fun y _ ↦ by positivity

/-- `log Γ (x + n)` from the functional equation of `Γ`. -/
private lemma log_Gamma_add_natCast (hx : 0 < x) (n : ℕ) :
    Real.log (Real.Gamma (x + n)) =
      Real.log (Real.Gamma x) + ∑ m ∈ Finset.range n, Real.log (x + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn : 0 < x + n := by positivity
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc x, Real.Gamma_add_one hxn.ne',
      Real.log_mul hxn.ne' (Real.Gamma_pos_of_pos hxn).ne', ih]
    ring

/-- `μ (x + n) → 0`, from Stirling's formula and the Bohr–Mollerup limit. -/
private lemma tendsto_stirlingRem_add_natCast (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ stirlingRem (x + n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (Real.Gamma x) - Real.BohrMollerup.logGammaSeq x n)
      atTop (𝓝 0) := by
    simpa using (Real.BohrMollerup.tendsto_log_gamma hx).const_sub (Real.log (Real.Gamma x))
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq n)) atTop
      (𝓝 (Real.log √Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 + x / n)) atTop (𝓝 x) :=
    (Real.tendsto_mul_log_one_add_div_atTop x).comp tendsto_natCast_atTop_atTop
  have h4 : Tendsto (fun n : ℕ ↦ Real.log (1 + x / n)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat x).const_add 1
    simpa using this.log (by norm_num)
  have h5 := (h1.add (h2.sub_const (Real.log √Real.pi))).add
    ((h3.add (h4.const_mul (x + 1 / 2))).const_sub x)
  rw [show (0 : ℝ) + (Real.log √Real.pi - Real.log √Real.pi) + (x - (x + (x + 1 / 2) * 0)) = 0 by
    ring] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by positivity
  have hxn : 0 < x + n := by positivity
  have hlog : Real.log (1 + x / n) = Real.log (x + n) - Real.log n := by
    rw [← Real.log_div hxn.ne' hn'.ne']
    congr 1
    field_simp
    ring
  have hst : Real.log (Stirling.stirlingSeq n) =
      Real.log n.factorial - (Real.log 2 + Real.log n) / 2 - n * (Real.log n - 1) := by
    rw [Stirling.stirlingSeq, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
      Real.log_mul two_ne_zero hn'.ne', Real.log_pow,
      Real.log_div hn'.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  rw [stirlingRem, log_Gamma_add_natCast hx, Real.BohrMollerup.logGammaSeq,
    Finset.sum_range_succ, hlog, hst, Real.log_sqrt Real.pi_pos.le,
    Real.log_mul two_ne_zero Real.pi_ne_zero]
  ring

/-- `μ` is the sum of the translates of `ν`. -/
private lemma hasSum_stirlingStep (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ stirlingStep (x + n)) (stirlingRem x) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦ stirlingStep_nonneg (by positivity)]
  have h : ∀ N : ℕ, ∑ n ∈ Finset.range N, stirlingStep (x + n) =
      stirlingRem x - stirlingRem (x + N) := by
    intro N
    have h' := Finset.sum_range_sub' (fun n : ℕ ↦ stirlingRem (x + n)) N
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, ← add_assoc] at h'
    rw [← h']
    exact Finset.sum_congr rfl fun n _ ↦ (stirlingRem_sub_add_one (by positivity)).symm
  simp_rw [h]
  simpa using (tendsto_stirlingRem_add_natCast hx).const_sub (stirlingRem x)

/-- `μ` is convex on `(0, ∞)`. -/
private lemma convexOn_stirlingRem : ConvexOn ℝ (Ioi 0) stirlingRem := by
  refine ⟨convex_Ioi 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have huv := convex_Ioi (0 : ℝ) hu hv ha hb hab
  refine hasSum_le (fun n ↦ ?_) (hasSum_stirlingStep huv)
    (((hasSum_stirlingStep hu).const_smul a).add ((hasSum_stirlingStep hv).const_smul b))
  have hun : u + n ∈ Ioi (0 : ℝ) := add_pos_of_pos_of_nonneg hu n.cast_nonneg
  have hvn : v + n ∈ Ioi (0 : ℝ) := add_pos_of_pos_of_nonneg hv n.cast_nonneg
  have h := convexOn_stirlingStep.2 hun hvn ha hb hab
  have e : a • (u + n) + b • (v + n) = a • u + b • v + n := by
    simp only [smul_eq_mul]
    linear_combination (n : ℝ) * hab
  rwa [e] at h

/-- The increments of a convex function on `(0, ∞)` increase. -/
private lemma stirlingRem_increment_mono {a b d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d) :
    stirlingRem (a + d) - stirlingRem a ≤ stirlingRem (b + d) - stirlingRem b := by
  rcases hd.eq_or_lt with rfl | hd
  · simp
  have hD : 0 < b + d - a := by linarith
  have hw : 0 ≤ d / (b + d - a) := by positivity
  have hw' : 0 ≤ (b - a) / (b + d - a) := div_nonneg (by linarith) hD.le
  have hs : (b - a) / (b + d - a) + d / (b + d - a) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hD.ne']
    ring
  have hbd : b + d ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith)
  have h1 := convexOn_stirlingRem.2 ha hbd hw' hw hs
  have h2 := convexOn_stirlingRem.2 ha hbd hw hw' (by rw [add_comm, hs])
  have e1 : ((b - a) / (b + d - a)) • a + (d / (b + d - a)) • (b + d) = a + d := by
    simp only [smul_eq_mul]
    field_simp
    ring
  have e2 : (d / (b + d - a)) • a + ((b - a) / (b + d - a)) • (b + d) = b := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [e1] at h1
  rw [e2] at h2
  simp only [smul_eq_mul] at h1 h2
  linear_combination h1 + h2 + (stirlingRem a + stirlingRem (b + d)) * hs

/-- The value of `μ` at `1 / 2`. -/
private lemma stirlingRem_one_half : stirlingRem (1 / 2) = 1 / 2 - Real.log 2 / 2 := by
  rw [stirlingRem, Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le,
    Real.log_mul two_ne_zero Real.pi_ne_zero]
  ring

/-- The inequality on `μ` behind Lemma 7.1 (b). -/
private lemma stirlingRem_combination_le (hα : 1 / 2 ≤ α) (hx : α ≤ x) :
    2 * stirlingRem α + stirlingRem (1 - α + x) - stirlingRem (α + x) ≤ 1 - Real.log 2 := by
  -- in `x`, the left-hand side is largest at `x = α`
  have h1 := stirlingRem_increment_mono (a := 1) (b := 1 - α + x) (d := 2 * α - 1) one_pos
    (by linarith) (by linarith)
  rw [show (1 : ℝ) + (2 * α - 1) = 2 * α by ring,
    show 1 - α + x + (2 * α - 1) = α + x by ring] at h1
  -- and then, in `α`, at `α = 1 / 2`
  have h2 := stirlingRem_increment_mono (a := 1 / 2) (b := 1 / 2 + α) (d := α - 1 / 2)
    (by norm_num) (by linarith) (by linarith)
  have h3 := stirlingRem_increment_mono (a := 1 / 2) (b := 1) (d := α - 1 / 2)
    (by norm_num) (by norm_num) (by linarith)
  rw [show (1 : ℝ) / 2 + (α - 1 / 2) = α by ring] at h2 h3
  rw [show 1 / 2 + α + (α - 1 / 2) = 2 * α by ring] at h2
  rw [show (1 : ℝ) + (α - 1 / 2) = 1 / 2 + α by ring] at h3
  have h4 := stirlingRem_one_half
  linarith

/-! ### The product formula and the bounds -/

/-- Stirling's formula for `log Γ` with remainder `μ`. -/
private lemma log_Gamma_eq_stirlingRem (y : ℝ) :
    Real.log (Real.Gamma y) =
      stirlingRem y + (y - 1 / 2) * Real.log y - y + Real.log (2 * Real.pi) / 2 := by
  unfold stirlingRem
  ring

/-- `g_α` is real on the real line. -/
private lemma gammaFun_ofReal (α x : ℝ) :
    gammaFun α x = ((Real.Gamma α ^ 2 / (Real.Gamma (α - x) * Real.Gamma (α + x)) : ℝ) : ℂ) := by
  simp only [gammaFun, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.Gamma_ofReal]
  push_cast
  rfl

/-- A real infinite product converges as a complex one if and only if it converges in `ℝ`. -/
private lemma hasProd_ofReal {f : ℕ → ℝ} {a : ℝ} :
    HasProd (fun n ↦ (f n : ℂ)) (a : ℂ) ↔ HasProd f a :=
  Topology.IsInducing.hasProd_iff (g := Complex.ofRealHom)
    Complex.isometry_ofReal.isEmbedding.isInducing f a

/-- `g_α` is even. -/
lemma gammaFun_neg (α : ℝ) (z : ℂ) : gammaFun α (-z) = gammaFun α z := by
  rw [gammaFun, gammaFun, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

/-- `g_α 0 = 1` for `α > 0`. -/
lemma gammaFun_zero (hα : 0 < α) : gammaFun α 0 = 1 := by
  have h : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hα)
  rw [gammaFun, sub_zero, add_zero, sq, div_self (mul_ne_zero h h)]

/-- The series `∑ |z² / (n + α)²|` converges, so the product (7.1) does. -/
private lemma summable_norm_sq_div (hα : 0 < α) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖-(z ^ 2 / ((n : ℂ) + α) ^ 2)‖ := by
  have h := ((Real.summable_one_div_nat_add_rpow α 2).2 one_lt_two).mul_left (‖z‖ ^ 2)
  refine h.congr fun n ↦ ?_
  have hn : (0 : ℝ) < n + α := by positivity
  have e : ‖(n : ℂ) + α‖ = n + α := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_of_nonneg hn.le]
  rw [norm_neg, norm_div, norm_pow, norm_pow, e, abs_of_pos hn, Real.rpow_two, mul_one_div]

/-- The quotient of Euler's approximations of `Γ` is a partial product of (7.1). -/
private lemma GammaSeq_quotient_eq (hα : 0 < α) (z : ℂ) {n : ℕ} (hn : n ≠ 0) :
    Complex.GammaSeq α n ^ 2 / (Complex.GammaSeq (α - z) n * Complex.GammaSeq (α + z) n) =
      ∏ j ∈ Finset.range (n + 1), (1 - z ^ 2 / ((j : ℂ) + α) ^ 2) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hj : ∀ j : ℕ, (α : ℂ) + j ≠ 0 := by
    intro j h
    have h0 : (0 : ℝ) < α + j := by positivity
    have : α + j = 0 := by exact_mod_cast h
    exact h0.ne' this
  have hP : ∏ j ∈ Finset.range (n + 1), (1 - z ^ 2 / ((j : ℂ) + α) ^ 2) =
      (∏ j ∈ Finset.range (n + 1), (α - z + j)) * (∏ j ∈ Finset.range (n + 1), (α + z + j)) /
        (∏ j ∈ Finset.range (n + 1), ((α : ℂ) + j)) ^ 2 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have := hj j
    rw [add_comm (j : ℂ), eq_div_iff (pow_ne_zero 2 this), sub_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 this)]
    ring
  have hpow : (n : ℂ) ^ ((α : ℂ) - z) * (n : ℂ) ^ ((α : ℂ) + z) = ((n : ℂ) ^ (α : ℂ)) ^ 2 := by
    rw [sq, ← Complex.cpow_add _ _ hn', ← Complex.cpow_add _ _ hn']
    congr 1
    ring
  have hα0 : ∏ j ∈ Finset.range (n + 1), ((α : ℂ) + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ ↦ hj j
  have hpow0 : (n : ℂ) ^ (α : ℂ) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hn']
  rw [hP]
  simp only [Complex.GammaSeq]
  rw [div_mul_div_comm, mul_mul_mul_comm, hpow]
  field_simp

/-- (7.1): the product representation of `g_α`. -/
theorem hasProd_gammaFun (hα : 0 < α) (z : ℂ) :
    HasProd (fun n : ℕ ↦ 1 - z ^ 2 / ((n : ℂ) + α) ^ 2) (gammaFun α z) := by
  have hm : Multipliable fun n : ℕ ↦ 1 - z ^ 2 / ((n : ℂ) + α) ^ 2 := by
    simpa only [← sub_eq_add_neg] using
      multipliable_one_add_of_summable (summable_norm_sq_div hα z)
  have ht := hm.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  suffices h : Tendsto (fun n ↦ ∏ j ∈ Finset.range (n + 1), (1 - z ^ 2 / ((j : ℂ) + α) ^ 2))
      atTop (𝓝 (gammaFun α z)) by
    rw [← tendsto_nhds_unique ht h]
    exact hm.hasProd
  by_cases h0 : Complex.Gamma (α - z) * Complex.Gamma (α + z) = 0
  · -- a pole of the denominator: one of the factors vanishes
    have hz : ∃ m : ℕ, z ^ 2 = ((m : ℂ) + α) ^ 2 := by
      rcases mul_eq_zero.1 h0 with h | h
      all_goals
        obtain ⟨m, hm'⟩ := (Complex.Gamma_eq_zero_iff _).1 h
        refine ⟨m, ?_⟩
      · rw [show z = (m : ℂ) + α by linear_combination -hm']
      · rw [show z = -((m : ℂ) + α) by linear_combination hm', neg_sq]
    obtain ⟨m, hm'⟩ := hz
    have hg : gammaFun α z = 0 := by rw [gammaFun, h0, div_zero]
    rw [hg]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    refine (Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_of_le hn)) ?_).symm
    have hne : (m : ℂ) + α ≠ 0 := by
      intro h
      have h' : (0 : ℝ) < m + α := by positivity
      have : (m : ℝ) + α = 0 := by exact_mod_cast h
      exact h'.ne' this
    rw [hm', div_self (pow_ne_zero 2 hne), sub_self]
  · have h := ((Complex.GammaSeq_tendsto_Gamma α).pow 2).div
      ((Complex.GammaSeq_tendsto_Gamma (α - z)).mul (Complex.GammaSeq_tendsto_Gamma (α + z))) h0
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact GammaSeq_quotient_eq hα z hn

/-- **Lemma 7.1 (a).** -/
theorem norm_gammaFun_le_left (hα : 0 < α) (h0 : 0 ≤ x) (hx : x ≤ α) :
    ‖gammaFun α x‖ ≤
      (1 - x / α) ^ (-(α - 1 / 2 - x)) * (1 + x / α) ^ (-(α - 1 / 2 + x)) := by
  rcases hx.eq_or_lt with rfl | hxα
  · have e : -(x - 1 / 2 - x) = (1 / 2 : ℝ) := by ring
    rw [gammaFun_ofReal, sub_self, Real.Gamma_zero, div_self hα.ne', sub_self, e,
      Real.zero_rpow (by norm_num)]
    simp
  have h1 : 0 < α - x := by linarith
  have h2 : 0 < α + x := by linarith
  have hG1 := Real.Gamma_pos_of_pos h1
  have hG2 := Real.Gamma_pos_of_pos h2
  have e1 : 1 - x / α = (α - x) / α := by field_simp
  have e2 : 1 + x / α = (α + x) / α := by field_simp
  have p1 : 0 < (α - x) / α := div_pos h1 hα
  have p2 : 0 < (α + x) / α := div_pos h2 hα
  rw [gammaFun_ofReal, Complex.norm_of_nonneg (by positivity), e1, e2,
    ← Real.log_le_log_iff (by positivity)
      (mul_pos (Real.rpow_pos_of_pos p1 _) (Real.rpow_pos_of_pos p2 _)),
    Real.log_div (by positivity) (by positivity), Real.log_mul hG1.ne' hG2.ne',
    Real.log_mul (Real.rpow_pos_of_pos p1 _).ne' (Real.rpow_pos_of_pos p2 _).ne',
    Real.log_pow, Real.log_rpow p1, Real.log_rpow p2, Real.log_div h1.ne' hα.ne',
    Real.log_div h2.ne' hα.ne', log_Gamma_eq_stirlingRem α, log_Gamma_eq_stirlingRem (α - x),
    log_Gamma_eq_stirlingRem (α + x)]
  have hc := stirlingRem_increment_mono (a := α - x) (b := α) (d := x) h1 (by linarith) h0
  rw [sub_add_cancel] at hc
  push_cast
  linear_combination hc

/-- **Lemma 7.1 (b).** -/
theorem norm_gammaFun_le_of_le (hα : 1 / 2 ≤ α) (hx : α ≤ x) :
    ‖gammaFun α x‖ ≤ α ^ (2 * α - 1) *
      ((1 - α + x) ^ (1 / 2 - α + x) / (α + x) ^ (α - 1 / 2 + x)) *
        |Real.sin (Real.pi * (α - x))| := by
  have hα0 : 0 < α := by linarith
  have h1 : 0 < 1 - α + x := by linarith
  have h2 : 0 < α + x := by linarith
  have hG1 := Real.Gamma_pos_of_pos h1
  have hG2 := Real.Gamma_pos_of_pos h2
  have hrefl := Real.Gamma_mul_Gamma_one_sub (α - x)
  rw [show 1 - (α - x) = 1 - α + x by ring] at hrefl
  have hinv : (Real.Gamma (α - x))⁻¹ =
      Real.sin (Real.pi * (α - x)) * Real.Gamma (1 - α + x) / Real.pi := by
    rw [eq_div_of_mul_eq hG1.ne' hrefl, inv_div, div_div_eq_mul_div, mul_comm]
  have e : Real.Gamma α ^ 2 / (Real.Gamma (α - x) * Real.Gamma (α + x)) =
      Real.Gamma α ^ 2 * Real.Gamma (1 - α + x) / (Real.pi * Real.Gamma (α + x)) *
        Real.sin (Real.pi * (α - x)) := by
    rw [div_eq_mul_inv, mul_inv, hinv]
    ring
  rw [gammaFun_ofReal, Complex.norm_real, Real.norm_eq_abs, e, abs_mul,
    abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have q1 := Real.rpow_pos_of_pos h1 (1 / 2 - α + x)
  have q2 := Real.rpow_pos_of_pos h2 (α - 1 / 2 + x)
  have q0 := Real.rpow_pos_of_pos hα0 (2 * α - 1)
  rw [← Real.log_le_log_iff (by positivity) (mul_pos q0 (div_pos q1 q2)),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hG1.ne',
    Real.log_mul Real.pi_ne_zero hG2.ne', Real.log_mul q0.ne' (div_pos q1 q2).ne',
    Real.log_div q1.ne' q2.ne', Real.log_pow, Real.log_rpow hα0, Real.log_rpow h1,
    Real.log_rpow h2, log_Gamma_eq_stirlingRem α, log_Gamma_eq_stirlingRem (1 - α + x),
    log_Gamma_eq_stirlingRem (α + x), Real.log_mul two_ne_zero Real.pi_ne_zero]
  have hc := stirlingRem_combination_le hα hx
  push_cast
  linear_combination hc

/-- Lemma 7.1 (b) with the quotient of powers bounded by `(α + x) ^ (1 - 2 α)`, which is the decay
of `g_α` on the real line. -/
lemma norm_gammaFun_le_rpow_mul_abs_sin (hα : 1 / 2 ≤ α) (hx : α ≤ x) :
    ‖gammaFun α x‖ ≤ α ^ (2 * α - 1) * (α + x) ^ (-(2 * α - 1)) *
      |Real.sin (Real.pi * (α - x))| := by
  have h1 : 0 < 1 - α + x := by linarith
  have h2 : 0 < α + x := by linarith
  refine (norm_gammaFun_le_of_le hα hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _)) (abs_nonneg _))
  rw [show -(2 * α - 1) = (1 / 2 - α + x) - (α - 1 / 2 + x) by ring, Real.rpow_sub h2]
  gcongr
  · linarith
  · linarith

/-- **Lemma 7.1 (c).** -/
theorem norm_gammaFun_le_cos (hα : 1 / 2 ≤ α) (h0 : 0 ≤ x) (hx : x ≤ α) :
    ‖gammaFun α x‖ ≤ Real.cos (Real.pi * x / (2 * α)) := by
  have hα0 : 0 < α := by linarith
  have hg : HasProd (fun n : ℕ ↦ 1 - x ^ 2 / ((n : ℝ) + α) ^ 2) (gammaFun α x).re := by
    have h := hasProd_gammaFun hα0 (x : ℂ)
    rw [gammaFun_ofReal] at h ⊢
    rw [Complex.ofReal_re, ← hasProd_ofReal]
    simpa using h
  have hc : HasProd (fun n : ℕ ↦ 1 - x ^ 2 / ((2 * (n : ℝ) + 1) * α) ^ 2)
      (Real.cos (Real.pi * x / (2 * α))) := by
    have h := Complex.hasProd_euler_cos_prod ((x / (2 * α) : ℝ) : ℂ)
    rw [← hasProd_ofReal, Complex.ofReal_cos]
    have e : ((Real.pi * x / (2 * α) : ℝ) : ℂ) = (Real.pi : ℂ) * ((x / (2 * α) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e]
    refine h.congr_fun fun n ↦ ?_
    have : (α : ℂ) ≠ 0 := by exact_mod_cast hα0.ne'
    push_cast
    field_simp
    ring
  have hnn : ∀ n : ℕ, 0 ≤ 1 - x ^ 2 / ((n : ℝ) + α) ^ 2 := by
    intro n
    have hxn : x ≤ (n : ℝ) + α := hx.trans (le_add_of_nonneg_left n.cast_nonneg)
    rw [sub_nonneg, div_le_one (by positivity)]
    exact pow_le_pow_left₀ h0 hxn 2
  have h0g : 0 ≤ (gammaFun α x).re :=
    ge_of_tendsto' hg.tendsto_prod_nat fun n ↦ Finset.prod_nonneg fun j _ ↦ hnn j
  have hnorm : ‖gammaFun α x‖ = (gammaFun α x).re := by
    rw [gammaFun_ofReal] at h0g ⊢
    rw [Complex.ofReal_re] at h0g ⊢
    exact Complex.norm_of_nonneg h0g
  rw [hnorm]
  refine le_of_tendsto_of_tendsto' hg.tendsto_prod_nat hc.tendsto_prod_nat fun N ↦
    Finset.prod_le_prod₀ (fun n _ ↦ hnn n) fun n _ ↦ ?_
  have hn : (n : ℝ) + α ≤ (2 * n + 1) * α := by
    nlinarith [mul_nonneg n.cast_nonneg (show (0 : ℝ) ≤ 2 * α - 1 by linarith)]
  gcongr

/-- The bound `|g_α(z)| ≤ cosh π|z|` for `α ≥ 1/2`, which gives the exponential type. -/
private lemma norm_gammaFun_le_cosh (hα : 1 / 2 ≤ α) (z : ℂ) :
    ‖gammaFun α z‖ ≤ Real.cosh (Real.pi * ‖z‖) := by
  have hg := (hasProd_gammaFun (by linarith : (0 : ℝ) < α) z).norm
  have hc : HasProd (fun n : ℕ ↦ 1 + ‖z‖ ^ 2 / ((n : ℝ) + 1 / 2) ^ 2)
      (Real.cosh (Real.pi * ‖z‖)) := by
    have h := Complex.hasProd_euler_cos_prod ((‖z‖ : ℂ) * Complex.I)
    rw [← mul_assoc, Complex.cos_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_cosh] at h
    rw [← hasProd_ofReal]
    refine h.congr_fun fun n ↦ ?_
    have h1 : (2 : ℂ) * n + 1 ≠ 0 := by exact_mod_cast (2 * n).succ_ne_zero
    have h2 : (n : ℂ) * 2 + 1 ≠ 0 := by rwa [mul_comm]
    push_cast
    rw [mul_pow, Complex.I_sq]
    field_simp
    ring
  refine le_of_tendsto_of_tendsto' hg.tendsto_prod_nat hc.tendsto_prod_nat fun N ↦
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun n _ ↦ ?_
  have hn : (0 : ℝ) < n + 1 / 2 := by positivity
  have hnα : (n : ℝ) + 1 / 2 ≤ n + α := by linarith
  have e : ‖(n : ℂ) + α‖ = n + α := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_of_nonneg (hn.le.trans hnα)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_div, norm_pow, norm_pow, e]
  gcongr

/-- `g_α` is entire. -/
lemma differentiable_gammaFun (α : ℝ) : Differentiable ℂ (gammaFun α) := by
  have h : gammaFun α = fun z : ℂ ↦
      Complex.Gamma α ^ 2 * ((Complex.Gamma (α - z))⁻¹ * (Complex.Gamma (α + z))⁻¹) := by
    funext z
    rw [gammaFun, div_eq_mul_inv, mul_inv]
  rw [h]
  have h1 : Differentiable ℂ fun z : ℂ ↦ (Complex.Gamma (α - z))⁻¹ :=
    Complex.differentiable_one_div_Gamma.comp ((differentiable_const _).sub differentiable_id)
  have h2 : Differentiable ℂ fun z : ℂ ↦ (Complex.Gamma (α + z))⁻¹ :=
    Complex.differentiable_one_div_Gamma.comp ((differentiable_const _).add differentiable_id)
  exact (h1.mul h2).const_mul _

/-- The decay `|g_α(x)| ≤ C (1 + |x|)^{1 - 2α}` on the real line. -/
private lemma exists_norm_gammaFun_le_rpow (hα : 1 / 2 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖gammaFun α x‖ ≤ C * (1 + |x|) ^ (-(2 * α - 1)) := by
  have hα0 : 0 < α := by linarith
  have hd : 0 < 2 * α - 1 := by linarith
  have hcont : Continuous fun x : ℝ ↦ gammaFun α x :=
    (differentiable_gammaFun α).continuous.comp Complex.continuous_ofReal
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := 2 * α)).exists_bound_of_continuousOn
    hcont.continuousOn
  set C1 : ℝ := max M 0 * (1 + 2 * α) ^ (2 * α - 1) with hC1
  set C2 : ℝ := α ^ (2 * α - 1) * 2 ^ (2 * α - 1)
  refine ⟨max C1 C2, le_max_of_le_left (by positivity), fun x ↦ ?_⟩
  have heven : gammaFun α x = gammaFun α (|x| : ℝ) := by
    rcases abs_choice x with h | h
    · rw [h]
    · rw [h, Complex.ofReal_neg, gammaFun_neg]
  rw [heven]
  have hy0 : 0 ≤ |x| := abs_nonneg x
  generalize |x| = y at hy0 ⊢
  have hpos : 0 < (1 + y) ^ (-(2 * α - 1)) := Real.rpow_pos_of_pos (by linarith) _
  rcases le_total y (2 * α) with hy | hy
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
    refine (hM y ⟨hy0, hy⟩).trans ((le_max_left M 0).trans ?_)
    rw [hC1, mul_assoc, Real.rpow_neg (by linarith), ← div_eq_mul_inv]
    refine le_mul_of_one_le_right (le_max_right _ _) ?_
    rw [one_le_div (Real.rpow_pos_of_pos (by linarith) _)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hd.le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le)
    have hhalf : (α + y) ^ (-(2 * α - 1)) ≤ 2 ^ (2 * α - 1) * (1 + y) ^ (-(2 * α - 1)) := by
      have h3 : (1 + y) / 2 ≤ α + y := by linarith
      refine (Real.rpow_le_rpow_of_nonpos (by linarith) h3 (by linarith)).trans_eq ?_
      rw [Real.div_rpow (by linarith) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
        mul_comm]
    refine (norm_gammaFun_le_rpow_mul_abs_sin hα.le (by linarith : α ≤ y)).trans ?_
    refine (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hα0.le _)
      (Real.rpow_nonneg (by linarith) _)) (Real.abs_sin_le_one _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg hα0.le _)

/-- `g_α` is in `PW^p` for `(2α - 1) p > 1`. -/
theorem gammaFun_mem_PW (hp : 0 < p) (hα : 1 < (2 * α - 1) * p) : gammaFun α ∈ PW p := by
  have hα' : 1 / 2 < α := by
    by_contra h
    have : (2 * α - 1) * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
    linarith
  have hcont : Continuous fun x : ℝ ↦ gammaFun α x :=
    (differentiable_gammaFun α).continuous.comp Complex.continuous_ofReal
  refine ⟨differentiable_gammaFun α, ?_, ?_⟩
  · refine AnalysisToolkit.isExpTypeLE_of_norm_le (C := 1) fun z ↦ (norm_gammaFun_le_cosh
      hα'.le z).trans ?_
    have hz : -(Real.pi * ‖z‖) ≤ Real.pi * ‖z‖ := neg_le_self (by positivity)
    rw [one_mul, Real.cosh_eq]
    linarith [Real.exp_le_exp.2 hz]
  · have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
    rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
    obtain ⟨C, hC, hb⟩ := exists_norm_gammaFun_le_rpow hα'
    have hi : Integrable fun x : ℝ ↦ C ^ p * (1 + ‖x‖) ^ (-((2 * α - 1) * p)) :=
      (integrable_one_add_norm (by simpa using hα)).const_mul _
    refine hi.mono' (hcont.norm.rpow_const fun _ ↦ Or.inr hp.le).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    have h1 : (0 : ℝ) ≤ 1 + |x| := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, ← neg_mul, Real.rpow_mul h1,
      ← Real.mul_rpow hC (Real.rpow_nonneg h1 _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hb x) hp.le

end PointEval
