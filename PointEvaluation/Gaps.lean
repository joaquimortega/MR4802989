/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.GapsFirst

/-!
# Numerical bounds for the zeros (Section 5, Theorem 1.5)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-- **Theorem 5.1 (a)**: `|t| ≥ 1/2` for every zero `t` of an extremal function, `0 < p < ∞`. -/
theorem IsExtremal.half_le_abs_of_apply_eq_zero (hp : 0 < p) (hφ : IsExtremal p φ) {x : ℝ}
    (hx : φ x = 0) : 1 / 2 ≤ |x| := by
  by_contra! h
  have h0 : ‖φ ((0 : ℝ) : ℂ)‖ = 1 := by rw [Complex.ofReal_zero, hφ.2.1, norm_one]
  have key := norm_mul_cos_le_norm hφ.1.1 hφ.1.2.1 (hφ.im_ofReal_eq_zero hp) (ξ := 0)
    (fun y ↦ h0.symm ▸ hφ.norm_ofReal_le_one hp y) (x := x) (by simpa using h.le)
  rw [h0, one_mul, sub_zero, hx, norm_zero] at key
  have habs := abs_lt.1 h
  have hcos : 0 < Real.cos (Real.pi * x) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  linarith

/-- The function `G_α` of (5.10). -/
noncomputable def gFun (α x : ℝ) : ℝ := Real.cos (Real.pi * α * x) / (1 - 4 * (α * x) ^ 2)

/-- The ratio in Lemmas 5.2 and 5.3. -/
noncomputable def ratioFun (α p x : ℝ) : ℝ :=
  ((3 - 2 * x) / (1 + 2 * x)) ^ (p - 1) * (gFun α (1 - x) / gFun α x) ^ p

/-- The number `A` of Lemma 5.2. -/
noncomputable def constA (α p : ℝ) : ℝ :=
  4 / 3 * ∫ x in (0 : ℝ)..(1 / 2), (1 / 4 - x ^ 2) * (2 - min 1 (2 * ratioFun α p x))

/-- The number `B` of Lemma 5.2. -/
noncomputable def constB (β : ℝ) : ℝ :=
  (16 / 3 - 4 * Real.log 3 + β ^ 2 * ((4 + 3 * Real.log 3) / 3)) *
    (1 / (√(4 - β ^ 2) + 2)) ^ 2

/-! ### The products behind `G_α` -/

/-- The partial products of `cos πu / (1 - 4u²)`. -/
private noncomputable def cosProd (N : ℕ) (u : ℝ) : ℝ :=
  ∏ j ∈ Finset.range N, (1 - u ^ 2 / ((j : ℝ) + 3 / 2) ^ 2)

/-- The factors of `cosProd` are nonnegative for `0 ≤ u ≤ 3/2`. -/
private lemma factor_nonneg (j : ℕ) {u : ℝ} (h0 : 0 ≤ u) (h : u ≤ 3 / 2) :
    0 ≤ 1 - u ^ 2 / ((j : ℝ) + 3 / 2) ^ 2 := by
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  rw [sub_nonneg, div_le_one (by positivity)]
  exact pow_le_pow_left₀ h0 (by linarith) 2

/-- The factors of `cosProd` are positive for `0 ≤ u < 3/2`. -/
private lemma factor_pos (j : ℕ) {u : ℝ} (h0 : 0 ≤ u) (h : u < 3 / 2) :
    0 < 1 - u ^ 2 / ((j : ℝ) + 3 / 2) ^ 2 := by
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  rw [sub_pos, div_lt_one (by positivity)]
  exact pow_lt_pow_left₀ (by linarith) h0 two_ne_zero

/-- `cosProd` is nonnegative on `[0, 3/2]`. -/
private lemma cosProd_nonneg (N : ℕ) {u : ℝ} (h0 : 0 ≤ u) (h : u ≤ 3 / 2) : 0 ≤ cosProd N u :=
  Finset.prod_nonneg fun j _ ↦ factor_nonneg j h0 h

/-- `cosProd` is positive on `[0, 3/2)`. -/
private lemma cosProd_pos (N : ℕ) {u : ℝ} (h0 : 0 ≤ u) (h : u < 3 / 2) : 0 < cosProd N u :=
  Finset.prod_pos fun j _ ↦ factor_pos j h0 h

/-- The product formula `G_α(x) = ∏_{n ≥ 1} (1 - (α x)²/(n + 1/2)²)`. -/
private lemma tendsto_cosProd {α x : ℝ} (h0 : 0 ≤ α * x) (h : α * x ≠ 1 / 2) :
    Tendsto (fun N ↦ cosProd N (α * x)) atTop (𝓝 (gFun α x)) := by
  set u := α * x with hu
  have h4 : 1 - 4 * u ^ 2 ≠ 0 := by
    intro h'
    have h1 : (1 - 2 * u) * (1 + 2 * u) = 0 := by linear_combination h'
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact h (by linarith)
    · linarith
  have e : ∀ N, ∏ j ∈ Finset.range (N + 1), (1 - u ^ 2 / ((j : ℝ) + 1 / 2) ^ 2) =
      (1 - 4 * u ^ 2) * cosProd N u := by
    intro N
    rw [Finset.prod_range_succ', mul_comm, cosProd]
    congr 1
    · push_cast
      ring
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      ring
  have ht := ((tendsto_prod_cos u).comp (tendsto_add_atTop_nat 1)).div_const (1 - 4 * u ^ 2)
  have eg : gFun α x = Real.cos (Real.pi * u) / (1 - 4 * u ^ 2) := by
    rw [gFun, hu, mul_assoc]
  rw [eg]
  refine ht.congr fun N ↦ ?_
  rw [Function.comp_apply, e, mul_div_cancel_left₀ _ h4]

/-- `G_α(x)` is nonnegative for `0 ≤ α x ≤ 3/2`. -/
private lemma gFun_nonneg {α x : ℝ} (h0 : 0 ≤ α * x) (h : α * x ≤ 3 / 2) : 0 ≤ gFun α x := by
  rcases eq_or_ne (α * x) (1 / 2) with h1 | h1
  · rw [gFun, h1]
    norm_num
  · exact ge_of_tendsto' (tendsto_cosProd h0 h1) fun N ↦ cosProd_nonneg N h0 h

/-- The partial products of `G_α(1 - x) / G_α(x)`. -/
private noncomputable def quotProd (N : ℕ) (α x : ℝ) : ℝ :=
  cosProd N (α * (1 - x)) / cosProd N (α * x)

/-- The partial products of the quotient `G_α(1 - x)/G_α(x)` converge to it. -/
private lemma tendsto_quotProd {α x : ℝ} (hα : 0 ≤ α) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h1 : α * (1 - x) ≠ 1 / 2) (h2 : α * x ≠ 1 / 2) (h3 : gFun α x ≠ 0) :
    Tendsto (fun N ↦ quotProd N α x) atTop (𝓝 (gFun α (1 - x) / gFun α x)) :=
  (tendsto_cosProd (mul_nonneg hα (sub_nonneg.2 hx1)) h1).div
    (tendsto_cosProd (mul_nonneg hα hx0) h2) h3

/-- `G_α` is positive on `[0, 1/2]` away from the point `α x = 1/2`. -/
private lemma gFun_pos {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) (3 / 2)) (hx : x ∈ Icc (0 : ℝ) (1 / 2))
    (h : α * x ≠ 1 / 2) : 0 < gFun α x := by
  have h0 : 0 ≤ α * x := mul_nonneg (by linarith [hα.1]) hx.1
  have h1 : α * x ≤ 3 / 4 := by nlinarith [hα.1, hα.2, hx.1, hx.2]
  refine (gFun_nonneg h0 (by linarith)).lt_of_ne' fun h' ↦ ?_
  have hs : 1 - 4 * (α * x) ^ 2 ≠ 0 := by
    intro h2
    have h3 : (1 - 2 * (α * x)) * (1 + 2 * (α * x)) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h (by linarith)
    · linarith
  rw [gFun, div_eq_zero_iff, or_iff_left hs, mul_assoc] at h'
  have hπ := Real.pi_pos
  rcases lt_or_gt_of_ne h with h2 | h2
  · exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩).ne' h'
  · exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)).ne h'

/-- The quotient decreases with `α`. -/
private lemma quotProd_anti (N : ℕ) {α β x : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) (hα : α ≤ 3 / 2)
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : quotProd N α x ≤ quotProd N β x := by
  have hx0 := hx.1
  have hx1 := hx.2
  have hα0 : 0 ≤ α := hβ.trans hβα
  have hs : α * x < 3 / 2 := by nlinarith
  have hs' : β * x < 3 / 2 := (mul_le_mul_of_nonneg_right hβα hx0).trans_lt hs
  rw [quotProd, quotProd, div_le_div_iff₀ (cosProd_pos N (mul_nonneg hα0 hx0) hs)
    (cosProd_pos N (mul_nonneg hβ hx0) hs')]
  simp only [cosProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (factor_nonneg j (mul_nonneg hα0
    (by linarith)) (by nlinarith)) (factor_nonneg j (mul_nonneg hβ hx0) hs'.le)) fun j _ ↦ ?_
  set A : ℝ := (((j : ℝ) + 3 / 2) ^ 2)⁻¹
  have hA0 : 0 ≤ A := by positivity
  simp only [div_eq_mul_inv]
  have key : 0 ≤ A * ((α ^ 2 - β ^ 2) * ((1 - x) ^ 2 - x ^ 2)) :=
    mul_nonneg hA0 (mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hβ hβα 2))
      (sub_nonneg.2 (pow_le_pow_left₀ hx0 (by linarith) 2)))
  linear_combination key

/-- `q_α(1 - x) / q_α(x) ≥ q_α(1) / q_α(0)` for the factors `q_α` of `G_α / G_1`. -/
private lemma quotProd_one_mul_le (N : ℕ) {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) (3 / 2))
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : quotProd N 1 x * quotProd N α 0 ≤
      quotProd N α x * quotProd N 1 0 := by
  have hx0 := hx.1
  have hx1 := hx.2
  have hα1 := hα.1
  have hα2 := hα.2
  have hα0 : 0 ≤ α := by linarith
  have h0 : cosProd N 0 = 1 := by simp [cosProd]
  have p1 : 0 < cosProd N x := cosProd_pos N hx0 (by linarith)
  have p2 : 0 < cosProd N (α * x) := cosProd_pos N (mul_nonneg hα0 hx0) (by nlinarith)
  simp only [quotProd, sub_zero, mul_one, one_mul, mul_zero, h0, div_one]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ p1 p2]
  simp only [cosProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (mul_nonneg
    (factor_nonneg j (u := 1 - x) (by linarith) (by linarith)) (factor_nonneg j hα0 hα2))
    (factor_nonneg j (mul_nonneg hα0 hx0) (by nlinarith))) fun j _ ↦ ?_
  have ha : (3 / 2 : ℝ) ≤ (j : ℝ) + 3 / 2 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  set a : ℝ := (j : ℝ) + 3 / 2
  set A : ℝ := (a ^ 2)⁻¹ with hA
  have hA0 : 0 ≤ A := by positivity
  simp only [div_eq_mul_inv, ← hA]
  have hAα : α ^ 2 * A ≤ 1 := by
    rw [hA, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hα0 (hα2.trans ha) 2
  have hA1 : A ≤ 1 := (le_mul_of_one_le_left hA0 (one_le_pow₀ hα1)).trans hAα
  have hpow : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y ^ 2 * A ≤ 1 := fun y h0 h1 ↦
    (mul_le_of_le_one_left hA0 (pow_le_one₀ h0 h1)).trans hA1
  -- `q_α(1) ≤ q_α(1 - x)` and `q_α(x) ≤ 1`
  have k1 : (1 - α ^ 2 * A) * (1 - (1 - x) ^ 2 * A) ≤
      (1 - (α * (1 - x)) ^ 2 * A) * (1 - A) := by
    have key : 0 ≤ A * ((α ^ 2 - 1) * (1 - (1 - x) ^ 2)) :=
      mul_nonneg hA0 (mul_nonneg (sub_nonneg.2 (one_le_pow₀ hα1))
        (sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))))
    linear_combination key
  have k2 : 1 - (α * x) ^ 2 * A ≤ 1 - x ^ 2 * A := by
    refine sub_le_sub_left (mul_le_mul_of_nonneg_right ?_ hA0) 1
    exact pow_le_pow_left₀ hx0 (le_mul_of_one_le_left hx0 hα1) 2
  have k0 : 0 ≤ (1 - α ^ 2 * A) * (1 - (1 - x) ^ 2 * A) :=
    mul_nonneg (sub_nonneg.2 hAα) (sub_nonneg.2 (hpow _ (by linarith) (by linarith)))
  have k3 : 0 ≤ 1 - (α * x) ^ 2 * A := by
    have h : (α * x) ^ 2 * A ≤ α ^ 2 * A := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hα0 hx0) ?_ 2) hA0
      exact mul_le_of_le_one_right hα0 (by linarith)
    linarith
  have := mul_le_mul k1 k2 k3 (k0.trans k1)
  linear_combination this

/-! ### Lemma 5.3 -/

/-- `G_1(1 - x) / G_1(x) = (1 + 2x) / (3 - 2x)`. -/
private lemma gFun_one_quot {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (h : x ≠ 1 / 2) :
    gFun 1 (1 - x) / gFun 1 x = (1 + 2 * x) / (3 - 2 * x) := by
  have hx0 := hx.1
  have hx' : x < 1 / 2 := lt_of_le_of_ne hx.2 h
  have hπ := Real.pi_pos
  have hc : 0 < Real.cos (Real.pi * x) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have e : Real.cos (Real.pi * (1 - x)) = -Real.cos (Real.pi * x) := by
    rw [mul_sub, mul_one, Real.cos_pi_sub]
  have : 0 < 1 - 4 * x ^ 2 := by nlinarith
  have h2 : 1 - 4 * (1 - x) ^ 2 = -((1 - 2 * x) * (3 - 2 * x)) := by ring
  have h3 : 1 - 4 * x ^ 2 = (1 - 2 * x) * (1 + 2 * x) := by ring
  have : 1 - 2 * x ≠ 0 := by intro h; linarith
  have : 3 - 2 * x ≠ 0 := by intro h; linarith
  have : 1 + 2 * x ≠ 0 := by intro h; linarith
  simp only [gFun, mul_one, one_mul, e]
  rw [h2, h3]
  field_simp
  have h4' : 1 - x * 2 ≠ 0 := by intro h; linarith
  have h5' : 3 - x * 2 ≠ 0 := by intro h; linarith
  rw [div_eq_div_iff (mul_ne_zero h4' h5') h5']
  ring

/-- The quotient `G_α(1 - x)/G_α(x)` is nonnegative. -/
private lemma gFun_quot_nonneg {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) (3 / 2))
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : 0 ≤ gFun α (1 - x) / gFun α x := by
  have hα1 := hα.1
  have hα2 := hα.2
  have hx0 := hx.1
  have hx1 := hx.2
  exact div_nonneg (gFun_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith))
    (gFun_nonneg (mul_nonneg (by linarith) hx0) (by nlinarith))

/-- The ratio of Lemmas 5.2 and 5.3 is nonnegative. -/
private lemma ratioFun_nonneg {α x : ℝ} (p : ℝ) (hα : α ∈ Icc (1 : ℝ) (3 / 2))
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : 0 ≤ ratioFun α p x := by
  have hx0 := hx.1
  have hx1 := hx.2
  refine mul_nonneg (Real.rpow_nonneg (div_nonneg ?_ ?_) _)
    (Real.rpow_nonneg (gFun_quot_nonneg hα hx) _)
  · linarith
  · linarith

/-- The quotient `G_α(1 - x)/G_α(x)` decreases with `α`. -/
private lemma gFun_quot_anti {α β x : ℝ} (hα : α ∈ Icc (1 : ℝ) (3 / 2))
    (hβ : β ∈ Icc (1 : ℝ) (3 / 2)) (hαβ : α ≤ β) (hx : x ∈ Icc (0 : ℝ) (1 / 2))
    (h1 : α * (1 - x) ≠ 1 / 2) (h2 : α * x ≠ 1 / 2) (h3 : β * (1 - x) ≠ 1 / 2)
    (h4 : β * x ≠ 1 / 2) :
    gFun β (1 - x) / gFun β x ≤ gFun α (1 - x) / gFun α x := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα.1
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ.1
  have hx1 : x ≤ 1 := hx.2.trans (by norm_num)
  exact le_of_tendsto_of_tendsto'
    (tendsto_quotProd hβ0 hx.1 hx1 h3 h4 (gFun_pos hβ hx h4).ne')
    (tendsto_quotProd hα0 hx.1 hx1 h1 h2 (gFun_pos hα hx h2).ne')
    fun N ↦ quotProd_anti N hα0 hαβ hβ.2 hx

/-- `G_α(1 - x)/G_α(x) ≥ 3 G_α(1) (1 + 2x)/(3 - 2x)`. -/
private lemma le_gFun_quot {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) (3 / 2))
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (h0 : x ≠ 1 / 2) (h1 : α * (1 - x) ≠ 1 / 2)
    (h2 : α * x ≠ 1 / 2) :
    3 * gFun α 1 * ((1 + 2 * x) / (3 - 2 * x)) ≤ gFun α (1 - x) / gFun α x := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα.1
  have hx1 : x ≤ 1 := hx.2.trans (by norm_num)
  have h10 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have h11 : (1 : ℝ) ∈ Icc (1 : ℝ) (3 / 2) := by norm_num
  have hx' : 1 - x ≠ 1 / 2 := fun h ↦ h0 (by linarith)
  have g0 : ∀ γ : ℝ, gFun γ 0 = 1 := fun γ ↦ by simp [gFun]
  have t1 := tendsto_quotProd zero_le_one hx.1 hx1 (by rwa [one_mul]) (by rwa [one_mul])
    (gFun_pos h11 hx (by rwa [one_mul])).ne'
  have t2 := tendsto_quotProd (α := α) hα0 le_rfl zero_le_one (by
    rw [sub_zero, mul_one]; intro h; linarith [hα.1]) (by norm_num) (by rw [g0]; exact one_ne_zero)
  have t3 := tendsto_quotProd hα0 hx.1 hx1 h1 h2 (gFun_pos hα hx h2).ne'
  have t4 := tendsto_quotProd (α := 1) zero_le_one le_rfl zero_le_one (by norm_num) (by norm_num)
    (by rw [g0]; exact one_ne_zero)
  have h := le_of_tendsto_of_tendsto' (t1.mul t2) (t3.mul t4) fun N ↦ quotProd_one_mul_le N hα hx
  have e : gFun 1 (1 - 0) / gFun 1 0 = 1 / 3 := by
    rw [gFun_one_quot h10 (by norm_num)]
    norm_num
  rw [e, gFun_one_quot hx h0, sub_zero, g0, div_one] at h
  linarith

/-- **Lemma 5.3**, in `α`. (The points where a denominator of `G_α` vanishes are excluded.) -/
theorem ratioFun_antitoneOn_left {p x : ℝ} (hp : 0 < p) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    AntitoneOn (fun α ↦ ratioFun α p x)
      {α | α ∈ Icc (1 : ℝ) (3 / 2) ∧ α * (1 - x) ≠ 1 / 2 ∧ α * x ≠ 1 / 2} := by
  rintro α ⟨hα, h1, h2⟩ β ⟨hβ, h3, h4⟩ hαβ
  have hx0 := hx.1
  have hx1 := hx.2
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (gFun_quot_nonneg hβ hx)
    (gFun_quot_anti hα hβ hαβ hx h1 h2 h3 h4) hp.le)
    (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)

/-- **Lemma 5.3**, in `p`. -/
theorem ratioFun_antitoneOn_right {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) (3 / 2))
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (h1 : α * (1 - x) ≠ 1 / 2) (h2 : α * x ≠ 1 / 2) :
    AntitoneOn (fun p ↦ ratioFun α p x) (Ioi 0) := by
  have hx0 := hx.1
  have hx1 := hx.2
  have : 0 ≤ α := zero_le_one.trans hα.1
  rcases eq_or_ne x (1 / 2) with rfl | hx'
  · have e : gFun α (1 - 1 / 2) / gFun α (1 / 2) = 1 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_self (gFun_pos hα hx h2).ne']
    have e' : ((3 - 2 * (1 / 2)) / (1 + 2 * (1 / 2)) : ℝ) = 1 := by norm_num
    intro p _ q _ _
    simp only [ratioFun, e, e', Real.one_rpow, le_refl]
  set c : ℝ := (3 - 2 * x) / (1 + 2 * x) with hc
  set Q := gFun α (1 - x) / gFun α x with hQ
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  have hQ0 : 0 ≤ Q := gFun_quot_nonneg hα hx
  have h11 : (1 : ℝ) ∈ Icc (1 : ℝ) (3 / 2) := by norm_num
  have hQ1 : Q ≤ (1 + 2 * x) / (3 - 2 * x) := by
    rw [← gFun_one_quot hx hx']
    exact gFun_quot_anti h11 hα hα.1 hx (by rw [one_mul]; intro h; exact hx' (by linarith))
      (by rwa [one_mul]) h1 h2
  have hcQ : c * Q ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hQ1 hc0.le).trans_eq ?_
    have h3 : 3 - 2 * x ≠ 0 := by intro h; linarith
    have h4 : 1 + 2 * x ≠ 0 := by intro h; linarith
    rw [hc]
    field_simp
  have e : ∀ p : ℝ, ratioFun α p x = (c * Q) ^ p / c := by
    intro p
    rw [ratioFun, ← hc, ← hQ, Real.rpow_sub_one hc0.ne', Real.mul_rpow hc0.le hQ0]
    ring
  intro p (hp : 0 < p) q _ hpq
  simp only [e]
  refine div_le_div_of_nonneg_right ?_ hc0.le
  rcases eq_or_lt_of_le (mul_nonneg hc0.le hQ0) with h | h
  · rw [← h, Real.zero_rpow hp.ne', Real.zero_rpow (hp.trans_le hpq).ne']
  · exact Real.rpow_le_rpow_of_exponent_ge h hcQ hpq

/-- `B` is the product of the numerator `kConst` and the square of the constant of (5.7). -/
private lemma constB_eq (β : ℝ) : constB β = kConst β * mConst β ^ 2 := rfl

/-- `B` is positive. -/
private lemma constB_pos (β : ℝ) : 0 < constB β :=
  mul_pos (kConst_pos β) (pow_pos (mConst_pos β) 2)

/-- A weighted geometric mean is at most the maximum. -/
private lemma rpow_mul_rpow_le_max {A B θ : ℝ} (hA : 0 < A) (hB : 0 < B) (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : A ^ θ * B ^ (1 - θ) ≤ max A B := by
  have hm : 0 < max A B := lt_max_of_lt_left hA
  refine (mul_le_mul (b := max A B ^ θ) (d := max A B ^ (1 - θ))
    (Real.rpow_le_rpow hA.le (le_max_left _ _) h0)
    (Real.rpow_le_rpow hB.le (le_max_right _ _) (sub_nonneg.2 h1)) (Real.rpow_nonneg hB.le _)
    (Real.rpow_nonneg hm.le _)).trans_eq ?_
  rw [← Real.rpow_add hm, add_sub_cancel, Real.rpow_one]

/-- **Theorem 5.1 (b)**: `t_{n+1} - t_n ≥ 3/5` for `p > 2`. -/
theorem IsExtremal.three_fifths_le_sub (hp : 2 < p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t)
    (n : ℕ) : 3 / 5 ≤ t (n + 1) - t n := by
  have hp0 : 0 < p := two_pos.trans hp
  set a := t n
  set b := t (n + 1)
  have hab : a < b := ht.1 n.lt_succ_self
  have ha0 : 0 < a := ht.pos n
  have hφa : φ a = 0 := ht.apply_eq_zero n
  have hφb : φ b = 0 := ht.apply_eq_zero (n + 1)
  have ha : 1 / 2 ≤ a := by
    have h := hφ.half_le_abs_of_apply_eq_zero hp0 hφa
    rwa [abs_of_pos ha0] at h
  by_contra! hlt
  obtain ⟨ψ, hψm, hψv, M, hM0, hMb, hM2⟩ := exists_psi hp0 hφ ha0 hab hφa hφb
  obtain ⟨hΨi, hΨo⟩ := integral_psiFun_compl hp0 hφ hab hφa hφb
  set δ := b - a with hδ
  set μ := (a + b) / 2 with hμ
  have hδ0 : 0 < δ := sub_pos.2 hab
  have hμ0 : 0 < μ := by rw [hμ]; linarith
  have hβμ : δ / μ ≤ 4 / 5 := by
    have : μ = a + δ / 2 := by rw [hμ, hδ]; ring
    rw [div_le_iff₀ hμ0]
    linarith
  set W := M ^ p * (δ ^ (2 * p - 2) * μ ^ (2 - p) * mConst (4 / 5) ^ (p - 2)) with hW
  have hup : ∫ x in (Icc (μ - δ) (μ + δ))ᶜ, psiFun p φ a b x ≤
      M ^ p * (δ ^ (2 * p - 1) * μ ^ (2 - p) * mConst (4 / 5) ^ (p - 2) * (1 / 6)) := by
    have hsub : (Icc (μ - δ) (μ + δ))ᶜ ⊆ (Icc a b)ᶜ :=
      compl_subset_compl.2 (Icc_subset_Icc (by rw [hμ, hδ]; linarith) (by rw [hμ, hδ]; linarith))
    refine (setIntegral_mono_set hΨi.integrableOn
      (.of_forall fun x ↦ psiFun_nonneg p φ a b x) (Eventually.of_forall hsub)).trans ?_
    rw [hΨo, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    have hc : Continuous fun x : ℝ ↦ W * (1 / 4 - ((x - μ) / δ) ^ 2) := by fun_prop
    refine (intervalIntegral.integral_mono_on hab.le hΨi.intervalIntegrable
      (hc.intervalIntegrable _ _) fun x hx ↦ ?_).trans_eq ?_
    · exact psiFun_le hp ha0 hab (by norm_num) hβμ hM0.le
        (fun y hya hyb ↦ (hψv y hya hyb).symm.le.trans (hMb y)) hx
    · have hv : ∫ x in a..b, (1 / 4 - ((x - μ) / δ) ^ 2) = δ / 6 := by
        have h1 : ∀ x, (x - μ) / δ = x / δ - μ / δ := fun x ↦ sub_div _ _ _
        simp only [h1]
        rw [intervalIntegral.integral_comp_div_sub (fun y ↦ 1 / 4 - y ^ 2) hδ0.ne',
          show a / δ - μ / δ = -(1 / 2) by rw [hμ, hδ]; field_simp; ring,
          show b / δ - μ / δ = 1 / 2 by rw [hμ, hδ]; field_simp; ring,
          intervalIntegral.integral_sub intervalIntegrable_const
            (intervalIntegral.intervalIntegrable_pow 2),
          intervalIntegral.integral_const, integral_pow, smul_eq_mul, smul_eq_mul]
        push_cast
        ring
      rw [intervalIntegral.integral_const_mul, hv, hW,
        show 2 * p - 1 = 2 * p - 2 + 1 by ring, Real.rpow_add_one hδ0.ne']
      ring
  have h := one_sub_le_of_upper (φ := φ) hp (Λ := 0.8595) ha0 hab hψm hψv hΨi hM0 hM2 (by norm_num)
    (concentration_three_fifths hψm hlt.le _) hβμ (by norm_num) hup
  rw [← constB_eq] at h
  have hB : constB (4 / 5) ≤ 2 / 9 := by
    have h1 := Real.log_three_gt_d9
    have h2 := Real.log_three_lt_d9
    have hr : (1.83 : ℝ) ≤ √(4 - (4 / 5) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hm : mConst (4 / 5) ≤ 1 / 3.83 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hk : kConst (4 / 5) ≤ 2.5 := by
      unfold kConst
      linarith
    rw [constB_eq]
    refine (mul_le_mul hk (pow_le_pow_left₀ (mConst_pos _).le hm 2) (sq_nonneg _)
      (by norm_num)).trans (by norm_num)
  have hmax : (4 * (1 / 6) / 3 : ℝ) ^ (2 / p) * constB (4 / 5) ^ (1 - 2 / p) ≤ 2 / 9 :=
    (rpow_mul_rpow_le_max (by norm_num) (constB_pos _) (by positivity)
      ((div_le_one hp0).2 hp.le)).trans (max_le (by norm_num) hB)
  rw [mul_assoc] at h
  have := mul_le_mul hlt.le hmax (mul_nonneg (by positivity)
    (Real.rpow_nonneg (constB_pos _).le _)) (by norm_num)
  norm_num at h this
  linarith

/-! ### The proof of Lemma 5.2 -/

/-- The integrand of `A` is integrable, and `A > 0`. -/
private lemma integrand_constA {α : ℝ} (p : ℝ) (hα : α ∈ Icc (1 : ℝ) (3 / 2)) :
    IntervalIntegrable (fun x ↦ (1 / 4 - x ^ 2) * (2 - min 1 (2 * ratioFun α p x)))
        volume 0 (1 / 2) ∧
      1 / 12 ≤ ∫ x in (0 : ℝ)..(1 / 2), (1 / 4 - x ^ 2) * (2 - min 1 (2 * ratioFun α p x)) := by
  set F : ℝ → ℝ := fun x ↦ (1 / 4 - x ^ 2) * (2 - min 1 (2 * ratioFun α p x)) with hF
  have hm : Measurable F := by
    unfold ratioFun gFun at hF
    rw [hF]
    fun_prop
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hbound : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 1 / 4 - x ^ 2 ≤ F x ∧ F x ≤ 1 / 2 := by
    intro x hx
    have hR := ratioFun_nonneg p hα hx
    have h1 : 0 ≤ 1 / 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h2 : 0 ≤ min 1 (2 * ratioFun α p x) := le_min zero_le_one (by positivity)
    have h3 : min 1 (2 * ratioFun α p x) ≤ 1 := min_le_left _ _
    refine ⟨le_mul_of_one_le_right h1 (by linarith), ?_⟩
    refine (mul_le_mul (by nlinarith : 1 / 4 - x ^ 2 ≤ 1 / 4)
      (by linarith : 2 - min 1 (2 * ratioFun α p x) ≤ 2) (by linarith) (by norm_num)).trans
      (by norm_num)
  have hi : IntervalIntegrable F volume 0 (1 / 2) := by
    refine (intervalIntegrable_const (c := (1 / 2 : ℝ))).mono_fun hm.aestronglyMeasurable ?_
    rw [uIoc_of_le h0]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun x hx ↦ ?_)
    have h := hbound x (Ioc_subset_Icc_self hx)
    have h1 : 0 ≤ 1 / 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
    change ‖F x‖ ≤ ‖(1 / 2 : ℝ)‖
    rw [Real.norm_of_nonneg (h1.trans h.1), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact h.2
  refine ⟨hi, ?_⟩
  have e : ∫ x in (0 : ℝ)..(1 / 2), (1 / 4 - x ^ 2) = 1 / 12 := by
    rw [integral_quarter_sub_sq]
    norm_num
  rw [← e]
  have hc : Continuous fun x : ℝ ↦ 1 / 4 - x ^ 2 := by fun_prop
  exact intervalIntegral.integral_mono_on h0 (hc.intervalIntegrable _ _) hi
    fun x hx ↦ (hbound x hx).1

/-- The factors `1 - y²/d²` of the product over the zeros are nonnegative for `0 ≤ y ≤ δ`, since
`δ ≤ 3δ₀/2 ≤ d`. -/
private lemma one_sub_sq_div_sq_nonneg {δ δ₀ y d : ℝ} {j : ℕ} (hδ₀ : 0 < δ₀)
    (h4 : δ ≤ 3 / 2 * δ₀) (hy0 : 0 ≤ y) (hy : y ≤ δ) (hd : δ₀ * ((j : ℝ) + 3 / 2) ≤ d) :
    0 ≤ 1 - y ^ 2 / d ^ 2 := by
  have h5 : δ ≤ d := by
    refine h4.trans (le_trans ?_ hd)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hδ₀.le
  have hd0 : 0 < d := lt_of_lt_of_le (mul_pos hδ₀ (by positivity)) hd
  rw [sub_nonneg, div_le_one (pow_pos hd0 2)]
  exact pow_le_pow_left₀ hy0 (hy.trans h5) 2

/-- The comparison (5.13) for the zeros on one side: moving `y` from `δ x` to `δ (1 - x)`
multiplies the product over these zeros at least by the partial product of `G_α(1 - x)/G_α(x)`,
`α = δ/δ₀`. -/
private lemma quotProd_mul_prod_le (N : ℕ) {δ δ₀ x : ℝ} {d : ℕ → ℝ} (hδ₀ : 0 < δ₀)
    (hδ : δ₀ ≤ δ) (h4 : δ ≤ 3 / 2 * δ₀) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (hd : ∀ j : ℕ, δ₀ * ((j : ℝ) + 3 / 2) ≤ d j) :
    quotProd N (δ / δ₀) x * ∏ j ∈ Finset.range N, (1 - (δ * x) ^ 2 / d j ^ 2) ≤
      ∏ j ∈ Finset.range N, (1 - (δ * (1 - x)) ^ 2 / d j ^ 2) := by
  have hδ0 : 0 < δ := hδ₀.trans_le hδ
  set α := δ / δ₀ with hα
  have hα0 : 0 ≤ α := (div_pos hδ0 hδ₀).le
  have hα2 : α ≤ 3 / 2 := (div_le_iff₀ hδ₀).2 h4
  have hP : 0 < cosProd N (α * x) :=
    cosProd_pos N (mul_nonneg hα0 hx0) (by nlinarith)
  have hy2 : 0 ≤ δ * x := mul_nonneg hδ0.le hx0
  have hy2' : δ * x ≤ δ := mul_le_of_le_one_right hδ0.le (by linarith)
  rw [quotProd, div_mul_eq_mul_div, div_le_iff₀ hP]
  simp only [cosProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (factor_nonneg j
    (mul_nonneg hα0 (by linarith)) (by nlinarith))
    (one_sub_sq_div_sq_nonneg hδ₀ h4 hy2 hy2' (hd j))) fun j _ ↦ ?_
  rw [hα]
  exact factor_compare hδ0.le hδ₀ (by positivity) (hd j) hx hx0

/-- The product over the zeros of `ψ` at `μ ± y`: that is, over the zeros of `φ` other than the ends
`μ ∓ δ/2` of the gap, together with `0`. It is expressed by the values of `φ`. -/
private noncomputable def restFun (φ : ℂ → ℂ) (μ δ y : ℝ) : ℝ :=
  (φ (μ - y : ℝ)).re * (φ (μ + y : ℝ)).re / (φ μ).re ^ 2 * (1 - y ^ 2 / μ ^ 2) /
    (1 - 4 * y ^ 2 / δ ^ 2) ^ 2

/-- The partial products over the zeros of `ψ` converge to `restFun`. -/
private lemma tendsto_prod_restFun (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t)
    {n : ℕ} {δ μ y : ℝ} (hδ : δ = t (n + 1) - t n) (hμ : μ = (t n + t (n + 1)) / 2)
    (hφμ : φ μ ≠ 0) (hc : 1 - 4 * y ^ 2 / δ ^ 2 ≠ 0) :
    Tendsto (fun N ↦ (∏ j ∈ Finset.range N, (1 - y ^ 2 / rightDist t μ n j ^ 2)) *
        ∏ j ∈ Finset.range (N + (2 * n + 3)), (1 - y ^ 2 / leftDist t μ n j ^ 2)) atTop
      (𝓝 (restFun φ μ δ y)) := by
  have hμa : μ - t n = δ / 2 := by rw [hμ, hδ]; ring
  have hμb : μ - t (n + 1) = -(δ / 2) := by rw [hμ, hδ]; ring
  have h := ((tendsto_prod_zeros hp hφ ht hφμ y).comp
    (tendsto_add_atTop_nat (n + 2))).mul_const (1 - y ^ 2 / μ ^ 2) |>.div_const
      ((1 - 4 * y ^ 2 / δ ^ 2) ^ 2)
  refine h.congr fun N ↦ ?_
  have key := prod_regroup (fun k ↦ 1 - y ^ 2 / (μ - t k) ^ 2)
    (fun k ↦ 1 - y ^ 2 / (μ + t k) ^ 2) (fun j ↦ 1 - y ^ 2 / rightDist t μ n j ^ 2)
    (fun j ↦ 1 - y ^ 2 / leftDist t μ n j ^ 2) (c := 1 - 4 * y ^ 2 / δ ^ 2)
    (d := 1 - y ^ 2 / μ ^ 2) (n := n)
    (by simp only [hμa]; ring) (by simp only [hμb]; ring)
    (fun j ↦ by simp only [rightDist]; rw [show (μ - t (n + 2 + j)) ^ 2 =
      (t (n + 2 + j) - μ) ^ 2 by ring])
    (fun k hk ↦ by
      simp only [leftDist]
      rw [ite_eq_left (by omega), show n - 1 - (n - 1 - k) = k by omega])
    (by simp only [leftDist, lt_irrefl, ite_false, ite_true])
    (fun k ↦ by
      simp only [leftDist]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show n + 1 + k - n - 1 = k by omega])
    N
  rw [Function.comp_apply, add_comm N (n + 2), key]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)

/-- (5.13) in the limit: `restFun` at `δ (1 - x)` is at least `(G_α(1 - x)/G_α(x))²` times `restFun`
at `δ x`, which is nonnegative. -/
private lemma restFun_compare (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (h1 : ∀ n, δ₀ ≤ t (n + 1) - t n) (h2 : δ₀ ≤ t 0) {n : ℕ}
    {δ μ x : ℝ} (hδ : δ = t (n + 1) - t n) (hμ : μ = (t n + t (n + 1)) / 2)
    (h4 : δ ≤ 3 / 2 * δ₀) (hφμ : φ μ ≠ 0) (hx0 : 0 ≤ x) (hx : x < 1 / 2)
    (hαx : δ / δ₀ * x ≠ 1 / 2) (hc1 : 1 - 4 * (δ * (1 - x)) ^ 2 / δ ^ 2 ≠ 0)
    (hc2 : 1 - 4 * (δ * x) ^ 2 / δ ^ 2 ≠ 0) :
    0 ≤ restFun φ μ δ (δ * x) ∧
      gFun (δ / δ₀) (1 - x) / gFun (δ / δ₀) x * (gFun (δ / δ₀) (1 - x) / gFun (δ / δ₀) x) *
        restFun φ μ δ (δ * x) ≤ restFun φ μ δ (δ * (1 - x)) := by
  set α := δ / δ₀
  have hδδ₀ : δ₀ ≤ δ := hδ ▸ h1 n
  have hδ0 : 0 < δ := hδ₀.trans_le hδδ₀
  have hαm : α ∈ Icc (1 : ℝ) (3 / 2) :=
    ⟨(one_le_div hδ₀).2 hδδ₀, (div_le_iff₀ hδ₀).2 h4⟩
  have hα0 : 0 ≤ α := zero_le_one.trans hαm.1
  have hxm : x ∈ Icc (0 : ℝ) (1 / 2) := ⟨hx0, hx.le⟩
  have hαx' : α * (1 - x) ≠ 1 / 2 := by
    have : 1 / 2 < α * (1 - x) := by nlinarith [hαm.1]
    exact this.ne'
  obtain ⟨hr, hl, -⟩ := dist_bounds ht hδ₀ h1 h2 hδ hμ h4
  set HN : ℝ → ℕ → ℝ := fun y N ↦ (∏ j ∈ Finset.range N, (1 - y ^ 2 / rightDist t μ n j ^ 2)) *
    ∏ j ∈ Finset.range (N + (2 * n + 3)), (1 - y ^ 2 / leftDist t μ n j ^ 2) with hHN
  have hHN0 : ∀ y N, 0 ≤ y → y ≤ δ → 0 ≤ HN y N := fun y N hy0 hy ↦ mul_nonneg
    (Finset.prod_nonneg fun j _ ↦ one_sub_sq_div_sq_nonneg hδ₀ h4 hy0 hy (hr j))
    (Finset.prod_nonneg fun j _ ↦ one_sub_sq_div_sq_nonneg hδ₀ h4 hy0 hy (hl j))
  have hy1 : 0 ≤ δ * (1 - x) := mul_nonneg hδ0.le (by linarith)
  have hy1' : δ * (1 - x) ≤ δ := mul_le_of_le_one_right hδ0.le (by linarith)
  have hy2 : 0 ≤ δ * x := mul_nonneg hδ0.le hx0
  have hy2' : δ * x ≤ δ := mul_le_of_le_one_right hδ0.le (by linarith)
  have hstep : ∀ N, quotProd N α x * quotProd (N + (2 * n + 3)) α x * HN (δ * x) N ≤
      HN (δ * (1 - x)) N := by
    intro N
    have hQ : ∀ M, 0 ≤ quotProd M α x := fun M ↦ div_nonneg
      (cosProd_nonneg M (mul_nonneg hα0 (by linarith)) (by nlinarith [hαm.2]))
      (cosProd_nonneg M (mul_nonneg hα0 hx0) (by nlinarith [hαm.2]))
    have h := mul_le_mul (quotProd_mul_prod_le N hδ₀ hδδ₀ h4 hx0 hx.le hr)
      (quotProd_mul_prod_le (N + (2 * n + 3)) hδ₀ hδδ₀ h4 hx0 hx.le hl)
      (mul_nonneg (hQ _) (Finset.prod_nonneg fun j _ ↦
        one_sub_sq_div_sq_nonneg hδ₀ h4 hy2 hy2' (hl j)))
      (Finset.prod_nonneg fun j _ ↦ one_sub_sq_div_sq_nonneg hδ₀ h4 hy1 hy1' (hr j))
    refine le_of_eq_of_le ?_ h
    simp only [hHN]
    ring
  have hlim : ∀ y, 1 - 4 * y ^ 2 / δ ^ 2 ≠ 0 → Tendsto (HN y) atTop (𝓝 (restFun φ μ δ y)) :=
    fun y hy ↦ tendsto_prod_restFun hp hφ ht hδ hμ hφμ hy
  have hqlim := tendsto_quotProd hα0 hx0 (by linarith) hαx' hαx (gFun_pos hαm hxm hαx).ne'
  exact ⟨ge_of_tendsto' (hlim _ hc2) fun N ↦ hHN0 _ N hy2 hy2',
    le_of_tendsto_of_tendsto' ((hqlim.mul (hqlim.comp (tendsto_add_atTop_nat (2 * n + 3)))).mul
      (hlim _ hc2)) (hlim _ hc1) hstep⟩

/-- `Ψ(μ - y) Ψ(μ + y)` factored as in the proof of Lemma 5.2. -/
private lemma psiFun_mul_eq_restFun (hp : 0 < p) (hφ : IsExtremal p φ) {a b δ μ y : ℝ}
    (hab : a < b) (hδ : δ = b - a) (hμ : μ = (a + b) / 2) (hφμ : φ μ ≠ 0) (hδμ : δ < μ)
    (hy0 : 0 ≤ y) (hy : y ≤ δ) (hc : 1 - 4 * y ^ 2 / δ ^ 2 ≠ 0) (hH : 0 ≤ restFun φ μ δ y) :
    psiFun p φ a b (μ - y) * psiFun p φ a b (μ + y) =
      (((φ μ).re ^ 2) ^ p * (16 * μ ^ 4 / δ ^ 4)) *
        (restFun φ μ δ y ^ p * |1 - 4 * y ^ 2 / δ ^ 2| ^ (2 * p - 2) *
          (1 - y ^ 2 / μ ^ 2) ^ (2 - p)) := by
  have hμ0 : 0 < μ := (hy0.trans hy).trans_lt hδμ
  have hE : 0 < 1 - y ^ 2 / μ ^ 2 := by
    rw [sub_pos, div_lt_one (pow_pos hμ0 2)]
    exact pow_lt_pow_left₀ (hy.trans_lt hδμ) hy0 two_ne_zero
  set f : ℝ → ℝ := fun z ↦ (φ z).re with hf
  have hnorm : ∀ z : ℝ, ‖φ z‖ = |f z| := fun z ↦ by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_re_apply hp hφ z]
  have hfμ : f μ ≠ 0 := fun h ↦ hφμ (norm_eq_zero.1 (by rw [hnorm, h, abs_zero]))
  have hprodf : ‖φ (μ - y : ℝ)‖ * ‖φ (μ + y : ℝ)‖ = f μ ^ 2 *
      (restFun φ μ δ y * (1 - 4 * y ^ 2 / δ ^ 2) ^ 2 / (1 - y ^ 2 / μ ^ 2)) := by
    have e : f μ ^ 2 * (restFun φ μ δ y * (1 - 4 * y ^ 2 / δ ^ 2) ^ 2 / (1 - y ^ 2 / μ ^ 2)) =
        f (μ - y) * f (μ + y) := by
      rw [restFun, div_mul_cancel₀ _ (pow_ne_zero 2 hc), mul_div_cancel_right₀ _ hE.ne',
        mul_div_cancel₀ _ (pow_ne_zero 2 hfμ)]
    have h0 : 0 ≤ f (μ - y) * f (μ + y) := by
      rw [← e]
      exact mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg hH (sq_nonneg _)) hE.le)
    rw [hnorm, hnorm, ← abs_mul, abs_of_nonneg h0, e]
  rw [hμ] at hprodf hμ0 hE hH ⊢
  rw [hδ] at hprodf hc hH ⊢
  exact psiFun_mul_psiFun hab rfl hc rfl hE hμ0 hH hprodf

/-- The last step of the lower bound of `𝒫`: the three factors of `Ψ(μ - y) Ψ(μ + y)` are compared
between `y = δ x` (index `2`) and `y = δ (1 - x)` (index `1`). -/
private lemma rpow_factors_le {p Q H₁ H₂ c₁ c₂ E₁ E₂ ρ K : ℝ} (hp : 2 < p) (hQ : 0 ≤ Q)
    (hH₂ : 0 ≤ H₂) (hH : Q * Q * H₂ ≤ H₁) (hρ : 0 < ρ) (hc : |c₁| = |c₂| * ρ) (hE₁ : 0 < E₁)
    (hE : E₁ ≤ E₂) (hK : 0 ≤ K) :
    (Q * Q) ^ p * ρ ^ (2 * p - 2) * (K * (H₂ ^ p * |c₂| ^ (2 * p - 2) * E₂ ^ (2 - p))) ≤
      K * (H₁ ^ p * |c₁| ^ (2 * p - 2) * E₁ ^ (2 - p)) := by
  have hQ2 : 0 ≤ Q * Q := mul_nonneg hQ hQ
  have hH₁ : 0 ≤ H₁ := (mul_nonneg hQ2 hH₂).trans hH
  have hHp : (Q * Q) ^ p * H₂ ^ p ≤ H₁ ^ p := by
    rw [← Real.mul_rpow hQ2 hH₂]
    exact Real.rpow_le_rpow (mul_nonneg hQ2 hH₂) hH (by linarith)
  have hEp : E₂ ^ (2 - p) ≤ E₁ ^ (2 - p) := Real.rpow_le_rpow_of_nonpos hE₁ hE (by linarith)
  rw [hc, Real.mul_rpow (abs_nonneg _) hρ.le]
  have key := mul_le_mul (mul_le_mul_of_nonneg_right hHp
    (show 0 ≤ |c₂| ^ (2 * p - 2) * ρ ^ (2 * p - 2) by positivity)) hEp
    (Real.rpow_nonneg (hE₁.le.trans hE) _) (mul_nonneg (Real.rpow_nonneg hH₁ _) (by positivity))
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left key hK).trans_eq ?_) <;> ring

/-- The lower bound of `𝒫` in the proof of Lemma 5.2. -/
private lemma ratio_sq_mul_le (hp : 2 < p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (h1 : ∀ n, δ₀ ≤ t (n + 1) - t n) (h2 : δ₀ ≤ t 0)
    {n : ℕ} {δ μ x : ℝ} (hδ : δ = t (n + 1) - t n) (hμ : μ = (t n + t (n + 1)) / 2)
    (h4 : δ ≤ 3 / 2 * δ₀) (hx0 : 0 ≤ x) (hx : x < 1 / 2) :
    ratioFun (δ / δ₀) p x ^ 2 * (psiFun p φ (t n) (t (n + 1)) (μ - δ * x) *
        psiFun p φ (t n) (t (n + 1)) (μ + δ * x)) ≤
      psiFun p φ (t n) (t (n + 1)) (μ - δ * (1 - x)) *
        psiFun p φ (t n) (t (n + 1)) (μ + δ * (1 - x)) := by
  have hp0 : 0 < p := two_pos.trans hp
  have hp2 : 1 / 2 ≤ p := by linarith
  set α := δ / δ₀ with hα
  have hδδ₀ : δ₀ ≤ δ := hδ ▸ h1 n
  have hδ0 : 0 < δ := hδ₀.trans_le hδδ₀
  have hαm : α ∈ Icc (1 : ℝ) (3 / 2) :=
    ⟨(one_le_div hδ₀).2 hδδ₀, (div_le_iff₀ hδ₀).2 h4⟩
  have hxm : x ∈ Icc (0 : ℝ) (1 / 2) := ⟨hx0, hx.le⟩
  rcases eq_or_ne (α * x) (1 / 2) with hαx | hαx
  · have : ratioFun α p x = 0 := by
      have hg : gFun α x = 0 := by
        rw [gFun, hαx]
        norm_num
      rw [ratioFun, hg, div_zero, Real.zero_rpow hp0.ne', mul_zero]
    rw [this, zero_pow two_ne_zero, zero_mul]
    exact mul_nonneg (psiFun_nonneg _ _ _ _ _) (psiFun_nonneg _ _ _ _ _)
  have hab : t n < t (n + 1) := ht.1 n.lt_succ_self
  have hφμ : φ μ ≠ 0 :=
    ht.apply_ne_zero_of_mem_Ioo (n := n) ⟨by linarith, by linarith⟩
  have hδμ : δ < μ := (dist_bounds ht hδ₀ h1 h2 hδ hμ h4).2.2
  have hμ0 : 0 < μ := hδ0.trans hδμ
  have h12 : 0 < 1 - 2 * x := by linarith
  have h32 : 0 < 3 - 2 * x := by linarith
  have h12' : 0 < 1 + 2 * x := by linarith
  have hc1 : 1 - 4 * (δ * (1 - x)) ^ 2 / δ ^ 2 = -((1 - 2 * x) * (3 - 2 * x)) := by
    field_simp; ring
  have hc2 : 1 - 4 * (δ * x) ^ 2 / δ ^ 2 = (1 - 2 * x) * (1 + 2 * x) := by
    field_simp; ring
  have hc10 : 1 - 4 * (δ * (1 - x)) ^ 2 / δ ^ 2 ≠ 0 := by
    rw [hc1]; exact neg_ne_zero.2 (mul_pos h12 h32).ne'
  have hc20 : 1 - 4 * (δ * x) ^ 2 / δ ^ 2 ≠ 0 := by
    rw [hc2]; exact (mul_pos h12 h12').ne'
  set Q := gFun α (1 - x) / gFun α x with hQ
  have hQ0 : 0 ≤ Q := gFun_quot_nonneg hαm hxm
  obtain ⟨hH2, hH12⟩ := restFun_compare hp2 hφ ht hδ₀ h1 h2 hδ hμ h4 hφμ hx0 hx hαx hc10 hc20
  rw [← hα, ← hQ] at hH12
  have hy1 : 0 ≤ δ * (1 - x) := mul_nonneg hδ0.le (by linarith)
  have hy1' : δ * (1 - x) ≤ δ := mul_le_of_le_one_right hδ0.le (by linarith)
  have hy2 : 0 ≤ δ * x := mul_nonneg hδ0.le hx0
  have hy2' : δ * x ≤ δ := mul_le_of_le_one_right hδ0.le (by linarith)
  have hH1 := (mul_nonneg (mul_nonneg hQ0 hQ0) hH2).trans hH12
  rw [psiFun_mul_eq_restFun hp0 hφ hab hδ hμ hφμ hδμ hy2 hy2' hc20 hH2,
    psiFun_mul_eq_restFun hp0 hφ hab hδ hμ hφμ hδμ hy1 hy1' hc10 hH1]
  set ρ := (3 - 2 * x) / (1 + 2 * x) with hρ
  have hρ0 : 0 < ρ := div_pos h32 h12'
  have eR : ratioFun α p x ^ 2 = (Q * Q) ^ p * ρ ^ (2 * p - 2) := by
    rw [ratioFun, ← hρ, ← hQ, mul_pow, Real.mul_rpow hQ0 hQ0, ← Real.rpow_mul_natCast hρ0.le,
      show (p - 1) * ((2 : ℕ) : ℝ) = 2 * p - 2 by push_cast; ring]
    ring
  have eC : |1 - 4 * (δ * (1 - x)) ^ 2 / δ ^ 2| = |1 - 4 * (δ * x) ^ 2 / δ ^ 2| * ρ := by
    rw [hc1, hc2, abs_neg, abs_of_pos (mul_pos h12 h32), abs_of_pos (mul_pos h12 h12'), hρ]
    field_simp
  have hE1 : 0 < 1 - (δ * (1 - x)) ^ 2 / μ ^ 2 := by
    rw [sub_pos, div_lt_one (pow_pos hμ0 2)]
    exact pow_lt_pow_left₀ (hy1'.trans_lt hδμ) hy1 two_ne_zero
  have hE : 1 - (δ * (1 - x)) ^ 2 / μ ^ 2 ≤ 1 - (δ * x) ^ 2 / μ ^ 2 :=
    sub_le_sub_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ hy2
      (mul_le_mul_of_nonneg_left (by linarith) hδ0.le) 2) (sq_nonneg _)) 1
  rw [eR]
  exact rpow_factors_le hp hQ0 hH2 hH12 hρ0 eC hE1 hE (by positivity)

/-- `Ψ` is positive between two consecutive positive zeros. -/
private lemma psiFun_pos_of_mem_Ioo (ht : IsZeroSeq φ t) (p : ℝ) {n : ℕ} {z : ℝ}
    (hz : z ∈ Ioo (t n) (t (n + 1))) : 0 < psiFun p φ (t n) (t (n + 1)) z := by
  have hz0 : 0 < z := (ht.pos n).trans hz.1
  exact div_pos (mul_pos (Real.rpow_pos_of_pos
      (norm_pos_iff.2 (ht.apply_ne_zero_of_mem_Ioo hz)) _) (pow_pos hz0 2))
    (mul_pos (abs_pos.2 (sub_ne_zero.2 hz.1.ne')) (abs_pos.2 (sub_ne_zero.2 hz.2.ne)))

/-- The pointwise bound of the proof of Lemma 5.2 for the folded integrand of
`∫_I Ψ - ∫_{J∖I} Ψ`. -/
private lemma fold_psiFun_le (hp : 2 < p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t)
    {δ₀ W : ℝ} (hδ₀ : 0 < δ₀) (h1 : ∀ n, δ₀ ≤ t (n + 1) - t n) (h2 : δ₀ ≤ t 0)
    {n : ℕ} {δ μ x : ℝ} (hδ : δ = t (n + 1) - t n) (hμ : μ = (t n + t (n + 1)) / 2)
    (h4 : δ ≤ 3 / 2 * δ₀) (hle : ∀ x ∈ Icc (t n) (t (n + 1)),
      psiFun p φ (t n) (t (n + 1)) x ≤ W * (1 / 4 - ((x - μ) / δ) ^ 2))
    (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) :
    psiFun p φ (t n) (t (n + 1)) (μ - δ * x) + psiFun p φ (t n) (t (n + 1)) (μ + δ * x) -
          psiFun p φ (t n) (t (n + 1)) (μ - δ * (1 - x)) -
          psiFun p φ (t n) (t (n + 1)) (μ + δ * (1 - x)) ≤
      W * ((1 / 4 - x ^ 2) * (2 - min 1 (2 * ratioFun (δ / δ₀) p x))) := by
  have hx0 := hx.1
  have hx1 := hx.2
  have hδ0 : 0 < δ := hδ₀.trans_le (hδ ▸ h1 n)
  have hδx : 0 < δ * x := mul_pos hδ0 hx0
  have hδx' : δ * x < δ / 2 := by
    have := mul_lt_mul_of_pos_left hx1 hδ0
    linarith
  have : t n = μ - δ / 2 := by rw [hμ, hδ]; ring
  have : t (n + 1) = μ + δ / 2 := by rw [hμ, hδ]; ring
  have hm1 : μ - δ * x ∈ Ioo (t n) (t (n + 1)) := ⟨by linarith, by linarith⟩
  have hm2 : μ + δ * x ∈ Ioo (t n) (t (n + 1)) := ⟨by linarith, by linarith⟩
  have hW1 : psiFun p φ (t n) (t (n + 1)) (μ - δ * x) ≤ W * (1 / 4 - x ^ 2) := by
    have h := hle _ (Ioo_subset_Icc_self hm1)
    rwa [show (μ - δ * x - μ) / δ = -x by field_simp; ring, neg_sq] at h
  have hW2 : psiFun p φ (t n) (t (n + 1)) (μ + δ * x) ≤ W * (1 / 4 - x ^ 2) := by
    have h := hle _ (Ioo_subset_Icc_self hm2)
    rwa [show (μ + δ * x - μ) / δ = x by field_simp; ring] at h
  rw [← mul_assoc]
  exact add_sub_le_mul_two_sub_min (psiFun_pos_of_mem_Ioo ht p hm1)
    (psiFun_pos_of_mem_Ioo ht p hm2) (psiFun_nonneg _ _ _ _ _) (psiFun_nonneg _ _ _ _ _) hW1 hW2
    (ratio_sq_mul_le hp hφ ht hδ₀ h1 h2 hδ hμ h4 hx0.le hx1)

/-- **Lemma 5.2.** `Λ` stands for a bound `λ₀(πδ) ≤ Λ` of the concentration on the intervals of
length `2δ`. -/
theorem IsExtremal.one_sub_le_mul_max (hp : 2 < p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t)
    {δ₀ γ : ℝ} (hδ₀ : 0 < δ₀) (h1 : ∀ n, δ₀ ≤ t (n + 1) - t n) (h2 : γ ≤ t 0) (h3 : δ₀ ≤ γ) {n : ℕ}
    {δ Λ : ℝ} (hδ : δ = t (n + 1) - t n) (h4 : δ ≤ 3 / 2 * δ₀) (hΛ : Λ ≤ 1)
    (hconc : ∀ f ∈ PW 2, ∀ μ : ℝ,
      ∫ x in Icc (μ - δ) (μ + δ), ‖f x‖ ^ 2 ≤ Λ * ∫ x : ℝ, ‖f x‖ ^ 2) :
    1 - Λ ≤ δ * max (constA (δ / δ₀) p) (constB (δ / (γ + δ / 2))) := by
  have hp0 : 0 < p := two_pos.trans hp
  have hab : t n < t (n + 1) := ht.1 n.lt_succ_self
  have ha0 : 0 < t n := ht.pos n
  have hφa : φ (t n) = 0 := ht.apply_eq_zero n
  have hφb : φ (t (n + 1)) = 0 := ht.apply_eq_zero (n + 1)
  have hδδ₀ : δ₀ ≤ δ := hδ ▸ h1 n
  have hδ0 : 0 < δ := hδ₀.trans_le hδδ₀
  have hα : δ / δ₀ ∈ Icc (1 : ℝ) (3 / 2) := ⟨(one_le_div hδ₀).2 hδδ₀, (div_le_iff₀ hδ₀).2 h4⟩
  obtain ⟨ψ, hψm, hψv, M, hM0, hMb, hM2⟩ := exists_psi hp0 hφ ha0 hab hφa hφb
  obtain ⟨hΨi, hΨo⟩ := integral_psiFun_compl hp0 hφ hab hφa hφb
  set μ := (t n + t (n + 1)) / 2 with hμ
  have : 0 < μ := by rw [hμ]; linarith
  set β := δ / (γ + δ / 2) with hβ
  have hγ0 : 0 < γ := hδ₀.trans_le h3
  have hden : 0 < γ + δ / 2 := by positivity
  have hβ2 : β ^ 2 ≤ 4 := by
    have h5 : β ≤ 2 := by
      rw [hβ, div_le_iff₀ hden]
      linarith
    have h6 : 0 ≤ β := div_nonneg hδ0.le hden.le
    nlinarith
  have hβμ : δ / μ ≤ β := by
    have h5 : γ + δ / 2 ≤ μ := by
      have h6 := h2.trans (ht.1.monotone (Nat.zero_le n))
      have : μ = t n + δ / 2 := by rw [hμ, hδ]; ring
      linarith
    exact div_le_div_of_nonneg_left hδ0.le hden h5
  obtain ⟨hIi, hI12⟩ := integrand_constA p hα
  set C := ∫ x in (0 : ℝ)..(1 / 2), (1 / 4 - x ^ 2) * (2 - min 1 (2 * ratioFun (δ / δ₀) p x))
    with hC
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) hI12
  set W := M ^ p * (δ ^ (2 * p - 2) * μ ^ (2 - p) * mConst β ^ (p - 2)) with hW
  have hle : ∀ x ∈ Icc (t n) (t (n + 1)),
      psiFun p φ (t n) (t (n + 1)) x ≤ W * (1 / 4 - ((x - μ) / δ) ^ 2) := by
    intro x hx
    have h := psiFun_le (φ := φ) (β := β) hp ha0 hab hβ2 (hδ ▸ hμ ▸ hβμ) hM0.le
      (fun y hya hyb ↦ (hψv y hya hyb).symm.le.trans (hMb y)) hx
    rwa [← hδ, ← hμ] at h
  have hup : ∫ x in (Icc (μ - δ) (μ + δ))ᶜ, psiFun p φ (t n) (t (n + 1)) x ≤
      M ^ p * (δ ^ (2 * p - 1) * μ ^ (2 - p) * mConst β ^ (p - 2) * C) := by
    refine (setIntegral_compl_le_of_fold_le hΨi hδ hμ hδ0 hΨo (hIi.const_mul W) fun x hx ↦
      fold_psiFun_le hp hφ ht hδ₀ h1 (h3.trans h2) hδ hμ h4 hle hx).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, ← hC, hW, show 2 * p - 1 = 2 * p - 2 + 1 by ring,
      Real.rpow_add_one hδ0.ne']
    ring
  have h := one_sub_le_of_upper hp (a := t n) (b := t (n + 1)) (β := β) (Λ := Λ) (C := C) ha0 hab
    hψm hψv hΨi hM0 hM2 hΛ (hδ ▸ hμ ▸ hconc ψ hψm μ) (hδ ▸ hμ ▸ hβμ) hC0 (hδ ▸ hμ ▸ hup)
  rw [← hδ, ← constB_eq] at h
  have hA : 4 * C / 3 = constA (δ / δ₀) p := by rw [constA, ← hC]; ring
  rw [hA, mul_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hδ0.le)
  -- the geometric mean is at most the maximum
  exact rpow_mul_rpow_le_max (hA ▸ by positivity) (constB_pos β) (by positivity)
    ((div_le_one hp0).2 hp.le)

/-! ### Theorem 1.5 (b): the constants -/

/-- `B ≤ 0.15` for `0 ≤ β ≤ 0.7`. -/
private lemma constB_le {β : ℝ} (h0 : 0 ≤ β) (h : β ≤ 0.7) : constB β ≤ 0.15 := by
  have h1 := Real.log_three_gt_d9
  have h2 := Real.log_three_lt_d9
  have hβ : β ^ 2 ≤ 0.49 := (pow_le_pow_left₀ h0 h 2).trans (by norm_num)
  have hr : (1.87 : ℝ) ≤ √(4 - β ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by linarith [show (0.49 : ℝ) ≤ 4 by norm_num])]
    exact le_trans (by norm_num) (sub_le_sub_left hβ 4)
  have hm : mConst β ≤ 1 / 3.87 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hk : kConst β ≤ 2.14 := by
    unfold kConst
    have := mul_le_mul hβ (show (4 + 3 * Real.log 3) / 3 ≤ 2.44 by linarith)
      (by linarith) (by norm_num)
    linarith
  rw [constB_eq]
  exact (mul_le_mul hk (pow_le_pow_left₀ (mConst_pos _).le hm 2) (sq_nonneg _)
    (by norm_num)).trans (by norm_num)

/-- `ratioFun α p ≥ κ⁴ r₁` for `2 < p ≤ 4`, `κ = 3 G_α(1)`. -/
private lemma le_ratioFun {α α₁ p c x : ℝ} (hα : α ∈ Icc (1 : ℝ) (3 / 2)) (hαα₁ : α ≤ α₁)
    (hα₁ : α₁ < 3 / 2) (hp : 0 < p) (hp4 : p ≤ 4) (hc : c ≤ (3 * gFun α₁ 1) ^ 4)
    (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) (h2 : α * x ≠ 1 / 2) :
    c * ((1 + 2 * x) / (3 - 2 * x)) ≤ ratioFun α p x := by
  have hx0 := hx.1
  have hx1 := hx.2
  have hxm : x ∈ Icc (0 : ℝ) (1 / 2) := ⟨hx0.le, hx1.le⟩
  have h1 : α * (1 - x) ≠ 1 / 2 := by
    have : 1 / 2 < α * (1 - x) := by nlinarith [hα.1]
    exact this.ne'
  have hα₁m : α₁ ∈ Icc (1 : ℝ) (3 / 2) := ⟨hα.1.trans hαα₁, hα₁.le⟩
  have h10 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have g0 : ∀ γ : ℝ, gFun γ 0 = 1 := fun γ ↦ by simp [gFun]
  have hk0 : ∀ γ : ℝ, 1 ≤ γ → γ ≠ 1 / 2 := fun γ h ↦ by intro h'; linarith
  have hanti := gFun_quot_anti hα hα₁m hαα₁ h10 (by simpa using hk0 α hα.1) (by norm_num)
    (by simpa using hk0 α₁ hα₁m.1) (by norm_num)
  rw [sub_zero, g0, g0, div_one, div_one] at hanti
  have hκ1 : 0 ≤ 3 * gFun α₁ 1 := mul_nonneg (by norm_num)
    (gFun_nonneg (by linarith [hα₁m.1]) (by linarith))
  set κ := 3 * gFun α 1
  have hκκ : 3 * gFun α₁ 1 ≤ κ := mul_le_mul_of_nonneg_left hanti (by norm_num)
  have hκ0 : 0 ≤ κ := hκ1.trans hκκ
  set r : ℝ := (1 + 2 * x) / (3 - 2 * x) with hr
  have h3x : 0 < 3 - 2 * x := by linarith
  have h1x : 0 < 1 + 2 * x := by linarith
  have hr0 : 0 < r := div_pos h1x h3x
  set Q := gFun α (1 - x) / gFun α x with hQ
  have hQ0 : 0 ≤ Q := gFun_quot_nonneg hα hxm
  have hQr : κ * r ≤ Q := le_gFun_quot hα hxm hx1.ne h1 h2
  have h11 : (1 : ℝ) ∈ Icc (1 : ℝ) (3 / 2) := by norm_num
  have hQ1 : Q ≤ r := by
    rw [hr, ← gFun_one_quot hxm hx1.ne]
    exact gFun_quot_anti h11 hα hα.1 hxm (by rw [one_mul]; intro h; exact hx1.ne (by linarith))
      (by rw [one_mul]; exact hx1.ne) h1 h2
  set ρ : ℝ := (3 - 2 * x) / (1 + 2 * x) with hρ
  have hρ0 : 0 < ρ := div_pos h3x h1x
  have hρr : ρ * r = 1 := by rw [hρ, hr]; field_simp
  have hρQ0 : 0 ≤ ρ * Q := mul_nonneg hρ0.le hQ0
  have hρQ1 : ρ * Q ≤ 1 := hρr ▸ mul_le_mul_of_nonneg_left hQ1 hρ0.le
  have hκρQ : κ ≤ ρ * Q := by
    have h := mul_le_mul_of_nonneg_left hQr hρ0.le
    rwa [mul_left_comm, hρr, mul_one] at h
  have hR : ratioFun α p x = (ρ * Q) ^ p * r := by
    have e : r = ρ⁻¹ := eq_inv_of_mul_eq_one_right hρr
    rw [ratioFun, ← hρ, ← hQ, Real.rpow_sub_one hρ0.ne', Real.mul_rpow hρ0.le hQ0, e]
    ring
  have h4 : κ ^ 4 ≤ (ρ * Q) ^ p := by
    refine (pow_le_pow_left₀ hκ0 hκρQ 4).trans ?_
    rcases eq_or_lt_of_le hρQ0 with h | h
    · rw [← h, Real.zero_rpow hp.ne', zero_pow four_ne_zero]
    · rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge h hρQ1 (by exact_mod_cast hp4)
  rw [hR]
  exact mul_le_mul_of_nonneg_right
    (hc.trans ((pow_le_pow_left₀ hκ1 hκκ 4).trans h4)) hr0.le

/-- An upper bound of `A` from a lower bound `m` of `min 1 (2 ratioFun)` on an interval. -/
private lemma constA_le {α p : ℝ} (hα : α ∈ Icc (1 : ℝ) (3 / 2)) {c y : ℝ}
    (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) (hc0 : 0 ≤ c) (hc : c * ((1 + 2 * y) / (3 - 2 * y)) ≤ 1)
    (hR : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), α * x ≠ 1 / 2 →
      c * ((1 + 2 * x) / (3 - 2 * x)) ≤ 2 * ratioFun α p x) :
    constA α p ≤ 4 / 3 * (1 / 6 -
      c * (y ^ 3 / 3 + y ^ 2 + 11 / 4 * y + 4 * (Real.log (3 - 2 * y) - Real.log 3)) -
      c * ((1 + 2 * y) / (3 - 2 * y)) * (1 / 12 - y / 4 + y ^ 3 / 3)) := by
  set r : ℝ → ℝ := fun x ↦ (1 + 2 * x) / (3 - 2 * x) with hr
  set F : ℝ → ℝ := fun x ↦ (1 / 4 - x ^ 2) * (2 - min 1 (2 * ratioFun α p x)) with hF
  obtain ⟨hFi, -⟩ := integrand_constA p hα
  have hmono : ∀ x, 0 ≤ x → x ≤ 1 / 2 → ∀ z, x ≤ z → z ≤ 1 / 2 → c * r x ≤ c * r z := by
    intro x hx0 _ z hxz hz
    refine mul_le_mul_of_nonneg_left ?_ hc0
    rw [hr]
    exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  have hne : ∀ᵐ x : ℝ, α * x ≠ 1 / 2 := by
    have h : ∀ᵐ x : ℝ, x ≠ 1 / 2 / α := by simp [ae_iff, measure_singleton]
    filter_upwards [h] with x hx h'
    have hα0 : α ≠ 0 := by
      intro h0
      linarith [hα.1]
    exact hx (by rw [← h']; field_simp)
  have key : ∀ (u v : ℝ) (G : ℝ → ℝ), 0 ≤ u → u ≤ v → v ≤ 1 / 2 →
      IntervalIntegrable G volume u v → IntervalIntegrable F volume u v →
      (∀ x ∈ Ioo u v, α * x ≠ 1 / 2 → F x ≤ G x) → ∫ x in u..v, F x ≤ ∫ x in u..v, G x := by
    intro u v G _ huv _ hG hF' h
    refine intervalIntegral.integral_mono_ae_restrict huv hF' hG ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have h1 : ∀ᵐ x : ℝ, x ≠ u := by simp [ae_iff, measure_singleton]
    have h2 : ∀ᵐ x : ℝ, x ≠ v := by simp [ae_iff, measure_singleton]
    filter_upwards [hne, h1, h2] with x hx hxu hxv hxI
    exact h x ⟨lt_of_le_of_ne hxI.1 hxu.symm, lt_of_le_of_ne hxI.2 hxv⟩ hx
  have hFb : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), ∀ m, m ≤ 1 → m ≤ 2 * ratioFun α p x →
      F x ≤ (1 / 4 - x ^ 2) * (2 - m) := by
    intro x hx m hm1 hm2
    have h1 : 0 ≤ 1 / 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (le_min hm1 hm2) 2) h1
  have huIcc : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 / 2 → uIcc u v ⊆ uIcc 0 (1 / 2) := by
    intro u v hu huv hv
    rw [uIcc_of_le huv, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Icc_subset_Icc hu hv
  have hF1 : IntervalIntegrable F volume 0 y :=
    hFi.mono_set (huIcc 0 y le_rfl hy0 hy)
  have hF2 : IntervalIntegrable F volume y (1 / 2) :=
    hFi.mono_set (huIcc y (1 / 2) hy0 hy le_rfl)
  have hw : IntervalIntegrable (fun x ↦ (1 / 4 - x ^ 2) * r x) volume 0 y := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_))
    rw [uIcc_of_le hy0] at hx
    intro h'
    linarith [hx.2]
  have hqi : ∀ u v : ℝ, IntervalIntegrable (fun x : ℝ ↦ 1 / 4 - x ^ 2) volume u v :=
    fun u v ↦ Continuous.intervalIntegrable (by fun_prop) u v
  have i1 : ∫ x in (0 : ℝ)..y, F x ≤
      2 * (y / 4 - y ^ 3 / 3) - c * ∫ x in (0 : ℝ)..y, (1 / 4 - x ^ 2) * r x := by
    have h := key 0 y (fun x ↦ 2 * (1 / 4 - x ^ 2) - c * ((1 / 4 - x ^ 2) * r x)) le_rfl hy0 hy
      (((hqi 0 y).const_mul 2).sub (hw.const_mul c)) hF1 fun x hx hxα ↦ by
        have hx' : x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hx.1, hx.2.trans_le hy⟩
        refine (hFb x hx' (c * r x) ?_ (hR x hx' hxα)).trans_eq (by ring)
        exact (hmono x hx.1.le hx'.2.le y hx.2.le hy).trans hc
    rw [intervalIntegral.integral_sub ((hqi 0 y).const_mul 2) (hw.const_mul c),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_quarter_sub_sq] at h
    linarith
  have i2 : ∫ x in y..(1 / 2), F x ≤ (2 - c * r y) * (1 / 12 - (y / 4 - y ^ 3 / 3)) := by
    have h := key y (1 / 2) (fun x ↦ (2 - c * r y) * (1 / 4 - x ^ 2)) hy0 hy le_rfl
      ((hqi _ _).const_mul _) hF2 fun x hx hxα ↦ by
        have hx' : x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hy0.trans_lt hx.1, hx.2⟩
        refine (hFb x hx' (c * r y) hc ?_).trans_eq (mul_comm _ _)
        exact (hmono y hy0 hy x hx.1.le hx'.2.le).trans (hR x hx' hxα)
    rw [intervalIntegral.integral_const_mul, integral_quarter_sub_sq] at h
    refine h.trans_eq ?_
    ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hF1 hF2
  rw [constA, ← hF, ← hsplit]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have e := integral_weight_ratio hy0 hy
  simp only [hr] at i1 i2
  rw [e] at i1
  refine (add_le_add i1 i2).trans_eq ?_
  ring

/-- A numerical lower bound `κ` of `3 G_α(1)` for `α ≥ 1`, through `cos (π (α - 1))`. -/
private lemma le_three_mul_gFun_one {α θ D κ : ℝ} (hα : 1 ≤ α) (hθ : Real.pi * (α - 1) ≤ θ)
    (hD : 4 * α ^ 2 - 1 ≤ D) (hκ0 : 0 ≤ κ) (hκ : κ * D ≤ 3 * (1 - θ ^ 2 / 2)) :
    κ ≤ 3 * gFun α 1 := by
  have hθ0 : 0 ≤ Real.pi * (α - 1) := mul_nonneg Real.pi_pos.le (by linarith)
  have h4 : 0 < 4 * α ^ 2 - 1 := by nlinarith
  have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos (Real.pi * (α - 1)) :=
    (sub_le_sub_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ hθ0 hθ 2) two_pos.le) 1).trans
      Real.one_sub_sq_div_two_le_cos
  have e : 3 * gFun α 1 = 3 * Real.cos (Real.pi * (α - 1)) / (4 * α ^ 2 - 1) := by
    rw [gFun, mul_one, mul_one, show Real.pi * α = Real.pi * (α - 1) + Real.pi by ring,
      Real.cos_add_pi, show 1 - 4 * α ^ 2 = -(4 * α ^ 2 - 1) by ring, neg_div_neg_eq,
      mul_div_assoc]
  rw [e, le_div_iff₀ h4]
  have := mul_le_mul_of_nonneg_left hD hκ0
  linarith

/-- `A < 0.163` for `α ≤ 10/(3π)`. -/
private lemma constA_le_step_one {α p : ℝ} (hα1 : 1 ≤ α) (hα : α ≤ 10 / (3 * Real.pi))
    (hp : 0 < p) (hp4 : p ≤ 4) : constA α p ≤ 0.163 := by
  have hπ1 := Real.pi_gt_d6
  have hπ2 := Real.pi_lt_d6
  have := Real.pi_pos
  set α₁ := 10 / (3 * Real.pi) with hα₁
  have hα₁l : α₁ ≤ 1.06104 := by
    rw [hα₁, div_le_iff₀ (by positivity)]
    linarith
  have hα₁u : 1.061 ≤ α₁ := by
    rw [hα₁, le_div_iff₀ (by positivity)]
    linarith
  have hc : (0.499 : ℝ) ≤ (3 * gFun α₁ 1) ^ 4 := by
    have h : (0.8405 : ℝ) ≤ 3 * gFun α₁ 1 := by
      have hθ : Real.pi * (α₁ - 1) = 10 / 3 - Real.pi := by rw [hα₁]; field_simp
      have h2 := pow_le_pow_left₀ (le_trans (by norm_num) hα₁u) hα₁l 2
      exact le_three_mul_gFun_one (θ := 0.191742) (D := 3.50323)
        (le_trans (by norm_num) hα₁u) (by rw [hθ]; linarith) (by linarith) (by norm_num)
        (by norm_num)
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h 4)
  have hm : α ∈ Icc (1 : ℝ) (3 / 2) := ⟨hα1, hα.trans (hα₁l.trans (by norm_num))⟩
  have h := constA_le (p := p) hm (c := 0.998) (y := 1 / 2) (by norm_num) le_rfl (by norm_num)
    (by norm_num) fun x hx hxα ↦ by
      have h := le_ratioFun (p := p) (c := 0.499) hm hα (hα₁l.trans_lt (by norm_num)) hp hp4 hc
        hx hxα
      have e : (0.998 : ℝ) = 2 * 0.499 := by norm_num
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_left h two_pos.le
  refine h.trans ?_
  have e : Real.log (3 - 2 * (1 / 2)) - Real.log 3 = Real.log 2 - Real.log 3 := by norm_num
  rw [e]
  have h1 := Real.log_three_lt_d9
  have h2 := Real.log_two_gt_d9
  norm_num
  linarith

/-- `A < 0.1535` for `α ≤ π/3`. -/
private lemma constA_le_step_two {α p : ℝ} (hα1 : 1 ≤ α) (hα : α ≤ Real.pi / 3)
    (hp : 0 < p) (hp4 : p ≤ 4) : constA α p ≤ 0.1535 := by
  have hπ1 := Real.pi_gt_d6
  have hπ2 := Real.pi_lt_d6
  set α₁ := Real.pi / 3 with hα₁
  have hα₁l : α₁ ≤ 1.047198 := by rw [hα₁]; linarith
  have hα₁u : 1.047197 ≤ α₁ := by rw [hα₁]; linarith
  have hc : (0.589 : ℝ) ≤ (3 * gFun α₁ 1) ^ 4 := by
    have h : (0.8761 : ℝ) ≤ 3 * gFun α₁ 1 := by
      have hθ : Real.pi * (α₁ - 1) ≤ 0.14829 :=
        (mul_le_mul hπ2.le (sub_le_sub_right hα₁l 1) (by linarith) (by norm_num)).trans
          (by norm_num)
      have h2 := pow_le_pow_left₀ (le_trans (by norm_num) hα₁u) hα₁l 2
      exact le_three_mul_gFun_one (D := 3.3865) (le_trans (by norm_num) hα₁u) hθ (by linarith)
        (by norm_num) (by norm_num)
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h 4)
  have hm : α ∈ Icc (1 : ℝ) (3 / 2) := ⟨hα1, hα.trans (hα₁l.trans (by norm_num))⟩
  have h := constA_le (p := p) hm (c := 1.178) (y := 2 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) fun x hx hxα ↦ by
      have h := le_ratioFun (p := p) (c := 0.589) hm hα (hα₁l.trans_lt (by norm_num)) hp hp4 hc
        hx hxα
      have e : (1.178 : ℝ) = 2 * 0.589 := by norm_num
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_left h two_pos.le
  refine h.trans ?_
  -- `log (11/15)` by the series of `log (1 - 4/15)`
  have hlog : -0.3103 ≤ Real.log (3 - 2 * (2 / 5)) - Real.log 3 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := 4 / 15)
      (by rw [abs_of_pos] <;> norm_num) 8
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4 / 15), abs_le] at h
    have e : Real.log (3 - 2 * (2 / 5)) - Real.log 3 = Real.log (1 - 4 / 15) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have h1 := h.1
    norm_num [Finset.sum_range_succ] at h1
    rw [e, show (1 : ℝ) - 4 / 15 = 11 / 15 by norm_num]
    linarith
  linarith

/-- **Theorem 1.5 (a).** `t_1 ≥ 2/π` for `2 ≤ p ≤ 4`. -/
theorem IsExtremal.two_div_pi_le (hp : p ∈ Icc (2 : ℝ) 4) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) : 2 / Real.pi ≤ t 0 := by
  rcases eq_or_lt_of_le hp.1 with h | h
  · subst h
    obtain ⟨m, hm0, hm⟩ := exists_nat_of_apply_eq_zero hφ (ht.pos 0) (ht.apply_eq_zero 0)
    have h1 : (1 : ℝ) ≤ t 0 := hm ▸ by exact_mod_cast hm0
    refine le_trans ?_ h1
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  · exact two_div_pi_le_of_two_lt h hp.2 hφ ht

/-- **Theorem 1.5 (b).** `t_{n+1} - t_n ≥ 2/3` for `2 ≤ p ≤ 4`. -/
theorem IsExtremal.two_thirds_le_sub (hp : p ∈ Icc (2 : ℝ) 4) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) (n : ℕ) : 2 / 3 ≤ t (n + 1) - t n := by
  rcases eq_or_lt_of_le hp.1 with h | h
  · subst h
    obtain ⟨m, -, hm⟩ := exists_nat_of_apply_eq_zero hφ (ht.pos n) (ht.apply_eq_zero n)
    obtain ⟨k, -, hk⟩ := exists_nat_of_apply_eq_zero hφ (ht.pos (n + 1)) (ht.apply_eq_zero (n + 1))
    have h1 : t n < t (n + 1) := ht.1 n.lt_succ_self
    rw [hm, hk] at h1 ⊢
    have h2 : (m : ℝ) + 1 ≤ k := by exact_mod_cast h1
    linarith
  have hp0 : 0 < p := two_pos.trans h
  have hπ1 := Real.pi_gt_d6
  have hπ2 := Real.pi_lt_d6
  have hπ0 := Real.pi_pos
  have hγ : 2 / Real.pi ≤ t 0 := hφ.two_div_pi_le hp ht
  have hγ1 : 0.6366 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ hπ0]
    linarith
  have hγ2 : 2 / Real.pi ≤ 0.63662 := by
    rw [div_le_iff₀ hπ0]
    linarith
  -- the first step: all gaps are at least `2/π`
  have step1 : ∀ m, 2 / Real.pi ≤ t (m + 1) - t m := by
    intro m
    by_contra! hlt
    set δ := t (m + 1) - t m with hδ
    have h35 : 3 / 5 ≤ δ := hφ.three_fifths_le_sub h ht m
    have key := hφ.one_sub_le_mul_max h ht (δ₀ := 3 / 5) (γ := 2 / Real.pi) (by norm_num)
      (hφ.three_fifths_le_sub h ht) hγ (le_trans (by norm_num) hγ1) hδ
      (by linarith) (Λ := 0.8813) (by norm_num)
      fun f hf μ ↦ concentration_two_div_pi hf hlt.le μ
    have hα : δ / (3 / 5) ≤ 10 / (3 * Real.pi) := by
      rw [show (10 : ℝ) / (3 * Real.pi) = 2 / Real.pi / (3 / 5) by field_simp; ring]
      exact div_le_div_of_nonneg_right hlt.le (by norm_num)
    have hA := constA_le_step_one (p := p) ((one_le_div (by norm_num)).2 h35) hα hp0 hp.2
    have hB : constB (δ / (2 / Real.pi + δ / 2)) ≤ 0.15 := by
      refine constB_le (div_nonneg (by linarith) (by linarith)) ?_
      rw [div_le_iff₀ (by linarith)]
      linarith
    have := mul_le_mul (show δ ≤ 0.63662 by linarith) (max_le hA (hB.trans (by norm_num)))
      (le_max_of_le_right (constB_pos _).le) (by norm_num)
    linarith
  -- the second step
  by_contra! hlt
  set δ := t (n + 1) - t n with hδ
  have h2π : 2 / Real.pi ≤ δ := step1 n
  have key := hφ.one_sub_le_mul_max h ht (δ₀ := 2 / Real.pi) (γ := 2 / Real.pi) (by positivity)
    step1 hγ le_rfl hδ (by linarith) (Λ := 0.8973) (by norm_num)
    fun f hf μ ↦ concentration_two_thirds hf hlt.le μ
  have hα : δ / (2 / Real.pi) ≤ Real.pi / 3 := by
    rw [show Real.pi / 3 = 2 / 3 / (2 / Real.pi) by field_simp]
    exact div_le_div_of_nonneg_right hlt.le (by positivity)
  have hA := constA_le_step_two (p := p) ((one_le_div (by positivity)).2 h2π) hα hp0 hp.2
  have hB : constB (δ / (2 / Real.pi + δ / 2)) ≤ 0.15 := by
    refine constB_le (div_nonneg (by linarith) (by linarith)) ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have := mul_le_mul hlt.le (max_le hA (hB.trans (by norm_num)))
    (le_max_of_le_right (constB_pos _).le) (by norm_num)
  linarith

end PointEval
