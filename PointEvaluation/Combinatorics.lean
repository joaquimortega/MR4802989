/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The combinatorial inequality of Section 6

The real-variable argument behind `integral_kernelK_le`: one induction replaces the algorithm of
Lemmas 6.4–6.6 of the paper. Here `h = 2/p ∈ [1/2, 1)`, the points `τ 1 < τ 2 < …` are the positive
zeros (`τ 0 = 0`), and `g` stands for `K_+²`: on `(τ n, τ (n+1))` (the level `n`) it is
`(sin (π (x - n) / h) / (π x))_+²`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PointEval.Comb

/-- The data of the combinatorial inequality. -/
structure Data where
  /-- The number `2 / p`. -/
  h : ℝ
  /-- The levels: `τ 0 = 0` and `τ n` is the `n`-th positive zero. -/
  τ : ℕ → ℝ
  /-- The function `K_+²`. -/
  g : ℝ → ℝ
  half_le : 1 / 2 ≤ h
  lt_one : h < 1
  τ_zero : τ 0 = 0
  le_τ_one : 2 / Real.pi ≤ τ 1
  gap : ∀ n, 1 ≤ n → 2 / 3 ≤ τ (n + 1) - τ n
  g_nonneg : ∀ y, 0 ≤ g y
  g_integrable : IntegrableOn g (Ioi 0)
  g_eq : ∀ (n : ℕ) (y : ℝ), 0 < y → τ n < y → y < τ (n + 1) →
    g y = max (Real.sin (Real.pi * (y - n) / h) / (Real.pi * y)) 0 ^ 2

variable (D : Data) {X x y z a b ξ η ℓ x' : ℝ}

namespace Data

/-- `S(y - ξ) w(y)`, where `S u = sin² (π u / h)` and `w y = 1 / (π y)²`. -/
noncomputable def F (ξ y : ℝ) : ℝ := Real.sin (Real.pi * (y - ξ) / D.h) ^ 2 / (Real.pi * y) ^ 2

/-- The integral of `S(y - x) w(y)` over `(x, b)`. -/
noncomputable def P (x b : ℝ) : ℝ := ∫ y in x..b, D.F x y

/-- The integral over a whole interval `(x, x + h)`. -/
noncomputable def J (x : ℝ) : ℝ := D.P x (x + D.h)

/-- The integral of `S(y - x) w(y)` over `(x, ∞)`. -/
noncomputable def V (x : ℝ) : ℝ := ∫ y in Ioi x, D.F x y

/-- The integral of `g` over `(a, X)`. -/
private noncomputable def T (X a : ℝ) : ℝ := ∫ y in Ioc a X, D.g y

/-- The number `h = 2 / p` is positive. -/
lemma h_pos : 0 < D.h := by linarith [D.half_le]

/-- The integrand `S(y - ξ) w(y)` is nonnegative. -/
private lemma F_nonneg (ξ y : ℝ) : 0 ≤ D.F ξ y := by unfold F; positivity

/-- `S(y - ξ) w(y)` is periodic in `ξ` with period `h`. -/
private lemma F_add_int_mul (ξ y : ℝ) (k : ℤ) : D.F (ξ + D.h * k) y = D.F ξ y := by
  have h0 := D.h_pos.ne'
  have e : Real.pi * (y - (ξ + D.h * k)) / D.h
      = Real.pi * (y - ξ) / D.h - k * Real.pi := by field_simp; ring
  unfold F
  rw [e, Real.sin_sub_int_mul_pi, mul_pow, ← zpow_natCast ((-1 : ℝ) ^ k), ← zpow_mul,
    mul_comm k, zpow_mul]
  norm_num

/-- The translation of `ξ` by one period `h`. -/
private lemma F_add_h (ξ y : ℝ) : D.F (ξ + D.h) y = D.F ξ y := by
  simpa using D.F_add_int_mul ξ y 1

/-- The bound `S(y - x) w(y) ≤ 8 / (1 + y²)` for `0 ≤ x ≤ y`, which gives integrability. -/
private lemma F_le (hx : 0 ≤ x) (hy : x ≤ y) : D.F x y ≤ 8 / (1 + y ^ 2) := by
  have h0 := D.h_pos
  have hπ := Real.pi_gt_three
  rcases (hx.trans hy).eq_or_lt with h | hy0
  · have : D.F x y = 0 := by simp [F, ← h]
    rw [this]; positivity
  unfold F
  rcases le_or_gt y 1 with h1 | h1
  · have hs : |Real.sin (Real.pi * (y - x) / D.h)| ≤ Real.pi * y / D.h := by
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_of_nonneg (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) h0.le)]
      gcongr
      linarith
    have hs2 : Real.sin (Real.pi * (y - x) / D.h) ^ 2 ≤ (Real.pi * y / D.h) ^ 2 :=
      sq_le_sq.2 (hs.trans (le_abs_self _))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (Real.pi * y / D.h) ^ 2 ≤ 4 * (Real.pi * y) ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have : 1 ≤ 4 * D.h ^ 2 := by nlinarith [D.half_le]
      nlinarith [sq_nonneg (Real.pi * y)]
    have : y ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (Real.pi * y), sq_nonneg (Real.sin (Real.pi * (y - x) / D.h))]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hs := Real.sin_sq_le_one (Real.pi * (y - x) / D.h)
    have : 1 ≤ y ^ 2 := by nlinarith
    have : 9 * y ^ 2 ≤ (Real.pi * y) ^ 2 := by
      rw [mul_pow]; gcongr; nlinarith
    nlinarith [sq_nonneg (Real.sin (Real.pi * (y - x) / D.h))]

/-- The integrand `S(y - ξ) w(y)` is measurable in `y`. -/
private lemma measurable_F (ξ : ℝ) : Measurable (D.F ξ) := by unfold F; fun_prop

/-- `S(y - x) w(y)` is integrable on `(x, ∞)`. -/
private lemma integrableOn_F (hx : 0 ≤ x) : IntegrableOn (D.F x) (Ioi x) := by
  have hi : Integrable fun y : ℝ ↦ 8 / (1 + y ^ 2) := by
    simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul 8
  refine Integrable.mono' hi.integrableOn (D.measurable_F x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_of_nonneg (D.F_nonneg _ _)]
  exact D.F_le hx (le_of_lt hy)

/-- `S(y - x) w(y)` is integrable on the intervals to the right of `x`. -/
private lemma intervalIntegrable_F (hx : 0 ≤ x) (ha : x ≤ a) (hb : x ≤ b) :
    IntervalIntegrable (D.F x) volume a b := by
  rw [intervalIntegrable_iff]
  refine (D.integrableOn_F hx).mono_set fun y hy ↦ ?_
  exact lt_of_le_of_lt (le_min ha hb) hy.1

/-- Monotonicity in the domain: the integrand is nonnegative. -/
private lemma integral_F_mono (hx : 0 ≤ x) {c d : ℝ} (hc : x ≤ c) (hca : c ≤ a) (hab : a ≤ b)
    (hbd : b ≤ d) : ∫ y in a..b, D.F x y ≤ ∫ y in c..d, D.F x y :=
  intervalIntegral.integral_mono_interval hca hab hbd
    (ae_of_all _ fun y ↦ D.F_nonneg x y)
    (D.intervalIntegrable_F hx hc (hc.trans (hca.trans (hab.trans hbd))))

/-- The integral over a subinterval of `(x, x + h)` is at most `J x`. -/
private lemma integral_F_le_J (hx : 0 ≤ x) (ha : x ≤ a) (hab : a ≤ b) (hb : b ≤ x + D.h) :
    ∫ y in a..b, D.F x y ≤ D.J x :=
  D.integral_F_mono hx le_rfl ha hab hb

/-- `P x b ≤ J x` for `b ∈ [x, x + h]`. -/
private lemma P_le_J (hx : 0 ≤ x) (hab : x ≤ b) (hb : b ≤ x + D.h) : D.P x b ≤ D.J x :=
  D.integral_F_le_J hx le_rfl hab hb

/-- Moving an interval to the left increases the integral. -/
private lemma P_shift_le (hx : 0 ≤ x) (hx' : x ≤ x') (hℓ : 0 ≤ ℓ) :
    D.P x' (x' + ℓ) ≤ D.P x (x + ℓ) := by
  have hx'0 : 0 ≤ x' := hx.trans hx'
  have e : ∀ c : ℝ, D.P c (c + ℓ) = ∫ u in (0 : ℝ)..ℓ, D.F c (u + c) := by
    intro c
    rw [intervalIntegral.integral_comp_add_right (fun y ↦ D.F c y), zero_add, add_comm ℓ]
    rfl
  have hi : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun u ↦ D.F c (u + c)) volume 0 ℓ := by
    intro c hc
    have := (D.intervalIntegrable_F (a := c) (b := ℓ + c) hc le_rfl (by linarith)).comp_add_right c
    simpa using this
  rw [e, e]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hℓ (hi x' hx'0) (hi x hx) fun u hu ↦ ?_
  have hux : 0 < u + x := by linarith [hu.1]
  simp only [F, add_sub_cancel_right]
  gcongr

/-- `V` is decreasing on `[0, ∞)`. -/
private lemma V_anti (hx : 0 ≤ x) (hxy : x ≤ y) : D.V y ≤ D.V x := by
  have e : ∀ c : ℝ, 0 ≤ c → Tendsto (fun ℓ ↦ D.P c (c + ℓ)) atTop (𝓝 (D.V c)) := fun c hc ↦
    intervalIntegral_tendsto_integral_Ioi c (D.integrableOn_F hc)
      (tendsto_atTop_add_const_left _ c tendsto_id)
  refine le_of_tendsto_of_tendsto (e y (hx.trans hxy)) (e x hx) ?_
  filter_upwards [eventually_ge_atTop 0] with ℓ hℓ
  exact D.P_shift_le hx hxy hℓ

/-- Splitting off the first interval: `V x = J x + V (x + h)`. -/
private lemma V_eq (hx : 0 ≤ x) : D.V x = D.J x + D.V (x + D.h) := by
  have h0 := D.h_pos
  have hF : D.F (x + D.h) = D.F x := funext fun y ↦ D.F_add_h x y
  unfold V J P
  rw [hF, intervalIntegral.integral_interval_add_Ioi' (D.intervalIntegrable_F hx le_rfl
    (by linarith)) ((D.integrableOn_F hx).mono_set (Ioi_subset_Ioi (by linarith)))]

/-- `V` is nonnegative. -/
private lemma V_nonneg (x : ℝ) : 0 ≤ D.V x := integral_nonneg fun y ↦ D.F_nonneg x y

/-- The gluing inequality (Lemma 6.6 of the paper): a piece at the beginning of an interval and a
piece at the end of another one, of total length at most `h`. -/
private lemma glue (hx : 0 ≤ x) (hx' : x ≤ x') (hℓ : 0 ≤ ℓ) (ha : a ≤ η) (hη : x + D.h ≤ η)
    (hlen : ℓ + (η - a) ≤ D.h) :
    D.P x' (x' + ℓ) + ∫ y in a..η, D.F (η - D.h) y ≤ D.J x := by
  have h0 := D.h_pos
  set d := η - (x + D.h)
  have had : x + ℓ ≤ a - d := by linarith
  have had' : a - d ≤ x + D.h := by linarith
  have hsecond : ∫ y in a..η, D.F (η - D.h) y ≤ ∫ y in (a - d)..(x + D.h), D.F x y := by
    have e : ∫ y in a..η, D.F (η - D.h) y
        = ∫ y in (a - d)..(x + D.h), D.F (η - D.h) (y + d) := by
      rw [intervalIntegral.integral_comp_add_right (fun y ↦ D.F (η - D.h) y), sub_add_cancel]
      congr 1
      ring
    rw [e]
    have i1 : IntervalIntegrable (fun y ↦ D.F (η - D.h) (y + d)) volume (a - d) (x + D.h) := by
      have := (D.intervalIntegrable_F (x := η - D.h) (a := a) (b := η) (by linarith) (by linarith)
        (by linarith)).comp_add_right d
      have e2 : η - d = x + D.h := by linarith
      rwa [e2] at this
    refine intervalIntegral.integral_mono_on_of_le_Ioo had' i1
      (D.intervalIntegrable_F hx (by linarith) (by linarith)) fun y hy ↦ ?_
    have hy0 : 0 < y := by linarith [hy.1]
    have e3 : y + d - (η - D.h) = y - x := by linarith
    simp only [F, e3]
    gcongr
    linarith
  have hfirst := D.P_shift_le hx hx' hℓ
  have hsum : D.P x (x + ℓ) + ∫ y in (a - d)..(x + D.h), D.F x y ≤ D.J x := by
    have i1 : IntervalIntegrable (D.F x) volume x (a - d) :=
      D.intervalIntegrable_F hx le_rfl (by linarith)
    have i2 : IntervalIntegrable (D.F x) volume (a - d) (x + D.h) :=
      D.intervalIntegrable_F hx (by linarith) (by linarith)
    have hJ : D.J x = (∫ y in x..(a - d), D.F x y) + ∫ y in (a - d)..(x + D.h), D.F x y :=
      (intervalIntegral.integral_add_adjacent_intervals i1 i2).symm
    have := D.integral_F_mono (x := x) (a := x) (b := x + ℓ) (c := x) (d := a - d) hx le_rfl
      le_rfl (by linarith) had
    rw [hJ]
    unfold P
    linarith
  linarith

/-! ### The function `g` on the levels -/

/-- The function `g` is integrable on the intervals of `[0, ∞)`. -/
private lemma g_intervalIntegrable (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable D.g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact D.g_integrable.mono_set fun y hy ↦ lt_of_le_of_lt ha hy.1

/-- On the level `n` the phase can be taken at any point of `n + 2 h ℤ`. -/
private lemma sin_level (n : ℕ) (k : ℤ) (hξ : ξ = n + 2 * D.h * k) (y : ℝ) :
    Real.sin (Real.pi * (y - n) / D.h) = Real.sin (Real.pi * (y - ξ) / D.h) := by
  have h0 := D.h_pos.ne'
  have e : Real.pi * (y - n) / D.h = Real.pi * (y - ξ) / D.h + k * (2 * Real.pi) := by
    rw [hξ]; field_simp; ring
  rw [e, Real.sin_add_int_mul_two_pi]

/-- The integral of `g` over a part of an interval of level `n`. -/
private lemma integral_g_on {n : ℕ} {k : ℤ} (hξ : ξ = n + 2 * D.h * k) (hξ0 : 0 ≤ ξ)
    (ha : D.τ n ≤ a)
    (hab : a ≤ b) (hb : b ≤ D.τ (n + 1)) (hξa : ξ ≤ a) (hbξ : b ≤ ξ + D.h) :
    ∫ y in a..b, D.g y = ∫ y in a..b, D.F ξ y := by
  have h0 := D.h_pos
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  have hy0 : 0 < y := by linarith [hy.1]
  rw [D.g_eq n y hy0 (ha.trans_lt hy.1) (hy.2.trans_le hb), D.sin_level n k hξ]
  have hs : 0 ≤ Real.sin (Real.pi * (y - ξ) / D.h) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact div_nonneg (mul_nonneg Real.pi_pos.le (by linarith [hy.1])) h0.le
    · rw [div_le_iff₀ h0]
      exact mul_le_mul_of_nonneg_left (by linarith [hy.2]) Real.pi_pos.le
  rw [max_eq_left (div_nonneg hs (mul_nonneg Real.pi_pos.le hy0.le)), div_pow]
  rfl

/-- `g` vanishes in the gaps of level `n`. -/
private lemma integral_g_off {n : ℕ} {k : ℤ} (hξ : ξ = n + 2 * D.h * k) (ha0 : 0 ≤ a)
    (ha : D.τ n ≤ a)
    (hab : a ≤ b) (hb : b ≤ D.τ (n + 1)) (hξa : ξ + D.h ≤ a) (hbξ : b ≤ ξ + 2 * D.h) :
    ∫ y in a..b, D.g y = 0 := by
  have h0 := D.h_pos
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  have hy0 : 0 < y := by linarith [hy.1]
  rw [D.g_eq n y hy0 (ha.trans_lt hy.1) (hy.2.trans_le hb), D.sin_level n k hξ]
  have hs : Real.sin (Real.pi * (y - ξ) / D.h) ≤ 0 := by
    rw [← Real.sin_sub_two_pi]
    apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
    · rw [sub_nonpos, div_le_iff₀ h0]
      nlinarith [mul_le_mul_of_nonneg_left
        (show y - ξ ≤ 2 * D.h by linarith [hy.2]) Real.pi_pos.le]
    · have : Real.pi ≤ Real.pi * (y - ξ) / D.h := by
        rw [le_div_iff₀ h0]
        exact mul_le_mul_of_nonneg_left (by linarith [hy.1]) Real.pi_pos.le
      linarith
  rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hs (mul_nonneg Real.pi_pos.le hy0.le))]
  norm_num

/-- `T X a` vanishes for `a ≥ X`. -/
private lemma T_of_le (ha : X ≤ a) : D.T X a = 0 := by simp [T, Ioc_eq_empty_of_le ha]

/-- Subadditivity of `T`: `T X a` is at most the integral of `g` over `(a, b)` plus `T X b`. -/
private lemma T_split (ha : 0 ≤ a) (hab : a ≤ b) : D.T X a ≤ (∫ y in a..b, D.g y) + D.T X b := by
  have hb : 0 ≤ b := ha.trans hab
  have i1 : IntegrableOn D.g (Ioc a b) :=
    D.g_integrable.mono_set fun y hy ↦ lt_of_le_of_lt ha hy.1
  have i2 : IntegrableOn D.g (Ioc b X) :=
    D.g_integrable.mono_set fun y hy ↦ lt_of_le_of_lt hb hy.1
  have hd : Disjoint (Ioc a b) (Ioc b X) := Ioc_disjoint_Ioc_of_le le_rfl
  unfold T
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_union hd measurableSet_Ioc i1 i2]
  refine setIntegral_mono_set (i1.union i2) (ae_of_all _ D.g_nonneg) (ae_of_all _ fun y hy ↦ ?_)
  rcases le_or_gt y b with h | h
  · exact Or.inl ⟨hy.1, h⟩
  · exact Or.inr ⟨h, hy.2⟩

/-! ### The two claims -/

/-- The claim (R'), at the point `z`. -/
private def R (X z : ℝ) : Prop :=
  ∀ (m : ℕ) (k : ℤ), z = m + 2 * D.h * k → D.τ m ≤ z + D.h → z + D.h ≤ D.τ (m + 1) →
    D.T X (z + D.h) ≤ D.V (z + 1) ∨
      (D.h < 2 / 3 ∧ D.τ (m + 1) < z + 1 ∧ z + 1 ≤ D.τ (m + 2) ∧ D.τ (m + 2) < z + 2 - D.h ∧
        D.T X (z + D.h) ≤ D.V (z + 2 - 2 * D.h))

/-- The claim (Z'), at the point `x`. -/
private def Z (X x : ℝ) : Prop :=
  ∀ (n : ℕ) (k : ℤ), x = n + 2 * D.h * k → x ≤ D.τ (n + 1) → D.τ (n + 1) < x + D.h →
    D.P x (D.τ (n + 1)) + D.T X (max (D.τ (n + 1)) (x + 1 - D.h)) ≤ D.J x + D.V (x + 1) ∨
      ((D.τ (n + 2) < x + 1 ∨
          (D.h < 2 / 3 ∧ x + 1 ≤ D.τ (n + 2) ∧ D.τ (n + 2) < x + 2 - D.h)) ∧
        D.P x (D.τ (n + 1)) + D.T X (max (D.τ (n + 1)) (x + 1 - D.h)) ≤ D.V x)

/-- The induction step is at least `c`. -/
private noncomputable def c : ℝ := min (1 / 2) (2 - 2 * D.h)

/-- The induction step `c` is positive. -/
private lemma c_pos : 0 < D.c := lt_min (by norm_num) (by linarith [D.lt_one])

/-- `c ≤ 1 / 2`. -/
private lemma c_le_half : D.c ≤ 1 / 2 := min_le_left _ _

/-- `c ≤ 2 - 2 h`. -/
private lemma c_le : D.c ≤ 2 - 2 * D.h := min_le_right _ _

/-- The claim (R) `T (z + h) ≤ V (z + h)`, weaker than (R'). -/
private lemma R.weak (H : D.R X z) (hz0 : 0 ≤ z) {m : ℕ} {k : ℤ} (hz : z = m + 2 * D.h * k)
    (h1 : D.τ m ≤ z + D.h) (h2 : z + D.h ≤ D.τ (m + 1)) : D.T X (z + D.h) ≤ D.V (z + D.h) := by
  have h0 := D.h_pos
  have hl := D.lt_one
  rcases H m k hz h1 h2 with h | ⟨h23, _, _, _, h⟩
  · exact h.trans (D.V_anti (by linarith) (by linarith))
  · exact h.trans (D.V_anti (by linarith) (by linarith))

/-- The claim (Z), weaker than (Z'): the right-hand side is `V x`. -/
private lemma Z.weak (H : D.Z X x) (hx0 : 0 ≤ x) {n : ℕ} {k : ℤ} (hx : x = n + 2 * D.h * k)
    (h1 : x ≤ D.τ (n + 1)) (h2 : D.τ (n + 1) < x + D.h) :
    D.P x (D.τ (n + 1)) + D.T X (max (D.τ (n + 1)) (x + 1 - D.h)) ≤ D.V x := by
  have hl := D.lt_one
  rcases H n k hx h1 h2 with h | ⟨_, h⟩
  · have := D.V_anti (x := x + D.h) (y := x + 1) (by linarith) (by linarith)
    have := D.V_eq hx0
    linarith
  · exact h

/-- `T y ≤ V y` if a whole interval of level `m` starts at `y` (Remark (A)). -/
private lemma T_le_V_of_start (H : D.R X y) (hy0 : 0 ≤ y) {m : ℕ} {k : ℤ} (hy : y = m + 2 * D.h * k)
    (h1 : D.τ m ≤ y) (h2 : y + D.h ≤ D.τ (m + 1)) : D.T X y ≤ D.V y := by
  have h0 := D.h_pos
  have hs := D.T_split (X := X) (a := y) (b := y + D.h) hy0 (by linarith)
  have e : ∫ u in y..(y + D.h), D.g u = D.J y :=
    D.integral_g_on hy hy0 h1 (by linarith) h2 le_rfl le_rfl
  have := H.weak D hy0 hy (by linarith) h2
  have := D.V_eq hy0
  linarith

/-! ### Step of (R') -/

variable {m n : ℕ} {k : ℤ}

/-- Case 1 of the proof of (R): `t_{m+1} ≥ z + 2 h`. -/
private lemma R_case1 (IH : ∀ y, z + D.c ≤ y → D.R X y ∧ D.Z X y) (hz0 : 0 ≤ z)
    (hz : z = m + 2 * D.h * k) (h1 : D.τ m ≤ z + D.h) (hs : z + 2 * D.h ≤ D.τ (m + 1)) :
    D.T X (z + D.h) ≤ D.V (z + 1) := by
  have h0 := D.h_pos
  have hh := D.half_le
  have hl := D.lt_one
  have hc := D.c_le_half
  have hoff : ∫ u in (z + D.h)..(z + 2 * D.h), D.g u = 0 :=
    D.integral_g_off hz (by linarith) h1 (by linarith) hs le_rfl le_rfl
  have hsp := D.T_split (X := X) (a := z + D.h) (b := z + 2 * D.h) (by linarith) (by linarith)
  have hy : z + 2 * D.h = m + 2 * D.h * ((k + 1 : ℤ) : ℝ) := by rw [hz]; push_cast; ring
  have hmono := D.V_anti (x := z + 1) (y := z + 2 * D.h) (by linarith) (by linarith)
  have IH2 := IH (z + 2 * D.h) (by linarith)
  rcases le_or_gt (z + 3 * D.h) (D.τ (m + 1)) with h3 | h3
  · have := D.T_le_V_of_start IH2.1 (by linarith) hy (by linarith) (by linarith)
    linarith
  set s := D.τ (m + 1) with hsdef
  have hZw := IH2.2.weak D (x := z + 2 * D.h) (by linarith) hy hs (by linarith)
  have hon : ∫ u in (z + 2 * D.h)..s, D.g u = D.P (z + 2 * D.h) s :=
    D.integral_g_on hy (by linarith) (by linarith) hs le_rfl le_rfl (by linarith)
  have hsp2 := D.T_split (X := X) (a := z + 2 * D.h) (b := s) (by linarith) hs
  rcases le_or_gt (z + 1 + D.h) s with h4 | h4
  · rw [← hsdef, max_eq_left (by linarith)] at hZw
    linarith
  have hgap : 2 / 3 ≤ D.τ (m + 2) - s := D.gap (m + 1) (by omega)
  have hz1 : z + 1 = ((m + 1 : ℕ) : ℝ) + 2 * D.h * k := by rw [hz]; push_cast; ring
  have harr : ∫ u in s..(z + 1 + D.h), D.g u = ∫ u in s..(z + 1 + D.h), D.F (z + 1) u :=
    D.integral_g_on hz1 (by linarith) le_rfl h4.le
      (show z + 1 + D.h ≤ D.τ (m + 2) by linarith) (by linarith) le_rfl
  have hglue := D.glue (x := z + 1) (x' := z + 2 * D.h) (ℓ := s - (z + 2 * D.h)) (a := s)
    (η := z + 1 + D.h) (by linarith) (by linarith) (by linarith) h4.le le_rfl (by linarith)
  rw [add_sub_cancel, add_sub_cancel_right] at hglue
  have hR := (IH (z + 1) (by linarith)).1.weak D (by linarith) hz1
    (show s ≤ z + 1 + D.h by linarith) (show z + 1 + D.h ≤ D.τ (m + 2) by linarith)
  have hsp3 := D.T_split (X := X) (a := s) (b := z + 1 + D.h) (by linarith) h4.le
  have hV := D.V_eq (x := z + 1) (by linarith)
  linarith

/-- Case 2 of the proof of (R): `z + 1 ≤ t_{m+1} < z + 2 h`. -/
private lemma R_case2 (IH : ∀ y, z + D.c ≤ y → D.R X y ∧ D.Z X y) (hz0 : 0 ≤ z)
    (hz : z = m + 2 * D.h * k) (h1 : D.τ m ≤ z + D.h) (hs1 : z + 1 ≤ D.τ (m + 1))
    (hs2 : D.τ (m + 1) < z + 2 * D.h) : D.T X (z + D.h) ≤ D.V (z + 1) := by
  have hl := D.lt_one
  have hc := D.c_le_half
  set s := D.τ (m + 1)
  have hgap : 2 / 3 ≤ D.τ (m + 2) - s := D.gap (m + 1) (by omega)
  have hoff : ∫ u in (z + D.h)..s, D.g u = 0 :=
    D.integral_g_off hz (by linarith) h1 (by linarith) le_rfl le_rfl hs2.le
  have hsp := D.T_split (X := X) (a := z + D.h) (b := s) (by linarith) (by linarith)
  have hz1 : z + 1 = ((m + 1 : ℕ) : ℝ) + 2 * D.h * k := by rw [hz]; push_cast; ring
  have IH1 := IH (z + 1) (by linarith)
  rcases le_or_gt (z + 1 + D.h) (D.τ (m + 2)) with h3 | h3
  · have harr : ∫ u in s..(z + 1 + D.h), D.g u = ∫ u in s..(z + 1 + D.h), D.F (z + 1) u :=
      D.integral_g_on hz1 (by linarith) le_rfl (by linarith) h3 hs1 le_rfl
    have hJ := D.integral_F_le_J (x := z + 1) (a := s) (b := z + 1 + D.h) (by linarith) hs1
      (by linarith) le_rfl
    have hsp2 := D.T_split (X := X) (a := s) (b := z + 1 + D.h) (by linarith) (by linarith)
    have hR := IH1.1.weak D (by linarith) hz1 (show s ≤ z + 1 + D.h by linarith) h3
    have hV := D.V_eq (x := z + 1) (by linarith)
    linarith
  set s' := D.τ (m + 2)
  have harr : ∫ u in s..s', D.g u = ∫ u in s..s', D.F (z + 1) u :=
    D.integral_g_on hz1 (by linarith) le_rfl (by linarith) le_rfl hs1 h3.le
  have hP := D.integral_F_mono (x := z + 1) (a := s) (b := s') (c := z + 1) (d := s')
    (by linarith) le_rfl hs1 (by linarith) le_rfl
  have hsp2 := D.T_split (X := X) (a := s) (b := s') (by linarith) (by linarith)
  have hZ := IH1.2.weak D (x := z + 1) (by linarith) hz1 (show z + 1 ≤ s' by linarith) h3
  rw [show D.τ (m + 1 + 1) = s' from rfl, max_eq_left (by linarith)] at hZ
  unfold P at hZ
  linarith

/-- Case 3 of the proof of (R): `z + h ≤ t_{m+1} < z + 1`. -/
private lemma R_case3 (IH : ∀ y, z + D.c ≤ y → D.R X y ∧ D.Z X y) (hz0 : 0 ≤ z)
    (hz : z = m + 2 * D.h * k) (h1 : D.τ m ≤ z + D.h) (hs1 : z + D.h ≤ D.τ (m + 1))
    (hs2 : D.τ (m + 1) < z + 1) :
    D.T X (z + D.h) ≤ D.V (z + 1) ∨
      (D.h < 2 / 3 ∧ D.τ (m + 1) < z + 1 ∧ z + 1 ≤ D.τ (m + 2) ∧ D.τ (m + 2) < z + 2 - D.h ∧
        D.T X (z + D.h) ≤ D.V (z + 2 - 2 * D.h)) := by
  have h0 := D.h_pos
  have hh := D.half_le
  have hl := D.lt_one
  have hc := D.c_le_half
  set s := D.τ (m + 1)
  have hgap : 2 / 3 ≤ D.τ (m + 2) - s := D.gap (m + 1) (by omega)
  have hoff : ∫ u in (z + D.h)..s, D.g u = 0 :=
    D.integral_g_off hz (by linarith) h1 hs1 le_rfl le_rfl (by linarith)
  have hsp := D.T_split (X := X) (a := z + D.h) (b := s) (by linarith) hs1
  have hz1 : z + 1 = ((m + 1 : ℕ) : ℝ) + 2 * D.h * k := by rw [hz]; push_cast; ring
  have hz1' : z + 1 - 2 * D.h = ((m + 1 : ℕ) : ℝ) + 2 * D.h * ((k - 1 : ℤ) : ℝ) := by
    rw [hz]; push_cast; ring
  have hoff2 : ∫ u in s..(z + 1), D.g u = 0 :=
    D.integral_g_off hz1' (by linarith) le_rfl hs2.le
      (show z + 1 ≤ D.τ (m + 2) by linarith) (by linarith) (by linarith)
  have hsp2 := D.T_split (X := X) (a := s) (b := z + 1) (by linarith) hs2.le
  have IH1 := IH (z + 1) (by linarith)
  rcases le_or_gt (z + 1 + D.h) (D.τ (m + 2)) with h3 | h3
  · have := D.T_le_V_of_start IH1.1 (by linarith) hz1 (show s ≤ z + 1 by linarith) h3
    left; linarith
  set s' := D.τ (m + 2)
  have hs' : z + 1 ≤ s' := by linarith
  have hon : ∫ u in (z + 1)..s', D.g u = D.P (z + 1) s' :=
    D.integral_g_on hz1 (by linarith) (show s ≤ z + 1 by linarith) hs' le_rfl le_rfl h3.le
  have hsp3 := D.T_split (X := X) (a := z + 1) (b := s') (by linarith) hs'
  have hZ := IH1.2.weak D (x := z + 1) (by linarith) hz1 hs' h3
  rw [show D.τ (m + 1 + 1) = s' from rfl] at hZ
  rcases le_or_gt (z + 2 - D.h) s' with h4 | h4
  · rw [max_eq_left (by linarith)] at hZ
    left; linarith
  right
  have h23 : D.h < 2 / 3 := by linarith
  refine ⟨h23, hs2, hs', h4, ?_⟩
  have hgap' : 2 / 3 ≤ D.τ (m + 3) - s' := D.gap (m + 2) (by omega)
  have hz2 : z + 2 - 2 * D.h = ((m + 2 : ℕ) : ℝ) + 2 * D.h * ((k - 1 : ℤ) : ℝ) := by
    rw [hz]; push_cast; ring
  have harr : ∫ u in s'..(z + 2 - D.h), D.g u
      = ∫ u in s'..(z + 2 - D.h), D.F (z + 2 - 2 * D.h) u :=
    D.integral_g_on hz2 (by linarith) le_rfl h4.le
      (show z + 2 - D.h ≤ D.τ (m + 3) by linarith) (by linarith) (by linarith)
  have hglue := D.glue (x := z + 2 - 2 * D.h) (x' := z + 1) (ℓ := s' - (z + 1)) (a := s')
    (η := z + 2 - D.h) (by linarith) (by linarith) (by linarith) h4.le (by linarith) (by linarith)
  rw [add_sub_cancel, show z + 2 - D.h - D.h = z + 2 - 2 * D.h by ring] at hglue
  have hR := (IH (z + 2 - 2 * D.h) (by linarith)).1.weak D (by linarith) hz2
    (show s' ≤ z + 2 - 2 * D.h + D.h by linarith)
    (show z + 2 - 2 * D.h + D.h ≤ D.τ (m + 3) by linarith)
  have hsp4 := D.T_split (X := X) (a := s') (b := z + 2 - D.h) (by linarith) h4.le
  have hV := D.V_eq (x := z + 2 - 2 * D.h) (by linarith)
  rw [show z + 2 - 2 * D.h + D.h = z + 2 - D.h by ring] at hR hV
  linarith

/-- The claim (R') at `z`, given both claims at all points `≥ z + c`. -/
private lemma R_step (IH : ∀ y, z + D.c ≤ y → D.R X y ∧ D.Z X y) (hz0 : 0 ≤ z) : D.R X z := by
  intro m k hz h1 h2
  rcases le_or_gt (z + 2 * D.h) (D.τ (m + 1)) with h3 | h3
  · exact Or.inl (D.R_case1 IH hz0 hz h1 h3)
  rcases le_or_gt (z + 1) (D.τ (m + 1)) with h4 | h4
  · exact Or.inl (D.R_case2 IH hz0 hz h1 h4 h3)
  exact D.R_case3 IH hz0 hz h1 h2 h4

/-! ### Step of (Z') -/

/-- Cases a and b of the proof of (Z): `t_{n+2} ≥ x + 1`. -/
private lemma Z_caseAB (IH : ∀ y, x + D.c ≤ y → D.R X y ∧ D.Z X y) (hx0 : 0 ≤ x)
    (hx : x = n + 2 * D.h * k) (h1 : x ≤ D.τ (n + 1)) (h2 : D.τ (n + 1) < x + D.h)
    (h3 : x + 1 ≤ D.τ (n + 2)) :
    D.P x (D.τ (n + 1)) + D.T X (max (D.τ (n + 1)) (x + 1 - D.h)) ≤ D.J x + D.V (x + 1) ∨
      ((D.h < 2 / 3 ∧ x + 1 ≤ D.τ (n + 2) ∧ D.τ (n + 2) < x + 2 - D.h) ∧
        D.P x (D.τ (n + 1)) + D.T X (max (D.τ (n + 1)) (x + 1 - D.h)) ≤ D.V x) := by
  have h0 := D.h_pos
  have hh := D.half_le
  have hl := D.lt_one
  have hc := D.c_le_half
  set b := D.τ (n + 1)
  have hgap : 2 / 3 ≤ D.τ (n + 2) - b := D.gap (n + 1) (by omega)
  set a0 := max b (x + 1 - D.h)
  have ha0 : b ≤ a0 := le_max_left _ _
  have ha0' : x + 1 - D.h ≤ a0 := le_max_right _ _
  have ha0x : a0 ≤ x + 1 := max_le (by linarith) (by linarith)
  have hx1' : x + 1 - 2 * D.h = ((n + 1 : ℕ) : ℝ) + 2 * D.h * ((k - 1 : ℤ) : ℝ) := by
    rw [hx]; push_cast; ring
  have hoff : ∫ u in a0..(x + 1), D.g u = 0 :=
    D.integral_g_off hx1' (by linarith) ha0 ha0x (show x + 1 ≤ D.τ (n + 2) from h3)
      (by linarith) (by linarith)
  have hsp := D.T_split (X := X) (a := a0) (b := x + 1) (by linarith) ha0x
  have hx1 : x + 1 = ((n + 1 : ℕ) : ℝ) + 2 * D.h * k := by rw [hx]; push_cast; ring
  have IH1 := IH (x + 1) (by linarith)
  have hPJ := D.P_le_J hx0 h1 h2.le
  rcases le_or_gt (x + 1 + D.h) (D.τ (n + 2)) with h4 | h4
  · have := D.T_le_V_of_start IH1.1 (by linarith) hx1 (show b ≤ x + 1 by linarith) h4
    left; linarith
  set b' := D.τ (n + 2)
  have hon : ∫ u in (x + 1)..b', D.g u = D.P (x + 1) b' :=
    D.integral_g_on hx1 (by linarith) (show b ≤ x + 1 by linarith) h3 le_rfl le_rfl h4.le
  have hsp2 := D.T_split (X := X) (a := x + 1) (b := b') (by linarith) h3
  have hZ := IH1.2.weak D (x := x + 1) (by linarith) hx1 h3 h4
  rw [show D.τ (n + 1 + 1) = b' from rfl] at hZ
  rcases le_or_gt (x + 2 - D.h) b' with h5 | h5
  · rw [max_eq_left (by linarith)] at hZ
    left; linarith
  rw [max_eq_right (by linarith), show x + 1 + 1 - D.h = x + 2 - D.h by ring] at hZ
  have hgap' : 2 / 3 ≤ D.τ (n + 3) - b' := D.gap (n + 2) (by omega)
  have hx2 : x + 2 - 2 * D.h = ((n + 2 : ℕ) : ℝ) + 2 * D.h * ((k - 1 : ℤ) : ℝ) := by
    rw [hx]; push_cast; ring
  have harr : ∫ u in b'..(x + 2 - D.h), D.g u
      = ∫ u in b'..(x + 2 - D.h), D.F (x + 2 - 2 * D.h) u :=
    D.integral_g_on hx2 (by linarith) le_rfl h5.le
      (show x + 2 - D.h ≤ D.τ (n + 3) by linarith) (by linarith) (by linarith)
  have hsp3 := D.T_split (X := X) (a := b') (b := x + 2 - D.h) (by linarith) h5.le
  rcases le_or_gt (2 / 3) D.h with h6 | h6
  · have hglue := D.glue (x := x) (x' := x) (ℓ := b - x) (a := b') (η := x + 2 - D.h)
      hx0 le_rfl (by linarith) h5.le (by linarith) (by linarith)
    rw [add_sub_cancel, show x + 2 - D.h - D.h = x + 2 - 2 * D.h by ring] at hglue
    left; linarith
  right
  refine ⟨⟨h6, h3, h5⟩, ?_⟩
  have hglue := D.glue (x := x + 2 - 2 * D.h) (x' := x + 1) (ℓ := b' - (x + 1)) (a := b')
    (η := x + 2 - D.h) (by linarith) (by linarith) (by linarith) h5.le (by linarith) (by linarith)
  rw [add_sub_cancel, show x + 2 - D.h - D.h = x + 2 - 2 * D.h by ring] at hglue
  have hR := (IH (x + 2 - 2 * D.h) (by linarith)).1.weak D (by linarith) hx2
    (show b' ≤ x + 2 - 2 * D.h + D.h by linarith)
    (show x + 2 - 2 * D.h + D.h ≤ D.τ (n + 3) by linarith)
  have hV := D.V_eq (x := x + 2 - 2 * D.h) (by linarith)
  rw [show x + 2 - 2 * D.h + D.h = x + 2 - D.h by ring] at hR hV
  have hVx := D.V_eq hx0
  have hmono := D.V_anti (x := x + D.h) (y := x + 2 - 2 * D.h) (by linarith) (by linarith)
  linarith

/-- Case c of the proof of (Z), first half: `x + 2 - 2 h ≤ t_{n+2} < x + 1`. -/
private lemma Z_caseC1 (IH : ∀ y, x + D.c ≤ y → D.R X y ∧ D.Z X y) (hx0 : 0 ≤ x)
    (hx : x = n + 2 * D.h * k) (h1 : x ≤ D.τ (n + 1)) (h2 : D.τ (n + 1) < x + D.h)
    (h3 : D.τ (n + 2) < x + 1) (h4 : x + 2 - 2 * D.h ≤ D.τ (n + 2)) :
    D.P x (D.τ (n + 1)) + D.T X (max (D.τ (n + 1)) (x + 1 - D.h)) ≤ D.V x := by
  have h0 := D.h_pos
  have hh := D.half_le
  have hl := D.lt_one
  have hc2 := D.c_le
  set b := D.τ (n + 1)
  set b' := D.τ (n + 2)
  have hgap : 2 / 3 ≤ b' - b := D.gap (n + 1) (by omega)
  have hgap' : 2 / 3 ≤ D.τ (n + 3) - b' := D.gap (n + 2) (by omega)
  set a0 := max b (x + 1 - D.h)
  have ha0 : b ≤ a0 := le_max_left _ _
  have ha0' : x + 1 - D.h ≤ a0 := le_max_right _ _
  have ha0x : a0 ≤ b' := max_le (by linarith) (by linarith)
  have hx1' : x + 1 - 2 * D.h = ((n + 1 : ℕ) : ℝ) + 2 * D.h * ((k - 1 : ℤ) : ℝ) := by
    rw [hx]; push_cast; ring
  have hoff : ∫ u in a0..b', D.g u = 0 :=
    D.integral_g_off hx1' (by linarith) ha0 ha0x (show b' ≤ D.τ (n + 2) from le_rfl)
      (by linarith) (by linarith)
  have hsp := D.T_split (X := X) (a := a0) (b := b') (by linarith) ha0x
  have hnext : x + 2 - D.h ≤ D.τ (n + 3) := by
    rcases le_total D.h (2 / 3) with _ | _ <;> linarith
  have h5 : b' ≤ x + 2 - D.h := by linarith
  have hx2 : x + 2 - 2 * D.h = ((n + 2 : ℕ) : ℝ) + 2 * D.h * ((k - 1 : ℤ) : ℝ) := by
    rw [hx]; push_cast; ring
  have harr : ∫ u in b'..(x + 2 - D.h), D.g u
      = ∫ u in b'..(x + 2 - D.h), D.F (x + 2 - 2 * D.h) u :=
    D.integral_g_on hx2 (by linarith) le_rfl h5 hnext h4 (by linarith)
  have hsp2 := D.T_split (X := X) (a := b') (b := x + 2 - D.h) (by linarith) h5
  have hR := (IH (x + 2 - 2 * D.h) (by linarith)).1.weak D (by linarith) hx2
    (show b' ≤ x + 2 - 2 * D.h + D.h by linarith)
    (show x + 2 - 2 * D.h + D.h ≤ D.τ (n + 3) by linarith)
  rw [show x + 2 - 2 * D.h + D.h = x + 2 - D.h by ring] at hR
  have hVx := D.V_eq hx0
  rcases le_or_gt (2 / 3) D.h with h6 | h6
  · have hglue := D.glue (x := x) (x' := x) (ℓ := b - x) (a := b') (η := x + 2 - D.h)
      hx0 le_rfl (by linarith) h5 (by linarith) (by linarith)
    rw [add_sub_cancel, show x + 2 - D.h - D.h = x + 2 - 2 * D.h by ring] at hglue
    have hmono := D.V_anti (x := x + D.h) (y := x + 2 - D.h) (by linarith) (by linarith)
    linarith
  have hPJ := D.P_le_J hx0 h1 h2.le
  have harrJ := D.integral_F_le_J (x := x + 2 - 2 * D.h) (a := b') (b := x + 2 - D.h)
    (by linarith) h4 h5 (by linarith)
  have hV := D.V_eq (x := x + 2 - 2 * D.h) (by linarith)
  rw [show x + 2 - 2 * D.h + D.h = x + 2 - D.h by ring] at hV
  have hmono := D.V_anti (x := x + D.h) (y := x + 2 - 2 * D.h) (by linarith) (by linarith)
  linarith

/-- Case c of the proof of (Z), second half: `t_{n+2} < x + 2 - 2 h` (and `t_{n+2} < x + 1`). -/
private lemma Z_caseC2 (IH : ∀ y, x + D.c ≤ y → D.R X y ∧ D.Z X y) (hx0 : 0 ≤ x)
    (hx : x = n + 2 * D.h * k) (h1 : x ≤ D.τ (n + 1)) (h2 : D.τ (n + 1) < x + D.h)
    (h3 : D.τ (n + 2) < x + 1) (h4 : D.τ (n + 2) < x + 2 - 2 * D.h) :
    D.P x (D.τ (n + 1)) + D.T X (max (D.τ (n + 1)) (x + 1 - D.h)) ≤ D.V x := by
  have h0 := D.h_pos
  have hh := D.half_le
  have hl := D.lt_one
  have := D.c_le_half
  set b := D.τ (n + 1)
  set b' := D.τ (n + 2)
  have hgap : 2 / 3 ≤ b' - b := D.gap (n + 1) (by omega)
  have hgap' : 2 / 3 ≤ D.τ (n + 3) - b' := D.gap (n + 2) (by omega)
  set a0 := max b (x + 1 - D.h)
  have ha0 : b ≤ a0 := le_max_left _ _
  have ha0' : x + 1 - D.h ≤ a0 := le_max_right _ _
  have ha0x : a0 ≤ b' := max_le (by linarith) (by linarith)
  have hx1' : x + 1 - 2 * D.h = ((n + 1 : ℕ) : ℝ) + 2 * D.h * ((k - 1 : ℤ) : ℝ) := by
    rw [hx]; push_cast; ring
  have hoff : ∫ u in a0..b', D.g u = 0 :=
    D.integral_g_off hx1' (by linarith) ha0 ha0x (show b' ≤ D.τ (n + 2) from le_rfl)
      (by linarith) (by linarith)
  have hsp := D.T_split (X := X) (a := a0) (b := b') (by linarith) ha0x
  set y := x + 2 - 2 * D.h with hydef
  have hy : y = ((n + 2 : ℕ) : ℝ) + 2 * D.h * ((k - 1 : ℤ) : ℝ) := by
    rw [hydef, hx]; push_cast; ring
  have hy' : y - 2 * D.h = ((n + 2 : ℕ) : ℝ) + 2 * D.h * ((k - 2 : ℤ) : ℝ) := by
    rw [hydef, hx]; push_cast; ring
  have hyb : y ≤ D.τ (n + 3) := by linarith
  have hoff2 : ∫ u in b'..y, D.g u = 0 :=
    D.integral_g_off hy' (by linarith) le_rfl h4.le hyb (by linarith) (by linarith)
  have hsp2 := D.T_split (X := X) (a := b') (b := y) (by linarith) h4.le
  have IHy := IH y (by linarith)
  have hPJ := D.P_le_J hx0 h1 h2.le
  have hVx := D.V_eq hx0
  have hmono := D.V_anti (x := x + D.h) (y := y) (by linarith) (by linarith)
  have key : D.T X y ≤ D.V (x + D.h) := by
    rcases le_or_gt (y + D.h) (D.τ (n + 3)) with h5 | h5
    · exact (D.T_le_V_of_start IHy.1 (by linarith) hy (show b' ≤ y by linarith) h5).trans hmono
    set b'' := D.τ (n + 3)
    have hon : ∫ u in y..b'', D.g u = D.P y b'' :=
      D.integral_g_on hy (by linarith) (show b' ≤ y by linarith) hyb le_rfl le_rfl h5.le
    have hsp3 := D.T_split (X := X) (a := y) (b := b'') (by linarith) hyb
    have hZ := IHy.2.weak D (x := y) (by linarith) hy hyb h5
    rw [show D.τ (n + 2 + 1) = b'' from rfl] at hZ
    rcases le_or_gt (y + 1 - D.h) b'' with h6 | h6
    · rw [max_eq_left h6] at hZ
      linarith
    have hgap'' : 2 / 3 ≤ D.τ (n + 4) - b'' := D.gap (n + 3) (by omega)
    have hw : y + 1 - 2 * D.h = ((n + 3 : ℕ) : ℝ) + 2 * D.h * ((k - 2 : ℤ) : ℝ) := by
      rw [hydef, hx]; push_cast; ring
    have harr : ∫ u in b''..(y + 1 - D.h), D.g u
        = ∫ u in b''..(y + 1 - D.h), D.F (y + 1 - 2 * D.h) u :=
      D.integral_g_on hw (by linarith) le_rfl h6.le
        (show y + 1 - D.h ≤ D.τ (n + 4) by linarith) (by linarith) (by linarith)
    have hsp4 := D.T_split (X := X) (a := b'') (b := y + 1 - D.h) (by linarith) h6.le
    have hglue := D.glue (x := y + 1 - 2 * D.h) (x' := y) (ℓ := b'' - y) (a := b'')
      (η := y + 1 - D.h) (by linarith) (by linarith) (by linarith) h6.le (by linarith)
      (by linarith)
    rw [add_sub_cancel, show y + 1 - D.h - D.h = y + 1 - 2 * D.h by ring] at hglue
    have hR := (IH (y + 1 - 2 * D.h) (by linarith)).1.weak D (by linarith) hw
      (show b'' ≤ y + 1 - 2 * D.h + D.h by linarith)
      (show y + 1 - 2 * D.h + D.h ≤ D.τ (n + 4) by linarith)
    have hV := D.V_eq (x := y + 1 - 2 * D.h) (by linarith)
    rw [show y + 1 - 2 * D.h + D.h = y + 1 - D.h by ring] at hR hV
    have hmono' := D.V_anti (x := x + D.h) (y := y + 1 - 2 * D.h) (by linarith) (by linarith)
    rw [max_eq_right h6.le] at hZ
    linarith
  linarith

/-- The claim (Z') at `x`, given both claims at all points `≥ x + c`. -/
private lemma Z_step (IH : ∀ y, x + D.c ≤ y → D.R X y ∧ D.Z X y) (hx0 : 0 ≤ x) : D.Z X x := by
  intro n k hx h1 h2
  rcases le_or_gt (x + 1) (D.τ (n + 2)) with h3 | h3
  · rcases D.Z_caseAB IH hx0 hx h1 h2 h3 with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨Or.inr h, h'⟩
  refine Or.inr ⟨Or.inl h3, ?_⟩
  rcases le_or_gt (x + 2 - 2 * D.h) (D.τ (n + 2)) with h4 | h4
  · exact D.Z_caseC1 IH hx0 hx h1 h2 h3 h4
  · exact D.Z_caseC2 IH hx0 hx h1 h2 h3 h4

/-! ### The induction and the end of the proof -/

/-- Both claims hold trivially at the points `x ≥ X`. -/
private lemma R_and_Z_of_le (hx : X ≤ x) (hx0 : 0 ≤ x) : D.R X x ∧ D.Z X x := by
  have h0 := D.h_pos
  have hl := D.lt_one
  refine ⟨fun m k _ _ _ ↦ Or.inl ?_, fun n k _ h1 h2 ↦ Or.inl ?_⟩
  · rw [D.T_of_le (by linarith)]
    exact D.V_nonneg _
  · rw [D.T_of_le (hx.trans (le_trans (by linarith) (le_max_right _ _)))]
    have := D.P_le_J hx0 h1 h2.le
    have := D.V_nonneg (x + 1)
    linarith

/-- The claims (R') and (Z') hold at every `x ≥ 0`, by induction from the right. -/
private lemma R_and_Z (hx0 : 0 ≤ x) : D.R X x ∧ D.Z X x := by
  have hc := D.c_pos
  have main : ∀ N : ℕ, ∀ x : ℝ, 0 ≤ x → X ≤ x + N * D.c → D.R X x ∧ D.Z X x := by
    intro N
    induction N with
    | zero =>
      intro x hx0 hx
      exact D.R_and_Z_of_le (by simpa using hx) hx0
    | succ N ih =>
      intro x hx0 hx
      have IH : ∀ y, x + D.c ≤ y → D.R X y ∧ D.Z X y := fun y hy ↦ by
        refine ih y (by linarith) ?_
        push_cast at hx
        linarith
      exact ⟨D.R_step IH hx0, D.Z_step IH hx0⟩
  obtain ⟨N, hN⟩ := exists_nat_ge ((X - x) / D.c)
  rw [div_le_iff₀ hc] at hN
  exact main N x hx0 (by linarith)

/-- The bounds `τ 2 ≥ 13 / 10` and `τ 1 > 1 / 2`, from `τ 1 ≥ 2 / π` and the gap. -/
private lemma two_le_τ : 13 / 10 ≤ D.τ 2 ∧ 1 / 2 < D.τ 1 := by
  have h1 := D.le_τ_one
  have h2 : 0.636 < 2 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d4]
  have h3 : 2 / 3 ≤ D.τ 2 - D.τ 1 := D.gap 1 le_rfl
  norm_num at h2
  constructor <;> linarith

/-- The inequality `sin² (π (y - 2) / h) ≤ sin² (π (y - 1) / h)` of the special case. -/
private lemma F_two_le_F_one (h1 : 5 / 4 ≤ y) (h2 : y ≤ 2 - D.h) :
    D.F (2 - 2 * D.h) y ≤ D.F 1 y := by
  have h0 := D.h_pos
  have hh := D.half_le
  have e : D.F (2 - 2 * D.h) y = D.F (2 - D.h) y := by
    rw [← D.F_add_h (2 - 2 * D.h)]
    congr 1
    ring
  rw [e]
  unfold F
  set α := Real.pi * (2 - D.h - y) / D.h with hα
  set β := Real.pi * (y - 1) / D.h with hβ
  have e2 : Real.sin (Real.pi * (y - (2 - D.h)) / D.h) = -Real.sin α := by
    rw [← Real.sin_neg, hα]; congr 1; ring
  rw [e2, neg_sq]
  have hα0 : 0 ≤ α := div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) h0.le
  have hαβ : α ≤ β := by
    rw [hα, hβ]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le) h0.le
  have hsum : α + β ≤ Real.pi := by
    have : α + β = Real.pi * (1 - D.h) / D.h := by rw [hα, hβ]; ring
    rw [this, div_le_iff₀ h0]
    exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
  have hsin : Real.sin α ≤ Real.sin β := by
    rcases le_total β (Real.pi / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h hαβ
    · rw [← Real.sin_pi_sub β]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
  have hsin0 : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith)
  gcongr

/-- The exceptional case at the end of the proof: `h < 2 / 3`, `t_1 < 1 ≤ t_2 < 2 - h`. -/
private lemma T_zero_le_special (h23 : D.h < 2 / 3) (h1 : D.τ 1 < 1) (h2 : 1 ≤ D.τ 2)
    (h3 : D.τ 2 < 2 - D.h) : D.T X 0 ≤ D.J 0 + D.V 1 := by
  have h0 := D.h_pos
  have hh := D.half_le
  obtain ⟨h13, h12⟩ := D.two_le_τ
  have hg2 : 2 / 3 ≤ D.τ 3 - D.τ 2 := D.gap 2 (by omega)
  have hg3 : 2 / 3 ≤ D.τ 4 - D.τ 3 := D.gap 3 (by omega)
  set a := D.τ 1
  set s := D.τ 2
  -- the level `0`
  have hfirst : ∫ u in (0 : ℝ)..a, D.g u ≤ D.J 0 := by
    have z0 : (0 : ℝ) = ((0 : ℕ) : ℝ) + 2 * D.h * ((0 : ℤ) : ℝ) := by simp
    have t0 : D.τ 0 ≤ 0 := D.τ_zero.le
    rcases le_total a D.h with h | h
    · have e : ∫ u in (0 : ℝ)..a, D.g u = D.P 0 a :=
        D.integral_g_on z0 le_rfl t0 (by linarith) le_rfl le_rfl (by linarith)
      rw [e]
      exact D.P_le_J le_rfl (by linarith) (by linarith)
    · have e : ∫ u in (0 : ℝ)..D.h, D.g u = D.J 0 := by
        rw [D.integral_g_on z0 le_rfl t0 h0.le h le_rfl (by linarith)]
        simp [J, P]
      have e' : ∫ u in D.h..a, D.g u = 0 :=
        D.integral_g_off z0 h0.le (D.τ_zero.le.trans h0.le) h le_rfl (by linarith) (by linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (D.g_intervalIntegrable le_rfl h0.le) (D.g_intervalIntegrable h0.le h), e, e', add_zero]
  have z1 : (1 : ℝ) = ((1 : ℕ) : ℝ) + 2 * D.h * ((0 : ℤ) : ℝ) := by simp
  have z1' : 1 - 2 * D.h = ((1 : ℕ) : ℝ) + 2 * D.h * ((-1 : ℤ) : ℝ) := by push_cast; ring
  have z2 : 2 - 2 * D.h = ((2 : ℕ) : ℝ) + 2 * D.h * ((-1 : ℤ) : ℝ) := by push_cast; ring
  have hoff : ∫ u in a..1, D.g u = 0 :=
    D.integral_g_off z1' (by linarith) le_rfl h1.le h2 (by linarith) (by linarith)
  have hon : ∫ u in (1 : ℝ)..s, D.g u = D.P 1 s :=
    D.integral_g_on z1 zero_le_one h1.le h2 le_rfl le_rfl (by linarith)
  have harr : ∫ u in s..(2 - D.h), D.g u = ∫ u in s..(2 - D.h), D.F (2 - 2 * D.h) u :=
    D.integral_g_on z2 (by linarith) le_rfl h3.le
      (show 2 - D.h ≤ D.τ 3 by linarith) (by linarith) (by linarith)
  have hsp1 := D.T_split (X := X) (a := 0) (b := a) le_rfl (by linarith)
  have hsp2 := D.T_split (X := X) (a := a) (b := 1) (by linarith) h1.le
  have hsp3 := D.T_split (X := X) (a := 1) (b := s) zero_le_one h2
  have hsp4 := D.T_split (X := X) (a := s) (b := 2 - D.h) (by linarith) h3.le
  have hmid : D.P 1 s + ∫ u in s..(2 - D.h), D.F (2 - 2 * D.h) u ≤ D.J 1 := by
    have i1 : IntervalIntegrable (D.F 1) volume 1 s := D.intervalIntegrable_F zero_le_one le_rfl h2
    have i2 : IntervalIntegrable (D.F 1) volume s (2 - D.h) :=
      D.intervalIntegrable_F zero_le_one h2 (by linarith)
    have hle : ∫ u in s..(2 - D.h), D.F (2 - 2 * D.h) u ≤ ∫ u in s..(2 - D.h), D.F 1 u :=
      intervalIntegral.integral_mono_on h3.le
        (D.intervalIntegrable_F (by linarith) (by linarith) (by linarith)) i2
        fun u hu ↦ D.F_two_le_F_one (by linarith [hu.1]) hu.2
    have hJ := D.integral_F_le_J (x := 1) (a := 1) (b := 2 - D.h) zero_le_one le_rfl
      (by linarith) (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2] at hJ
    unfold P
    linarith
  have htail : D.T X (2 - D.h) ≤ D.V (1 + D.h) := by
    have H := (D.R_and_Z (X := X) (x := 2 - 2 * D.h) (by linarith)).1 2 (-1) z2
      (show s ≤ 2 - 2 * D.h + D.h by linarith)
      (show 2 - 2 * D.h + D.h ≤ D.τ 3 by linarith)
    rw [show 2 - 2 * D.h + D.h = 2 - D.h by ring] at H
    rcases H with H | ⟨_, _, _, H4, _⟩
    · exact H.trans (D.V_anti (by linarith) (by linarith))
    · change D.τ 4 < 2 - 2 * D.h + 2 - D.h at H4
      linarith
  have hV := D.V_eq (x := 1) zero_le_one
  linarith

/-- `T X 0 ≤ J 0 + V 1`: the combinatorial inequality, truncated at `X`. -/
private lemma T_zero_le : D.T X 0 ≤ D.J 0 + D.V 1 := by
  have h0 := D.h_pos
  have hl := D.lt_one
  obtain ⟨h13, h12⟩ := D.two_le_τ
  have z0 : (0 : ℝ) = ((0 : ℕ) : ℝ) + 2 * D.h * ((0 : ℤ) : ℝ) := by simp
  have H := D.R_and_Z (X := X) (x := 0) le_rfl
  rcases lt_or_ge (D.τ 1) D.h with h | h
  · have hsp := D.T_split (X := X) (a := 0) (b := D.τ 1) le_rfl (by linarith)
    have e : ∫ u in (0 : ℝ)..D.τ 1, D.g u = D.P 0 (D.τ 1) :=
      D.integral_g_on z0 le_rfl D.τ_zero.le (by linarith) le_rfl le_rfl (by linarith)
    have hZ := H.2 0 0 z0 (show 0 ≤ D.τ 1 by linarith) (show D.τ 1 < 0 + D.h by linarith)
    simp only [zero_add] at hZ
    rw [max_eq_left (by linarith)] at hZ
    rcases hZ with hZ | ⟨h' | ⟨h23, h2, h3⟩, _⟩
    · linarith
    · linarith
    · exact D.T_zero_le_special h23 (by linarith) h2 h3
  · have hsp := D.T_split (X := X) (a := 0) (b := D.h) le_rfl h0.le
    have e : ∫ u in (0 : ℝ)..D.h, D.g u = D.J 0 := by
      rw [D.integral_g_on z0 le_rfl D.τ_zero.le h0.le h le_rfl (by linarith)]
      simp [J, P]
    have hR := H.1 0 0 z0 (show D.τ 0 ≤ 0 + D.h by rw [D.τ_zero]; linarith)
      (show 0 + D.h ≤ D.τ 1 by linarith)
    simp only [zero_add] at hR
    rcases hR with hR | ⟨h23, h1, h2, h3, _⟩
    · linarith
    · exact D.T_zero_le_special h23 h1 h2 h3

/-- The combinatorial inequality of Section 6. -/
theorem integral_le : ∫ y in Ioi (0 : ℝ), D.g y ≤ D.J 0 + D.V 1 := by
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 D.g_integrable tendsto_id) ?_
  filter_upwards [eventually_ge_atTop 0] with X hX
  rw [id, intervalIntegral.integral_of_le hX]
  exact D.T_zero_le

end Data

end PointEval.Comb
