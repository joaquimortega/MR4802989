/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Basic
public import AnalysisToolkit.PaleyWiener.Spectrum

/-!
# Auxiliary lemmas for the consequences of convexity

Hölder estimates for the dual function `Φ`, the first variation of `∫ |u + ε v|^p`, some
particular functions of `PW^p`, and general facts on limits in `L^p` (dilations, multipliers),
used in `PointEvaluation.Convex`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal SchwartzMap FourierTransform

namespace PointEval

variable {p q : ℝ} {φ ψ f : ℂ → ℂ}

/-- Two entire functions which agree on the real line are equal. -/
lemma eq_of_forall_ofReal_eq {g h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) (e : ∀ x : ℝ, g x = h x) : g = h := by
  refine AnalyticOnNhd.eq_of_frequently_eq (𝕜 := ℂ) (z₀ := 0)
    (fun z _ ↦ hg.analyticAt z) (fun z _ ↦ hh.analyticAt z) ?_
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using Complex.continuous_ofReal.continuousWithinAt.tendsto (x := (0 : ℝ))
        (s := {0}ᶜ)
    · exact eventually_nhdsWithin_of_forall fun x hx ↦ by simpa using hx
  exact ht.frequently (Eventually.of_forall e).frequently

/-- The restriction to `ℝ` of a function of `PW^p` is continuous. -/
lemma continuous_ofReal_comp (hf : f ∈ PW p) : Continuous fun x : ℝ ↦ f x :=
  hf.1.continuous.comp Complex.continuous_ofReal

/-- A nonzero function of `PW^p` has positive norm. -/
lemma normPow_pos_of_ne (hp : 0 < p) (hf : f ∈ PW p) (h0 : f ≠ 0) : 0 < normPow p f := by
  refine (normPow_nonneg p f).lt_of_ne fun h ↦ h0 ?_
  refine eq_of_forall_ofReal_eq hf.1 (differentiable_const 0) fun x ↦ ?_
  have h' := norm_rpow_ofReal_le_pointConst_mul hp hf x
  rw [← h, mul_zero] at h'
  have h'' := le_antisymm h' (Real.rpow_nonneg (norm_nonneg _) _)
  rw [Real.rpow_eq_zero (norm_nonneg _) hp.ne', norm_eq_zero] at h''
  exact h''

/-- The equality case in the convexity of `t ↦ |t| ^ p`, for real numbers. -/
lemma mul_nonneg_and_eq_of_abs_add_div_two_rpow_eq (hp : 1 ≤ p) {a b : ℝ}
    (h : |(a + b) / 2| ^ p = (|a| ^ p + |b| ^ p) / 2) :
    0 ≤ a * b ∧ (1 < p → a = b) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have h1 : |(a + b) / 2| ≤ (|a| + |b|) / 2 := by
    rw [abs_div, abs_two]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two
  have e : (|a| + |b|) / 2 = (1 / 2 : ℝ) • |a| + (1 / 2 : ℝ) • |b| := by
    simp only [smul_eq_mul]; ring
  have e' : (|a| ^ p + |b| ^ p) / 2 = (1 / 2 : ℝ) • |a| ^ p + (1 / 2 : ℝ) • |b| ^ p := by
    simp only [smul_eq_mul]; ring
  have h2 : ((|a| + |b|) / 2) ^ p ≤ (|a| ^ p + |b| ^ p) / 2 := by
    rw [e, e']
    exact (convexOn_rpow hp).2 (abs_nonneg a) (abs_nonneg b)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h3 : |(a + b) / 2| = (|a| + |b|) / 2 := by
    refine le_antisymm h1 ((Real.rpow_le_rpow_iff (by positivity) (abs_nonneg _) hp0).1 ?_)
    exact h2.trans h.ge
  have hab : 0 ≤ a * b := by
    rw [abs_div, abs_two, div_left_inj₀ (two_ne_zero' ℝ)] at h3
    have h4 := congrArg (· ^ 2) h3
    simp only [add_sq, sq_abs, mul_assoc, ← abs_mul] at h4
    have h5 : |a| * |b| = a * b := by linarith [abs_mul a b]
    rw [← h5]
    positivity
  refine ⟨hab, fun hp1 ↦ ?_⟩
  have h4 : |a| = |b| := by
    by_contra hne
    have h5 := (strictConvexOn_rpow hp1).2 (abs_nonneg a) (abs_nonneg b) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [← e, ← e', ← h3] at h5
    exact h5.ne h
  rcases abs_eq_abs.1 h4 with h5 | h5
  · exact h5
  · rw [h5] at hab ⊢
    have h6 : b * b = 0 := le_antisymm (by linarith) (mul_self_nonneg b)
    rw [mul_self_eq_zero.1 h6, neg_zero]

/-- The values of an extremal function on `ℝ` are real. -/
lemma ofReal_re_apply (hp : 0 < p) (hφ : IsExtremal p φ) (x : ℝ) :
    (((φ x).re : ℝ) : ℂ) = φ x :=
  Complex.ext (by simp) (by simp [hφ.im_ofReal_eq_zero hp x])

/-- The derivative of the real part on `ℝ` of an entire function. -/
lemma hasDerivAt_re (hf : Differentiable ℂ f) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (f y).re) (deriv f x).re x :=
  (hf x).hasDerivAt.real_of_complex

/-- The derivative of a function which is real on `ℝ` is real on `ℝ`. -/
lemma im_deriv_eq_zero (hf : Differentiable ℂ f) (hr : ∀ x : ℝ, (f x).im = 0) (x : ℝ) :
    (deriv f x).im = 0 := by
  have h1 : HasDerivAt (fun y : ℝ ↦ f y) (deriv f x) x := (hf x).hasDerivAt.comp_ofReal
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h1
  have e : (Complex.imCLM ∘ fun y : ℝ ↦ f y) = fun _ ↦ 0 := funext hr
  rw [e] at h2
  exact h2.unique (hasDerivAt_const x 0)

/-- A set of positive numbers which is infinite and has finitely many points in every bounded set
is the range of a strictly increasing sequence tending to `∞`. -/
lemma exists_strictMono_range {S : Set ℝ} (hS : S.Infinite) (hpos : ∀ x ∈ S, 0 < x)
    (hfin : ∀ b, (S ∩ Iic b).Finite) :
    ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧ range t = S := by
  have hnext : ∀ b : ℝ, ∃ m ∈ S, b < m ∧ ∀ x ∈ S, b < x → m ≤ x := by
    intro b
    obtain ⟨y, hy, hby⟩ : ∃ y ∈ S, b < y := by
      by_contra! h
      exact hS ((hfin b).subset fun x hx ↦ ⟨hx, h x hx⟩)
    have hf : (S ∩ Ioc b y).Finite := (hfin y).subset fun x hx ↦ ⟨hx.1, hx.2.2⟩
    obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ id hf ⟨y, hy, hby, le_rfl⟩
    refine ⟨m, hm.1, hm.2.1, fun x hx hbx ↦ ?_⟩
    rcases le_total x y with h | h
    · exact hmin x ⟨hx, hbx, h⟩
    · exact hm.2.2.trans h
  choose m hmS hlt hmin using hnext
  set t : ℕ → ℝ := fun n ↦ Nat.rec (m 0) (fun _ b ↦ m b) n
  have htS : ∀ n, t n ∈ S := by
    intro n
    cases n with
    | zero => exact hmS 0
    | succ n => exact hmS _
  have hmono : StrictMono t := strictMono_nat_of_lt_succ fun n ↦ hlt (t n)
  have htop : ∀ b : ℝ, ∃ n, b ≤ t n := by
    intro b
    by_contra! h
    exact Set.infinite_range_of_injective hmono.injective
      ((hfin b).subset (range_subset_iff.2 fun n ↦ ⟨htS n, (h n).le⟩))
  refine ⟨t, hmono, tendsto_atTop_atTop_of_monotone hmono.monotone htop,
    Subset.antisymm (range_subset_iff.2 htS) fun x hx ↦ ?_⟩
  by_contra hxr
  have hlt' : ∀ n, t n < x := by
    intro n
    induction n with
    | zero => exact (hmin 0 x hx (hpos x hx)).lt_of_ne fun h ↦ hxr ⟨0, h⟩
    | succ n ih => exact (hmin _ x hx ih).lt_of_ne fun h ↦ hxr ⟨n + 1, h⟩
  obtain ⟨n, hn⟩ := htop x
  exact (hlt' n).not_ge hn

/-- A polynomial has exponential type zero: the factor `1 - z²/c²`. -/
lemma isExpTypeLE_one_sub_sq_div {c : ℝ} (hc : c ≠ 0) :
    AnalysisToolkit.IsExpTypeLE 0 fun z : ℂ ↦ 1 - z ^ 2 / (c : ℂ) ^ 2 := by
  intro ε hε
  refine ⟨1 + 2 / (ε ^ 2 * c ^ 2), fun z ↦ ?_⟩
  have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hε.le (norm_nonneg z))
  have h1 : (ε * ‖z‖) ^ 2 / 2 ≤ Real.exp (ε * ‖z‖) := by
    nlinarith [mul_nonneg hε.le (norm_nonneg z)]
  have h2 : 1 ≤ Real.exp (ε * ‖z‖) := Real.one_le_exp (mul_nonneg hε.le (norm_nonneg z))
  have h3 : ‖z‖ ^ 2 / c ^ 2 ≤ 2 / (ε ^ 2 * c ^ 2) * Real.exp (ε * ‖z‖) := by
    have e : ‖z‖ ^ 2 / c ^ 2 = 2 / (ε ^ 2 * c ^ 2) * ((ε * ‖z‖) ^ 2 / 2) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    zero_add, add_mul, one_mul]
  exact add_le_add h2 h3

section Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {u : ℝ → E} {v : ℝ → F}

/-- `|v|^{p-1}` is in the dual space of `L^p`. -/
lemma memLp_norm_rpow_sub_one (hp : 1 < p) (hv : MemLp v (ENNReal.ofReal p)) :
    MemLp (fun x ↦ ‖v x‖ ^ (p - 1)) (ENNReal.ofReal p.conjExponent) := by
  have hp1 : 0 < p - 1 := by linarith
  have h := hv.norm_rpow_div (q := ENNReal.ofReal (p - 1))
    (Or.inr (by simpa using hp1)) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp1.le, ← ENNReal.ofReal_div_of_pos hp1] at h
  exact h

/-- `|u| |v|^{p-1}` is integrable for `u, v ∈ L^p`. -/
lemma integrable_norm_mul_rpow (hp : 1 ≤ p) (hu : MemLp u (ENNReal.ofReal p))
    (hv : MemLp v (ENNReal.ofReal p)) : Integrable fun x ↦ ‖u x‖ * ‖v x‖ ^ (p - 1) := by
  rcases hp.eq_or_lt with rfl | hp1
  · rw [ENNReal.ofReal_one, memLp_one_iff_integrable] at hu
    simpa using hu.norm
  have := (Real.HolderConjugate.conjExponent hp1).ennrealOfReal
  exact hu.norm.integrable_mul (memLp_norm_rpow_sub_one hp1 hv)

/-- Hölder's inequality for `|u| |v|^{p-1}`. -/
lemma integral_norm_mul_rpow_le (hp : 1 ≤ p) (hu : MemLp u (ENNReal.ofReal p))
    (hv : MemLp v (ENNReal.ofReal p)) :
    ∫ x, ‖u x‖ * ‖v x‖ ^ (p - 1) ≤
      (∫ x, ‖u x‖ ^ p) ^ (1 / p) * (∫ x, ‖v x‖ ^ p) ^ (1 - 1 / p) := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  have hpq := Real.HolderConjugate.conjExponent hp1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) hpq
    (.of_forall fun x ↦ norm_nonneg (u x))
    (.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg (v x)) _)
    hu.norm (memLp_norm_rpow_sub_one hp1 hv)
  have e : ∀ x, (‖v x‖ ^ (p - 1)) ^ p.conjExponent = ‖v x‖ ^ p := fun x ↦ by
    rw [← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
  have e' : 1 / p.conjExponent = 1 - 1 / p := by
    rw [one_div, one_div, hpq.one_sub_inv]
  simpa only [e, e'] using h

end Holder

/-- The bound `|Φ| ≤ |φ|^{p-1} / ‖φ‖_p^p`. -/
lemma norm_dualFun_le (x : ℝ) : ‖dualFun p φ x‖ ≤ ‖φ x‖ ^ (p - 1) / normPow p φ := by
  have hN := normPow_nonneg p φ
  rw [dualFun, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hN), div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hN
  rcases eq_or_ne (φ x) 0 with h | h
  · rw [h, norm_zero, mul_zero]
    exact Real.rpow_nonneg le_rfl _
  have e := Real.rpow_add_one (norm_ne_zero_iff.2 h) (p - 2)
  rw [show p - 2 + 1 = p - 1 by ring] at e
  exact e.ge

/-- The dual function is measurable. -/
lemma measurable_dualFun (hφ : φ ∈ PW p) : Measurable (dualFun p φ) := by
  have hc := (continuous_ofReal_comp hφ).measurable
  exact (Complex.measurable_ofReal.comp ((hc.norm.pow_const _).div_const _)).mul hc

/-- The bound of `|g Φ|`. -/
private lemma norm_mul_dualFun_le {g : ℝ → ℂ} (x : ℝ) :
    ‖g x * dualFun p φ x‖ ≤ ‖g x‖ * ‖φ x‖ ^ (p - 1) / normPow p φ := by
  rw [norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (norm_dualFun_le x) (norm_nonneg _)

/-- `g Φ` is integrable for `g ∈ L^p`. -/
lemma integrable_mul_dualFun_of_memLp (hp : 1 ≤ p) (hφ : φ ∈ PW p) {g : ℝ → ℂ}
    (hg : MemLp g (ENNReal.ofReal p)) : Integrable fun x : ℝ ↦ g x * dualFun p φ x :=
  Integrable.mono' ((integrable_norm_mul_rpow hp hg hφ.2.2).div_const (normPow p φ))
    (hg.aestronglyMeasurable.mul (measurable_dualFun hφ).aestronglyMeasurable)
    (.of_forall fun x ↦ norm_mul_dualFun_le x)

/-- Hölder's inequality for `∫ g Φ`. -/
lemma norm_integral_mul_dualFun_le (hp : 1 ≤ p) (hφ : φ ∈ PW p) {g : ℝ → ℂ}
    (hg : MemLp g (ENNReal.ofReal p)) :
    ‖∫ x : ℝ, g x * dualFun p φ x‖ ≤
      (∫ x, ‖g x‖ ^ p) ^ (1 / p) * normPow p φ ^ (1 - 1 / p) / normPow p φ := by
  refine (norm_integral_le_of_norm_le
    ((integrable_norm_mul_rpow hp hg hφ.2.2).div_const (normPow p φ))
    (.of_forall fun x ↦ norm_mul_dualFun_le x)).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right (integral_norm_mul_rpow_le hp hg hφ.2.2)
    (normPow_nonneg p φ)

/-- Convergence to zero in `L^p`, written with integrals. -/
lemma tendsto_integral_rpow_of_eLpNorm {E : Type*} [NormedAddCommGroup E] (hp : 0 < p)
    {g : ℕ → ℝ → E} (hg : ∀ n, MemLp (g n) (ENNReal.ofReal p))
    (h : Tendsto (fun n ↦ eLpNorm (g n) (ENNReal.ofReal p)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ x, ‖g n x‖ ^ p) ^ (1 / p)) atTop (𝓝 0) := by
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h'
  refine h'.congr fun n ↦ ?_
  rw [Function.comp_apply, (hg n).eLpNorm_eq_integral_rpow_norm (by simpa using hp)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (by positivity),
    one_div]

/-- `g ↦ ∫ g Φ` is continuous on `L^p`. -/
lemma tendsto_integral_mul_dualFun (hp : 1 ≤ p) (hφ : φ ∈ PW p) {g : ℕ → ℝ → ℂ}
    {g₀ : ℝ → ℂ} (hg : ∀ n, MemLp (g n) (ENNReal.ofReal p)) (hg₀ : MemLp g₀ (ENNReal.ofReal p))
    (h : Tendsto (fun n ↦ eLpNorm (fun x ↦ g n x - g₀ x) (ENNReal.ofReal p)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x : ℝ, g n x * dualFun p φ x) atTop
      (𝓝 (∫ x : ℝ, g₀ x * dualFun p φ x)) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hd : ∀ n, MemLp (fun x ↦ g n x - g₀ x) (ENNReal.ofReal p) := fun n ↦ (hg n).sub hg₀
  have h1 := ((tendsto_integral_rpow_of_eLpNorm hp0 hd h).mul_const
    (normPow p φ ^ (1 - 1 / p))).div_const (normPow p φ)
  rw [zero_mul, zero_div] at h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h1
  rw [← integral_sub (integrable_mul_dualFun_of_memLp hp hφ (hg n))
    (integrable_mul_dualFun_of_memLp hp hφ hg₀)]
  simp only [← sub_mul]
  exact norm_integral_mul_dualFun_le hp hφ (hd n)

/-- The dual function of a function which is real on `ℝ`. -/
lemma dualFun_eq_of_real (hr : ∀ x : ℝ, (((φ x).re : ℝ) : ℂ) = φ x) (x : ℝ) :
    dualFun p φ x = ((|(φ x).re| ^ (p - 2) * (φ x).re / normPow p φ : ℝ) : ℂ) := by
  have h : ‖φ x‖ = |(φ x).re| := by rw [← Real.norm_eq_abs, ← Complex.norm_real, hr]
  have e : ∀ c : ℝ, (c : ℂ) * φ x = ((c * (φ x).re : ℝ) : ℂ) := fun c ↦ by
    rw [Complex.ofReal_mul, hr]
  rw [dualFun, h, e, div_mul_eq_mul_div]

/-- `|a|^{p-2} a² = |a|^p`. -/
lemma abs_rpow_sub_two_mul_sq (hp : p ≠ 0) (a : ℝ) :
    |a| ^ (p - 2) * a * a = |a| ^ p := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Real.zero_rpow hp]
  rw [mul_assoc, ← abs_mul_abs_self a, ← pow_two, ← Real.rpow_two,
    ← Real.rpow_add (abs_pos.2 ha), sub_add_cancel]

/-- The first variation of `∫ |u + ε v|^p` at `ε = 0`. -/
lemma integral_variation_eq_zero (hp : 1 ≤ p) {u v : ℝ → ℝ}
    (hu : MemLp u (ENNReal.ofReal p)) (hv : MemLp v (ENNReal.ofReal p))
    (h0 : ∀ᵐ x : ℝ, u x ≠ 0) (hmin : ∀ ε : ℝ, ∫ x, |u x| ^ p ≤ ∫ x, |u x + ε * v x| ^ p) :
    ∫ x, |u x| ^ (p - 2) * u x * v x = 0 := by
  have hp0 : 0 < p := one_pos.trans_le hp
  set F : ℝ → ℝ → ℝ := fun ε x ↦ |u x + ε * v x| ^ p with hF
  set F' : ℝ → ℝ := fun x ↦ p * (|u x| ^ (p - 2) * u x * v x) with hF'
  set b : ℝ → ℝ := fun x ↦ p * (‖v x‖ * ‖‖u x‖ + ‖v x‖‖ ^ (p - 1)) with hb
  have hFm : ∀ ε, AEStronglyMeasurable (F ε) volume := fun ε ↦
    (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.add (hv.aestronglyMeasurable.const_mul ε)).norm
  have hbi : Integrable b :=
    (integrable_norm_mul_rpow hp hv (hu.norm.add hv.norm)).const_mul p
  have hF0 : Integrable (F 0) := by
    have h := hu.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp0.le, hF, zero_mul, add_zero, Real.norm_eq_abs] using h
  have hF'm : AEStronglyMeasurable F' volume := by
    have h1 := hu.aestronglyMeasurable.aemeasurable
    have h2 := hv.aestronglyMeasurable.aemeasurable
    exact AEMeasurable.aestronglyMeasurable (by fun_prop)
  have hlip : ∀ᵐ x : ℝ, LipschitzOnWith (Real.nnabs (b x)) (F · x) (Metric.ball 0 1) := by
    refine .of_forall fun x ↦ LipschitzOnWith.of_dist_le_mul fun ε hε δ hδ ↦ ?_
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hε hδ
    set M : ℝ := |u x| + |v x| with hM
    have hM0 : 0 ≤ M := by positivity
    have hbound : ∀ t : ℝ, |t| < 1 → |u x + t * v x| ∈ Icc 0 M := fun t ht ↦ by
      refine ⟨abs_nonneg _, (abs_add_le _ _).trans (add_le_add le_rfl ?_)⟩
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.le
    have hmv := (convex_Icc (0 : ℝ) M).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ t ^ p) (f' := fun t ↦ p * t ^ (p - 1)) (C := p * M ^ (p - 1))
      (fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg ht.1 _))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) hp0.le)
      (hbound δ hδ) (hbound ε hε)
    have hbx : b x = p * M ^ (p - 1) * |v x| := by
      simp only [hb, Real.norm_eq_abs]
      rw [← hM, abs_of_nonneg hM0]
      ring
    have hbx0 : 0 ≤ b x := by rw [hbx]; positivity
    rw [Real.coe_nnabs, abs_of_nonneg hbx0, Real.dist_eq, Real.dist_eq, hbx,
      mul_assoc (p * M ^ (p - 1))]
    refine hmv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Real.norm_eq_abs]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
    rw [show u x + ε * v x - (u x + δ * v x) = (ε - δ) * v x by ring, abs_mul, mul_comm]
  have hdiff : ∀ᵐ x : ℝ, HasDerivAt (F · x) (F' x) 0 := by
    filter_upwards [h0] with x hx
    have h1 : HasDerivAt (fun ε : ℝ ↦ u x + ε * v x) (v x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v x)).const_add (u x)
    have h2 : HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * |u x| ^ (p - 2) * u x) (u x + 0 * v x) := by
      rw [zero_mul, add_zero]
      have h := (hasDerivAt_abs hx).rpow_const (p := p) (Or.inl (abs_ne_zero.2 hx))
      refine h.congr_deriv ?_
      have e : |u x| ^ (p - 1) = |u x| ^ (p - 2) * |u x| := by
        rw [← Real.rpow_add_one (abs_ne_zero.2 hx)]
        ring_nf
      have e' : ((SignType.sign (u x) : ℝ)) * |u x| = u x := sign_mul_abs (u x)
      rw [e]
      linear_combination (p * |u x| ^ (p - 2)) * e'
    exact (h2.comp 0 h1).congr_deriv (show _ = F' x by simp only [hF']; ring)
  have h := (hasDerivAt_integral_of_dominated_loc_of_lip (Metric.ball_mem_nhds 0 one_pos)
    (.of_forall hFm) hF0 hF'm hlip hbi hdiff).2
  have hloc : IsLocalMin (fun ε ↦ ∫ x, F ε x) 0 :=
    .of_forall fun ε ↦ by simpa only [hF, zero_mul, add_zero] using hmin ε
  have hz := hloc.hasDerivAt_eq_zero h
  rw [hF', integral_const_mul] at hz
  exact (mul_eq_zero.1 hz).resolve_left hp0.ne'

/-- A kernel of type `π`, equal to `1` at the origin, bounded on `ℝ` by `1`, whose restriction to
`ℝ` is a Schwartz function. -/
lemma exists_kernel : ∃ κ : ℂ → ℂ, Differentiable ℂ κ ∧
    (∀ z : ℂ, ‖κ z‖ ≤ Real.exp (Real.pi * |z.im|)) ∧ κ 0 = 1 ∧
    ∃ σ : 𝓢(ℝ, ℂ), ∀ x : ℝ, κ x = σ (-(2 * Real.pi)⁻¹ * x) := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set ρ : ℝ → ℂ := fun s ↦ ((β.normed volume s : ℝ) : ℂ) with hρ
  have hρs : HasCompactSupport ρ := β.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have hρd : ContDiff ℝ (⊤ : ℕ∞) ρ := Complex.ofRealCLM.contDiff.comp β.contDiff_normed
  have hsupp : Function.support ρ ⊆ Ioc (-Real.pi) Real.pi := by
    intro s hs
    have h : s ∈ Function.support (β.normed volume) := fun h ↦ hs (by simp [hρ, h])
    rw [β.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h
    have h' := abs_lt.1 (show |s| < 2 from h)
    exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hint : ∫ s in -Real.pi..Real.pi, β.normed volume s = 1 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset, β.integral_normed]
    intro s hs
    exact hsupp (by simpa [hρ] using hs)
  have hnorm : ∀ s, ‖ρ s‖ = β.normed volume s := fun s ↦ by
    rw [hρ, Complex.norm_real, Real.norm_of_nonneg (β.nonneg_normed s)]
  refine ⟨TauCeti.paleyWienerFunction Real.pi ρ,
    TauCeti.differentiable_paleyWienerFunction _ _, fun z ↦ ?_, ?_,
    𝓕 (hρs.toSchwartzMap hρd), fun x ↦ ?_⟩
  · have h := TauCeti.norm_paleyWienerFunction_le Real.pi_nonneg ρ z
    simp only [hnorm, hint, one_mul] at h
    exact h
  · rw [TauCeti.paleyWienerFunction_def]
    simp only [mul_zero, Complex.exp_zero, mul_one, hρ, intervalIntegral.integral_ofReal, hint,
      Complex.ofReal_one]
  · rw [TauCeti.paleyWienerFunction_ofReal_eq_fourier Real.pi_nonneg,
      indicator_eq_self.2 hsupp, SchwartzMap.fourier_coe]
    rfl

/-- The derivatives on `ℝ` of a function of `PW^p` are bounded, so it has temperate growth. -/
lemma hasTemperateGrowth_of_mem_PW (hp : 0 < p) (hf : f ∈ PW p) :
    Function.HasTemperateGrowth fun x : ℝ ↦ f x := by
  have hmem : ∀ n, iteratedDeriv n f ∈ PW p := by
    intro n
    induction n with
    | zero => rwa [iteratedDeriv_zero]
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact AnalysisToolkit.deriv_mem_paleyWienerLp ih
  have hd : ∀ n, iteratedDeriv n (fun x : ℝ ↦ f x) = fun x : ℝ ↦ iteratedDeriv n f x := by
    intro n
    induction n with
    | zero => simp only [iteratedDeriv_zero]
    | succ n ih =>
      funext x
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
      exact ((hmem n).1 x).hasDerivAt.comp_ofReal.deriv
  refine ⟨(hf.1.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff, fun n ↦ ?_⟩
  refine ⟨0, (pointConst p * normPow p (iteratedDeriv n f)) ^ p⁻¹, fun x ↦ ?_⟩
  rw [pow_zero, mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hd]
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
    (norm_rpow_ofReal_le_pointConst_mul hp (hmem n) x) (inv_nonneg.2 hp.le)
  rwa [Real.rpow_rpow_inv (norm_nonneg _) hp.ne'] at h

/-- `z ↦ sin² (a z) φ (b z) / a²`, the test function of Corollary 3.7, is in `PW^p`. -/
lemma sin_sq_mul_mem (hφ : φ ∈ PW p) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : 2 * a + b * Real.pi = Real.pi) :
    (fun z : ℂ ↦ Complex.sin (a * z) ^ 2 / (a : ℂ) ^ 2 * φ (b * z)) ∈ PW p := by
  have hsin : ∀ z : ℂ, ‖Complex.sin (a * z)‖ ≤ Real.exp (a * |z.im|) := by
    intro z
    have h : ∀ w : ℂ, |w.re| ≤ a * |z.im| → ‖Complex.exp w‖ ≤ Real.exp (a * |z.im|) :=
      fun w hw ↦ by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans hw)
    rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, RCLike.norm_ofNat,
      div_le_iff₀ two_pos, mul_two]
    refine (norm_sub_le _ _).trans (add_le_add (h _ ?_) (h _ ?_)) <;>
      simp [abs_mul, abs_of_pos ha]
  have hs : AnalysisToolkit.IsExpTypeLE (2 * a)
      fun z : ℂ ↦ Complex.sin (a * z) ^ 2 / (a : ℂ) ^ 2 := by
    refine AnalysisToolkit.isExpTypeLE_of_norm_le_im (C := (a ^ 2)⁻¹) (by positivity) fun z ↦ ?_
    rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le,
      div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (pow_le_pow_left₀ (norm_nonneg _) (hsin z) 2).trans_eq ?_
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_assoc]
  have hd : Differentiable ℂ fun z : ℂ ↦ Complex.sin (a * z) ^ 2 / (a : ℂ) ^ 2 * φ (b * z) := by
    have := hφ.1
    fun_prop
  have hm := AnalysisToolkit.comp_ofReal_mul_mem_paleyWienerLp hφ hb.ne'
  rw [abs_of_pos hb] at hm
  have ht := hs.mul (hφ.2.1.comp_const_mul (b : ℂ))
  rw [Complex.norm_real, Real.norm_of_nonneg hb.le, hab] at ht
  refine ⟨hd, ht, ?_⟩
  refine (hm.2.2.norm.const_mul (a ^ 2)⁻¹).mono'
    (hd.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le,
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) ?_) (norm_nonneg _)
  refine pow_le_one₀ (norm_nonneg _) ((hsin x).trans_eq ?_)
  rw [Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero]

/-- A Schwartz function with spectrum in a compact subset of the open band is the restriction of a
function of `PW^p`. -/
lemma exists_mem_PW_of_tsupport (hp : 0 < p) (s : 𝓢(ℝ, ℂ))
    (hs : tsupport (𝓕 (s : ℝ → ℂ)) ⊆ Ioo (-(1 / 2)) (1 / 2)) :
    ∃ g ∈ PW p, ∀ x : ℝ, g x = s x := by
  have h2π : 2 * Real.pi ≠ 0 := by positivity
  set h : ℝ → ℂ := 𝓕 (s : ℝ → ℂ)
  have hhs : h = ((𝓕 s : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := (SchwartzMap.fourier_coe s).symm ▸ rfl
  have hhc : Continuous h := hhs ▸ (𝓕 s : 𝓢(ℝ, ℂ)).continuous
  set ψ : ℝ → ℂ := fun t ↦ h (t / (2 * Real.pi)) / (2 * Real.pi) with hψ
  have hψc : Continuous ψ := by
    rw [hψ]
    fun_prop
  have hψm : MemLp ψ 2 (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
      hψc.continuousOn
    refine MemLp.of_bound hψc.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC t (Ioc_subset_Icc_self ht)
  set g : ℂ → ℂ := TauCeti.paleyWienerFunction Real.pi ψ with hg
  have hgm : g ∈ AnalysisToolkit.paleyWienerLp Real.pi 2 :=
    (AnalysisToolkit.mem_paleyWienerLp_two_iff Real.pi_pos.le).2 ⟨ψ, hψm, rfl⟩
  have hgx : ∀ x : ℝ, g x = s x := by
    intro x
    set k : ℝ → ℂ := fun ξ ↦ h ξ * Complex.exp (Complex.I * (2 * Real.pi * ξ) * x) with hk
    have hsupp : Function.support k ⊆ Ioc (-(1 / 2)) (1 / 2) := fun ξ hξ ↦
      Ioo_subset_Ioc_self (hs (subset_tsupport h (left_ne_zero_of_mul hξ)))
    have h1 : g x = ∫ ξ, k ξ := by
      have e : ∀ t : ℝ, ψ t * Complex.exp (Complex.I * t * x)
          = (2 * Real.pi : ℂ)⁻¹ * k (t / (2 * Real.pi)) := fun t ↦ by
        have h2 : (2 * Real.pi : ℂ) * ((t / (2 * Real.pi) : ℝ) : ℂ) = t := by
          exact_mod_cast mul_div_cancel₀ t h2π
        simp only [hψ, hk, h2]
        ring
      rw [hg, TauCeti.paleyWienerFunction_def]
      simp only [e]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ h2π,
        show -Real.pi / (2 * Real.pi) = -(1 / 2) by field_simp,
        show Real.pi / (2 * Real.pi) = 1 / 2 by field_simp,
        intervalIntegral.integral_eq_integral_of_support_subset hsupp, Complex.real_smul]
      push_cast
      rw [inv_mul_cancel_left₀]
      exact_mod_cast h2π
    have h3 : 𝓕⁻ (𝓕 s) = s := FourierTransform.fourierInv_fourier_eq s
    have h4 := congrArg (fun q : 𝓢(ℝ, ℂ) ↦ q x) h3
    rw [h1, ← h4, SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← hhs]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [hk, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  refine ⟨g, ⟨hgm.1, hgm.2.1, ?_⟩, hgx⟩
  simp only [hgx]
  exact s.memLp _ (ENNReal.ofReal_pos.2 hp).ne'

/-- `PW^p` is invariant under `z ↦ -z`. -/
lemma reflect_mem (hf : f ∈ PW p) : (fun z ↦ f (-z)) ∈ PW p := by
  have h := AnalysisToolkit.comp_ofReal_mul_mem_paleyWienerLp hf (a := -1) (by norm_num)
  rw [abs_neg, abs_one, one_mul] at h
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at h
  exact h

/-- `sinc πx` is in `L^p(ℝ)` for `p > 1`. -/
lemma memLp_sinc_pi (hp : 1 < p) :
    MemLp (fun x : ℝ ↦ (Real.sinc (Real.pi * x) : ℂ)) (ENNReal.ofReal p) := by
  have hp0 : 0 < p := one_pos.trans hp
  have hc : Continuous fun x : ℝ ↦ (Real.sinc (Real.pi * x) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
  refine (integrable_norm_rpow_iff hc.aestronglyMeasurable (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  have hi : Integrable fun x : ℝ ↦ (2 : ℝ) ^ p * (1 + ‖x‖) ^ (-p) :=
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := p) (by simpa using hp)).const_mul _
  refine hi.mono' ((Real.continuous_rpow_const hp0.le).comp hc.norm).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have h1 : (0 : ℝ) < 1 + |x| := by positivity
  have h2 : |Real.sinc (Real.pi * x)| ≤ 2 / (1 + |x|) := by
    rw [le_div_iff₀ h1]
    rcases le_total |x| 1 with h | h
    · have h3 := mul_le_mul (Real.abs_sinc_le_one (Real.pi * x)) (add_le_add_right h 1) h1.le
        zero_le_one
      linarith
    have hx : x ≠ 0 := fun hx ↦ by
      rw [hx, abs_zero] at h
      linarith
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx), abs_div, abs_mul,
      abs_of_pos Real.pi_pos, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (Real.pi * x)) h1.le
    nlinarith [Real.pi_gt_three]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg h1.le, ← div_eq_mul_inv,
    ← Real.div_rpow zero_le_two h1.le]
  exact Real.rpow_le_rpow (abs_nonneg _) h2 hp0.le

section Dilations

variable {E : Type*} [NormedAddCommGroup E] {P : ℝ≥0∞}

/-- A dilation by a factor `a ≥ 1/2` at most doubles the `L^P` norm, `1 ≤ P < ∞`. -/
lemma eLpNorm_comp_mul_le_two_mul (hP1 : 1 ≤ P) (hPtop : P ≠ ∞) {g : ℝ → E}
    (hg : AEStronglyMeasurable g volume) {a : ℝ} (ha : 1 / 2 ≤ a) :
    eLpNorm (fun x ↦ g (a * x)) P volume ≤ 2 * eLpNorm g P volume := by
  have ha0 : 0 < a := by linarith
  have hm := Real.map_volume_mul_left ha0.ne'
  have hg' : AEStronglyMeasurable g (Measure.map (a * ·) volume) := by
    rw [hm]; exact hg.smul_measure _
  have e := eLpNorm_map_measure (p := P) hg' (measurable_const_mul a).aemeasurable
  rw [show (fun x ↦ g (a * x)) = g ∘ (a * ·) from rfl, ← e, hm,
    eLpNorm_smul_measure_of_ne_top hPtop g _ hg, smul_eq_mul]
  refine mul_le_mul_left ?_ _
  have h2 : ENNReal.ofReal |a⁻¹| ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_pos (inv_pos.2 ha0)]
    exact inv_le_of_inv_le₀ two_pos (by linarith)
  have h3 : (1 / P).toReal ≤ 1 := by
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one, one_div]
    exact ENNReal.inv_le_one.2 hP1
  calc ENNReal.ofReal |a⁻¹| ^ (1 / P).toReal ≤ 2 ^ (1 / P).toReal :=
        ENNReal.rpow_le_rpow h2 ENNReal.toReal_nonneg
    _ ≤ 2 ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le one_le_two h3
    _ = 2 := ENNReal.rpow_one 2

/-- Dilations of a continuous function with compact support are continuous in `L^P`. -/
lemma tendsto_eLpNorm_comp_mul_sub_of_hasCompactSupport {c : ℝ → E} (hcs : HasCompactSupport c)
    (hcc : Continuous c) (P : ℝ≥0∞) :
    Tendsto (fun a : ℝ ↦ eLpNorm (fun x ↦ c (a * x) - c x) P volume) (𝓝 1) (𝓝 0) := by
  obtain ⟨R, hR0, hR⟩ := hcs.isCompact.isBounded.exists_pos_norm_le
  have hzero : ∀ x : ℝ, R < |x| → c x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ (hR x h).not_gt hx
  have huc := hcc.uniformContinuous_of_tendsto_cocompact (x := 0) (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hcs.isCompact.compl_mem_cocompact] with x hx
    exact (image_eq_zero_of_notMem_tsupport hx).symm)
  set K : Set ℝ := Icc (-(2 * R)) (2 * R)
  set V : ℝ≥0∞ := volume K ^ P.toReal⁻¹
  have hVtop : V ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    simp [K, Real.volume_Icc]
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ V * ENNReal.ofReal d ≤ η := by
    have h : Tendsto (fun d : ℝ ↦ V * ENNReal.ofReal d) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun d : ℝ ↦ ENNReal.ofReal d) (𝓝[>] 0) (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa using ENNReal.Tendsto.const_mul h0 (Or.inr hVtop)
    obtain ⟨d, hd1, hd2⟩ := ((h.eventually_lt_const hη).and self_mem_nhdsWithin).exists
    exact ⟨d, hd2, hd1.le⟩
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.1 huc d hd0
  have hδ' : 0 < min (1 / 2) (δ / (2 * R + 1)) := lt_min one_half_pos (by positivity)
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hδ'] with a ha
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at ha
  have ha1 := abs_lt.1 ha.1
  have hsupp : Function.support (fun x ↦ c (a * x) - c x) ⊆ K := by
    intro x hx
    by_contra h
    have h1 : 2 * R < |x| := by
      by_contra h'
      exact h (abs_le.1 (not_lt.1 h'))
    have h2 : R < |a * x| := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < a)]
      nlinarith
    exact hx (by simp only [hzero _ h2, hzero x (by linarith), sub_zero])
  rw [← eLpNorm_restrict_eq_of_support_subset (f := fun x ↦ c (a * x) - c x)
    ((hcc.comp (continuous_const_mul a)).sub hcc).aestronglyMeasurable hsupp]
  refine (eLpNorm_le_of_ae_bound (C := d)
    ((hcc.comp (continuous_const_mul a)).sub hcc).aestronglyMeasurable ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hx' : |x| ≤ 2 * R := abs_le.2 hx
    change ‖c (a * x) - c x‖ ≤ d
    rw [← dist_eq_norm]
    refine (hδ ?_).le
    rw [Real.dist_eq, show a * x - x = (a - 1) * x by ring, abs_mul]
    have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * R + 1)).1 ha.2
    nlinarith [abs_nonneg (a - 1)]
  · rwa [Measure.restrict_apply_univ]

end Dilations

/-- Multiplication by functions `m n`, bounded by `1` and tending to `1` pointwise, does not change
a limit in `L^p`, `0 < p < ∞`. -/
lemma tendsto_eLpNorm_mul_sub (hp : 1 ≤ p) {G m : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hG : ∀ n, AEStronglyMeasurable (G n) volume) (hg : MemLp g (ENNReal.ofReal p))
    (hGg : Tendsto (fun n ↦ eLpNorm (fun x ↦ G n x - g x) (ENNReal.ofReal p)) atTop (𝓝 0))
    (hm : ∀ n, Continuous (m n)) (hm1 : ∀ n x, ‖m n x‖ ≤ 1)
    (hmlim : ∀ x, Tendsto (fun n ↦ m n x) atTop (𝓝 1)) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ G n x * m n x - g x) (ENNReal.ofReal p)) atTop (𝓝 0) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  set P := ENNReal.ofReal p with hP
  have hP1 : 1 ≤ P := by rwa [hP, ENNReal.one_le_ofReal]
  set A : ℕ → ℝ → ℂ := fun n x ↦ (G n x - g x) * m n x with hA
  set B : ℕ → ℝ → ℂ := fun n x ↦ g x * (m n x - 1) with hB
  have hAm : ∀ n, AEStronglyMeasurable (A n) volume := fun n ↦
    ((hG n).sub hg.aestronglyMeasurable).mul (hm n).aestronglyMeasurable
  have hBm : ∀ n, AEStronglyMeasurable (B n) volume := fun n ↦
    hg.aestronglyMeasurable.mul ((hm n).sub continuous_const).aestronglyMeasurable
  have hA0 : Tendsto (fun n ↦ eLpNorm (A n) P volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGg
      (fun _ ↦ zero_le) fun n ↦ eLpNorm_mono (hAm n) fun x ↦ ?_
    simp only [hA, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hm1 n x)
  have hB2 : ∀ n x, ‖B n x‖ ≤ 2 * ‖g x‖ := fun n x ↦ by
    simp only [hB, norm_mul]
    rw [mul_comm 2]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_one]
    linarith [hm1 n x]
  have hBLp : ∀ n, MemLp (B n) P := fun n ↦
    (hg.norm.const_mul 2).mono' (hBm n) (.of_forall (hB2 n))
  have hB0 : Tendsto (fun n ↦ eLpNorm (B n) P volume) atTop (𝓝 0) := by
    have hgi : Integrable fun x ↦ ‖g x‖ ^ p := by
      have h := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      simpa only [hP, ENNReal.toReal_ofReal hp0.le] using h
    have hi : Tendsto (fun n ↦ ∫ x, ‖B n x‖ ^ p) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ 2 ^ p * ‖g x‖ ^ p)
        (fun n ↦ (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable (hBm n).norm)
        (hgi.const_mul _) (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.mul_rpow zero_le_two (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hB2 n x) hp0.le
      · have h2 : Tendsto (fun n ↦ B n x) atTop (𝓝 (g x * (1 - 1))) :=
          ((hmlim x).sub_const 1).const_mul (g x)
        rw [sub_self, mul_zero] at h2
        have h3 := h2.norm.rpow_const (p := p) (Or.inr hp0.le)
        rwa [norm_zero, Real.zero_rpow hp0.ne'] at h3
    rw [integral_zero] at hi
    have h := ENNReal.tendsto_ofReal (hi.rpow_const (p := p⁻¹) (Or.inr (inv_nonneg.2 hp0.le)))
    rw [Real.zero_rpow (inv_ne_zero hp0.ne'), ENNReal.ofReal_zero] at h
    refine h.congr fun n ↦ ?_
    rw [(hBLp n).eLpNorm_eq_integral_rpow_norm (by simpa [hP] using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
  have h := hA0.add hB0
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun n ↦ ?_
  have e : (fun x : ℝ ↦ G n x * m n x - g x) = A n + B n := by
    funext x
    simp only [hA, hB, Pi.add_apply]
    ring
  rw [e]
  exact eLpNorm_add_le hP1

/-- A temperate function times a dilated Schwartz function is a Schwartz function. -/
lemma exists_schwartzMap_eq_mul_comp {g : ℝ → ℂ} (hg : Function.HasTemperateGrowth g)
    (σ : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : c ≠ 0) :
    ∃ s : 𝓢(ℝ, ℂ), ∀ x : ℝ, s x = g x * σ (c * x) := by
  set e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)
  refine ⟨SchwartzMap.smulLeftCLM ℂ g (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e σ),
    fun x ↦ ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, smul_eq_mul]
  congr 2
  exact mul_comm x c

/-- The spectrum of a function of `PW_t^1` which is a Schwartz function on `ℝ` is in
`[-t/2π, t/2π]`. -/
lemma tsupport_fourier_subset_of_mem_paleyWienerLp_one {t : ℝ} {F : ℂ → ℂ}
    (hF : F ∈ AnalysisToolkit.paleyWienerLp t 1) {s : ℝ → ℂ} (hs : ∀ x : ℝ, F x = s x) :
    tsupport (𝓕 s) ⊆ Icc (-(t / (2 * Real.pi))) (t / (2 * Real.pi)) := by
  have e : s = fun x : ℝ ↦ F x := funext fun x ↦ (hs x).symm
  refine closure_minimal (fun ξ hξ ↦ abs_le.1 (le_of_not_gt fun h ↦ hξ ?_)) isClosed_Icc
  rw [e]
  refine AnalysisToolkit.fourier_eq_zero_of_mem_paleyWienerLp_one hF ?_
  rw [div_lt_iff₀ (by positivity)] at h
  linarith

/-- Let `w_n → w` in `L^p`, `|v| ≤ |w|^{p-1}`, and `|σ_n| ≤ 1`, `σ_n → 1` pointwise. If all the
integrals `∫ σ_n w_n v` vanish, then `∫ w v = 0`. -/
lemma integral_mul_eq_zero_of_tendsto_eLpNorm (hp : 1 ≤ p) {w v : ℝ → ℝ} {wn σ : ℕ → ℝ → ℝ}
    (hw : MemLp w (ENNReal.ofReal p)) (hwn : ∀ n, MemLp (wn n) (ENNReal.ofReal p))
    (hlim : Tendsto (fun n ↦ eLpNorm (fun x ↦ wn n x - w x) (ENNReal.ofReal p)) atTop (𝓝 0))
    (hv : AEStronglyMeasurable v volume) (hvw : ∀ x, ‖v x‖ ≤ ‖w x‖ ^ (p - 1))
    (hσc : ∀ n, Continuous (σ n)) (hσ1 : ∀ n x, ‖σ n x‖ ≤ 1)
    (hσlim : ∀ x, Tendsto (fun n ↦ σ n x) atTop (𝓝 1))
    (hzero : ∀ n, ∫ x, σ n x * (wn n x * v x) = 0) : ∫ x, w x * v x = 0 := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hwv : ∀ (g : ℝ → ℝ) (x : ℝ), ‖g x * v x‖ ≤ ‖g x‖ * ‖w x‖ ^ (p - 1) := fun g x ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hvw x) (norm_nonneg _)
  have hint : ∀ g : ℝ → ℝ, MemLp g (ENNReal.ofReal p) → Integrable fun x ↦ g x * v x :=
    fun g hg ↦ (integrable_norm_mul_rpow hp hg hw).mono'
      (hg.aestronglyMeasurable.mul hv) (.of_forall (hwv g))
  have hlim1 : Tendsto (fun n ↦ ∫ x, σ n x * ((wn n x - w x) * v x)) atTop (𝓝 0) := by
    have h1 := (tendsto_integral_rpow_of_eLpNorm hp0 (fun n ↦ (hwn n).sub hw) hlim).mul_const
      ((∫ x, ‖w x‖ ^ p) ^ (1 - 1 / p))
    rw [zero_mul] at h1
    refine squeeze_zero_norm (fun n ↦ ?_) h1
    refine (norm_integral_le_of_norm_le
      (integrable_norm_mul_rpow hp ((hwn n).sub hw) hw) (.of_forall fun x ↦ ?_)).trans
      (integral_norm_mul_rpow_le hp ((hwn n).sub hw) hw)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hσ1 n x)).trans
      (hwv (fun y ↦ wn n y - w y) x)
  have hlim2 : Tendsto (fun n ↦ ∫ x, σ n x * (w x * v x)) atTop (𝓝 (∫ x, w x * v x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖w x * v x‖)
      (fun n ↦ (hσc n).aestronglyMeasurable.mul (hint w hw).aestronglyMeasurable)
      (hint w hw).norm (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hσ1 n x)
    · simpa using (hσlim x).mul_const (w x * v x)
  have hsum : ∀ n, ∫ x, σ n x * (wn n x * v x)
      = (∫ x, σ n x * ((wn n x - w x) * v x)) + ∫ x, σ n x * (w x * v x) := by
    intro n
    have hi : ∀ g : ℝ → ℝ, MemLp g (ENNReal.ofReal p) → Integrable fun x ↦ σ n x * (g x * v x) :=
      fun g hg ↦ (hint g hg).bdd_mul (c := 1) (hσc n).aestronglyMeasurable
        (.of_forall (hσ1 n))
    rw [← integral_add (hi (fun x ↦ wn n x - w x) ((hwn n).sub hw)) (hi w hw)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have h := hlim1.add hlim2
  simp only [← hsum, hzero, zero_add] at h
  exact (tendsto_nhds_unique tendsto_const_nhds h).symm

end PointEval
