/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.GammaFun
public import PointEvaluation.PowerFormula
public import PointEvaluation.Variation
public import PointEvaluation.SmallPNumerics
import AnalysisToolkit.Complex.JensenZeros

/-!
# The constant `C_p` as `p → 0` (Section 7.3, Theorem 1.3)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p q r : ℝ} {f : ℂ → ℂ}

/-! ### Jensen's formula with multiplicities -/

/-- Jensen's formula with multiplicities for a function of type at most `π`, bounded on `ℝ` by
`‖f 0‖ = 1`. -/
private lemma sum_order_mul_log_le_of_norm_eq_one (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE Real.pi f) (h0 : ‖f 0‖ = 1) (hM : ∀ x : ℝ, ‖f x‖ ≤ 1)
    {R : ℝ} (hR : 0 < R) (S : Finset ℂ) (hS : ∀ u ∈ S, ‖u‖ ≤ R) :
    ∑ u ∈ S, (analyticOrderNatAt f u : ℝ) * Real.log (R / ‖u‖) ≤ 2 * R := by
  have hf0 : f 0 ≠ 0 := norm_ne_zero_iff.1 (by simp [h0])
  have hfa : AnalyticOnNhd ℂ f (Metric.closedBall 0 |R|) := fun z _ ↦ hf.analyticAt z
  have havg : Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R ≤ 2 * R := by
    have hle : Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R ≤
        Real.circleAverage (fun z : ℂ ↦ 0 + Real.pi * |z.im|) 0 R := by
      refine Real.circleAverage_mono
        (MeromorphicOn.circleIntegrable_log_norm fun z _ ↦ (hf.analyticAt z).meromorphicAt)
        (Continuous.continuousOn (by fun_prop)).circleIntegrable' fun z _ ↦ ?_
      rw [zero_add]
      rcases eq_or_ne (f z) 0 with hz | hz
      · rw [hz, norm_zero, Real.log_zero]
        positivity
      refine (Real.log_le_log (norm_pos_iff.2 hz) ?_).trans_eq (Real.log_exp _)
      simpa using ht.norm_le_mul_exp_abs_im hf hM z
    have h := AnalysisToolkit.circleAverage_add_mul_abs_im 0 Real.pi 0 R
    rw [Complex.ofReal_zero, abs_of_pos hR] at h
    rw [h] at hle
    refine hle.trans_eq ?_
    field_simp
    ring
  rw [hfa.circleAverage_log_norm hf0, h0, Real.log_one, add_zero] at havg
  simp only [zero_sub, norm_neg, ← div_eq_mul_inv] at havg
  set D := MeromorphicOn.divisor f (Metric.closedBall 0 |R|) with hDdef
  have hmem : ∀ u : ℂ, u ∈ Metric.closedBall 0 |R| ↔ ‖u‖ ≤ R := fun u ↦ by
    rw [mem_closedBall_zero_iff, abs_of_pos hR]
  have hlog : ∀ u : ℂ, ‖u‖ ≤ R → 0 ≤ Real.log (R / ‖u‖) := fun u hu ↦ by
    rcases (norm_nonneg u).eq_or_lt with h | h
    · simp [← h]
    · exact Real.log_nonneg ((one_le_div h).2 hu)
  have hterm : ∀ u, 0 ≤ (D u : ℝ) * Real.log (R / ‖u‖) := fun u ↦ by
    by_cases hu : u ∈ Metric.closedBall 0 |R|
    · exact mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa u)
        (hlog u ((hmem u).1 hu))
    · simp [D, hu]
  have hDS : ∀ u ∈ S, D u = (analyticOrderNatAt f u : ℤ) := fun u hu ↦ by
    rw [hDdef, MeromorphicOn.AnalyticOnNhd.divisor_apply hfa ((hmem u).2 (hS u hu)),
      analyticOrderNatAt]
    cases analyticOrderAt f u <;> simp
  have hfin : (D.support ∪ S).Finite :=
    (D.finiteSupport (isCompact_closedBall _ _)).union S.finite_toSet
  have hsupp : (Function.support fun u ↦ (D u : ℝ) * Real.log (R / ‖u‖)) ⊆ hfin.toFinset :=
    fun u hu ↦ hfin.mem_toFinset.2 (Or.inl fun h ↦ hu (by simp [h]))
  refine le_trans ?_ havg
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun u hu ↦ by rw [hDS u hu, Int.cast_natCast]))
    (Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ hfin.mem_toFinset.2 (Or.inr hu))
      fun u _ _ ↦ hterm u)

/-- Jensen's formula with multiplicities: `∑ m_u log (R / |u|) ≤ 2 R`. -/
private lemma sum_order_mul_log_le (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE Real.pi f) (h0 : f 0 ≠ 0) (hM : ∀ x : ℝ, ‖f x‖ ≤ ‖f 0‖)
    {R : ℝ} (hR : 0 < R) (S : Finset ℂ) (hS : ∀ u ∈ S, ‖u‖ ≤ R) :
    ∑ u ∈ S, (analyticOrderNatAt f u : ℝ) * Real.log (R / ‖u‖) ≤ 2 * R := by
  set c : ℂ := ((‖f 0‖ : ℝ) : ℂ)⁻¹ with hc
  have hc0 : c ≠ 0 := by simpa [hc] using h0
  have hn : ∀ z, ‖f z * c‖ = ‖f z‖ / ‖f 0‖ := fun z ↦ by simp [hc, div_eq_mul_inv]
  have hg : Differentiable ℂ fun z ↦ f z * c := hf.mul_const c
  have htg : AnalysisToolkit.IsExpTypeLE Real.pi fun z ↦ f z * c := by
    have h := ht.mul (AnalysisToolkit.isExpTypeLE_const le_rfl c)
    rwa [add_zero] at h
  have h := sum_order_mul_log_le_of_norm_eq_one hg htg
    (by rw [hn, div_self (norm_ne_zero_iff.2 h0)])
    (fun x ↦ by rw [hn]; exact div_le_one_of_le₀ (hM x) (norm_nonneg _)) hR S hS
  refine le_of_eq_of_le (Finset.sum_congr rfl fun u _ ↦ ?_) h
  have e : analyticOrderNatAt (fun z ↦ f z * c) u = analyticOrderNatAt f u :=
    analyticOrderNatAt_mul_const (hf.analyticAt u) hc0
  rw [e]

/-- `zeroCount` as a finite sum. -/
private lemma zeroCount_eq_sum {S : Set ℝ} (h : {t : ℝ | t ∈ S ∧ f t = 0}.Finite) :
    zeroCount f S = ∑ t ∈ h.toFinset, analyticOrderNatAt f t :=
  finsum_mem_eq_finite_toFinset_sum _ h

/-- There are finitely many real zeros in a bounded interval. -/
private lemma finite_zeros_Ioc (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (a b : ℝ) :
    {t : ℝ | t ∈ Ioc a b ∧ f t = 0}.Finite :=
  (finite_realZeros_inter_Icc hf h0 a b).subset fun _ ht ↦ ⟨ht.2, Ioc_subset_Icc_self ht.1⟩

/-- **Lemma 7.2 (a).** If `|f| ≤ |f(0)| ≠ 0` on `ℝ`, there are at most `2er` zeros in `(0, r]`, with
multiplicities; that is, `t_n ≥ n/(2e)`. -/
theorem zeroCount_le_of_norm_le (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE Real.pi f) (h0 : f 0 ≠ 0) (hM : ∀ x : ℝ, ‖f x‖ ≤ ‖f 0‖)
    (hr : 0 < r) : (zeroCount f (Ioc 0 r) : ℝ) ≤ 2 * Real.exp 1 * r := by
  have hfin := finite_zeros_Ioc hf h0 0 r
  rw [zeroCount_eq_sum hfin]
  set Z := hfin.toFinset
  set N : ℕ := ∑ t ∈ Z, analyticOrderNatAt f t with hN
  by_contra! hlt
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  set R : ℝ := N / 2 with hR
  have hrR : Real.exp 1 * r < R := by rw [hR]; linarith
  have hR0 : 0 < R := lt_trans (by positivity) hrR
  have hrR' : r ≤ R := le_trans (le_mul_of_one_le_left hr.le he) hrR.le
  have hZmem : ∀ t ∈ Z, 0 < t ∧ t ≤ r := fun t ht' ↦ (hfin.mem_toFinset.1 ht').1
  have hJ := sum_order_mul_log_le hf ht h0 hM hR0 (Z.map ⟨_, Complex.ofReal_injective⟩)
    fun u hu ↦ by
      obtain ⟨t, ht', rfl⟩ := Finset.mem_map.1 hu
      change ‖(t : ℂ)‖ ≤ R
      rw [Complex.norm_real, Real.norm_of_nonneg (hZmem t ht').1.le]
      exact (hZmem t ht').2.trans hrR'
  rw [Finset.sum_map] at hJ
  have hlow : (N : ℝ) * Real.log (R / r) ≤
      ∑ t ∈ Z, (analyticOrderNatAt f t : ℝ) * Real.log (R / ‖(t : ℂ)‖) := by
    rw [hN, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht' ↦ ?_
    have h1 := hZmem t ht'
    rw [Complex.norm_real, Real.norm_of_nonneg h1.1.le]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_left hR0.le h1.1 h1.2
  have hlog : 1 < Real.log (R / r) := by
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hr]
    exact hrR
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hlt
  have h2 : (N : ℝ) * 1 < N * Real.log (R / r) := mul_lt_mul_of_pos_left hlog hN0
  have h3 := hlow.trans hJ
  rw [hR] at h2 h3
  linarith

/-- The multiplicities of the zeros of an even function are even functions. -/
private lemma analyticOrderNatAt_neg_of_even (he : ∀ z, f (-z) = f z) (z : ℂ) :
    analyticOrderNatAt f (-z) = analyticOrderNatAt f z := by
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := Neg.neg) (z₀ := z)
    analyticAt_id.neg (by simp)
  rw [show f ∘ Neg.neg = f from funext he] at h
  rw [analyticOrderNatAt, analyticOrderNatAt, ← h]

/-- **Lemma 7.2 (b).** If moreover `f` is even, `t_n ≥ n/e`. -/
theorem zeroCount_le_of_even (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE Real.pi f) (h0 : f 0 ≠ 0) (hM : ∀ x : ℝ, ‖f x‖ ≤ ‖f 0‖)
    (he : ∀ z, f (-z) = f z) (hr : 0 < r) :
    (zeroCount f (Ioc 0 r) : ℝ) ≤ Real.exp 1 * r := by
  have hfin := finite_zeros_Ioc hf h0 0 r
  rw [zeroCount_eq_sum hfin]
  set Z := hfin.toFinset
  set N : ℕ := ∑ t ∈ Z, analyticOrderNatAt f t with hN
  by_contra! hlt
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hrR' : r ≤ (N : ℝ) := le_trans (le_mul_of_one_le_left hr.le he1) hlt.le
  have hR0 : (0 : ℝ) < N := hr.trans_le hrR'
  have hZmem : ∀ t ∈ Z, 0 < t ∧ t ≤ r := fun t ht' ↦ (hfin.mem_toFinset.1 ht').1
  set e₁ : ℝ ↪ ℂ := ⟨_, Complex.ofReal_injective⟩
  set e₂ : ℝ ↪ ℂ := e₁.trans (Equiv.neg ℂ).toEmbedding
  have hdisj : Disjoint (Z.map e₁) (Z.map e₂) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨b, hb, hab⟩ := Finset.mem_map.1 hu'
    change -(b : ℂ) = (a : ℂ) at hab
    have : -b = a := by exact_mod_cast hab
    linarith [(hZmem a ha).1, (hZmem b hb).1]
  have hJ := sum_order_mul_log_le hf ht h0 hM hR0 ((Z.map e₁).disjUnion (Z.map e₂) hdisj)
    fun u hu ↦ by
      have key : ∀ t ∈ Z, ‖(t : ℂ)‖ ≤ (N : ℝ) := fun t ht' ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (hZmem t ht').1.le]
        exact (hZmem t ht').2.trans hrR'
      rcases Finset.mem_disjUnion.1 hu with hu | hu
      · obtain ⟨t, ht', rfl⟩ := Finset.mem_map.1 hu
        exact key t ht'
      · obtain ⟨t, ht', rfl⟩ := Finset.mem_map.1 hu
        change ‖-(t : ℂ)‖ ≤ (N : ℝ)
        rw [norm_neg]
        exact key t ht'
  have h2 : ∀ t : ℝ, (analyticOrderNatAt f (e₂ t) : ℝ) * Real.log (N / ‖e₂ t‖) =
      (analyticOrderNatAt f (e₁ t) : ℝ) * Real.log (N / ‖e₁ t‖) := fun t ↦ by
    have : e₂ t = -e₁ t := rfl
    rw [this, norm_neg, analyticOrderNatAt_neg_of_even he]
  rw [Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map] at hJ
  simp only [h2, ← two_mul] at hJ
  have hlow : (N : ℝ) * Real.log (N / r) ≤
      ∑ t ∈ Z, (analyticOrderNatAt f (e₁ t) : ℝ) * Real.log (N / ‖e₁ t‖) := by
    have hNc : (N : ℝ) = ∑ t ∈ Z, (analyticOrderNatAt f t : ℝ) := by rw [hN, Nat.cast_sum]
    refine le_of_eq_of_le ((congrArg (· * Real.log (N / r)) hNc).trans (Finset.sum_mul ..)) ?_
    refine Finset.sum_le_sum fun t ht' ↦ ?_
    have h1 := hZmem t ht'
    change (analyticOrderNatAt f (t : ℂ) : ℝ) * Real.log (N / r) ≤
      (analyticOrderNatAt f (t : ℂ) : ℝ) * Real.log (N / ‖(t : ℂ)‖)
    rw [Complex.norm_real, Real.norm_of_nonneg h1.1.le]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_left hR0.le h1.1 h1.2
  have hlog : 1 < Real.log (N / r) := by
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hr]
    exact hlt
  have h3 : (N : ℝ) * 1 < N * Real.log (N / r) := mul_lt_mul_of_pos_left hlog hR0
  linarith

/-! ### The zeros between `0` and `x` -/

/-- For `x < 0` the zeros between `0` and `x` are counted by those of `f (-·)` in `(0, -x]`. -/
private lemma zerosBetween_le_of_neg (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) {x : ℝ} (hx : x < 0) :
    zerosBetween f x ≤ zeroCount (fun z ↦ f (-z)) (Ioc 0 (-x)) := by
  set g : ℂ → ℂ := fun z ↦ f (-z) with hg
  have hgd : Differentiable ℂ g := hf.comp differentiable_neg
  have hg0 : g 0 ≠ 0 := by simpa [hg] using h0
  have hord : ∀ z, analyticOrderNatAt g (-z) = analyticOrderNatAt f z := fun z ↦ by
    have h := analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := Neg.neg) (z₀ := -z)
      analyticAt_id.neg (by simp)
    rw [neg_neg] at h
    rw [analyticOrderNatAt, analyticOrderNatAt, ← h]
    rfl
  have e : zerosBetween f x = zeroCount g (Ico 0 (-x)) := by
    rw [zerosBetween, uIoc_of_ge hx.le]
    refine finsum_mem_eq_of_bijOn Neg.neg ⟨fun t ht ↦ ?_, neg_injective.injOn, fun t ht ↦ ?_⟩
      fun t _ ↦ ?_
    · refine ⟨⟨neg_nonneg.2 ht.1.2, neg_lt_neg ht.1.1⟩, ?_⟩
      simpa [hg] using ht.2
    · refine ⟨-t, ⟨⟨?_, neg_nonpos.2 ht.1.1⟩, ?_⟩, neg_neg t⟩
      · linarith [ht.1.2]
      · simpa [hg] using ht.2
    · rw [Complex.ofReal_neg, hord]
  have hfin := finite_zeros_Ioc hgd hg0 0 (-x)
  have hsub : {t : ℝ | t ∈ Ico 0 (-x) ∧ g t = 0} ⊆ {t : ℝ | t ∈ Ioc 0 (-x) ∧ g t = 0} := by
    refine fun t ht ↦ ⟨⟨lt_of_le_of_ne ht.1.1 ?_, ht.1.2.le⟩, ht.2⟩
    rintro rfl
    exact hg0 (by simpa using ht.2)
  rw [e, zeroCount_eq_sum (hfin.subset hsub), zeroCount_eq_sum hfin]
  exact Finset.sum_le_sum_of_subset (Finite.toFinset_subset_toFinset.2 hsub)

/-- A bound `c r` for the number of zeros of `f` and of `f (-·)` in `(0, r]` gives a bound for the
number of zeros between `0` and `x`. -/
private lemma zerosBetween_le_mul (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) {c : ℝ}
    (h₁ : ∀ r, 0 < r → (zeroCount f (Ioc 0 r) : ℝ) ≤ c * r)
    (h₂ : ∀ r, 0 < r → (zeroCount (fun z ↦ f (-z)) (Ioc 0 r) : ℝ) ≤ c * r) (x : ℝ) :
    (zerosBetween f x : ℝ) ≤ c * |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]
    exact (Nat.cast_le.2 (zerosBetween_le_of_neg hf h0 hx)).trans (h₂ _ (neg_pos.2 hx))
  · simp [zerosBetween, zeroCount]
  · rw [abs_of_pos hx, zerosBetween, uIoc_of_le hx.le]
    exact h₁ x hx

/-! ### The pointwise bound of the kernel of Theorem 2.4 -/

/-- The majorant of the kernel of Theorem 2.4 with exponent `Q`. -/
private noncomputable def kern (Q δ x : ℝ) : ℝ :=
  if x ≤ δ then Real.sin (Real.pi * Q * x) / (Real.pi * x) else 1 / (Real.pi * x)

/-- `sin b ≤ sin a` for `b ∈ [-π - a, a]` and `a ≤ π / 2`. -/
private lemma sin_le_sin_of_mem {a b : ℝ} (ha : a ≤ Real.pi / 2) (h1 : -Real.pi - a ≤ b)
    (h2 : b ≤ a) : Real.sin b ≤ Real.sin a := by
  rcases le_or_gt (-(Real.pi / 2)) b with hb | hb
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two hb ha h2
  · have e : Real.sin b = Real.sin (-Real.pi - b) := by
      rw [show -Real.pi - b = -(b + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi, neg_neg]
    rw [e]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ha (by linarith)

/-- For `0 ≤ δ ≤ 1 / (2 Q)` and `x ≤ δ` one has `Q x ≤ 1 / 2`. -/
private lemma mul_le_half {Q δ x : ℝ} (hQ : 0 < Q) (hδ : δ ≤ 1 / (2 * Q)) (hx : x ≤ δ) :
    Q * x ≤ 1 / 2 := by
  have h := hx.trans hδ
  rw [le_div_iff₀ (by positivity)] at h
  linarith

/-- The pointwise bound (7.17), (7.23) of the kernel of Theorem 2.4 by its majorant. -/
private lemma sin_div_le_kern {Q δ x n : ℝ} (hQ : 0 < Q) (hδ : δ ≤ 1 / (2 * Q)) (hx : 0 < x)
    (hn0 : 0 ≤ n) (hn : x ≤ δ → n ≤ 1 / Q + 2 * x) :
    Real.sin (Real.pi * Q * (x - n)) / (Real.pi * x) ≤ kern Q δ x := by
  have hpi := Real.pi_pos
  rw [kern]
  split_ifs with h
  · have hQx := mul_le_half hQ hδ h
    have hQn : Q * n ≤ 1 + 2 * (Q * x) := by
      have := mul_le_mul_of_nonneg_left (hn h) hQ.le
      rw [mul_add, mul_one_div_cancel hQ.ne'] at this
      linarith
    gcongr
    refine sin_le_sin_of_mem ?_ ?_ ?_
    · nlinarith
    · nlinarith
    · have : 0 ≤ Real.pi * Q * n := by positivity
      linarith
  · gcongr
    exact Real.sin_le_one _

/-- The majorant is nonnegative on `[0, ∞)`. -/
private lemma kern_nonneg {Q δ x : ℝ} (hQ : 0 < Q) (hδ : δ ≤ 1 / (2 * Q)) (hx : 0 ≤ x) :
    0 ≤ kern Q δ x := by
  have hpi := Real.pi_pos
  rw [kern]
  split_ifs with h
  · have hQx := mul_le_half hQ hδ h
    refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_) (by positivity)
    nlinarith
  · positivity

/-- The majorant is measurable. -/
private lemma measurable_kern (Q δ : ℝ) : Measurable (kern Q δ) :=
  Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

/-- `sinc (π x)` is nonnegative for `0 ≤ x ≤ 1 / 2`. -/
private lemma sinc_pi_mul_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    0 ≤ Real.sinc (Real.pi * x) := by
  refine (Real.sinc_pos ?_).le
  rw [abs_of_nonneg (by positivity)]
  nlinarith [Real.pi_pos]

/-- The integral of the `s`-th power of the majorant. -/
private lemma integral_kern_rpow {Q δ s : ℝ} (hQ : 0 < Q) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / (2 * Q))
    (hs : 1 < s) :
    IntegrableOn (fun x ↦ kern Q δ x ^ s) (Ioi 0) ∧
      ∫ x in Ioi 0, kern Q δ x ^ s =
        Q ^ (s - 1) * (∫ x in (0 : ℝ)..(Q * δ), Real.sinc (Real.pi * x) ^ s) +
          δ ^ (1 - s) / (Real.pi ^ s * (s - 1)) := by
  have hpi := Real.pi_pos
  have hs0 : 0 ≤ s := by linarith
  have e1 : EqOn (fun x ↦ kern Q δ x ^ s)
      (fun x ↦ Q ^ s * Real.sinc (Real.pi * (Q * x)) ^ s) (Ioc 0 δ) := fun x hx ↦ by
    have hx0 : 0 < x := hx.1
    have hQx := mul_le_half hQ hδ hx.2
    have h : kern Q δ x = Q * Real.sinc (Real.pi * (Q * x)) := by
      rw [kern, ite_eq_left hx.2, Real.sinc_of_ne_zero (by positivity), mul_assoc]
      field_simp
    simp only [h, Real.mul_rpow hQ.le (sinc_pi_mul_nonneg (by positivity) hQx)]
  have e2 : EqOn (fun x ↦ kern Q δ x ^ s) (fun x ↦ (Real.pi ^ s)⁻¹ * x ^ (-s)) (Ioi δ) :=
    fun x hx ↦ by
      have hx0 : 0 < x := hδ0.trans hx
      simp only [kern, ite_eq_right (not_le.2 (mem_Ioi.1 hx))]
      rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow hpi.le hx0.le, mul_inv,
        Real.rpow_neg hx0.le]
  have hc : Continuous fun x : ℝ ↦ Q ^ s * Real.sinc (Real.pi * (Q * x)) ^ s :=
    continuous_const.mul ((Real.continuous_sinc.comp (by fun_prop)).rpow_const
      fun _ ↦ Or.inr hs0)
  have i1 : IntegrableOn (fun x ↦ kern Q δ x ^ s) (Ioc 0 δ) :=
    (hc.integrableOn_Ioc).congr_fun e1.symm measurableSet_Ioc
  have i2 : IntegrableOn (fun x ↦ kern Q δ x ^ s) (Ioi δ) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by linarith) hδ0).const_mul _) e2.symm
      measurableSet_Ioi
  have hU : Ioc 0 δ ∪ Ioi δ = Ioi 0 := Ioc_union_Ioi_eq_Ioi hδ0.le
  refine ⟨hU ▸ i1.union i2, ?_⟩
  rw [← hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2,
    setIntegral_congr_fun measurableSet_Ioc e1, setIntegral_congr_fun measurableSet_Ioi e2,
    integral_const_mul, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hδ0,
    ← intervalIntegral.integral_of_le hδ0.le,
    intervalIntegral.integral_comp_mul_left (fun x ↦ Real.sinc (Real.pi * x) ^ s) hQ.ne',
    mul_zero, smul_eq_mul, Real.rpow_sub_one hQ.ne']
  congr 1
  · field_simp
  · rw [show -s + 1 = 1 - s by ring, show 1 - s = -(s - 1) by ring]
    have : s - 1 ≠ 0 := by linarith
    field_simp

/-- Theorem 2.4 with exponent `p / q`, the pointwise bound of the kernel and Hölder's
inequality. -/
private lemma one_le_normPow_mul {q' δ : ℝ} (hq : q.HolderConjugate q') (hp : 0 < p)
    (hf : f ∈ PW p) (h0 : f 0 = 1) (hz : ∀ z, f z = 0 → z.im = 0) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / (2 * (p / q)))
    (hn : ∀ x : ℝ, |x| ≤ δ → (zerosBetween f x : ℝ) ≤ 1 / (p / q) + 2 * |x|) :
    1 ≤ normPow p f * (2 * ∫ x in Ioi 0, kern (p / q) δ x ^ q') ^ (q - 1) := by
  have hq0 : 0 < q := hq.pos
  have hq'0 : 0 < q' := hq.symm.pos
  set Q := p / q
  have hQ : 0 < Q := div_pos hp hq0
  have hQq : Q * q = p := div_mul_cancel₀ p hq0.ne'
  have hf0 : f 0 ≠ 0 := by simp [h0]
  have hfc : Continuous fun x : ℝ ↦ f x := hf.1.continuous.comp Complex.continuous_ofReal
  set u : ℝ → ℝ := fun x ↦ ‖f x‖ ^ Q with hu
  set v : ℝ → ℝ := fun x ↦ kern Q δ |x| with hv
  have hu0 : ∀ x, 0 ≤ u x := fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hv0 : ∀ x, 0 ≤ v x := fun x ↦ kern_nonneg hQ hδ (abs_nonneg _)
  have huc : Continuous u := hfc.norm.rpow_const fun _ ↦ Or.inr hQ.le
  have hvm : Measurable v := (measurable_kern Q δ).comp measurable_norm
  have hupow : ∀ x, u x ^ q = ‖f x‖ ^ p := fun x ↦ by
    rw [hu, ← Real.rpow_mul (norm_nonneg _), hQq]
  have hmemLp : ∀ (w : ℝ → ℝ) (s : ℝ), 0 < s → (∀ x, 0 ≤ w x) → AEStronglyMeasurable w →
      Integrable (fun x ↦ w x ^ s) → MemLp w (ENNReal.ofReal s) := fun w s hs hw0 hwm hi ↦ by
    rw [← integrable_norm_rpow_iff hwm (by simpa using hs) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs.le]
    simpa only [Real.norm_of_nonneg (hw0 _)] using hi
  obtain ⟨hki, -⟩ := integral_kern_rpow (s := q') hQ hδ0 hδ hq.symm.lt
  have hvi : Integrable fun x ↦ v x ^ q' := by
    have h : IntegrableOn (fun x ↦ v x ^ q') (Ioi 0) :=
      hki.congr_fun (fun x hx ↦ by simp only [hv, abs_of_pos (mem_Ioi.1 hx)]) measurableSet_Ioi
    have h' : IntegrableOn (fun x ↦ v x ^ q') (Iic 0) := by
      have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (f := fun x ↦ v x ^ q') (s := Ici 0)
      have h2 : IntegrableOn (fun x ↦ v x ^ q') (Ici 0) := by
        rwa [integrableOn_Ici_iff_integrableOn_Ioi]
      have h3 := this.2 h2
      simpa [Function.comp_def, hv] using h3
    have := h'.union h
    rwa [Iic_union_Ioi, integrableOn_univ] at this
  have hum : MemLp u (ENNReal.ofReal q) :=
    hmemLp u q hq0 hu0 huc.aestronglyMeasurable
      (by simpa only [hupow] using integrable_norm_rpow_of_mem_PW hp hf)
  have hvLp : MemLp v (ENNReal.ofReal q') :=
    hmemLp v q' hq'0 hv0 hvm.aestronglyMeasurable hvi
  have huv : Integrable fun x ↦ u x * v x := by
    have := hq.ennrealOfReal
    exact hum.integrable_mul hvLp
  have h24 := norm_rpow_eq_integral_zerosBetween hp hQ hf hf0 hz
  rw [h0, norm_one, Real.one_rpow] at h24
  have h1 : 1 ≤ ∫ x, u x * v x := by
    refine h24.le.trans (integral_mono_ae
      (integrable_norm_rpow_mul_sin_div hp hQ hf hf0 hz) huv ?_)
    filter_upwards [Measure.ae_ne volume 0] with x hx
    refine mul_le_mul_of_nonneg_left ?_ (hu0 x)
    exact sin_div_le_kern hQ hδ (abs_pos.2 hx) (Nat.cast_nonneg _) (hn x)
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hq (.of_forall hu0) (.of_forall hv0) hum hvLp
  have hA : ∫ x, u x ^ q = normPow p f := by
    simp only [hupow, normPow]
  have hB : ∫ x, v x ^ q' = 2 * ∫ x in Ioi 0, kern Q δ x ^ q' :=
    integral_comp_abs (f := fun x ↦ kern Q δ x ^ q')
  rw [hA, hB] at hH
  have hA0 : 0 ≤ normPow p f := hA ▸ integral_nonneg fun x ↦ Real.rpow_nonneg (hu0 x) _
  have hB0 : 0 ≤ 2 * ∫ x in Ioi 0, kern Q δ x ^ q' :=
    hB ▸ integral_nonneg fun x ↦ Real.rpow_nonneg (hv0 x) _
  have h2 := Real.rpow_le_rpow zero_le_one (h1.trans hH) hq0.le
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _),
    ← Real.rpow_mul hA0, ← Real.rpow_mul hB0, one_div_mul_cancel hq0.ne', Real.rpow_one,
    one_div_mul_eq_div, hq.div_conj_eq_sub_one] at h2
  exact h2

/-- **Lemma 7.3.** `C_p ≤ (25/18) p` for every `0 < p < ∞`. -/
theorem pointConst_le_mul (hp : 0 < p) : pointConst p ≤ 25 / 18 * p := by
  obtain ⟨φ, hφ⟩ := exists_isExtremal hp
  have h0 : φ 0 ≠ 0 := by simp [hφ.2.1]
  have hd : Differentiable ℂ φ := hφ.1.1
  have hpi := Real.pi_pos
  have he1 := Real.exp_one_lt_three
  have h72 : ∀ ψ : ℂ → ℂ, IsExtremal p ψ → ∀ r, 0 < r →
      (zeroCount ψ (Ioc 0 r) : ℝ) ≤ 2 * Real.exp 1 * r := fun ψ hψ r hr ↦
    zeroCount_le_of_norm_le hψ.1.1 hψ.1.2.1 (by simp [hψ.2.1])
      (fun x ↦ by simpa [hψ.2.1] using hψ.norm_ofReal_le_one hp x) hr
  have hn := zerosBetween_le_mul hd h0 (h72 φ hφ) (h72 _ hφ.comp_neg)
  have hQ : 0 < p / 2 := by positivity
  have hδ : 1 / (2 * p) ≤ 1 / (2 * (p / 2)) := by
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h := one_le_normPow_mul (q := 2) (q' := 2) (δ := 1 / (2 * p)) Real.HolderConjugate.two_two
    hp hφ.1 hφ.2.1 (fun z hz ↦ hφ.im_eq_zero_of_apply_eq_zero hp hz) (by positivity) hδ
    fun x hx ↦ by
      refine (hn x).trans ?_
      have h1 : (Real.exp 1 - 1) * |x| ≤ 1 / p := by
        refine (mul_le_mul (by linarith : Real.exp 1 - 1 ≤ 2) hx (abs_nonneg _)
          zero_le_two).trans_eq ?_
        field_simp
      rw [one_div_div, show 2 / p = 2 * (1 / p) by ring]
      linarith
  obtain ⟨-, hk⟩ := integral_kern_rpow (Q := p / 2) (δ := 1 / (2 * p)) (s := 2) hQ (by positivity)
    hδ one_lt_two
  have hsinc : ∫ x in (0 : ℝ)..(p / 2 * (1 / (2 * p))), Real.sinc (Real.pi * x) ^ (2 : ℝ) ≤
      1 / 4 := by
    have e : p / 2 * (1 / (2 * p)) = 1 / 4 := by
      field_simp
      ring
    rw [e]
    have h := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1 / 4)
      (f := fun x ↦ Real.sinc (Real.pi * x) ^ (2 : ℝ)) (g := fun _ ↦ 1) (by norm_num)
      (((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).rpow_const
        fun _ ↦ Or.inr zero_le_two).intervalIntegrable _ _)
      intervalIntegrable_const fun x _ ↦ by
        rw [Real.rpow_two]
        exact (sq_le_one_iff_abs_le_one _).2 (Real.abs_sinc_le_one _)
    simpa using h
  have hJ : 2 * ∫ x in Ioi 0, kern (p / 2) (1 / (2 * p)) x ^ (2 : ℝ) ≤ 25 / 18 * p := by
    have h2 : (1 / (2 * p)) ^ (1 - 2 : ℝ) / (Real.pi ^ (2 : ℝ) * (2 - 1)) ≤ 2 * p / 9 := by
      rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div, inv_inv, Real.rpow_two,
        show (2 - 1 : ℝ) = 1 by norm_num, mul_one]
      refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
      nlinarith [Real.pi_gt_three]
    have h3 := mul_le_mul_of_nonneg_left hsinc hQ.le
    rw [hk, show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [show (2 - 1 : ℝ) = 1 by norm_num] at h2
    linarith
  rw [show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hpos : 0 < normPow p φ := normPow_pos hp hφ.1 h0
  rw [hφ.pointConst_eq hp, inv_le_iff_one_le_mul₀' hpos]
  exact h.trans (mul_le_mul_of_nonneg_left hJ hpos.le)

/-- The number `c₀` of Theorem 1.3, as the supremum (7.18). -/
noncomputable def smallPConst : ℝ := ⨆ k : ℕ, 2 * ((k : ℝ) + 1) * pointConst (1 / ((k : ℝ) + 1))

/-- Lemma 7.3 bounds the terms of the supremum (7.18). -/
private lemma two_mul_pointConst_le (k : ℕ) :
    2 * ((k : ℝ) + 1) * pointConst (1 / ((k : ℝ) + 1)) ≤ 25 / 9 := by
  have h := pointConst_le_mul (p := 1 / ((k : ℝ) + 1)) (by positivity)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  field_simp
  ring

/-- Each term of the supremum (7.18) is at most `c₀`. -/
private lemma le_smallPConst (k : ℕ) :
    2 * ((k : ℝ) + 1) * pointConst (1 / ((k : ℝ) + 1)) ≤ smallPConst :=
  le_ciSup (f := fun k : ℕ ↦ 2 * ((k : ℝ) + 1) * pointConst (1 / ((k : ℝ) + 1)))
    ⟨25 / 9, forall_mem_range.2 two_mul_pointConst_le⟩ k

/-- The number `c₀` is positive. -/
theorem smallPConst_pos : 0 < smallPConst := by
  refine lt_of_lt_of_le ?_ (le_smallPConst 0)
  have h := pointConst_pos (p := 1 / (((0 : ℕ) : ℝ) + 1)) (by positivity)
  positivity

/-- **Theorem 1.3 (a).** `(2/p) C_p → c₀` as `p → 0+`. -/
theorem tendsto_two_div_mul_pointConst :
    Tendsto (fun p : ℝ ↦ 2 / p * pointConst p) (𝓝[>] 0) (𝓝 smallPConst) := by
  have hc0 := smallPConst_pos
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨K, hK⟩ := exists_lt_of_lt_ciSup (max_lt ha hc0)
    set q : ℝ := 1 / ((K : ℝ) + 1) with hqdef
    have hq : 0 < q := by positivity
    set v : ℝ := 2 * ((K : ℝ) + 1) * pointConst q with hv
    have hav : a < v := (le_max_left _ _).trans_lt hK
    have hlim : Tendsto (fun p : ℝ ↦ v * q / (q + p)) (𝓝[>] 0) (𝓝 v) := by
      have h : ContinuousAt (fun p : ℝ ↦ v * q / (q + p)) 0 :=
        continuousAt_const.div (continuousAt_const.add continuousAt_id) (by simpa using hq.ne')
      have h' := h.tendsto
      rw [add_zero, mul_div_cancel_right₀ v hq.ne'] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (lt_mem_nhds hav), Ioo_mem_nhdsGT hq] with p hp hpq
    refine hp.trans_le ?_
    have hp0 : 0 < p := hpq.1
    set k := ⌈q / p⌉₊ with hk
    have hk0 : 0 < k := Nat.ceil_pos.2 (div_pos hq hp0)
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
    have hqk : q / k ≤ p := by
      rw [div_le_iff₀ hk', ← div_le_iff₀' hp0]
      exact Nat.le_ceil _
    have hpk : p * k ≤ q + p := by
      have h := (Nat.ceil_lt_add_one (div_pos hq hp0).le).le
      rw [← hk] at h
      refine (mul_le_mul_of_nonneg_left h hp0.le).trans_eq ?_
      field_simp
    have h1 := pointConst_nat_mul_le (div_pos hq hk') hk0
    rw [mul_div_cancel₀ q hk'.ne', div_le_div_iff₀ hq (div_pos hq hk')] at h1
    have h2 : pointConst q ≤ k * pointConst p := by
      have h3 : pointConst q ≤ k * pointConst (q / k) := by
        refine le_of_mul_le_mul_right (h1.trans_eq ?_) (div_pos hq hk')
        field_simp
      exact h3.trans (mul_le_mul_of_nonneg_left (pointConst_mono (div_pos hq hk') hqk) hk'.le)
    have e : v * q = 2 * pointConst q := by
      rw [hv, hqdef]
      field_simp
    have hC := (pointConst_pos hp0).le
    rw [e, div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hp0]
    nlinarith [mul_le_mul_of_nonneg_right hpk hC, mul_le_mul_of_nonneg_left h2 hp0.le]
  · have hlim : Tendsto (fun p : ℝ ↦ smallPConst / (1 - p)) (𝓝[>] 0) (𝓝 smallPConst) := by
      have h : ContinuousAt (fun p : ℝ ↦ smallPConst / (1 - p)) 0 :=
        continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simp)
      have h' := h.tendsto
      rw [sub_zero, div_one] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (gt_mem_nhds hb), Ioo_mem_nhdsGT zero_lt_one] with p hp hp1
    refine lt_of_le_of_lt ?_ hp
    have hp0 : 0 < p := hp1.1
    set k := ⌊1 / p⌋₊ with hk
    have hk1 : 1 ≤ k := Nat.le_floor (by simpa using (one_le_one_div hp0 hp1.2.le))
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk1
    have hpk : p ≤ 1 / k := by
      rw [le_one_div hp0 hk']
      exact Nat.floor_le (by positivity)
    have hkp : 1 - p ≤ p * k := by
      have h := Nat.lt_floor_add_one (1 / p)
      rw [← hk, div_lt_iff₀ hp0] at h
      linarith
    have h1 : 2 * (k : ℝ) * pointConst (1 / k) ≤ smallPConst := by
      have h := le_smallPConst (k - 1)
      have e : (((k - 1 : ℕ)) : ℝ) + 1 = k := by
        rw [Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel]
      rwa [e] at h
    have h2 := pointConst_mono hp0 hpk
    have hC := (pointConst_pos hp0).le
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hp0 (by linarith [hp1.2])]
    have h3 : 2 * k * pointConst p ≤ smallPConst :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
    nlinarith [mul_le_mul_of_nonneg_left hkp (mul_nonneg zero_le_two hC),
      mul_le_mul_of_nonneg_left h3 hp0.le]

/-- The constant `C_{p,e}` for the even functions. -/
noncomputable def evenPointConst (p : ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ f ∈ PW p, (∀ z, f (-z) = f z) → ‖f 0‖ ^ p ≤ C * normPow p f}

/-- The even function `x ↦ φ (x / 2) φ (-x / 2)`, where `φ` is extremal for `2 p`. -/
private lemma exists_even (hp : 0 < p) :
    ∃ f ∈ PW p, f 0 = 1 ∧ (∀ z, f (-z) = f z) ∧ (∀ x : ℝ, ‖f x‖ ≤ 1) ∧
      (∀ z, f z = 0 → z.im = 0) ∧ normPow p f ≤ 2 * (pointConst (2 * p))⁻¹ := by
  have h2p : 0 < 2 * p := by positivity
  obtain ⟨φ, hφ⟩ := exists_isExtremal h2p
  set g : ℂ → ℂ := fun z ↦ φ (((1 / 2 : ℝ) : ℂ) * z) with hg
  have hgm := AnalysisToolkit.comp_ofReal_mul_mem_paleyWienerLp hφ.1 (a := 1 / 2) (by norm_num)
  have hgd : Differentiable ℂ g := hgm.1
  have hgt : AnalysisToolkit.IsExpTypeLE (|1 / 2| * Real.pi) g := hgm.2.1
  have hgt' : AnalysisToolkit.IsExpTypeLE (|1 / 2| * Real.pi) fun z ↦ g (-z) := by
    have h := hgt.comp_const_mul (-1)
    simpa only [norm_neg, norm_one, one_mul, neg_one_mul] using h
  set f : ℂ → ℂ := fun z ↦ g z * g (-z) with hf
  have hfd : Differentiable ℂ f := hgd.mul (hgd.comp differentiable_neg)
  have hfc : Continuous fun x : ℝ ↦ f x := hfd.continuous.comp Complex.continuous_ofReal
  have hb : ∀ x : ℝ, ‖g x‖ ≤ 1 := fun x ↦ by
    have h := hφ.norm_ofReal_le_one h2p (1 / 2 * x)
    rwa [Complex.ofReal_mul] at h
  have hb' : ∀ x : ℝ, ‖g (-x)‖ ≤ 1 := fun x ↦ by
    rw [← Complex.ofReal_neg]
    exact hb _
  have hgi : Integrable fun x : ℝ ↦ ‖g x‖ ^ (2 * p) := by
    have h := (integrable_norm_rpow_of_mem_PW h2p hφ.1).comp_mul_left' (R := 1 / 2) (by norm_num)
    simpa only [hg, Complex.ofReal_mul] using h
  have hgi' : Integrable fun x : ℝ ↦ ‖g (-x)‖ ^ (2 * p) := by
    simpa only [Complex.ofReal_neg] using hgi.comp_neg
  have hgint : ∫ x : ℝ, ‖g x‖ ^ (2 * p) = 2 * normPow (2 * p) φ := by
    have h := Measure.integral_comp_mul_left (fun x : ℝ ↦ ‖φ x‖ ^ (2 * p)) (1 / 2)
    rw [show |((1 / 2 : ℝ))⁻¹| = 2 by norm_num, smul_eq_mul] at h
    simpa only [hg, Complex.ofReal_mul, normPow] using h
  have hgint' : ∫ x : ℝ, ‖g (-x)‖ ^ (2 * p) = 2 * normPow (2 * p) φ := by
    have h := integral_neg_eq_self (fun x : ℝ ↦ ‖g x‖ ^ (2 * p)) volume
    simp only [Complex.ofReal_neg] at h
    rw [h, hgint]
  have hpt : ∀ x : ℝ, ‖f x‖ ^ p ≤ (‖g x‖ ^ (2 * p) + ‖g (-x)‖ ^ (2 * p)) / 2 := fun x ↦ by
    rw [hf, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm 2 p,
      Real.rpow_mul (norm_nonneg _), Real.rpow_mul (norm_nonneg _), Real.rpow_two, Real.rpow_two]
    nlinarith [sq_nonneg (‖g x‖ ^ p - ‖g (-x)‖ ^ p)]
  have hsum : Integrable fun x : ℝ ↦ (‖g x‖ ^ (2 * p) + ‖g (-x)‖ ^ (2 * p)) / 2 :=
    (hgi.add hgi').div_const 2
  have hfi : Integrable fun x : ℝ ↦ ‖f x‖ ^ p := by
    refine hsum.mono' (hfc.norm.rpow_const fun _ ↦ Or.inr hp.le).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hpt x
  have hg0 : g 0 = 1 := by simp [hg, hφ.2.1]
  refine ⟨f, ⟨hfd, ?_, ?_⟩, by simp [hf, hg0], fun z ↦ by simp [hf, mul_comm], fun x ↦ ?_,
    fun z hz ↦ ?_, ?_⟩
  · have h := hgt.mul hgt'
    have e : |(1 / 2 : ℝ)| * Real.pi + |(1 / 2 : ℝ)| * Real.pi = Real.pi := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    rwa [e] at h
  · have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
    rw [← integrable_norm_rpow_iff hfc.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
    exact hfi
  · rw [hf, norm_mul]
    exact (mul_le_mul (hb x) (hb' x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · have key : ∀ w : ℂ, g w = 0 → w.im = 0 := fun w hw ↦ by
      have h := hφ.im_eq_zero_of_apply_eq_zero h2p hw
      rw [Complex.im_ofReal_mul] at h
      linarith
    rcases mul_eq_zero.1 hz with h | h
    · exact key z h
    · simpa using key (-z) h
  · refine (integral_mono hfi hsum hpt).trans_eq ?_
    rw [integral_div, integral_add hgi hgi', hgint, hgint', hφ.pointConst_eq h2p, inv_inv]
    ring

/-- `2 p → 0+` as `p → 0+`. -/
private lemma tendsto_two_mul_nhdsGT : Tendsto (fun p : ℝ ↦ 2 * p) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun p hp ↦
    mul_pos two_pos hp⟩
  have h : Tendsto (fun p : ℝ ↦ 2 * p) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
  rw [mul_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **Corollary 7.4.** `(2/p) C_{p,e} → c₀` as `p → 0+`. -/
theorem tendsto_two_div_mul_evenPointConst :
    Tendsto (fun p : ℝ ↦ 2 / p * evenPointConst p) (𝓝[>] 0) (𝓝 smallPConst) := by
  have h2 := tendsto_two_div_mul_pointConst.comp tendsto_two_mul_nhdsGT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_two_div_mul_pointConst ?_ ?_
  all_goals
    filter_upwards [self_mem_nhdsWithin] with p hp
    replace hp : 0 < p := hp
    have hmem : pointConst p ∈
        {C : ℝ | 0 ≤ C ∧ ∀ f ∈ PW p, (∀ z, f (-z) = f z) → ‖f 0‖ ^ p ≤ C * normPow p f} :=
      ⟨(pointConst_pos hp).le, fun f hf _ ↦ norm_rpow_le_pointConst_mul hp hf⟩
  · have h : pointConst (2 * p) / 2 ≤ evenPointConst p := by
      refine le_csInf ⟨_, hmem⟩ fun C hC ↦ ?_
      obtain ⟨f, hf, h0, he, -, -, hN⟩ := exists_even hp
      have h1 := hC.2 f hf he
      rw [h0, norm_one, Real.one_rpow] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hN hC.1)
      have h3 := pointConst_pos (p := 2 * p) (by positivity)
      rw [← mul_assoc, ← div_eq_mul_inv, one_le_div h3] at h2
      linarith
    have e : 2 / (2 * p) * pointConst (2 * p) = 2 / p * (pointConst (2 * p) / 2) := by
      field_simp
    rw [Function.comp_apply, e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · exact mul_le_mul_of_nonneg_left (csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem) (by positivity)

/-- **Theorem 7.5.** -/
theorem smallPConst_le {q' : ℝ} (hq : q.HolderConjugate q') :
    smallPConst ≤ 2 ^ q / q *
      ((∫ x in (0 : ℝ)..(1 / 2), Real.sinc (Real.pi * x) ^ q') +
        2 ^ (q' - 1) / (Real.pi ^ q' * (q' - 1))) ^ (q - 1) := by
  have h2 := tendsto_two_div_mul_pointConst.comp tendsto_two_mul_nhdsGT
  refine le_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  replace hp : 0 < p := hp
  have hq0 : 0 < q := hq.pos
  have hq'1 : 0 < q' - 1 := sub_pos.2 hq.symm.lt
  obtain ⟨f, hf, h0, he, hb, hz, hN⟩ := exists_even hp
  have hf0 : f 0 ≠ 0 := by simp [h0]
  have h72 : ∀ r, 0 < r → (zeroCount f (Ioc 0 r) : ℝ) ≤ Real.exp 1 * r := fun r hr ↦
    zeroCount_le_of_even hf.1 hf.2.1 hf0 (fun x ↦ by simpa [h0] using hb x) he hr
  have h72' : ∀ r, 0 < r → (zeroCount (fun z ↦ f (-z)) (Ioc 0 r) : ℝ) ≤ Real.exp 1 * r := by
    rwa [show (fun z ↦ f (-z)) = f from funext he]
  have hn := zerosBetween_le_mul hf.1 hf0 h72 h72'
  set Q := p / q with hQdef
  have hQ : 0 < Q := div_pos hp hq0
  have h := one_le_normPow_mul (δ := 1 / (2 * Q)) hq hp hf h0 hz (by positivity) le_rfl
    fun x hx ↦ by
      refine (hn x).trans ?_
      have h1 : (Real.exp 1 - 2) * |x| ≤ 1 / Q := by
        have h2 : Real.exp 1 - 2 ≤ 2 := by linarith [Real.exp_one_lt_three]
        refine (mul_le_mul h2 hx (abs_nonneg _) zero_le_two).trans_eq ?_
        field_simp
      rw [← hQdef]
      linarith
  obtain ⟨-, hk⟩ := integral_kern_rpow (Q := Q) (δ := 1 / (2 * Q)) (s := q') hQ (by positivity)
    le_rfl hq.symm.lt
  set I := ∫ x in (0 : ℝ)..(1 / 2), Real.sinc (Real.pi * x) ^ q' with hI
  set X := I + 2 ^ (q' - 1) / (Real.pi ^ q' * (q' - 1)) with hX
  have hI0 : 0 ≤ I := by
    exact intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
      Real.rpow_nonneg (sinc_pi_mul_nonneg hx.1 hx.2) _
  have hX0 : 0 ≤ X := by positivity
  have hk' : ∫ x in Ioi 0, kern Q (1 / (2 * Q)) x ^ q' = Q ^ (q' - 1) * X := by
    have e : Q * (1 / (2 * Q)) = 1 / 2 := by field_simp
    have e' : (1 / (2 * Q)) ^ (1 - q') = Q ^ (q' - 1) * 2 ^ (q' - 1) := by
      rw [show 1 - q' = -(q' - 1) by ring, one_div, Real.rpow_neg (by positivity),
        Real.inv_rpow (by positivity), inv_inv, Real.mul_rpow zero_le_two hQ.le, mul_comm]
    rw [hk, e, e', ← hI, hX]
    ring
  have hpow : (2 * (Q ^ (q' - 1) * X)) ^ (q - 1) = 2 ^ (q - 1) * Q * X ^ (q - 1) := by
    have hqq : (q' - 1) * (q - 1) = 1 := by
      linear_combination hq.mul_eq_add
    rw [Real.mul_rpow zero_le_two (mul_nonneg (by positivity) hX0),
      Real.mul_rpow (by positivity) hX0, ← Real.rpow_mul hQ.le, hqq, Real.rpow_one, mul_assoc]
  rw [hk', hpow] at h
  have hC := pointConst_pos (p := 2 * p) (by positivity)
  have hY : 0 ≤ 2 ^ (q - 1) * Q * X ^ (q - 1) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hX0 _)
  have h3 := h.trans (mul_le_mul_of_nonneg_right hN hY)
  rw [mul_right_comm, ← div_eq_mul_inv, one_le_div hC] at h3
  have e : 2 ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
    rw [Real.rpow_sub_one two_ne_zero]
    ring
  have e2 : 2 ^ q / q * X ^ (q - 1) = (2 * (2 ^ (q - 1) * Q * X ^ (q - 1))) / p := by
    rw [e, hQdef]
    field_simp
  rw [Function.comp_apply, e2, show 2 / (2 * p) * pointConst (2 * p) = pointConst (2 * p) / p by
    field_simp]
  exact div_le_div_of_nonneg_right h3 hp.le

/-- Lemma 7.1 (a) for `α = 1/2 + γ/p`, raised to the power `p`. -/
private lemma norm_gammaFun_rpow_le_of_lt_one {γ u : ℝ} (hp : 0 < p) (hγ0 : 0 < γ)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    ‖gammaFun (1 / 2 + γ / p) ((1 / 2 + γ / p) * u : ℝ)‖ ^ p ≤
      ((1 - u) ^ (γ * (1 - u)) * (1 + u) ^ (γ * (1 + u)))⁻¹ := by
  set α : ℝ := 1 / 2 + γ / p with hα
  have hα0 : 0 < α := by positivity
  have h1 : 0 < 1 - u := sub_pos.2 hu.2
  have h2 : 0 < 1 + u := by linarith [hu.1]
  have h := norm_gammaFun_le_left (x := α * u) hα0 (mul_nonneg hα0.le hu.1.le)
    (mul_le_of_le_one_right hα0.le hu.2.le)
  rw [mul_div_cancel_left₀ u hα0.ne'] at h
  refine (Real.rpow_le_rpow (norm_nonneg _) h hp.le).trans ?_
  rw [Real.mul_rpow (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _),
    ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le]
  have x1 : -(α - 1 / 2 - α * u) * p = -(γ * (1 - u)) + p * u / 2 := by
    rw [hα]
    field_simp
    ring
  have x2 : -(α - 1 / 2 + α * u) * p = -(γ * (1 + u)) + -(p * u / 2) := by
    rw [hα]
    field_simp
    ring
  have hpu : 0 ≤ p * u / 2 := by
    have := hu.1
    positivity
  rw [x1, x2, mul_inv, ← Real.rpow_neg h1.le, ← Real.rpow_neg h2.le]
  refine mul_le_mul ?_ ?_ (Real.rpow_nonneg h2.le _) (Real.rpow_nonneg h1.le _)
  · rw [Real.rpow_add h1]
    exact mul_le_of_le_one_right (Real.rpow_nonneg h1.le _)
      (Real.rpow_le_one h1.le (by linarith [hu.1]) hpu)
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith [hu.1]) (by linarith)

/-- Lemma 7.1 (b) for `α = 1/2 + γ/p`, raised to the power `p`. -/
private lemma norm_gammaFun_rpow_le_of_one_lt {γ u : ℝ} (hp : 0 < p) (hγ0 : 0 < γ) (hu : 1 < u) :
    ‖gammaFun (1 / 2 + γ / p) ((1 / 2 + γ / p) * u : ℝ)‖ ^ p ≤
      (u - (1 - 1 / (1 / 2 + γ / p))) ^ (γ * (u - 1)) * (1 + u) ^ (-(γ * (1 + u))) := by
  set α : ℝ := 1 / 2 + γ / p with hα
  have hα0 : 0 < α := by positivity
  have hα2 : 1 / 2 ≤ α := le_add_of_nonneg_right (by positivity)
  have h2 : 0 < 1 + u := by linarith
  have h1 : 0 < u - (1 - 1 / α) := by
    have : 0 < 1 / α := by positivity
    linarith
  set a₁ := 1 / 2 - α + α * u with ha₁
  set a₂ := α - 1 / 2 + α * u with ha₂
  have h : ‖gammaFun α (α * u : ℝ)‖ ≤ (u - (1 - 1 / α)) ^ a₁ * (1 + u) ^ (-a₂) := by
    refine (norm_gammaFun_le_of_le hα2 (le_mul_of_one_le_right hα0.le hu.le)).trans ?_
    have e1 : 1 - α + α * u = α * (u - (1 - 1 / α)) := by
      field_simp
      ring
    have e2 : α + α * u = α * (1 + u) := by ring
    have e3 : α ^ (2 * α - 1) * α ^ a₁ = α ^ a₂ := by
      rw [← Real.rpow_add hα0, ha₁, ha₂]
      congr 1
      ring
    refine (mul_le_of_le_one_right ?_ (Real.abs_sin_le_one _)).trans_eq ?_
    · refine mul_nonneg (Real.rpow_nonneg hα0.le _) (div_nonneg ?_ ?_)
      · rw [e1]
        exact Real.rpow_nonneg (mul_nonneg hα0.le h1.le) _
      · rw [e2]
        exact Real.rpow_nonneg (mul_nonneg hα0.le h2.le) _
    rw [← ha₁, ← ha₂, e1, e2, Real.mul_rpow hα0.le h1.le, Real.mul_rpow hα0.le h2.le,
      Real.rpow_neg h2.le, ← mul_div_assoc, ← mul_assoc, e3,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos hα0 _).ne', div_eq_mul_inv]
  refine (Real.rpow_le_rpow (norm_nonneg _) h hp.le).trans ?_
  rw [Real.mul_rpow (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _),
    ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le]
  have x1 : a₁ * p = γ * (u - 1) + p * u / 2 := by
    rw [ha₁, hα]
    field_simp
    ring
  have x2 : -a₂ * p = -(γ * (1 + u)) + -(p * u / 2) := by
    rw [ha₂, hα]
    field_simp
    ring
  have hpu : 0 ≤ p * u / 2 := by positivity
  have h4 : u - (1 - 1 / α) ≤ 1 + u := by
    have : 1 / α ≤ 2 := by
      rw [div_le_iff₀ hα0]
      linarith
    linarith
  have h5 : (u - (1 - 1 / α)) ^ (p * u / 2) * (1 + u) ^ (-(p * u / 2)) ≤ 1 := by
    rw [Real.rpow_neg h2.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h2 _)]
    exact Real.rpow_le_rpow h1.le h4 hpu
  rw [x1, x2, Real.rpow_add h1, Real.rpow_add h2, mul_mul_mul_comm]
  exact mul_le_of_le_one_right
    (mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _)) h5

/-- The integrand of Theorem 7.6 on `(0, 1)`. -/
private noncomputable def nearIntegrand (γ x : ℝ) : ℝ :=
  ((1 - x) ^ (γ * (1 - x)) * (1 + x) ^ (γ * (1 + x)))⁻¹

/-- The integrand of Theorem 7.6 on `(1, ∞)`, with the singularity moved to the point `c`. -/
private noncomputable def farIntegrand (γ c x : ℝ) : ℝ :=
  (x - c) ^ (γ * (x - 1)) * (1 + x) ^ (-(γ * (1 + x)))

/-- The integrand of Theorem 7.6 on `(1, ∞)` is `farIntegrand γ 1`. -/
private lemma inv_eq_farIntegrand {γ x : ℝ} (hx : 1 < x) :
    ((x - 1) ^ (γ * (1 - x)) * (1 + x) ^ (γ * (1 + x)))⁻¹ = farIntegrand γ 1 x := by
  have h1 : 0 < x - 1 := sub_pos.2 hx
  have h2 : (0 : ℝ) < 1 + x := by linarith
  rw [farIntegrand, mul_inv, ← Real.rpow_neg h1.le, ← Real.rpow_neg h2.le,
    show -(γ * (1 - x)) = γ * (x - 1) by ring]

/-- The majorant `(x + 1) ^ (-2 γ)` of the integrand on `(1, ∞)`. -/
private lemma farIntegrand_mem_Icc {γ c x : ℝ} (hγ0 : 0 ≤ γ) (hc : -1 ≤ c) (hc1 : c ≤ 1)
    (hx : 1 < x) : farIntegrand γ c x ∈ Icc 0 ((x + 1) ^ (-(2 * γ))) := by
  have h3 : 0 < x - c := by linarith
  have h4 : x - c ≤ 1 + x := by linarith
  have h5 : 0 < 1 + x := by linarith
  refine ⟨mul_nonneg (Real.rpow_nonneg h3.le _) (Real.rpow_nonneg h5.le _), ?_⟩
  have h6 : 0 ≤ γ * (x - 1) := mul_nonneg hγ0 (by linarith)
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h3.le h4 h6)
    (Real.rpow_nonneg h5.le _)).trans_eq ?_
  rw [← Real.rpow_add h5, add_comm x 1]
  congr 1
  ring

/-- The majorant is integrable for `γ > 1/2`. -/
private lemma integrableOn_farMajorant {γ : ℝ} (hγ : 1 / 2 < γ) :
    IntegrableOn (fun x : ℝ ↦ (x + 1) ^ (-(2 * γ))) (Ioi 1) :=
  integrableOn_add_rpow_Ioi_of_lt (by linarith) (by norm_num)

/-- The integrand on `(1, ∞)` is measurable. -/
private lemma measurable_farIntegrand (γ c : ℝ) : Measurable (farIntegrand γ c) := by
  unfold farIntegrand
  fun_prop

/-- The integrand on `(1, ∞)` is integrable for `γ > 1/2`. -/
private lemma integrableOn_farIntegrand {γ c : ℝ} (hγ : 1 / 2 < γ) (hc : -1 ≤ c) (hc1 : c ≤ 1) :
    IntegrableOn (farIntegrand γ c) (Ioi 1) := by
  refine (integrableOn_farMajorant hγ).mono' (measurable_farIntegrand γ c).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
  have h := farIntegrand_mem_Icc (γ := γ) (by linarith) hc hc1 hx
  rw [Real.norm_of_nonneg h.1]
  exact h.2

/-- The integrand on `(0, 1)` is integrable: it extends continuously to `[0, 1]`. -/
private lemma integrableOn_nearIntegrand (γ : ℝ) : IntegrableOn (nearIntegrand γ) (Ioo 0 1) := by
  have hcont : Continuous fun x : ℝ ↦ Real.exp (-(γ * ((1 - x) * Real.log (1 - x) +
      (1 + x) * Real.log (1 + x)))) := by
    have h := Real.continuous_mul_log
    exact Real.continuous_exp.comp (continuous_const.mul
      ((h.comp (continuous_const.sub continuous_id)).add
        (h.comp (continuous_const.add continuous_id)))).neg
  refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun x hx ↦ ?_)
    measurableSet_Ioo
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  have h2 : 0 < 1 + x := by linarith [hx.1]
  simp only [nearIntegrand]
  rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, ← Real.exp_add, ← Real.exp_neg]
  congr 1
  ring

/-- The point `1 - p / (p / 2 + γ)`, to which the singularity of Theorem 7.6 is moved, lies in
`[-1, 1]` for small `p`. -/
private lemma one_sub_div_mem_Icc {γ p : ℝ} (hγ0 : 0 < γ) (hp : 0 < p) :
    1 - p / (p / 2 + γ) ∈ Icc (-1 : ℝ) 1 := by
  have h0 : 0 ≤ p / (p / 2 + γ) := by positivity
  have h2 : p / (p / 2 + γ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  constructor <;> linarith

/-- The bound of Theorem 7.6 before the limit `p → 0`: `C_p ≥ 1 / ‖g_α‖_p^p` with
`α = 1/2 + γ / p`, and Lemma 7.1 (a), (b). -/
private lemma inv_two_div_mul_pointConst_le {γ p : ℝ} (hγ : 1 / 2 < γ) (hp : 0 < p) :
    (2 / p * pointConst p)⁻¹ ≤ (p / 2 + γ) * ((∫ x in Ioo (0 : ℝ) 1, nearIntegrand γ x) +
      ∫ x in Ioi 1, farIntegrand γ (1 - p / (p / 2 + γ)) x) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨hc, hc1⟩ := one_sub_div_mem_Icc hγ0 hp
  set α : ℝ := 1 / 2 + γ / p with hα
  have hα0 : 0 < α := by positivity
  have hpα : p * α = p / 2 + γ := by
    rw [hα]
    field_simp
  have hcp : 1 - p / (p / 2 + γ) = 1 - 1 / α := by
    rw [← hpα]
    field_simp
  have hgPW : gammaFun α ∈ PW p := by
    refine gammaFun_mem_PW hp ?_
    have : (2 * α - 1) * p = 2 * γ := by
      rw [hα]
      field_simp
      ring
    linarith
  set F : ℝ → ℝ := fun x ↦ ‖gammaFun α x‖ ^ p with hF
  have hFi : Integrable F := integrable_norm_rpow_of_mem_PW hp hgPW
  have hN : normPow p (gammaFun α) = 2 * (α * ∫ u in Ioi 0, F (α * u)) := by
    have e : (fun x ↦ F |x|) = F := by
      funext x
      rcases abs_choice x with h | h
      · rw [h]
      · simp only [hF, h, Complex.ofReal_neg, gammaFun_neg]
    have h := integral_comp_abs (f := F)
    rw [e] at h
    have h' := integral_comp_mul_left_Ioi F 0 hα0
    rw [mul_zero, smul_eq_mul] at h'
    rw [h', mul_inv_cancel_left₀ hα0.ne']
    exact h
  have hFα : Integrable fun u ↦ F (α * u) := hFi.comp_mul_left' hα0.ne'
  have hsplit : ∫ u in Ioi 0, F (α * u) =
      (∫ u in Ioo 0 1, F (α * u)) + ∫ u in Ioi 1, F (α * u) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hFα.integrableOn hFα.integrableOn, integral_Ioc_eq_integral_Ioo]
  have hA : ∫ u in Ioo 0 1, F (α * u) ≤ ∫ u in Ioo 0 1, nearIntegrand γ u :=
    setIntegral_mono_on hFα.integrableOn (integrableOn_nearIntegrand γ) measurableSet_Ioo
      fun u hu ↦ norm_gammaFun_rpow_le_of_lt_one hp hγ0 hu
  have hB : ∫ u in Ioi 1, F (α * u) ≤
      ∫ u in Ioi 1, farIntegrand γ (1 - p / (p / 2 + γ)) u := by
    refine setIntegral_mono_on hFα.integrableOn (integrableOn_farIntegrand hγ hc hc1)
      measurableSet_Ioi fun u hu ↦ ?_
    simp only [hF, farIntegrand, hcp]
    exact norm_gammaFun_rpow_le_of_one_lt hp hγ0 hu
  have h1 := norm_rpow_le_pointConst_mul hp hgPW
  rw [gammaFun_zero hα0, norm_one, Real.one_rpow] at h1
  have hC := pointConst_pos hp
  rw [mul_inv, inv_div]
  have h2 : p / 2 * (pointConst p)⁻¹ ≤ p / 2 * normPow p (gammaFun α) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rwa [inv_le_iff_one_le_mul₀' hC]
  refine h2.trans ?_
  rw [hN, hsplit, show p / 2 * (2 * (α * ((∫ u in Ioo 0 1, F (α * u)) +
    ∫ u in Ioi 1, F (α * u)))) = p * α * ((∫ u in Ioo 0 1, F (α * u)) +
    ∫ u in Ioi 1, F (α * u)) by ring, hpα]
  exact mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)

/-- Dominated convergence: the integral on `(1, ∞)` as the singularity tends to `1`. -/
private lemma tendsto_integral_farIntegrand {γ : ℝ} (hγ : 1 / 2 < γ) :
    Tendsto (fun p ↦ ∫ x in Ioi 1, farIntegrand γ (1 - p / (p / 2 + γ)) x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi 1, farIntegrand γ 1 x)) := by
  have hγ0 : 0 < γ := by linarith
  have hclim : Tendsto (fun p : ℝ ↦ 1 - p / (p / 2 + γ)) (𝓝[>] 0) (𝓝 1) := by
    have h : ContinuousAt (fun p : ℝ ↦ 1 - p / (p / 2 + γ)) 0 := by
      refine continuousAt_const.sub (continuousAt_id.div
        ((continuousAt_id.div_const 2).add continuousAt_const) ?_)
      simpa using hγ0.ne'
    have h' := h.tendsto
    rw [zero_div, sub_zero] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun p ↦ (measurable_farIntegrand _ _).aestronglyMeasurable) ?_
    (integrableOn_farMajorant hγ) ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    obtain ⟨hc, hc1⟩ := one_sub_div_mem_Icc hγ0 hp
    have h := farIntegrand_mem_Icc hγ0.le hc hc1 hx
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    have h1 : x - 1 ≠ 0 := (sub_pos.2 (mem_Ioi.1 hx)).ne'
    exact ((hclim.const_sub x).rpow_const (Or.inl h1)).mul_const _

/-- **Theorem 7.6.** -/
theorem inv_smallPConst_le {γ : ℝ} (hγ : 1 / 2 < γ) :
    smallPConst⁻¹ ≤ γ *
      ((∫ x in Ioo (0 : ℝ) 1, ((1 - x) ^ (γ * (1 - x)) * (1 + x) ^ (γ * (1 + x)))⁻¹) +
        ∫ x in Ioi (1 : ℝ), ((x - 1) ^ (γ * (1 - x)) * (1 + x) ^ (γ * (1 + x)))⁻¹) := by
  have e : ∫ x in Ioi (1 : ℝ), ((x - 1) ^ (γ * (1 - x)) * (1 + x) ^ (γ * (1 + x)))⁻¹ =
      ∫ x in Ioi (1 : ℝ), farIntegrand γ 1 x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ inv_eq_farIntegrand hx
  rw [e]
  have hfac : Tendsto (fun p : ℝ ↦ p / 2 + γ) (𝓝[>] 0) (𝓝 γ) := by
    have h : Tendsto (fun p : ℝ ↦ p / 2 + γ) (𝓝 0) (𝓝 (0 / 2 + γ)) :=
      (tendsto_id.div_const 2).add_const γ
    rw [zero_div, zero_add] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto (tendsto_two_div_mul_pointConst.inv₀ smallPConst_pos.ne')
    (hfac.mul ((tendsto_integral_farIntegrand hγ).const_add _))
    (eventually_mem_nhdsWithin.mono fun _ hp ↦ inv_two_div_mul_pointConst_le hγ hp)

/-- **Theorem 1.3 (b)**, with fewer digits. The paper gives the interval `[1.1393830, 1.1481785]`,
computed in floating point arithmetic. -/
theorem smallPConst_mem_Icc : smallPConst ∈ Icc (1.13 : ℝ) 1.149 := by
  constructor
  · have h := (inv_smallPConst_le (γ := 1) (by norm_num)).trans smallP_lower_numeric
    exact (inv_le_inv₀ smallPConst_pos (by norm_num)).1 h
  · have hq : (9 / 5 : ℝ).HolderConjugate (9 / 4) := by
      rw [Real.holderConjugate_iff]
      norm_num
    exact (smallPConst_le hq).trans smallP_upper_numeric

end PointEval
