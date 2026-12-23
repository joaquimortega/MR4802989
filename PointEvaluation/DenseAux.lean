/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Estimates used to prove that the zeros are uniformly dense

Facts of real and complex analysis that do not involve the extremal function: the partial products
of `sinh πy / πy`, the functions `sinc` of `PW`, integrals of functions with power decay off an
interval, and the Hölder estimate of the last step of Theorem 1.4 (c).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

/-! ### Products and the functions `sinc` -/

/-- The partial products of the product of `sinh πy / πy`. -/
lemma prod_one_add_div_sq_le {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    ∏ j ∈ Finset.range m, (1 + y ^ 2 / ((j : ℝ) + 1) ^ 2) ≤ Real.exp (Real.pi * y) := by
  rcases hy.eq_or_lt with rfl | hy0
  · simp
  set P : ℕ → ℝ := fun m ↦ ∏ j ∈ Finset.range m, (1 + y ^ 2 / ((j : ℝ) + 1) ^ 2) with hP
  have hmono : Monotone P := monotone_nat_of_le_succ fun k ↦ by
    simp only [hP, Finset.prod_range_succ]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (le_add_of_nonneg_right (by positivity))
  have hlim := (Complex.tendsto_euler_sin_prod (Complex.I * y)).norm
  have hterm : ∀ j : ℕ, 1 - (Complex.I * y) ^ 2 / ((j : ℂ) + 1) ^ 2
      = ((1 + y ^ 2 / ((j : ℝ) + 1) ^ 2 : ℝ) : ℂ) := fun j ↦ by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  have hpy : 0 < Real.pi * y := by positivity
  have e1 : ∀ k : ℕ, ‖(Real.pi : ℂ) * (Complex.I * y) *
      ∏ j ∈ Finset.range k, (1 - (Complex.I * y) ^ 2 / ((j : ℂ) + 1) ^ 2)‖
      = Real.pi * y * P k := fun k ↦ by
    simp only [hterm, ← Complex.ofReal_prod]
    have h0 : 0 ≤ P k := Finset.prod_nonneg fun _ _ ↦ by positivity
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg hy, Real.norm_of_nonneg h0]
  have e2 : ‖Complex.sin (Real.pi * (Complex.I * y))‖ = Real.sinh (Real.pi * y) := by
    rw [show (Real.pi : ℂ) * (Complex.I * y) = ((Real.pi * y : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.sin_mul_I, norm_mul, Complex.norm_I, mul_one,
      ← Complex.ofReal_sinh, Complex.norm_real,
      Real.norm_of_nonneg (Real.sinh_nonneg_iff.2 hpy.le)]
  simp only [e1, e2] at hlim
  have h1 : Real.pi * y * P m ≤ Real.sinh (Real.pi * y) := by
    refine ge_of_tendsto hlim (eventually_atTop.2 ⟨m, fun k hk ↦ ?_⟩)
    exact mul_le_mul_of_nonneg_left (hmono hk) hpy.le
  have h2 : Real.sinh (Real.pi * y) ≤ Real.pi * y * Real.exp (Real.pi * y) := by
    set z := Real.pi * y
    have h3 := Real.add_one_le_exp (-(2 * z))
    have h4 : Real.exp (-z) = Real.exp z * Real.exp (-(2 * z)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [Real.sinh_eq, h4]
    nlinarith [mul_le_mul_of_nonneg_left h3 (Real.exp_pos z).le]
  exact le_of_mul_le_mul_left (h1.trans h2) hpy

/-- A polynomial grows more slowly than any exponential. -/
lemma one_add_sq_div_pow_le {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → (1 + r ^ 2 / a ^ 2) ^ n ≤ C * Real.exp (ε * r) := by
  set d := ε / (2 * n) with hd
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hd0 : 0 < d := by positivity
  set M := max 1 (1 / (a * d))
  have hM : 0 < M := lt_max_of_lt_left one_pos
  refine ⟨M ^ (2 * n), fun r hr ↦ ?_⟩
  have h1 : 1 + r / a ≤ M * Real.exp (d * r) := by
    have h2 : r / a = 1 / (a * d) * (d * r) := by field_simp
    have h3 : 1 + r / a ≤ M * (1 + d * r) := by
      rw [mul_add, mul_one, h2]
      exact add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact h3.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (d * r)]) hM.le)
  have h4 : 1 + r ^ 2 / a ^ 2 ≤ (1 + r / a) ^ 2 := by
    have : 0 ≤ r / a := by positivity
    rw [← div_pow]
    nlinarith
  calc (1 + r ^ 2 / a ^ 2) ^ n ≤ ((1 + r / a) ^ 2) ^ n := pow_le_pow_left₀ (by positivity) h4 n
    _ = (1 + r / a) ^ (2 * n) := (pow_mul _ _ _).symm
    _ ≤ (M * Real.exp (d * r)) ^ (2 * n) := pow_le_pow_left₀ (by positivity) h1 _
    _ = M ^ (2 * n) * Real.exp (ε * r) := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        congr 2
        rw [hd]
        push_cast
        field_simp

/-- A function of `PW^2` of type `τ` that is `sinc τ(x - μ)` on the real line, and the integral of
its square. -/
lemma exists_sinc {τ : ℝ} (hτ : 0 < τ) (μ : ℝ) :
    ∃ g ∈ AnalysisToolkit.paleyWienerLp τ 2, (∀ x : ℝ, g x = (Real.sinc (τ * (x - μ)) : ℂ)) ∧
      ∫ x : ℝ, Real.sinc (τ * (x - μ)) ^ 2 = Real.pi / τ := by
  set K := TauCeti.paleyWienerKernel τ (μ : ℂ)
  have hK : K ∈ AnalysisToolkit.paleyWienerLp τ 2 := by
    refine (AnalysisToolkit.mem_paleyWienerLp_two_iff hτ.le).2
      ⟨_, TauCeti.memLp_paleyWienerKernel_density τ (μ : ℂ), ?_⟩
    funext z
    exact (TauCeti.paleyWienerKernel_def _ _ _).symm
  set c : ℂ := ((Real.pi / τ : ℝ) : ℂ)
  have hval : ∀ x : ℝ, c * K x = (Real.sinc (τ * (x - μ)) : ℂ) := by
    intro x
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
    rcases eq_or_ne x μ with rfl | hx
    · simp only [c, K, TauCeti.paleyWienerKernel_ofReal_self, sub_self, mul_zero, Real.sinc_zero]
      push_cast
      field_simp
    · have h : (x : ℂ) ≠ (starRingEnd ℂ) (μ : ℂ) := by
        rw [Complex.conj_ofReal]
        exact_mod_cast hx
      have h1 : (x : ℂ) - μ ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hx)
      simp only [c, K]
      rw [TauCeti.paleyWienerKernel_eq _ h, Complex.conj_ofReal,
        Real.sinc_of_ne_zero (mul_ne_zero hτ.ne' (sub_ne_zero.2 hx))]
      push_cast
      field_simp
  refine ⟨fun z ↦ c * K z, ?_, hval, ?_⟩
  · exact Submodule.smul_mem _ c hK
  · have h := TauCeti.integral_norm_paleyWienerKernel_ofReal_sq hτ.le μ
    have h1 : ∀ x : ℝ, Real.sinc (τ * (x - μ)) ^ 2 = (Real.pi / τ) ^ 2 * ‖K x‖ ^ 2 := by
      intro x
      have h2 := congrArg (‖·‖) (hval x)
      simp only [norm_mul, c, Complex.norm_real, Real.norm_eq_abs] at h2
      rw [← sq_abs (Real.sinc _), ← h2, mul_pow, sq_abs]
    simp only [h1]
    rw [integral_const_mul, h]
    field_simp

/-- The integral off `(u, v)` of a function with power decay around the midpoint. -/
lemma setIntegral_compl_Ioo_le {G : ℝ → ℝ} {u v B r : ℝ} (huv : u < v) (hr : 1 < r)
    (hG : Integrable G) (h : ∀ x ∉ Ioo u v, G x ≤ B * |x - (u + v) / 2| ^ (-r)) :
    ∫ x in (Ioo u v)ᶜ, G x ≤ 2 * B * (((v - u) / 2) ^ (1 - r) / (r - 1)) := by
  set μ := (u + v) / 2 with hμ
  set d := (v - u) / 2 with hd
  have hd0 : 0 < d := by linarith
  have hr' : -r < -1 := by linarith
  have key : ∀ H : ℝ → ℝ, Integrable H → (∀ x, d < x → H x ≤ B * x ^ (-r)) →
      ∫ x in Ioi d, H x ≤ B * (d ^ (1 - r) / (r - 1)) := by
    intro H hH hle
    have h1 := (integrableOn_Ioi_rpow_of_lt hr' hd0).const_mul B
    refine (setIntegral_mono_on hH.integrableOn h1 measurableSet_Ioi hle).trans_eq ?_
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hr' hd0, show -r + 1 = 1 - r by ring,
      neg_div, ← div_neg, neg_sub]
  have hR : ∫ x in Ioi v, G x ≤ B * (d ^ (1 - r) / (r - 1)) := by
    have h1 := (measurePreserving_add_right volume μ).setIntegral_preimage_emb
      (MeasurableEquiv.addRight μ).measurableEmbedding G (Ioi v)
    have h2 : (fun x ↦ x + μ) ⁻¹' Ioi v = Ioi d := by
      ext x
      simp only [mem_preimage, mem_Ioi]
      constructor <;> intro h <;> linarith
    rw [← h1, h2]
    refine key _ (hG.comp_add_right μ) fun x hx ↦ ?_
    have h3 := h (x + μ) fun h4 ↦ by linarith [h4.2]
    rwa [add_sub_cancel_right, abs_of_pos (hd0.trans hx)] at h3
  have hL : ∫ x in Iio u, G x ≤ B * (d ^ (1 - r) / (r - 1)) := by
    have h1 := (Measure.measurePreserving_sub_left volume μ).setIntegral_preimage_emb
      (MeasurableEquiv.subLeft μ).measurableEmbedding G (Iio u)
    have h2 : (fun x ↦ μ - x) ⁻¹' Iio u = Ioi d := by
      ext x
      simp only [mem_preimage, mem_Iio, mem_Ioi]
      constructor <;> intro h <;> linarith
    rw [← h1, h2]
    refine key _ (hG.comp_sub_left μ) fun x hx ↦ ?_
    have h3 := h (μ - x) fun h4 ↦ by linarith [h4.1]
    rwa [sub_sub_cancel_left, abs_neg, abs_of_pos (hd0.trans hx)] at h3
  have hsplit : (Ioo u v)ᶜ = Iic u ∪ Ici v := by
    ext x
    simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt, mem_union, mem_Iic, mem_Ici]
  rw [hsplit, setIntegral_union (Iic_disjoint_Ici.2 huv.not_ge) measurableSet_Ici hG.integrableOn
    hG.integrableOn, integral_Iic_eq_integral_Iio, integral_Ici_eq_integral_Ioi]
  linarith

/-- The function `x² sinc⁴(π(x - μ)/4)` belongs to `PW^p`, `p ≥ 1`. -/
lemma exists_sq_mul_sinc_pow {p : ℝ} (hp : 1 ≤ p) (μ : ℝ) :
    ∃ f ∈ PW p, ∀ x : ℝ, f x = ((x ^ 2 * Real.sinc (Real.pi / 4 * (x - μ)) ^ 4 : ℝ) : ℂ) := by
  have hp0 : 0 < p := by linarith
  have hτ : (0 : ℝ) < Real.pi / 4 := by positivity
  obtain ⟨g, hg, hgx, -⟩ := exists_sinc hτ μ
  set f : ℂ → ℂ := id * g * (id * g) * g * g with hfdef
  have hval : ∀ x : ℝ, f x = ((x ^ 2 * Real.sinc (Real.pi / 4 * (x - μ)) ^ 4 : ℝ) : ℂ) := by
    intro x
    simp only [hfdef, Pi.mul_apply, id_eq, hgx]
    push_cast
    ring
  have hgd : Differentiable ℂ g := hg.1
  have hfd : Differentiable ℂ f :=
    ((((differentiable_id.mul hgd).mul (differentiable_id.mul hgd)).mul hgd).mul hgd)
  have hid : AnalysisToolkit.IsExpTypeLE 0 (id : ℂ → ℂ) := fun ε hε ↦ by
    refine ⟨1 / ε, fun z ↦ ?_⟩
    rw [id_eq, zero_add, div_mul_eq_mul_div, one_mul, le_div_iff₀ hε, mul_comm ‖z‖]
    linarith [Real.add_one_le_exp (ε * ‖z‖)]
  have htype : AnalysisToolkit.IsExpTypeLE Real.pi f := by
    have h := ((((hid.mul hg.2.1).mul (hid.mul hg.2.1)).mul hg.2.1).mul hg.2.1)
    rwa [show 0 + Real.pi / 4 + (0 + Real.pi / 4) + Real.pi / 4 + Real.pi / 4 = Real.pi by
      ring] at h
  set B := |μ| + 2 with hB
  have hxs : ∀ x : ℝ, |x * Real.sinc (Real.pi / 4 * (x - μ))| ≤ B := by
    intro x
    have h1 : |(x - μ) * Real.sinc (Real.pi / 4 * (x - μ))| ≤ 2 := by
      rcases eq_or_ne x μ with rfl | h
      · simp
      have h2 : x - μ ≠ 0 := sub_ne_zero.2 h
      have e : (x - μ) * Real.sinc (Real.pi / 4 * (x - μ))
          = Real.sin (Real.pi / 4 * (x - μ)) / (Real.pi / 4) := by
        rw [Real.sinc_of_ne_zero (mul_ne_zero hτ.ne' h2)]
        field_simp
      rw [e, abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
      exact (Real.abs_sin_le_one _).trans (by linarith [Real.pi_gt_three])
    have h3 : |μ * Real.sinc (Real.pi / 4 * (x - μ))| ≤ |μ| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
    have e : x * Real.sinc (Real.pi / 4 * (x - μ)) =
        μ * Real.sinc (Real.pi / 4 * (x - μ)) + (x - μ) * Real.sinc (Real.pi / 4 * (x - μ)) := by
      ring
    rw [e, hB]
    exact (abs_add_le _ _).trans (add_le_add h3 h1)
  have hfb : ∀ x : ℝ, ‖f x‖ ≤ B ^ 2 * ‖g x‖ ^ 2 ∧ ‖f x‖ ≤ B ^ 2 := by
    intro x
    set S := Real.sinc (Real.pi / 4 * (x - μ))
    have h1 : ‖f x‖ = (x * S) ^ 2 * S ^ 2 := by
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    have h2 : (x * S) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hxs x) 2
    have h3 : S ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
    have h4 : ‖g x‖ ^ 2 = S ^ 2 := by
      rw [hgx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h1, h4]
    exact ⟨mul_le_mul_of_nonneg_right h2 (sq_nonneg _),
      (mul_le_mul h2 h3 (sq_nonneg _) (sq_nonneg _)).trans_eq (mul_one _)⟩
  refine ⟨f, ⟨hfd, htype, ?_⟩, hval⟩
  have hcont : Continuous fun x : ℝ ↦ f x := hfd.continuous.comp Complex.continuous_ofReal
  refine (integrable_norm_rpow_iff hcont.aestronglyMeasurable (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  have hg2 : Integrable fun x : ℝ ↦ ‖g x‖ ^ 2 :=
    hg.2.2.integrable_norm_pow two_ne_zero
  refine (hg2.const_mul ((B ^ 2) ^ (p - 1) * B ^ 2)).mono'
    (hcont.norm.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_assoc]
  have h1 : ‖f x‖ ^ p = ‖f x‖ ^ (p - 1) * ‖f x‖ := by
    conv_lhs => rw [show p = p - 1 + 1 by ring]
    rw [Real.rpow_add' (norm_nonneg _) (by linarith), Real.rpow_one]
  rw [h1]
  exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hfb x).2 (by linarith)) (hfb x).1
    (norm_nonneg _) (Real.rpow_nonneg (sq_nonneg _) _)

/-- `sinc` is at least `1/2` near the origin. -/
lemma half_le_sinc {y : ℝ} (hy : |y| ≤ 1 / 4) : 1 / 2 ≤ Real.sinc y := by
  have h6 : Real.sinc y = Real.sinc |y| := by
    rcases abs_choice y with h | h
    · rw [h]
    · rw [h, Real.sinc_neg]
  rw [h6]
  rcases (abs_nonneg y).eq_or_lt with h | h
  · rw [← h, Real.sinc_zero]
    norm_num
  rw [Real.sinc_of_ne_zero h.ne', le_div_iff₀ h]
  have h7 := Real.sin_gt_sub_cube h
  nlinarith [mul_le_mul hy hy h.le (by norm_num : (0 : ℝ) ≤ 1 / 4)]

/-! ### The second factor in Hölder's inequality -/

/-- The weight `x² |sinc π(x - μ)/4|^{4p} (|x - u| |x - v|)^{p-1}`, with `μ` the midpoint of
`(u, v)`. -/
noncomputable def gapWeight (p u v x : ℝ) : ℝ :=
  x ^ 2 * |Real.sinc (Real.pi / 4 * (x - (u + v) / 2))| ^ (4 * p) *
    (|x - u| * |x - v|) ^ (p - 1)

/-- The weight is nonnegative. -/
lemma gapWeight_nonneg (p u v x : ℝ) : 0 ≤ gapWeight p u v x := by
  unfold gapWeight
  positivity

/-- The weight is continuous for `p > 1`. -/
lemma continuous_gapWeight {p u v : ℝ} (hp : 1 < p) : Continuous (gapWeight p u v) := by
  unfold gapWeight
  refine ((continuous_pow 2).mul ?_).mul ?_
  · exact (Real.continuous_sinc.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).abs.rpow_const fun _ ↦ Or.inr (by linarith)
  · exact ((continuous_abs.comp (continuous_id.sub continuous_const)).mul
      (continuous_abs.comp (continuous_id.sub continuous_const))).rpow_const
      fun _ ↦ Or.inr (by linarith)

/-- Off a gap of length at least `4`, the weight decays like `|x - μ|^(-2p)`. -/
private lemma gapWeight_le {p u v x : ℝ} (hp : 1 < p) (hu : 0 ≤ u) (huv : 4 ≤ v - u)
    (hx : x ∉ Ioo u v) : gapWeight p u v x ≤
      4 * ((u + v) / 2) ^ 2 * 2 ^ (4 * p + 2 * (p - 1)) *
        |x - (u + v) / 2| ^ (-(2 * p)) := by
  have hq : 0 < p - 1 := by linarith
  unfold gapWeight
  set τ := v - u with hτ
  set μ := (u + v) / 2 with hμ
  have hμ2 : 2 ≤ μ := by linarith
  have hμ0 : 0 < μ := by linarith
  set w := |x - μ| with hw
  have hwτ : τ / 2 ≤ w := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rw [hw, le_abs]
    rcases hx with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hw1 : 1 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  have hs : |Real.sinc (Real.pi / 4 * (x - μ))| ≤ 2 / w := by
    have h1 : Real.pi / 4 * (x - μ) ≠ 0 :=
      mul_ne_zero (by positivity) (abs_pos.1 hw0)
    rw [Real.sinc_of_ne_zero h1, abs_div, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4), ← hw,
      div_le_div_iff₀ (by positivity) hw0]
    have h2 := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (Real.pi / 4 * (x - μ))) hw0.le
    nlinarith [Real.pi_gt_three]
  have hx2 : x ^ 2 ≤ 4 * μ ^ 2 * w ^ 2 := by
    have h1 : |x| ≤ 2 * μ * w := by
      have h2 : |x| ≤ μ + w := by
        have := abs_sub_abs_le_abs_sub x μ
        rw [abs_of_pos hμ0] at this
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hw1 hμ0.le,
        mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ μ by linarith) hw0.le]
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by ring)
  have hd : ∀ y : ℝ, |y - μ| = τ / 2 → |x - y| ≤ 2 * w := fun y hy ↦ by
    have h1 := abs_sub_le x μ y
    rw [abs_sub_comm μ y, hy, ← hw] at h1
    linarith
  have huu : |u - μ| = τ / 2 := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hvv : |v - μ| = τ / 2 := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hAB : |x - u| * |x - v| ≤ 2 ^ 2 * w ^ 2 :=
    (mul_le_mul (hd u huu) (hd v hvv) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h3 := Real.rpow_le_rpow (abs_nonneg _) hs (show 0 ≤ 4 * p by linarith)
  have h4 := Real.rpow_le_rpow (by positivity) hAB hq.le
  refine (mul_le_mul (mul_le_mul hx2 h3 (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)) h4
    (Real.rpow_nonneg (by positivity) _) (by positivity)).trans_eq ?_
  have e1 : ((2 : ℝ) ^ 2 * w ^ 2) ^ (p - 1) = 2 ^ (2 * (p - 1)) * w ^ (2 * (p - 1)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul zero_le_two,
      ← Real.rpow_natCast_mul hw0.le, Nat.cast_ofNat]
  have e2 : w ^ 2 * w ^ (2 * (p - 1)) / w ^ (4 * p) = w ^ (-(2 * p)) := by
    rw [← Real.rpow_two, ← Real.rpow_add hw0, ← Real.rpow_sub hw0]
    congr 1
    ring
  rw [e1, Real.div_rpow zero_le_two hw0.le, ← e2, Real.rpow_add two_pos]
  ring

/-- The weight is integrable. -/
lemma integrable_gapWeight {p u v : ℝ} (hp : 1 < p) (hu : 0 ≤ u) (huv : 4 ≤ v - u) :
    Integrable (gapWeight p u v) := by
  have hWc := continuous_gapWeight (u := u) (v := v) hp
  have h1 : IntegrableOn (gapWeight p u v) (Ioo u v) :=
    (hWc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h2 : IntegrableOn (gapWeight p u v) (Ioo u v)ᶜ := by
    set μ := (u + v) / 2 with hμ
    set B := 4 * μ ^ 2 * (2 : ℝ) ^ (4 * p + 2 * (p - 1)) with hB
    have hB0 : 0 ≤ B := by positivity
    have h3 : Integrable fun x : ℝ ↦ B * 2 ^ (2 * p) * (1 + ‖x - μ‖) ^ (-(2 * p)) := by
      refine Integrable.const_mul ?_ _
      exact (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2 * p)
        (by rw [Module.finrank_self, Nat.cast_one]; linarith)).comp_sub_right μ
    refine h3.integrableOn.mono' hWc.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo.compl).2 (.of_forall fun x hx ↦ ?_))
    rw [Real.norm_of_nonneg (gapWeight_nonneg _ _ _ _), Real.norm_eq_abs]
    refine (gapWeight_le hp hu huv hx).trans ?_
    rw [← hμ, ← hB]
    have hw1 : 1 ≤ |x - μ| := by
      rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hx
      rw [le_abs]
      rcases hx with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    have h4 : (1 + |x - μ|) ^ (2 * p) ≤ 2 ^ (2 * p) * |x - μ| ^ (2 * p) := by
      rw [← Real.mul_rpow zero_le_two (abs_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have h5 : |x - μ| ^ (-(2 * p)) ≤ 2 ^ (2 * p) * (1 + |x - μ|) ^ (-(2 * p)) := by
      rw [Real.rpow_neg (abs_nonneg _), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _), inv_mul_le_iff₀
        (Real.rpow_pos_of_pos (by linarith) _), mul_comm (|x - μ| ^ (2 * p))]
      exact h4
    exact (mul_le_mul_of_nonneg_left h5 hB0).trans_eq (by ring)
  have h3 := h1.union h2
  rwa [union_compl_self, integrableOn_univ] at h3

/-- The integral of `gapWeight` off the gap. -/
lemma setIntegral_compl_gapWeight_le {p u v : ℝ} (hp : 1 < p) (hu : 0 ≤ u) (huv : 4 ≤ v - u) :
    ∫ x in (Ioo u v)ᶜ, gapWeight p u v x ≤
      8 * (2 : ℝ) ^ (4 * p + 2 * (p - 1)) * 2 ^ (2 * p - 1) / (2 * p - 1) *
        ((u + v) / 2) ^ 2 * (v - u) ^ (1 - 2 * p) := by
  refine (setIntegral_compl_Ioo_le (show u < v by linarith) (show 1 < 2 * p by linarith)
    (integrable_gapWeight hp hu huv) fun x hx ↦ gapWeight_le hp hu huv hx).trans_eq ?_
  have hτ0 : 0 ≤ v - u := by linarith
  rw [Real.div_rpow hτ0 zero_le_two, show (1 : ℝ) - 2 * p = -(2 * p - 1) by ring,
    Real.rpow_neg zero_le_two, div_inv_eq_mul]
  ring

/-! ### Hölder's inequality and the final estimate -/

/-- Hölder's inequality for `Ψ^{(p-1)/p} W^{1/p}`. -/
lemma setIntegral_rpow_mul_rpow_le {p : ℝ} {Ψ W : ℝ → ℝ} (hp : 1 < p) (hΨ : Integrable Ψ)
    (hW : Integrable W) (hΨ0 : ∀ x, 0 ≤ Ψ x) (hW0 : ∀ x, 0 ≤ W x) (S : Set ℝ) :
    ∫ x in S, Ψ x ^ ((p - 1) / p) * W x ^ (1 / p) ≤
      (∫ x in S, Ψ x) ^ ((p - 1) / p) * (∫ x in S, W x) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < p - 1 := by linarith
  have hconj : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  set f₁ : ℝ → ℝ := fun x ↦ Ψ x ^ ((p - 1) / p) with hf₁
  set f₂ : ℝ → ℝ := fun x ↦ W x ^ (1 / p) with hf₂
  have hf₁0 : ∀ x, 0 ≤ f₁ x := fun x ↦ Real.rpow_nonneg (hΨ0 x) _
  have hf₂0 : ∀ x, 0 ≤ f₂ x := fun x ↦ Real.rpow_nonneg (hW0 x) _
  have e1 : ∀ x, f₁ x ^ (p / (p - 1)) = Ψ x := fun x ↦ by
    rw [hf₁]
    simp only
    rw [← Real.rpow_mul (hΨ0 x), show (p - 1) / p * (p / (p - 1)) = 1 by field_simp,
      Real.rpow_one]
  have e2 : ∀ x, f₂ x ^ p = W x := fun x ↦ by
    rw [hf₂]
    simp only
    rw [one_div, Real.rpow_inv_rpow (hW0 x) hp0.ne']
  have hm₁ : MemLp f₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict S) := by
    have hr0 : 0 < p / (p - 1) := div_pos hp0 hq
    refine (integrable_norm_rpow_iff ?_ (ENNReal.ofReal_pos.2 hr0).ne'
      ENNReal.ofReal_ne_top).1 ?_
    · exact (hΨ.aemeasurable.pow_const _).aestronglyMeasurable.restrict
    · simp only [ENNReal.toReal_ofReal hr0.le, Real.norm_of_nonneg (hf₁0 _), e1]
      exact hΨ.integrableOn
  have hm₂ : MemLp f₂ (ENNReal.ofReal p) (volume.restrict S) := by
    refine (integrable_norm_rpow_iff ?_ (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top).1 ?_
    · exact (hW.aemeasurable.pow_const _).aestronglyMeasurable.restrict
    · simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hf₂0 _), e2]
      exact hW.integrableOn
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hconj (.of_forall hf₁0) (.of_forall hf₂0)
    hm₁ hm₂
  simp only [e1, e2, one_div_div] at h
  exact h

/-- The factorization of `f |φ|^{p-1}` used in Hölder's inequality; `b = |φ(x)|`, `S` is the
value of the `sinc` and `P = |x - u| |x - v|`. -/
lemma mul_rpow_eq_rpow_mul_rpow {p b x S P : ℝ} (hp : 1 < p) (hb : 0 ≤ b) (hP : 0 < P) :
    x ^ 2 * S ^ 4 * b ^ (p - 1) =
      (b ^ p * x ^ 2 / P) ^ ((p - 1) / p) *
        (x ^ 2 * |S| ^ (4 * p) * P ^ (p - 1)) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hS0 : 0 ≤ |S| := abs_nonneg _
  have hS4 : S ^ 4 = |S| ^ 4 := by rw [Even.pow_abs (by decide)]
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  set G := x ^ 2 * S ^ 4 * b ^ (p - 1) with hG
  have hG0 : 0 ≤ G := by
    rw [hG, hS4]
    have := Real.rpow_nonneg hb (p - 1)
    positivity
  set Ψ := b ^ p * x ^ 2 / P with hΨ
  set W := x ^ 2 * |S| ^ (4 * p) * P ^ (p - 1) with hW
  have hΨ0 : 0 ≤ Ψ := by
    have := Real.rpow_nonneg hb p
    positivity
  have hW0 : 0 ≤ W := by
    have := Real.rpow_nonneg hP.le (p - 1)
    have := Real.rpow_nonneg hS0 (4 * p)
    positivity
  have key : Ψ ^ (p - 1) * W = G ^ p := by
    have l : Ψ ^ (p - 1) * W = (b ^ p) ^ (p - 1) * (|x| ^ 2) ^ p * |S| ^ (4 * p) := by
      have h1 : (|x| ^ 2) ^ p = (|x| ^ 2) ^ (p - 1) * |x| ^ 2 := by
        conv_lhs => rw [show p = p - 1 + 1 by ring]
        rw [Real.rpow_add' (sq_nonneg _) (by linarith), Real.rpow_one]
      rw [hΨ, hW, hx2, Real.div_rpow (mul_nonneg (Real.rpow_nonneg hb _) (sq_nonneg _)) hP.le,
        Real.mul_rpow (Real.rpow_nonneg hb _) (sq_nonneg _), h1]
      have := (Real.rpow_pos_of_pos hP (p - 1)).ne'
      field_simp
    have r : G ^ p = (b ^ (p - 1)) ^ p * (|x| ^ 2) ^ p * (|S| ^ 4) ^ p := by
      rw [hG, hS4, hx2, Real.mul_rpow (by positivity) (Real.rpow_nonneg hb _),
        Real.mul_rpow (sq_nonneg _) (by positivity)]
      ring
    rw [l, r, ← Real.rpow_mul hb, ← Real.rpow_mul hb, mul_comm p,
      ← Real.rpow_natCast_mul hS0, Nat.cast_ofNat]
  have h1 := congrArg (· ^ (1 / p)) key
  rw [Real.mul_rpow (Real.rpow_nonneg hΨ0 _) hW0, ← Real.rpow_mul hΨ0, mul_one_div, one_div,
    Real.rpow_rpow_inv hG0 hp0.ne'] at h1
  rw [one_div]
  exact h1.symm

/-- The arithmetic of the last step: the two estimates of the integrals bound the length of the
gap. -/
lemma rpow_le_of_gap_estimates {p C c₁ c₂ τ μ a Ψμ : ℝ} (hp : 1 < p) (hC : 0 < C)
    (hc₁ : 0 < c₁) (hτ : 0 < τ) (hμ : 0 < μ) (ha : 0 < a)
    (hΨμ : Ψμ = a ^ p * μ ^ 2 / (τ / 2) ^ 2)
    (hmain : (c₁ * μ ^ 2 * a ^ (p - 1)) ^ p ≤
      (C * τ ^ 3 * Ψμ) ^ (p - 1) * (c₂ * μ ^ 2 * τ ^ (1 - 2 * p))) :
    τ ^ p ≤ (4 * C) ^ (p - 1) * c₂ / c₁ ^ p := by
  have e1 : C * τ ^ 3 * Ψμ = 4 * C * τ * a ^ p * μ ^ 2 := by
    rw [hΨμ]
    field_simp
    ring
  have hμ2p : (μ ^ 2) ^ p = (μ ^ 2) ^ (p - 1) * μ ^ 2 := by
    conv_lhs => rw [show p = p - 1 + 1 by ring]
    rw [Real.rpow_add' (sq_nonneg _) (by linarith), Real.rpow_one]
  have e2 : (c₁ * μ ^ 2 * a ^ (p - 1)) ^ p =
      c₁ ^ p * ((μ ^ 2) ^ (p - 1) * μ ^ 2 * (a ^ p) ^ (p - 1)) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ha.le _),
      Real.mul_rpow hc₁.le (sq_nonneg _), hμ2p, ← Real.rpow_mul ha.le,
      ← Real.rpow_mul ha.le, mul_comm p (p - 1)]
    ring
  have e3 : τ ^ (p - 1) * τ ^ (1 - 2 * p) = (τ ^ p)⁻¹ := by
    rw [← Real.rpow_add hτ, ← Real.rpow_neg hτ.le]
    congr 1
    ring
  have e4 : (C * τ ^ 3 * Ψμ) ^ (p - 1) * (c₂ * μ ^ 2 * τ ^ (1 - 2 * p)) =
      (4 * C) ^ (p - 1) * c₂ / τ ^ p * ((μ ^ 2) ^ (p - 1) * μ ^ 2 * (a ^ p) ^ (p - 1)) := by
    rw [e1, Real.mul_rpow (by positivity) (sq_nonneg _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg ha.le _),
      Real.mul_rpow (by positivity) hτ.le, div_eq_mul_inv, ← e3]
    ring
  rw [e2, e4] at hmain
  have : 0 < a ^ p := Real.rpow_pos_of_pos ha _
  have h1 := le_of_mul_le_mul_right hmain (by positivity)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hτ _)] at h1
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hc₁ _), mul_comm]
  exact h1

end PointEval
