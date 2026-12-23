/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Defs
public import AnalysisToolkit.PaleyWiener.Lattice
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# The constant `C_p` and the extremal problem

Basic facts on `C_p`: (1.1), (1.6), the power trick (Lemma 2.1), existence of extremal functions,
the type of an extremal function is exactly `π`, extremal functions are real on `ℝ` (Lemma 2.3),
the reproducing formula (1.2), `C_2 = 1`, and `C_4 ≤ 2 - 1/12` (Theorem 2.2).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

namespace PointEval

variable {p q : ℝ} {f φ : ℂ → ℂ}

/-- The functions of `PW^p` are entire. -/
private lemma differentiable_of_mem_PW (hf : f ∈ PW p) : Differentiable ℂ f := hf.1

/-- `|f|^p` is continuous on `ℝ` for `f ∈ PW^p`. -/
lemma continuous_norm_rpow (hp : 0 < p) (hf : f ∈ PW p) :
    Continuous fun x : ℝ ↦ ‖f x‖ ^ p :=
  ((differentiable_of_mem_PW hf).continuous.comp Complex.continuous_ofReal).norm.rpow_const
    fun _ ↦ Or.inr hp.le

/-- `‖f‖_p^p` is nonnegative. -/
lemma normPow_nonneg (p : ℝ) (f : ℂ → ℂ) : 0 ≤ normPow p f :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- The reproducing kernel of `PW^2` at the origin is `sinc πx` on the real line. -/
lemma kernel_ofReal (x : ℝ) :
    TauCeti.paleyWienerKernel Real.pi 0 x = (Real.sinc (Real.pi * x) : ℂ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h := TauCeti.paleyWienerKernel_ofReal_self Real.pi 0
    rw [Complex.ofReal_zero] at h
    rw [Complex.ofReal_zero, h, mul_zero, Real.sinc_zero, Complex.ofReal_one]
    exact div_self (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  · have h : (x : ℂ) ≠ conj (0 : ℂ) := by simpa using hx
    rw [TauCeti.paleyWienerKernel_eq _ h, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)]
    simp

/-- The reproducing kernel at the origin belongs to `PW^2`. -/
lemma kernel_mem :
    TauCeti.paleyWienerKernel Real.pi 0 ∈ AnalysisToolkit.paleyWienerLp Real.pi 2 := by
  refine (AnalysisToolkit.mem_paleyWienerLp_two_iff Real.pi_pos.le).2
    ⟨_, TauCeti.memLp_paleyWienerKernel_density Real.pi 0, ?_⟩
  funext z
  exact (TauCeti.paleyWienerKernel_def _ _ _).symm

/-- The power trick: `z ↦ f (z / k) ^ k` has type at most `π`. -/
private lemma comp_div_pow_mem {k : ℕ} (hk : 0 < k) {r : ℝ≥0∞}
    (hf : f ∈ AnalysisToolkit.paleyWienerLp Real.pi r) :
    (fun z ↦ f (((k : ℝ)⁻¹ : ℝ) * z) ^ k) ∈
      AnalysisToolkit.paleyWienerLp Real.pi (r / k) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hg := AnalysisToolkit.comp_ofReal_mul_mem_paleyWienerLp hf (a := (k : ℝ)⁻¹)
    (inv_ne_zero hk'.ne')
  refine ⟨hg.1.pow k, ?_, ?_⟩
  · have h := hg.2.1.pow k
    rwa [abs_of_pos (inv_pos.2 hk'), mul_inv_cancel_left₀ hk'.ne'] at h
  · have h := hg.2.2.norm_rpow_div (q := (k : ℝ≥0∞)) (Or.inr (Nat.cast_ne_zero.2 hk.ne'))
      (ENNReal.natCast_ne_top k)
    rw [ENNReal.toReal_natCast] at h
    refine (memLp_norm_iff ?_).1 (by simpa only [Real.rpow_natCast, norm_pow] using h)
    exact ((hg.1.pow k).continuous.comp Complex.continuous_ofReal).aestronglyMeasurable

/-- The functions of `PW^p` have integrable `|f|^p` on `ℝ`. -/
theorem integrable_norm_rpow_of_mem_PW (hp : 0 < p) (hf : f ∈ PW p) :
    Integrable fun x : ℝ ↦ ‖f x‖ ^ p := by
  have h := hf.2.2.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal hp.le] using h

private lemma exists_const (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ PW p, ‖f 0‖ ^ p ≤ C * normPow p f := by
  refine ⟨2 * Real.exp (p * |Real.pi| * 1) / (Real.pi * 1), by positivity, fun f hf ↦ ?_⟩
  have h := hf.2.1.enorm_rpow_le_lintegral hf.1 hp one_pos 0
  have hint : ∫⁻ x : ℝ, ‖f x‖ₑ ^ p = ENNReal.ofReal (normPow p f) := by
    rw [normPow, ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow_of_mem_PW hp hf)
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [hint, Complex.zero_im, abs_zero, mul_zero, Real.exp_zero, mul_one,
    ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (normPow_nonneg p f))).1 h

private lemma pointConst_mem (hp : 0 < p) :
    pointConst p ∈ {C : ℝ | 0 ≤ C ∧ ∀ f ∈ PW p, ‖f 0‖ ^ p ≤ C * normPow p f} := by
  refine IsClosed.csInf_mem ?_ (exists_const hp) ⟨0, fun C hC ↦ hC.1⟩
  rw [ofPred_and]
  refine (isClosed_le continuous_const continuous_id).inter ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (continuous_id.mul continuous_const)

private lemma pointConst_nonneg (hp : 0 < p) : 0 ≤ pointConst p := (pointConst_mem hp).1

/-- (1.1) at the origin, with the constant `C_p`. -/
theorem norm_rpow_le_pointConst_mul (hp : 0 < p) (hf : f ∈ PW p) :
    ‖f 0‖ ^ p ≤ pointConst p * normPow p f := by
  exact (pointConst_mem hp).2 f hf

/-- (1.1) at every real point. -/
theorem norm_rpow_ofReal_le_pointConst_mul (hp : 0 < p) (hf : f ∈ PW p) (x : ℝ) :
    ‖f x‖ ^ p ≤ pointConst p * normPow p f := by
  have h := norm_rpow_le_pointConst_mul hp
    (AnalysisToolkit.comp_add_ofReal_mem_paleyWienerLp hf x : (fun z ↦ f (z + x)) ∈ PW p)
  have e : normPow p (fun z ↦ f (z + x)) = normPow p f := by
    simp only [normPow, ← Complex.ofReal_add]
    exact integral_add_right_eq_self (fun y : ℝ ↦ ‖f y‖ ^ p) x
  rwa [e, zero_add] at h

/-- `C_p` is the smallest constant in (1.1). -/
theorem pointConst_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ f ∈ PW p, ‖f 0‖ ^ p ≤ C * normPow p f) :
    pointConst p ≤ C := by
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hC, h⟩

theorem pointConst_pos (hp : 0 < p) : 0 < pointConst p := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / p)
  have hk' : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk0 : 0 < k := Nat.cast_pos.1 hk'
  have hle : (2 : ℝ≥0∞) / k ≤ ENNReal.ofReal p := by
    have e : (2 : ℝ≥0∞) / k = ENNReal.ofReal (2 / k) := by
      rw [ENNReal.ofReal_div_of_pos hk', ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    rw [e]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hk']
    rw [div_lt_iff₀ hp] at hk
    linarith
  have hs := AnalysisToolkit.paleyWienerLp_mono_exponent hle (comp_div_pow_mem hk0 kernel_mem)
  have h := norm_rpow_le_pointConst_mul hp hs
  have h0 : TauCeti.paleyWienerKernel Real.pi 0 0 = 1 := by
    simpa using kernel_ofReal 0
  rw [mul_zero, h0, one_pow, norm_one, Real.one_rpow] at h
  refine (pointConst_nonneg hp).lt_of_ne fun h' ↦ ?_
  rw [← h', zero_mul] at h
  exact absurd h (by norm_num)

/-- The integral of `|f|^p` is positive if `f ∈ PW^p` is not zero at the origin. -/
theorem normPow_pos (hp : 0 < p) (hf : f ∈ PW p) (h0 : f 0 ≠ 0) : 0 < normPow p f := by
  have h := norm_rpow_le_pointConst_mul hp hf
  have h1 : 0 < ‖f 0‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 h0) _
  exact pos_of_mul_pos_right (h1.trans_le h) (pointConst_nonneg hp)

/-- The extremal problem (1.6) has a solution, for every `0 < p < ∞`. -/
theorem exists_isExtremal (hp : 0 < p) : ∃ φ, IsExtremal p φ := by
  set S : Set ℝ := normPow p '' {f | f ∈ PW p ∧ f 0 = 1}
  have hne : S.Nonempty := by
    obtain ⟨f, hf, h0⟩ : ∃ f ∈ PW p, f 0 ≠ 0 := by
      by_contra! h
      refine (pointConst_pos hp).not_ge (pointConst_le le_rfl fun f hf ↦ ?_)
      rw [h f hf, norm_zero, Real.zero_rpow hp.ne', zero_mul]
    exact ⟨_, (f 0)⁻¹ • f, ⟨Submodule.smul_mem _ _ hf, by simp [h0]⟩, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, _, rfl⟩
    exact normPow_nonneg p f
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sInf hne hbdd
  choose F hF hFu using huS
  obtain ⟨B, hB⟩ := hu.bddAbove_range
  set M : ℝ := (pointConst p * B) ^ p⁻¹
  have hreal : ∀ n (x : ℝ), ‖F n x‖ ≤ M := by
    intro n x
    have h1 : ‖F n x‖ ^ p ≤ pointConst p * B := by
      refine (norm_rpow_ofReal_le_pointConst_mul hp (hF n).1 x).trans ?_
      rw [hFu n]
      exact mul_le_mul_of_nonneg_left (hB (mem_range_self n)) (pointConst_nonneg hp)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.2 hp.le)
    rwa [Real.rpow_rpow_inv (norm_nonneg _) hp.ne'] at h2
  have hM : 0 ≤ M := (norm_nonneg _).trans (hreal 0 0)
  have hgrow : ∀ n z, ‖F n z‖ ≤ M * Real.exp (Real.pi * |z.im|) := fun n z ↦
    (hF n).1.2.1.norm_le_mul_exp_abs_im (hF n).1.1 (hreal n) z
  have hloc : TauCeti.IsLocallyBoundedOn F univ := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine ⟨M * Real.exp (Real.pi * R), fun n z hz ↦ (hgrow n z).trans ?_⟩
    gcongr
    exact (Complex.abs_im_le_norm z).trans (hR z hz)
  obtain ⟨σ, g, hσ, hg, hlim⟩ :=
    TauCeti.montel isOpen_univ (fun n ↦ (hF n).1.1.differentiableOn) hloc
  have hpt : ∀ z, Tendsto (fun n ↦ F (σ n) z) atTop (𝓝 (g z)) := fun z ↦
    hlim.tendsto_at (mem_univ z)
  have hgd : Differentiable ℂ g := differentiableOn_univ.1 hg
  have hg0 : g 0 = 1 := by
    refine tendsto_nhds_unique (hpt 0) ?_
    simp only [(hF _).2, tendsto_const_nhds_iff]
  have hggrow : ∀ z, ‖g z‖ ≤ M * Real.exp (Real.pi * |z.im|) := fun z ↦
    le_of_tendsto' (hpt z).norm fun n ↦ hgrow _ z
  have hgc : Continuous fun x : ℝ ↦ ‖g x‖ ^ p :=
    (hgd.continuous.comp Complex.continuous_ofReal).norm.rpow_const fun _ ↦ Or.inr hp.le
  have hfatou : ∫⁻ x : ℝ, ENNReal.ofReal (‖g x‖ ^ p) ≤ ENNReal.ofReal (sInf S) := by
    have h1 : ∀ x : ℝ, Tendsto (fun n ↦ ENNReal.ofReal (‖F (σ n) x‖ ^ p)) atTop
        (𝓝 (ENNReal.ofReal (‖g x‖ ^ p))) := fun x ↦
      ENNReal.tendsto_ofReal ((hpt x).norm.rpow_const (Or.inr hp.le))
    have h2 : ∀ n, ∫⁻ x : ℝ, ENNReal.ofReal (‖F (σ n) x‖ ^ p) = ENNReal.ofReal (u (σ n)) := by
      intro n
      rw [← hFu (σ n), normPow, ofReal_integral_eq_lintegral_ofReal
        (integrable_norm_rpow_of_mem_PW hp (hF _).1)
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    calc ∫⁻ x : ℝ, ENNReal.ofReal (‖g x‖ ^ p)
        = ∫⁻ x : ℝ, liminf (fun n ↦ ENNReal.ofReal (‖F (σ n) x‖ ^ p)) atTop :=
          lintegral_congr fun x ↦ (h1 x).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ x : ℝ, ENNReal.ofReal (‖F (σ n) x‖ ^ p)) atTop :=
          lintegral_liminf_le fun n ↦
            (continuous_norm_rpow hp (hF _).1).measurable.ennreal_ofReal
      _ = ENNReal.ofReal (sInf S) := by
          simp only [h2]
          exact (ENNReal.tendsto_ofReal (hu.comp hσ.tendsto_atTop)).liminf_eq
  have hgint : Integrable fun x : ℝ ↦ ‖g x‖ ^ p :=
    ⟨hgc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).2
        (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  have hgmem : g ∈ PW p := by
    refine AnalysisToolkit.mem_paleyWienerLp_of_norm_le_im Real.pi_pos.le hgd hggrow ?_
    refine (integrable_norm_rpow_iff ?_ (ENNReal.ofReal_pos.2 hp).ne'
      ENNReal.ofReal_ne_top).1 ?_
    · exact (hgd.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
    · simpa only [ENNReal.toReal_ofReal hp.le] using hgint
  have hgle : normPow p g ≤ sInf S := by
    have h0 : 0 ≤ sInf S := by
      refine le_csInf hne ?_
      rintro _ ⟨f, _, rfl⟩
      exact normPow_nonneg p f
    rw [← ENNReal.ofReal_le_ofReal_iff h0, normPow, ofReal_integral_eq_lintegral_ofReal hgint
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact hfatou
  exact ⟨g, hgmem, hg0, fun f hf h0 ↦ hgle.trans (csInf_le hbdd ⟨f, ⟨hf, h0⟩, rfl⟩)⟩

/-- (1.6): `1 / C_p` is the value of the extremal problem. -/
theorem IsExtremal.pointConst_eq (hp : 0 < p) (hφ : IsExtremal p φ) :
    pointConst p = (normPow p φ)⁻¹ := by
  have hpos : 0 < normPow p φ := normPow_pos hp hφ.1 (by simp [hφ.2.1])
  refine le_antisymm (pointConst_le (inv_nonneg.2 hpos.le) fun f hf ↦ ?_) ?_
  · rcases eq_or_ne (f 0) 0 with h0 | h0
    · rw [h0, norm_zero, Real.zero_rpow hp.ne']
      exact mul_nonneg (inv_nonneg.2 hpos.le) (normPow_nonneg p f)
    have h := hφ.2.2 ((f 0)⁻¹ • f) (Submodule.smul_mem _ _ hf) (by simp [h0])
    have e : normPow p ((f 0)⁻¹ • f) = (‖f 0‖ ^ p)⁻¹ * normPow p f := by
      simp only [normPow, Pi.smul_apply, norm_smul, norm_inv]
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only
      rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow (norm_nonneg _)]
    have h1 : 0 < ‖f 0‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 h0) _
    rw [e, le_inv_mul_iff₀ h1] at h
    rwa [le_inv_mul_iff₀ hpos, mul_comm]
  · have h := norm_rpow_le_pointConst_mul hp hφ.1
    rw [hφ.2.1, norm_one, Real.one_rpow] at h
    rwa [inv_le_iff_one_le_mul₀ hpos]

/-- (1.6): a function of `PW^p` with value `1` at the origin and norm at most `1 / C_p` is a
solution. -/
theorem isExtremal_of_normPow_le (hp : 0 < p) (hφ : φ ∈ PW p) (h0 : φ 0 = 1)
    (h : normPow p φ ≤ (pointConst p)⁻¹) : IsExtremal p φ := by
  refine ⟨hφ, h0, fun f hf hf0 ↦ h.trans ?_⟩
  have h1 := norm_rpow_le_pointConst_mul hp hf
  rw [hf0, norm_one, Real.one_rpow] at h1
  rwa [inv_le_iff_one_le_mul₀' (pointConst_pos hp)]

/-- An extremal function is bounded by its value at the origin. -/
theorem IsExtremal.norm_ofReal_le_one (hp : 0 < p) (hφ : IsExtremal p φ) (x : ℝ) :
    ‖φ x‖ ≤ 1 := by
  have h := norm_rpow_ofReal_le_pointConst_mul hp hφ.1 x
  have hpos : 0 < normPow p φ := normPow_pos hp hφ.1 (by simp [hφ.2.1])
  rw [hφ.pointConst_eq hp, inv_mul_cancel₀ hpos.ne'] at h
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) zero_le_one hp).1 (by rwa [Real.one_rpow])

/-- `C_p` increases with `p`. -/
theorem pointConst_mono (hp : 0 < p) (hpq : p ≤ q) : pointConst p ≤ pointConst q := by
  have hq : 0 < q := hp.trans_le hpq
  obtain ⟨φ, hφ⟩ := exists_isExtremal hp
  have hmem : φ ∈ PW q :=
    AnalysisToolkit.paleyWienerLp_mono_exponent (ENNReal.ofReal_le_ofReal hpq) hφ.1
  have hle : normPow q φ ≤ normPow p φ := by
    refine integral_mono (integrable_norm_rpow_of_mem_PW hq hmem)
      (integrable_norm_rpow_of_mem_PW hp hφ.1) fun x ↦ ?_
    exact Real.rpow_le_rpow_of_exponent_ge_of_imp (norm_nonneg _) (hφ.norm_ofReal_le_one hp x)
      hpq fun _ h ↦ absurd h hq.ne'
  have h := norm_rpow_le_pointConst_mul hq hmem
  rw [hφ.2.1, norm_one, Real.one_rpow] at h
  have hpos : 0 < normPow p φ := normPow_pos hp hφ.1 (by simp [hφ.2.1])
  rw [hφ.pointConst_eq hp, inv_le_iff_one_le_mul₀ hpos]
  exact h.trans (mul_le_mul_of_nonneg_left hle (pointConst_nonneg hq))

/-- **Lemma 2.1** (the power trick): `C_{kp} / (kp) ≤ C_p / p`. -/
theorem pointConst_nat_mul_le (hp : 0 < p) {k : ℕ} (hk : 0 < k) :
    pointConst (k * p) / (k * p) ≤ pointConst p / p := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hkp : 0 < (k : ℝ) * p := mul_pos hk' hp
  have hmain : pointConst (k * p) ≤ k * pointConst p := by
    refine pointConst_le (mul_nonneg hk'.le (pointConst_nonneg hp)) fun f hf ↦ ?_
    set g : ℂ → ℂ := fun z ↦ f (((k : ℝ)⁻¹ : ℝ) * z) ^ k with hg
    have hgm : g ∈ PW p := by
      have h := comp_div_pow_mem hk hf
      have e : ENNReal.ofReal (k * p) / k = ENNReal.ofReal p := by
        rw [ENNReal.ofReal_mul hk'.le, ENNReal.ofReal_natCast, mul_comm]
        exact ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.2 hk.ne') (ENNReal.natCast_ne_top k)
      rwa [e] at h
    have hpow : ∀ w : ℂ, ‖w ^ k‖ ^ p = ‖w‖ ^ ((k : ℝ) * p) := fun w ↦ by
      rw [norm_pow, ← Real.rpow_natCast_mul (norm_nonneg _)]
    have e : normPow p g = k * normPow (k * p) f := by
      simp only [normPow, hg, hpow, ← Complex.ofReal_mul, inv_mul_eq_div]
      rw [Measure.integral_comp_div (fun y : ℝ ↦ ‖f y‖ ^ ((k : ℝ) * p)), Nat.abs_cast,
        smul_eq_mul]
    have h := norm_rpow_le_pointConst_mul hp hgm
    rw [e] at h
    simp only [hg, mul_zero, hpow] at h
    exact h.trans_eq (by ring)
  rw [div_le_div_iff₀ hkp hp]
  exact (mul_le_mul_of_nonneg_right hmain hp.le).trans_eq (by ring)

/-- An extremal function has exponential type exactly `π`. -/
theorem IsExtremal.not_isExpTypeLE (hp : 0 < p) (hφ : IsExtremal p φ) {τ : ℝ} (hτ : τ < Real.pi) :
    ¬ AnalysisToolkit.IsExpTypeLE τ φ := by
  intro h
  set σ : ℝ := max τ (Real.pi / 2)
  have hσ0 : 0 < σ := lt_max_of_lt_right (by positivity)
  have hσπ : σ < Real.pi := max_lt hτ (by linarith [Real.pi_pos])
  have hmem : φ ∈ AnalysisToolkit.paleyWienerLp σ (ENNReal.ofReal p) :=
    ⟨hφ.1.1, h.mono (le_max_left _ _), hφ.1.2.2⟩
  set a : ℝ := Real.pi / σ with ha
  have ha0 : 0 < a := div_pos Real.pi_pos hσ0
  have hψ : (fun z ↦ φ (a * z)) ∈ PW p := by
    have h' := AnalysisToolkit.comp_ofReal_mul_mem_paleyWienerLp hmem ha0.ne'
    rwa [abs_of_pos ha0, ha, div_mul_cancel₀ _ hσ0.ne'] at h'
  have h1 := hφ.2.2 _ hψ (by simp [hφ.2.1])
  have e : normPow p (fun z ↦ φ (a * z)) = a⁻¹ * normPow p φ := by
    simp only [normPow, ← Complex.ofReal_mul]
    rw [Measure.integral_comp_mul_left (fun y : ℝ ↦ ‖φ y‖ ^ p),
      abs_of_pos (inv_pos.2 ha0), smul_eq_mul]
  have hpos : 0 < normPow p φ := normPow_pos hp hφ.1 (by simp [hφ.2.1])
  have hlt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rwa [ha, one_lt_div hσ0])
  rw [e] at h1
  exact h1.not_gt (mul_lt_of_lt_one_left hpos hlt)

/-- **Lemma 2.3.** The solutions of (1.6) are real on the real line. -/
theorem IsExtremal.im_ofReal_eq_zero (hp : 0 < p) (hφ : IsExtremal p φ) (x : ℝ) :
    (φ x).im = 0 := by
  set ψ : ℂ → ℂ := (2⁻¹ : ℂ) • (φ + fun z ↦ conj (φ (conj z))) with hψ
  have hψm : ψ ∈ PW p := Submodule.smul_mem _ _
    (Submodule.add_mem _ hφ.1 (AnalysisToolkit.conj_conj_mem_paleyWienerLp hφ.1))
  have hre : ∀ y : ℝ, ψ y = ((φ y).re : ℂ) := fun y ↦ by
    simp only [hψ, Pi.smul_apply, Pi.add_apply, Complex.conj_ofReal, Complex.add_conj,
      smul_eq_mul]
    push_cast
    ring
  have hψ0 : ψ 0 = 1 := by
    rw [← Complex.ofReal_zero, hre, Complex.ofReal_zero, hφ.2.1, Complex.one_re,
      Complex.ofReal_one]
  have hle : ∀ y : ℝ, ‖ψ y‖ ^ p ≤ ‖φ y‖ ^ p := fun y ↦ by
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
    rw [hre, Complex.norm_real]
    exact Complex.abs_re_le_norm _
  have hi1 := integrable_norm_rpow_of_mem_PW hp hφ.1
  have hi2 := integrable_norm_rpow_of_mem_PW hp hψm
  have hzero : ∫ y : ℝ, (‖φ y‖ ^ p - ‖ψ y‖ ^ p) = 0 := by
    rw [integral_sub hi1 hi2]
    exact sub_eq_zero.2 (le_antisymm (hφ.2.2 ψ hψm hψ0) (integral_mono hi2 hi1 hle))
  have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ sub_nonneg.2 (hle y))
    (hi1.sub hi2)).1 hzero
  have heq := ((continuous_norm_rpow hp hφ.1).sub (continuous_norm_rpow hp hψm)).ae_eq_iff_eq
    volume continuous_zero |>.1 hae
  have h := sub_eq_zero.1 (congrFun heq x)
  rw [Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne', hre, Complex.norm_real] at h
  exact Complex.abs_re_eq_norm.1 h.symm

/-- The function `z ↦ φ(-z)` is a solution of (1.6) if `φ` is. -/
theorem IsExtremal.comp_neg (hφ : IsExtremal p φ) : IsExtremal p fun z ↦ φ (-z) := by
  have hm : (fun z ↦ φ (-z)) ∈ PW p := by
    have h := AnalysisToolkit.comp_ofReal_mul_mem_paleyWienerLp hφ.1 (a := -1) (by norm_num)
    rw [abs_neg, abs_one, one_mul] at h
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at h
    exact h
  have e : normPow p (fun z ↦ φ (-z)) = normPow p φ := by
    simp only [normPow, ← Complex.ofReal_neg]
    exact integral_neg_eq_self (fun y : ℝ ↦ ‖φ y‖ ^ p) volume
  exact ⟨hm, by simpa using hφ.2.1, fun f hf h ↦ e.trans_le (hφ.2.2 f hf h)⟩

/-- (1.2): the reproducing formula at the origin in `PW^2`. -/
theorem integral_mul_sinc (hf : f ∈ PW 2) :
    ∫ x : ℝ, f x * (Real.sinc (Real.pi * x) : ℂ) = f 0 := by
  have hf' : f ∈ AnalysisToolkit.paleyWienerLp Real.pi 2 := by
    rwa [PW, ENNReal.ofReal_ofNat] at hf
  obtain ⟨ψ, hψ, rfl⟩ := (AnalysisToolkit.mem_paleyWienerLp_two_iff Real.pi_pos.le).1 hf'
  rw [TauCeti.paleyWienerFunction_eq_integral_mul_conj_paleyWienerKernel Real.pi_pos.le hψ 0]
  simp only [kernel_ofReal, Complex.conj_ofReal]

private lemma integral_sinc_sq : ∫ x : ℝ, Real.sinc (Real.pi * x) ^ 2 = 1 := by
  have h := TauCeti.integral_norm_paleyWienerKernel_ofReal_sq Real.pi_pos.le 0
  rw [Complex.ofReal_zero, div_self Real.pi_ne_zero] at h
  simpa only [kernel_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

private lemma memLp_sinc : MemLp (fun x : ℝ ↦ Real.sinc (Real.pi * x)) 2 := by
  have h : MemLp (fun x : ℝ ↦ TauCeti.paleyWienerKernel Real.pi 0 x) 2 := kernel_mem.2.2
  simpa only [kernel_ofReal, Complex.ofReal_re, RCLike.re_to_complex] using h.re

/-- Cauchy–Schwarz for nonnegative real functions. -/
lemma integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}
    (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * ∫ x, v x ^ 2 ∂μ := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (.of_forall hu0) (.of_forall hv0) (by simpa using hu) (by simpa using hv)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have h0 : 0 ≤ ∫ x, u x * v x ∂μ := integral_nonneg fun x ↦ mul_nonneg (hu0 x) (hv0 x)
  refine (pow_le_pow_left₀ h0 h 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)]

/-- `C_2 = 1`. -/
theorem pointConst_two : pointConst 2 = 1 := by
  refine le_antisymm (pointConst_le zero_le_one fun f hf ↦ ?_) ?_
  · have hfm : MemLp (fun x : ℝ ↦ ‖f x‖) 2 := by
      have h := hf.2.2.norm
      rwa [ENNReal.ofReal_ofNat] at h
    have h1 : ‖f 0‖ ≤ ∫ x : ℝ, ‖f x‖ * |Real.sinc (Real.pi * x)| := by
      rw [← integral_mul_sinc hf]
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := integral_mul_sq_le (fun x : ℝ ↦ norm_nonneg (f x))
      (fun x ↦ abs_nonneg (Real.sinc (Real.pi * x))) hfm memLp_sinc.abs
    simp only [sq_abs, integral_sinc_sq, mul_one] at h2
    rw [Real.rpow_two, one_mul]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans_eq ?_)
    simp only [normPow, Real.rpow_two]
  · have hm : TauCeti.paleyWienerKernel Real.pi 0 ∈ PW 2 := by
      rw [PW, ENNReal.ofReal_ofNat]
      exact kernel_mem
    have h := norm_rpow_le_pointConst_mul two_pos hm
    have h0 : TauCeti.paleyWienerKernel Real.pi 0 0 = 1 := by
      simpa using kernel_ofReal 0
    have e : normPow 2 (TauCeti.paleyWienerKernel Real.pi 0) = 1 := by
      simp only [normPow, kernel_ofReal, Complex.norm_real, Real.norm_eq_abs, Real.rpow_two,
        sq_abs, integral_sinc_sq]
    rwa [h0, norm_one, Real.one_rpow, e, mul_one] at h

/-- (2.1): `|f(0)|² = 2 ∫ |f(x)|² sinc 2πx dx` for `f ∈ PW^4`. -/
theorem two_mul_integral_normSq_mul_sinc (hf : f ∈ PW 4) :
    2 * ∫ x : ℝ, ‖f x‖ ^ 2 * Real.sinc (2 * Real.pi * x) = ‖f 0‖ ^ 2 := by
  have hf' : f ∈ AnalysisToolkit.paleyWienerLp Real.pi 4 := by
    rwa [PW, ENNReal.ofReal_ofNat] at hf
  have h1 := AnalysisToolkit.comp_ofReal_mul_mem_paleyWienerLp hf' (a := 2⁻¹) (by norm_num)
  have : ENNReal.HolderTriple 4 4 2 := by
    refine ⟨?_⟩
    have e : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [e, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]
  have h2 := AnalysisToolkit.mul_mem_paleyWienerLp (r := 2) h1
    (AnalysisToolkit.conj_conj_mem_paleyWienerLp h1)
  rw [← add_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at h2
  have e : (2⁻¹ + 2⁻¹) * Real.pi = Real.pi := by ring
  rw [e, ← ENNReal.ofReal_ofNat 2] at h2
  have h3 := integral_mul_sinc h2
  have hval : ∀ x : ℝ, f ((2⁻¹ : ℝ) * (x : ℂ)) * conj (f ((2⁻¹ : ℝ) * conj (x : ℂ)))
      = ((‖f ((2⁻¹ * x : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.mul_conj', Complex.ofReal_pow]
  have h0 : f ((2⁻¹ : ℝ) * (0 : ℂ)) * conj (f ((2⁻¹ : ℝ) * conj (0 : ℂ)))
      = ((‖f 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_zero, mul_zero, Complex.mul_conj', Complex.ofReal_pow]
  simp only [Pi.mul_apply, hval, h0, ← Complex.ofReal_mul (‖_‖ ^ 2), integral_complex_ofReal,
    Complex.ofReal_inj] at h3
  rw [← h3]
  have h4 := Measure.integral_comp_mul_left
    (fun x : ℝ ↦ ‖f ((2⁻¹ * x : ℝ) : ℂ)‖ ^ 2 * Real.sinc (Real.pi * x)) 2
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), smul_eq_mul] at h4
  have h5 : ∫ x : ℝ, ‖f x‖ ^ 2 * Real.sinc (2 * Real.pi * x)
      = ∫ x : ℝ, ‖f ((2⁻¹ * (2 * x) : ℝ) : ℂ)‖ ^ 2 * Real.sinc (Real.pi * (2 * x)) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [inv_mul_cancel_left₀ (two_ne_zero' ℝ), mul_left_comm Real.pi, mul_assoc]
  rw [h5, h4, mul_inv_cancel_left₀ two_ne_zero]

private lemma integral_sinc_two_sq : ∫ x : ℝ, Real.sinc (2 * Real.pi * x) ^ 2 = 1 / 2 := by
  have h := Measure.integral_comp_mul_left (fun x : ℝ ↦ Real.sinc (Real.pi * x) ^ 2) 2
  rw [integral_sinc_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), smul_eq_mul, mul_one,
    inv_eq_one_div] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [mul_left_comm Real.pi, mul_assoc]

private lemma memLp_sinc_two : MemLp (fun x : ℝ ↦ Real.sinc (2 * Real.pi * x)) 2 := by
  have h := AnalysisToolkit.comp_ofReal_mul_mem_paleyWienerLp kernel_mem (a := 2) two_ne_zero
  have h' := h.2.2.re
  simpa only [← Complex.ofReal_mul, kernel_ofReal, RCLike.re_to_complex, Complex.ofReal_re,
    mul_left_comm Real.pi, ← mul_assoc] using h'

private lemma integral_sin_two_pi_sq (k : ℕ) :
    ∫ x in (k + 1 / 2 : ℝ)..(k + 1), Real.sin (2 * Real.pi * x) ^ 2 = 1 / 4 := by
  have h2π : 2 * Real.pi ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun y ↦ Real.sin y ^ 2) h2π, integral_sin_sq]
  have e1 : 2 * Real.pi * (k + 1 / 2 : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast; ring
  have e2 : 2 * Real.pi * (k + 1 : ℝ) = ((2 * k + 2 : ℕ) : ℝ) * Real.pi := by
    push_cast; ring
  rw [e1, e2, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- The integral of the square of the negative part of `sinc 2πx` on one half period. -/
private lemma le_integral_min_sinc_sq (k : ℕ) :
    1 / (16 * Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) ≤
      ∫ x in (k : ℝ)..(k + 1), min (Real.sinc (2 * Real.pi * x)) 0 ^ 2 := by
  have hc : Continuous fun x : ℝ ↦ min (Real.sinc (2 * Real.pi * x)) 0 ^ 2 :=
    ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).min continuous_const).pow 2
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsub : ∫ x in (k + 1 / 2 : ℝ)..(k + 1), min (Real.sinc (2 * Real.pi * x)) 0 ^ 2 ≤
      ∫ x in (k : ℝ)..(k + 1), min (Real.sinc (2 * Real.pi * x)) 0 ^ 2 :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (.of_forall fun _ ↦ sq_nonneg _) (hc.intervalIntegrable _ _)
  refine le_trans ?_ hsub
  have e : 1 / (16 * Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2)
      = ∫ x in (k + 1 / 2 : ℝ)..(k + 1),
          (4 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2)⁻¹ * Real.sin (2 * Real.pi * x) ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_sin_two_pi_sq]
    field_simp
    ring
  rw [e]
  refine intervalIntegral.integral_mono_on (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hc.intervalIntegrable _ _) fun x hx ↦ ?_
  have hx0 : 0 < x := by linarith [hx.1]
  have h2x : 2 * Real.pi * x ≠ 0 := by positivity
  have hsin : Real.sin (2 * Real.pi * x) ≤ 0 := by
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * (k + 1 - x))
      (mul_nonneg (by positivity) (by linarith [hx.2]))
      (by nlinarith [hx.1, Real.pi_pos])
    have e' : 2 * Real.pi * (k + 1 - x) = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) - 2 * Real.pi * x := by
      push_cast; ring
    rw [e', Real.sin_nat_mul_two_pi_sub] at h
    linarith
  have hsinc : Real.sinc (2 * Real.pi * x) ≤ 0 := by
    rw [Real.sinc_of_ne_zero h2x]
    exact div_nonpos_of_nonpos_of_nonneg hsin (by positivity)
  rw [min_eq_left hsinc, Real.sinc_of_ne_zero h2x, div_pow, inv_mul_eq_div]
  refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
  have h := pow_le_pow_left₀ hx0.le hx.2 2
  have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2)
  exact le_of_eq_of_le (by ring) h'

private lemma le_integral_min_sinc_sq_line :
    1 / 48 ≤ ∫ x : ℝ, min (Real.sinc (2 * Real.pi * x)) 0 ^ 2 := by
  set n : ℝ → ℝ := fun x ↦ min (Real.sinc (2 * Real.pi * x)) 0 ^ 2 with hn
  have hc : Continuous n :=
    ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).min continuous_const).pow 2
  have hint : Integrable n := by
    refine memLp_sinc_two.integrable_sq.mono' hc.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_le_sq.2 ?_
    rcases le_total (Real.sinc (2 * Real.pi * x)) 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, abs_zero]
      exact abs_nonneg _
  have heven : ∀ x, n (-x) = n x := fun x ↦ by simp only [hn, mul_neg, Real.sinc_neg]
  have hfin : ∀ N : ℕ, 2 * ∑ k ∈ Finset.range N, 1 / (16 * Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2)
      ≤ ∫ x, n x := by
    intro N
    have h1 : ∑ k ∈ Finset.range N, 1 / (16 * Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2)
        ≤ ∫ x in (0 : ℝ)..N, n x := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (f := n) (μ := volume)
        (a := fun k : ℕ ↦ (k : ℝ)) (n := N) fun k _ ↦ hc.intervalIntegrable _ _
      rw [Nat.cast_zero] at h
      rw [← h]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Nat.cast_add_one]
      exact le_integral_min_sinc_sq k
    have h2 : ∫ x in (-N : ℝ)..0, n x = ∫ x in (0 : ℝ)..N, n x := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := N) n
      simp only [heven, neg_zero] at h
      exact h.symm
    have h3 : ∫ x in (-N : ℝ)..N, n x ≤ ∫ x, n x := by
      rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])]
      exact setIntegral_le_integral hint (.of_forall fun _ ↦ sq_nonneg _)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), h2] at h3
    linarith
  have hsum : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using h
  have hlim := ((hsum.mul_left (1 / (16 * Real.pi ^ 2))).tendsto_sum_nat).const_mul 2
  have e : 2 * (1 / (16 * Real.pi ^ 2) * (Real.pi ^ 2 / 6)) = 1 / 48 := by
    field_simp
    ring
  rw [e] at hlim
  exact le_of_tendsto' hlim hfin

/-- **Theorem 2.2.** `C_4 ≤ 2 - 1/12`. -/
theorem pointConst_four_le : pointConst 4 ≤ 2 - 1 / 12 := by
  refine pointConst_le (by norm_num) fun f hf ↦ ?_
  set s : ℝ → ℝ := fun x ↦ Real.sinc (2 * Real.pi * x)
  set sp : ℝ → ℝ := fun x ↦ max (s x) 0 with hsp
  set u : ℝ → ℝ := fun x ↦ ‖f x‖ ^ 2 with hu
  have hfc : Continuous fun x : ℝ ↦ f x :=
    (differentiable_of_mem_PW hf).continuous.comp Complex.continuous_ofReal
  have hum : MemLp u 2 := by
    refine (memLp_two_iff_integrable_sq (hfc.norm.pow 2).aestronglyMeasurable).2 ?_
    refine (integrable_norm_rpow_of_mem_PW (by norm_num : (0 : ℝ) < 4) hf).congr
      (.of_forall fun x ↦ ?_)
    norm_num [hu, ← pow_mul]
  have hsm : MemLp s 2 := memLp_sinc_two
  have hspm : MemLp sp 2 := hsm.pos_part
  have h1 : ∫ x, u x * s x ≤ ∫ x, u x * sp x :=
    integral_mono (hum.integrable_mul hsm) (hum.integrable_mul hspm) fun x ↦
      mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
  have h2 := integral_mul_sq_le (u := u) (v := sp) (fun _ ↦ sq_nonneg _)
    (fun _ ↦ le_max_right _ _) hum hspm
  have h3 : ∫ x, sp x ^ 2 ≤ 1 / 2 - 1 / 48 := by
    have e : (fun x ↦ sp x ^ 2) = fun x ↦ s x ^ 2 - min (s x) 0 ^ 2 := by
      funext x
      rcases le_total (s x) 0 with h | h <;> simp [hsp, h]
    have hmin : MemLp (fun x ↦ min (s x) 0) 2 := by
      have h : (fun x ↦ min (s x) 0) = fun x ↦ s x - sp x := by
        funext x
        have := min_add_max (s x) 0
        simp only [hsp]
        linarith
      rw [h]
      exact hsm.sub hspm
    rw [e, integral_sub hsm.integrable_sq hmin.integrable_sq]
    exact sub_le_sub integral_sinc_two_sq.le le_integral_min_sinc_sq_line
  have h4 : ∫ x, u x ^ 2 = normPow 4 f := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    norm_num [hu, ← pow_mul]
  have h5 : ‖f 0‖ ^ 2 ≤ 2 * ∫ x, u x * sp x := by
    rw [← two_mul_integral_normSq_mul_sinc hf]
    exact mul_le_mul_of_nonneg_left h1 two_pos.le
  have h6 : ‖f 0‖ ^ (4 : ℝ) = (‖f 0‖ ^ 2) ^ 2 := by
    rw [← pow_mul, ← Real.rpow_natCast]
    norm_num
  have h7 : 0 ≤ ∫ x, u x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [h6, ← h4]
  calc (‖f 0‖ ^ 2) ^ 2 ≤ (2 * ∫ x, u x * sp x) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h5 2
    _ = 4 * (∫ x, u x * sp x) ^ 2 := by ring
    _ ≤ 4 * ((∫ x, u x ^ 2) * (1 / 2 - 1 / 48)) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h3 h7)
    _ = (2 - 1 / 12) * ∫ x, u x ^ 2 := by ring

end PointEval
