/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Variation
public import PointEvaluation.GapsAux
public import PointEvaluation.ConvexAux
public import AnalysisToolkit.PaleyWiener.Zeros

/-!
# The argument common to Theorem 5.1, Lemma 5.2 and Theorem 1.5 (a)

The function `ψ = x φ / ((x - a)(x - b))`, the lower bound by Hölder's inequality outside the
doubled interval, and the ingredients of the upper bound: the bound of `Ψ` on `[a, b]`, the product
over the zeros, and the folding of the doubled interval onto `[0, 1/2]`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-! ### The argument common to Theorem 5.1, Lemma 5.2 and Theorem 1.5 (a) -/

/-- The terms of the sequence of positive zeros are zeros. -/
theorem IsZeroSeq.apply_eq_zero (ht : IsZeroSeq φ t) (n : ℕ) : φ (t n : ℂ) = 0 :=
  (ht.2.2.2 _).2 ⟨n, Or.inl rfl⟩

/-- The terms of the sequence of positive zeros are positive. -/
theorem IsZeroSeq.pos (ht : IsZeroSeq φ t) (n : ℕ) : 0 < t n :=
  ht.2.1.trans_le (ht.1.monotone (Nat.zero_le n))

/-- There is no zero between two consecutive terms of the sequence of positive zeros. -/
theorem IsZeroSeq.apply_ne_zero_of_mem_Ioo (ht : IsZeroSeq φ t) {n : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (t n) (t (n + 1))) : φ x ≠ 0 := by
  intro h
  obtain ⟨k, hk | hk⟩ := (ht.2.2.2 _).1 h
  · have hk' : x = t k := Complex.ofReal_injective hk
    have h5 : n < k := ht.1.lt_iff_lt.1 (hk' ▸ hx.1)
    have h6 : k < n + 1 := ht.1.lt_iff_lt.1 (hk' ▸ hx.2)
    omega
  · rw [← Complex.ofReal_neg] at hk
    have hk' : x = -t k := Complex.ofReal_injective hk
    linarith [ht.pos n, ht.pos k, hx.1]

/-- A function of exponential type `π` with `‖f x‖ |x|` bounded for large `x` belongs to `PW²`. -/
theorem mem_PW_two_of_le {ψ : ℂ → ℂ} (hd : Differentiable ℂ ψ)
    (he : AnalysisToolkit.IsExpTypeLE Real.pi ψ) {C R : ℝ}
    (h : ∀ x : ℝ, R ≤ |x| → ‖ψ x‖ * |x| ≤ C) : ψ ∈ PW 2 := by
  have hc : Continuous fun x : ℝ ↦ ψ x := hd.continuous.comp Complex.continuous_ofReal
  set R' := max R 1
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := -R') (b := R')).exists_bound_of_continuousOn hc.continuousOn
  have hbound : ∀ x : ℝ, ‖ψ x‖ ^ 2 ≤ (M ^ 2 * (1 + R' ^ 2) + 2 * C ^ 2) * (1 + x ^ 2)⁻¹ := by
    intro x
    have h1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h1]
    rcases le_or_gt |x| R' with hx | hx
    · have h2 := hM x (abs_le.1 hx)
      have h3 : x ^ 2 ≤ R' ^ 2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      have h4 : ‖ψ x‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have := mul_le_mul h4 (by linarith : 1 + x ^ 2 ≤ 1 + R' ^ 2) h1.le (sq_nonneg M)
      nlinarith [sq_nonneg C]
    · have h2 := h x ((le_max_left _ _).trans hx.le)
      have h3 : 1 ≤ |x| := (le_max_right _ _).trans hx.le
      have h4 : (‖ψ x‖ * |x|) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      rw [mul_pow, sq_abs] at h4
      have h5 : 1 ≤ x ^ 2 := by rw [← sq_abs x]; exact one_le_pow₀ h3
      have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg ‖ψ x‖)
      have h7 : 0 ≤ M ^ 2 * (1 + R' ^ 2) := by positivity
      nlinarith
  refine ⟨hd, he, ?_⟩
  rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine (integrable_inv_one_add_sq.const_mul (M ^ 2 * (1 + R' ^ 2) + 2 * C ^ 2)).mono'
    (hc.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hbound x

/-- A bound `M` of a nonzero function of `PW²` with `M² ≤ ‖ψ‖₂²` (that is, `C_2 = 1`). -/
theorem exists_norm_le_of_mem_PW_two {ψ : ℂ → ℂ} (hψ : ψ ∈ PW 2) {x₀ : ℝ} (hx₀ : ψ x₀ ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ (∀ x : ℝ, ‖ψ x‖ ≤ M) ∧ M ^ 2 ≤ ∫ x : ℝ, ‖ψ x‖ ^ 2 := by
  have h : ∀ x : ℝ, ‖ψ x‖ ≤ √(∫ x : ℝ, ‖ψ x‖ ^ 2) := by
    intro x
    have h := norm_rpow_ofReal_le_pointConst_mul two_pos hψ x
    rw [pointConst_two, one_mul, normPow] at h
    simp only [Real.rpow_two] at h
    exact (le_abs_self _).trans (Real.abs_le_sqrt h)
  have hbdd : BddAbove (range fun x : ℝ ↦ ‖ψ x‖) := ⟨_, forall_mem_range.2 h⟩
  refine ⟨⨆ x : ℝ, ‖ψ x‖, (norm_pos_iff.2 hx₀).trans_le (le_ciSup hbdd x₀), le_ciSup hbdd, ?_⟩
  have h0 : 0 ≤ ⨆ x : ℝ, ‖ψ x‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  exact (Real.le_sqrt h0 (integral_nonneg fun _ ↦ sq_nonneg _)).1 (ciSup_le h)

/-- If an interval carries at most the fraction `Λ` of the energy of `ψ ∈ PW²` and `M² ≤ ‖ψ‖₂²`,
then the complement carries at least `(1 - Λ) M²`. -/
theorem one_sub_mul_sq_le_setIntegral_compl {ψ : ℂ → ℂ} (hψ : ψ ∈ PW 2) {u v Λ M : ℝ}
    (hM : M ^ 2 ≤ ∫ x : ℝ, ‖ψ x‖ ^ 2) (hΛ : Λ ≤ 1)
    (h : ∫ x in Icc u v, ‖ψ x‖ ^ 2 ≤ Λ * ∫ x : ℝ, ‖ψ x‖ ^ 2) :
    (1 - Λ) * M ^ 2 ≤ ∫ x in (Icc u v)ᶜ, ‖ψ x‖ ^ 2 := by
  have hi : Integrable fun x : ℝ ↦ ‖ψ x‖ ^ 2 := by
    simpa only [Real.rpow_two] using integrable_norm_rpow_of_mem_PW two_pos hψ
  have h1 := integral_add_compl (measurableSet_Icc (a := u) (b := v)) hi
  have h2 := mul_le_mul_of_nonneg_left hM (sub_nonneg.2 hΛ)
  linarith

/-- The lower bound: Hölder's inequality outside the interval. -/
theorem one_sub_le_rpow {ψ : ℂ → ℂ} {p Λ M T K : ℝ} (hp : 2 < p)
    {E : Set ℝ} (hM : 0 < M) (hT : 0 < T) (hK : 0 < K) {Ψ H : ℝ → ℝ}
    (hΨ0 : ∀ x, 0 ≤ Ψ x) (hH0 : ∀ x, 0 ≤ H x) (hΨi : IntegrableOn Ψ E) (hHi : IntegrableOn H E)
    (hlow : (1 - Λ) * M ^ 2 ≤ ∫ x in E, ‖ψ x‖ ^ 2)
    (hpt : ∀ᵐ x : ℝ ∂volume.restrict E, ‖ψ x‖ ^ 2 ≤ Ψ x ^ (2 / p) * H x ^ (1 - 2 / p))
    (hΨ : ∫ x in E, Ψ x ≤ M ^ p * T) (hH : ∫ x in E, H x ≤ K) :
    1 - Λ ≤ T ^ (2 / p) * K ^ (1 - 2 / p) := by
  have hp0 : 0 < p := two_pos.trans hp
  have h := integral_le_rpow_mul_rpow (μ := volume.restrict E) (θ := 2 / p)
    (h := fun x ↦ ‖ψ x‖ ^ 2) (by positivity) ((div_le_one hp0).2 hp.le)
    (mul_pos (Real.rpow_pos_of_pos hM p) hT) hK (.of_forall fun _ ↦ sq_nonneg _)
    (.of_forall hΨ0) (.of_forall hH0) hpt hΨi hHi hΨ hH
  have e : (M ^ p * T) ^ (2 / p) = T ^ (2 / p) * M ^ 2 := by
    rw [Real.mul_rpow (by positivity) hT.le, ← Real.rpow_mul hM.le, mul_div_cancel₀ _ hp0.ne',
      Real.rpow_two, mul_comm]
  rw [e, mul_right_comm] at h
  exact le_of_mul_le_mul_right (hlow.trans h) (pow_pos hM 2)

/-- The numerator of `B`. -/
@[expose] noncomputable def kConst (β : ℝ) : ℝ :=
  16 / 3 - 4 * Real.log 3 + β ^ 2 * ((4 + 3 * Real.log 3) / 3)

/-- The constant of (5.7). -/
@[expose] noncomputable def mConst (β : ℝ) : ℝ := 1 / (√(4 - β ^ 2) + 2)

/-- The constant of (5.7) is positive. -/
theorem mConst_pos (β : ℝ) : 0 < mConst β :=
  one_div_pos.2 (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) two_pos)

/-- The numerator of `B` is positive. -/
theorem kConst_pos (β : ℝ) : 0 < kConst β := by
  have h1 := Real.log_three_lt_d9
  have h2 := Real.log_three_gt_d9
  unfold kConst
  exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (by linarith))

/-- `Ψ` is nonnegative. -/
theorem psiFun_nonneg (p : ℝ) (φ : ℂ → ℂ) (a b x : ℝ) : 0 ≤ psiFun p φ a b x :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- `Ψ = |ψ|^p v`, where `ψ = x φ / ((x - a)(x - b))`. -/
private theorem psiFun_eq {p a b x y : ℝ} (hxa : x ≠ a) (hxb : x ≠ b) (hx : x ≠ 0)
    (hy : y = |x| * ‖φ x‖ / (|x - a| * |x - b|)) :
    psiFun p φ a b x = y ^ p * ((|x - a| * |x - b|) ^ (p - 1) / |x| ^ (p - 2)) := by
  have h1 : 0 < |x - a| * |x - b| :=
    mul_pos (abs_pos.2 (sub_ne_zero.2 hxa)) (abs_pos.2 (sub_ne_zero.2 hxb))
  have h2 : 0 < |x| := abs_pos.2 hx
  rw [psiFun, hy, Real.div_rpow (by positivity) h1.le, Real.mul_rpow h2.le (norm_nonneg _),
    Real.rpow_sub h1, Real.rpow_sub h2, Real.rpow_one, Real.rpow_two, sq_abs]
  have h3 : (|x - a| * |x - b|) ^ p ≠ 0 := (Real.rpow_pos_of_pos h1 _).ne'
  have h4 : |x| ^ p ≠ 0 := (Real.rpow_pos_of_pos h2 _).ne'
  have h5 : |x - a| ≠ 0 := (abs_pos.2 (sub_ne_zero.2 hxa)).ne'
  have h6 : |x - b| ≠ 0 := (abs_pos.2 (sub_ne_zero.2 hxb)).ne'
  field_simp

/-- The upper bound of `Ψ` on `[a, b]`. -/
theorem psiFun_le {p a b β M : ℝ} (hp : 2 < p) (ha : 0 < a) (hab : a < b) (hβ : β ^ 2 ≤ 4)
    (hβμ : (b - a) / ((a + b) / 2) ≤ β) (hM : 0 ≤ M)
    (hψ : ∀ x : ℝ, x ≠ a → x ≠ b → |x| * ‖φ x‖ / (|x - a| * |x - b|) ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) :
    psiFun p φ a b x ≤ M ^ p * ((b - a) ^ (2 * p - 2) * ((a + b) / 2) ^ (2 - p) *
      mConst β ^ (p - 2)) * (1 / 4 - ((x - (a + b) / 2) / (b - a)) ^ 2) := by
  set δ := b - a with hδ
  set μ := (a + b) / 2 with hμ
  set s := (x - μ) / δ with hs
  have hδ0 : 0 < δ := sub_pos.2 hab
  have hμ0 : 0 < μ := by rw [hμ]; linarith
  have hxs : x = μ + δ * s := by rw [hs]; field_simp; ring
  have hxa : x - a = δ * (1 / 2 + s) := by rw [hxs, hδ, hμ]; ring
  have hxb : b - x = δ * (1 / 2 - s) := by rw [hxs, hδ, hμ]; ring
  have hs1 : 0 ≤ 1 / 2 + s :=
    nonneg_of_mul_nonneg_right (hxa ▸ sub_nonneg.2 hx.1) hδ0
  have hs2 : 0 ≤ 1 / 2 - s :=
    nonneg_of_mul_nonneg_right (hxb ▸ sub_nonneg.2 hx.2) hδ0
  have hq : 1 / 4 - s ^ 2 = (1 / 2 + s) * (1 / 2 - s) := by ring
  have hq0 : 0 ≤ 1 / 4 - s ^ 2 := hq ▸ mul_nonneg hs1 hs2
  have hR : 0 ≤ M ^ p * (δ ^ (2 * p - 2) * μ ^ (2 - p) * mConst β ^ (p - 2)) *
      (1 / 4 - s ^ 2) := by
    have := mConst_pos β
    positivity
  rcases eq_or_lt_of_le hx.1 with h1 | h1
  · rw [psiFun, ← h1, sub_self, abs_zero, zero_mul, div_zero]
    exact hR
  rcases eq_or_lt_of_le hx.2 with h2 | h2
  · rw [psiFun, h2, sub_self, abs_zero, mul_zero, div_zero]
    exact hR
  have hx0 : 0 < x := ha.trans h1
  have hqpos : 0 < 1 / 4 - s ^ 2 := by
    rw [hq]
    refine mul_pos (pos_of_mul_pos_right (hxa ▸ sub_pos.2 h1) hδ0.le)
      (pos_of_mul_pos_right (hxb ▸ sub_pos.2 h2) hδ0.le)
  have habs : |x - a| * |x - b| = δ ^ 2 * (1 / 4 - s ^ 2) := by
    rw [abs_sub_comm x b, abs_of_pos (sub_pos.2 h1), abs_of_pos (sub_pos.2 h2), hxa, hxb, hq]
    ring
  -- (5.7)
  have h57 : (1 / 4 - s ^ 2) / x ≤ mConst β / μ := by
    have : |s| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h3 : 1 / 4 - s ^ 2 ≤ mConst β * (1 - δ / μ * |s|) := by
      have h4 := quarter_sub_sq_le hβ |s|
      rw [sq_abs] at h4
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ (mConst_pos β).le)
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hβμ (abs_nonneg _)) _
    have h5 : μ * (1 - δ / μ * |s|) ≤ x := by
      have : μ * (1 - δ / μ * |s|) = μ - δ * |s| := by field_simp
      rw [this, hxs]
      nlinarith [neg_abs_le s]
    rw [div_le_div_iff₀ hx0 hμ0]
    calc (1 / 4 - s ^ 2) * μ ≤ mConst β * (1 - δ / μ * |s|) * μ :=
          mul_le_mul_of_nonneg_right h3 hμ0.le
      _ = mConst β * (μ * (1 - δ / μ * |s|)) := by ring
      _ ≤ mConst β * x := mul_le_mul_of_nonneg_left h5 (mConst_pos β).le
  rw [psiFun_eq h1.ne' h2.ne hx0.ne' rfl]
  have hy := Real.rpow_le_rpow (by positivity) (hψ x h1.ne' h2.ne) (by linarith : (0 : ℝ) ≤ p)
  refine (mul_le_mul_of_nonneg_right hy (by positivity)).trans ?_
  rw [mul_assoc (M ^ p)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [habs, abs_of_pos hx0]
  have h6 := Real.rpow_le_rpow (div_nonneg hq0 hx0.le) h57 (by linarith : (0 : ℝ) ≤ p - 2)
  rw [Real.div_rpow hq0 hx0.le, Real.div_rpow (mConst_pos β).le hμ0.le] at h6
  have e1 : (δ ^ 2 * (1 / 4 - s ^ 2)) ^ (p - 1) =
      δ ^ (2 * p - 2) * ((1 / 4 - s ^ 2) ^ (p - 2) * (1 / 4 - s ^ 2)) := by
    rw [Real.mul_rpow (sq_nonneg _) hq0, ← Real.rpow_natCast_mul hδ0.le,
      show ((2 : ℕ) : ℝ) * (p - 1) = 2 * p - 2 by push_cast; ring,
      show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one hqpos.ne']
  have e2 : μ ^ (2 - p) = (μ ^ (p - 2))⁻¹ := by
    rw [← Real.rpow_neg hμ0.le, neg_sub]
  rw [e1, e2]
  have h7 := mul_le_mul_of_nonneg_left h6
    (show 0 ≤ δ ^ (2 * p - 2) * (1 / 4 - s ^ 2) by positivity)
  refine le_of_eq_of_le ?_ (h7.trans_eq ?_)
  · ring
  · ring

/-- The orthogonality relation of Lemma 3.3 (b), in terms of `Ψ`. -/
theorem integral_psiFun_compl (hp : 0 < p) (hφ : IsExtremal p φ) {a b : ℝ} (hab : a < b)
    (ha : φ a = 0) (hb : φ b = 0) :
    Integrable (psiFun p φ a b) ∧
      ∫ x in (Icc a b)ᶜ, psiFun p φ a b x = ∫ x in Icc a b, psiFun p φ a b x := by
  obtain ⟨hi, h0⟩ := hφ.integral_mul_sq_div_eq_zero hp ha hb hab.ne
  set g : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ p * (x ^ 2 / ((x - a) * (x - b))) with hg
  have habs : psiFun p φ a b = fun x ↦ |g x| := by
    ext x
    rw [hg, psiFun]
    simp only [abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (φ x)) p),
      abs_of_nonneg (sq_nonneg x), mul_div_assoc]
  rw [habs]
  refine ⟨hi.abs, setIntegral_compl_abs_eq measurableSet_Icc hi h0 (fun x hx ↦ ?_) fun x hx ↦ ?_⟩
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx.1) (sub_nonpos.2 hx.2)))
  · refine mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) ?_)
    rcases not_and_or.1 hx with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [not_le.1 h]) (by linarith [not_le.1 h])
    · exact mul_nonneg (by linarith [not_le.1 h]) (by linarith [not_le.1 h])

/-- The algebra of the constants. -/
private theorem rpow_mul_rpow_eq {p δ μ m k C : ℝ} (hp : 2 < p) (hδ : 0 < δ) (hμ : 0 < μ)
    (hm : 0 < m) (hk : 0 < k) (hC : 0 < C) :
    (δ ^ (2 * p - 1) * μ ^ (2 - p) * m ^ (p - 2) * C) ^ (2 / p) *
        ((3 * δ ^ 2 / 4) ^ (-(2 / (p - 2))) * (μ ^ 2 * (δ ^ 3)⁻¹ * k)) ^ (1 - 2 / p) =
      δ * (4 * C / 3) ^ (2 / p) * (k * m ^ 2) ^ (1 - 2 / p) := by
  have hp0 : p ≠ 0 := by positivity
  have hp2 : p - 2 ≠ 0 := (sub_pos.2 hp).ne'
  refine Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity)) ?_
  have e1 : Real.log (3 * δ ^ 2 / 4) = Real.log 3 + 2 * Real.log δ - Real.log 4 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Nat.cast_ofNat]
  have e2 : Real.log (4 * C / 3) = Real.log 4 + Real.log C - Real.log 3 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hC.ne']
  have h1 : (3 * δ ^ 2 / 4) ^ (-(2 / (p - 2))) ≠ 0 := (by positivity : (0 : ℝ) < _).ne'
  have h2 : μ ^ 2 * (δ ^ 3)⁻¹ * k ≠ 0 := (by positivity : (0 : ℝ) < _).ne'
  have : δ ^ (2 * p - 1) * μ ^ (2 - p) * m ^ (p - 2) * C ≠ 0 :=
    (by positivity : (0 : ℝ) < _).ne'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_mul h1 h2, Real.log_rpow (by positivity), e1, e2,
    Real.log_mul (by positivity) hC.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hδ, Real.log_rpow hμ,
    Real.log_rpow hm, Real.log_mul (by positivity) hk.ne', Real.log_mul (by positivity)
      (by positivity), Real.log_inv, Real.log_pow, Real.log_pow, Real.log_mul hk.ne'
      (by positivity), Real.log_pow]
  push_cast
  field_simp
  ring

/-- The integral of `x² / ((x - a)² (x - b)²)` outside the doubled interval. -/
private theorem integral_compl_sq_div {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IntegrableOn (fun x ↦ x ^ 2 / ((x - a) * (x - b)) ^ 2)
        (Icc ((a + b) / 2 - (b - a)) ((a + b) / 2 + (b - a)))ᶜ ∧
      ∫ x in (Icc ((a + b) / 2 - (b - a)) ((a + b) / 2 + (b - a)))ᶜ,
          x ^ 2 / ((x - a) * (x - b)) ^ 2 =
        ((a + b) / 2) ^ 2 * ((b - a) ^ 3)⁻¹ * kConst ((b - a) / ((a + b) / 2)) := by
  set δ := b - a with hδ
  set μ := (a + b) / 2 with hμ
  have hδ0 : 0 < δ := sub_pos.2 hab
  have ea : a = μ - δ / 2 := by rw [hμ, hδ]; ring
  have eb : b = μ + δ / 2 := by rw [hμ, hδ]; ring
  set g : ℝ → ℝ := fun x ↦ x ^ 2 / ((x - a) * (x - b)) ^ 2 with hg
  have eg : ∀ y : ℝ, g (μ + δ * y) = (μ + δ * y) ^ 2 / (δ ^ 4 * (y ^ 2 - 1 / 4) ^ 2) := by
    intro y
    simp only [hg]
    rw [show (μ + δ * y - a) * (μ + δ * y - b) = δ ^ 2 * (y ^ 2 - 1 / 4) by rw [ea, eb]; ring]
    ring
  have eg' : ∀ y : ℝ, g (μ - δ * y) = (μ - δ * y) ^ 2 / (δ ^ 4 * (y ^ 2 - 1 / 4) ^ 2) := by
    intro y
    simp only [hg]
    rw [show (μ - δ * y - a) * (μ - δ * y - b) = δ ^ 2 * (y ^ 2 - 1 / 4) by rw [ea, eb]; ring]
    ring
  obtain ⟨hi, hv⟩ := integral_Ioi_one_div_sq (2 * μ ^ 2) (2 * δ ^ 2) (by positivity)
    (by positivity)
  have hsum : ∀ y : ℝ, g (μ + δ * y) + g (μ - δ * y) =
      (δ ^ 4)⁻¹ * ((2 * μ ^ 2 + 2 * δ ^ 2 * y ^ 2) / (y ^ 2 - 1 / 4) ^ 2) := by
    intro y
    rw [eg, eg']
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hsumi : IntegrableOn (fun y ↦ g (μ + δ * y) + g (μ - δ * y)) (Ioi 1) := by
    simp only [hsum]
    exact hi.const_mul _
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hgm : Measurable g := by rw [hg]; fun_prop
  have h1 : IntegrableOn (fun y ↦ g (μ + δ * y)) (Ioi 1) := by
    refine hsumi.mono' (hgm.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hg0 _)]
    exact le_add_of_nonneg_right (hg0 _)
  have h2 : IntegrableOn (fun y ↦ g (μ - δ * y)) (Ioi 1) := by
    refine hsumi.mono' (hgm.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hg0 _)]
    exact le_add_of_nonneg_left (hg0 _)
  obtain ⟨h3, h4⟩ := integral_compl_Icc hδ0 h1 h2
  refine ⟨h3, h4.trans ?_⟩
  simp only [hsum]
  have hμ0 : μ ≠ 0 := by
    have : 0 < μ := by rw [hμ]; linarith
    exact this.ne'
  rw [integral_const_mul, hv, kConst]
  field_simp
  ring

/-- The common argument of Theorem 5.1 (b) and Lemma 5.2: an upper bound of `∫_{ℝ∖J} Ψ` gives an
upper bound of `1 - Λ`. -/
theorem one_sub_le_of_upper (hp : 2 < p) {a b β Λ M C : ℝ} {ψ : ℂ → ℂ} (ha : 0 < a)
    (hab : a < b) (hψm : ψ ∈ PW 2)
    (hψ : ∀ x : ℝ, x ≠ a → x ≠ b → ‖ψ x‖ = |x| * ‖φ x‖ / (|x - a| * |x - b|))
    (hΨi : Integrable (psiFun p φ a b)) (hM : 0 < M) (hM2 : M ^ 2 ≤ ∫ x : ℝ, ‖ψ x‖ ^ 2)
    (hΛ : Λ ≤ 1)
    (hconc : ∫ x in Icc ((a + b) / 2 - (b - a)) ((a + b) / 2 + (b - a)), ‖ψ x‖ ^ 2 ≤
      Λ * ∫ x : ℝ, ‖ψ x‖ ^ 2)
    (hβμ : (b - a) / ((a + b) / 2) ≤ β) (hC : 0 < C)
    (hup : ∫ x in (Icc ((a + b) / 2 - (b - a)) ((a + b) / 2 + (b - a)))ᶜ, psiFun p φ a b x ≤
      M ^ p * ((b - a) ^ (2 * p - 1) * ((a + b) / 2) ^ (2 - p) * mConst β ^ (p - 2) * C)) :
    1 - Λ ≤ (b - a) * (4 * C / 3) ^ (2 / p) * (kConst β * mConst β ^ 2) ^ (1 - 2 / p) := by
  set δ := b - a with hδ
  set μ := (a + b) / 2 with hμ
  have hδ0 : 0 < δ := sub_pos.2 hab
  have hμ0 : 0 < μ := by rw [hμ]; linarith
  have hp2 : 0 < p - 2 := sub_pos.2 hp
  set E : Set ℝ := (Icc (μ - δ) (μ + δ))ᶜ with hE
  set c₀ : ℝ := (3 * δ ^ 2 / 4) ^ (-(2 / (p - 2))) with hc₀
  set H : ℝ → ℝ := fun x ↦ c₀ * (x ^ 2 / ((x - a) * (x - b)) ^ 2) with hH
  obtain ⟨hHi, hHv⟩ := integral_compl_sq_div ha hab
  rw [← hμ, ← hδ, ← hE] at hHi hHv
  have hc₀0 : 0 < c₀ := by positivity
  have hm := mConst_pos β
  have hk := kConst_pos β
  have hkle : kConst (δ / μ) ≤ kConst β := by
    have h1 := Real.log_three_gt_d9
    unfold kConst
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hβμ 2) (by linarith)) _
  have hmain := one_sub_le_rpow (ψ := ψ) (p := p) (Λ := Λ) (M := M) (E := E) (Ψ := psiFun p φ a b)
    (H := H) (T := δ ^ (2 * p - 1) * μ ^ (2 - p) * mConst β ^ (p - 2) * C)
    (K := c₀ * (μ ^ 2 * (δ ^ 3)⁻¹ * kConst β)) hp hM
    (by positivity) (by positivity) (psiFun_nonneg p φ a b)
    (fun x ↦ mul_nonneg hc₀0.le (div_nonneg (sq_nonneg _) (sq_nonneg _))) hΨi.integrableOn
    (hHi.const_mul c₀) ?_ ?_ hup ?_
  · rw [hc₀, rpow_mul_rpow_eq hp hδ0 hμ0 hm hk hC] at hmain
    exact hmain
  · exact one_sub_mul_sq_le_setIntegral_compl hψm hM2 hΛ hconc
  · rw [ae_restrict_iff' measurableSet_Icc.compl]
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx0 hxE
    have hxa : x ≠ a := by
      rintro rfl
      exact hxE ⟨by rw [hμ, hδ]; linarith, by rw [hμ, hδ]; linarith⟩
    have hxb : x ≠ b := by
      rintro rfl
      exact hxE ⟨by rw [hμ, hδ]; linarith, by rw [hμ, hδ]; linarith⟩
    set q := |x - a| * |x - b| with hq
    have hq0 : 0 < q := mul_pos (abs_pos.2 (sub_ne_zero.2 hxa)) (abs_pos.2 (sub_ne_zero.2 hxb))
    have hqle : 3 * δ ^ 2 / 4 ≤ q := by
      have h3 : (x - a) * (x - b) = (x - μ) ^ 2 - δ ^ 2 / 4 := by rw [hμ, hδ]; ring
      rw [hq, ← abs_mul, h3]
      exact three_mul_sq_div_four_le_abs hδ0.le hxE
    have hx' : 0 < |x| := abs_pos.2 hx0
    set v := q ^ (p - 1) / |x| ^ (p - 2) with hv
    have hv0 : 0 < v := by positivity
    have hΨ : psiFun p φ a b x = ‖ψ x‖ ^ p * v := psiFun_eq hxa hxb hx0 (hψ x hxa hxb)
    rw [hΨ]
    refine sq_le_rpow_mul_rpow hp (norm_nonneg _) hv0 ?_
    have e1 : v ^ (-(2 / (p - 2))) = x ^ 2 / q ^ 2 * q ^ (-(2 / (p - 2))) := by
      rw [hv, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hq0.le,
        ← Real.rpow_mul hx'.le,
        show (p - 2) * -(2 / (p - 2)) = -2 by field_simp,
        show (p - 1) * -(2 / (p - 2)) = -(2 / (p - 2)) + -2 by field_simp; ring,
        Real.rpow_add hq0, Real.rpow_neg hq0.le 2, Real.rpow_neg hx'.le 2, Real.rpow_two,
        Real.rpow_two, sq_abs]
      simp only [div_inv_eq_mul]
      ring
    have e2 : q ^ 2 = ((x - a) * (x - b)) ^ 2 := by rw [hq, ← abs_mul, sq_abs]
    rw [e1, e2, mul_comm (x ^ 2 / _)]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (sq_nonneg _) (sq_nonneg _))
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hqle
      (neg_nonpos.2 (div_nonneg two_pos.le hp2.le))
  · rw [hH, integral_const_mul, hHv]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkle (by positivity)) hc₀0.le

/-- The function `ψ = x φ / ((x - a)(x - b))` of Theorem 5.1 and Lemma 5.2. -/
theorem exists_psi (hp : 0 < p) (hφ : IsExtremal p φ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    ∃ ψ : ℂ → ℂ, ψ ∈ PW 2 ∧
      (∀ x : ℝ, x ≠ a → x ≠ b → ‖ψ x‖ = |x| * ‖φ x‖ / (|x - a| * |x - b|)) ∧
      ∃ M : ℝ, 0 < M ∧ (∀ x : ℝ, ‖ψ x‖ ≤ M) ∧ M ^ 2 ≤ ∫ x : ℝ, ‖ψ x‖ ^ 2 := by
  set g := dslope φ (a : ℂ) with hg
  have hgm : g ∈ PW p := AnalysisToolkit.dslope_mem_paleyWienerLp hφ.1 hφa
  have hgv : ∀ z : ℂ, z ≠ a → g z = φ z / (z - a) := fun z hz ↦ by
    rw [hg, dslope_of_ne _ hz, slope_def_field, hφa, sub_zero]
  have hgb : g b = 0 := by
    rw [hgv _ (by exact_mod_cast hab.ne'), hφb, zero_div]
  set ψ : ℂ → ℂ := fun z ↦ (z - 0) * dslope g b z with hψ
  have hψm : ψ ∈ PW p := AnalysisToolkit.sub_mul_dslope_mem_paleyWienerLp hgm hgb 0
  have hψv : ∀ x : ℝ, x ≠ a → x ≠ b →
      ‖ψ x‖ = |x| * ‖φ x‖ / (|x - a| * |x - b|) := by
    intro x hxa hxb
    have h1 : (x : ℂ) ≠ a := by exact_mod_cast hxa
    have h2 : (x : ℂ) ≠ b := by exact_mod_cast hxb
    simp only [hψ, sub_zero]
    rw [dslope_of_ne _ h2, slope_def_field, hgb, sub_zero, hgv _ h1]
    simp only [norm_mul, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hψ2 : ψ ∈ PW 2 := by
    refine mem_PW_two_of_le hψm.1 hψm.2.1 (C := 4) (R := 2 * b) fun x hx ↦ ?_
    have hb : 0 < b := ha.trans hab
    have h1 : |x| / 2 ≤ |x - a| := by
      have := abs_sub_abs_le_abs_sub x a
      rw [abs_of_pos ha] at this
      linarith
    have h2 : |x| / 2 ≤ |x - b| := by
      have := abs_sub_abs_le_abs_sub x b
      rw [abs_of_pos hb] at this
      linarith
    have hx0 : 0 < |x| := by linarith
    have hxa : x ≠ a := by
      rintro rfl
      rw [abs_of_pos ha] at hx
      linarith
    have hxb : x ≠ b := by
      rintro rfl
      rw [abs_of_pos hb] at hx
      linarith
    have hq : 0 < |x - a| * |x - b| := mul_pos (by linarith) (by linarith)
    rw [hψv x hxa hxb, div_mul_eq_mul_div, div_le_iff₀ hq]
    have h3 := mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left (hφ.norm_ofReal_le_one hp x) (mul_nonneg hx0.le hx0.le)
    nlinarith only [h3, h4]
  refine ⟨ψ, hψ2, hψv, ?_⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, ψ x₀ ≠ 0 := by
    have hc : ContinuousAt (fun x : ℝ ↦ φ x) 0 :=
      (hφ.1.1.continuous.comp Complex.continuous_ofReal).continuousAt
    have h1 : ∀ᶠ x : ℝ in 𝓝 0, φ x ≠ 0 :=
      hc.eventually_ne (by rw [Complex.ofReal_zero, hφ.2.1]; exact one_ne_zero)
    have h2 : ∀ᶠ x : ℝ in 𝓝 0, x < a := eventually_lt_nhds ha
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := (((h1.and h2).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
    refine ⟨x, fun h ↦ ?_⟩
    have hx0 : 0 < x := hx3
    have h3 := hψv x hx2.ne (hx2.trans hab).ne
    rw [h, norm_zero] at h3
    refine (div_pos (mul_pos (abs_pos.2 hx0.ne') (norm_pos_iff.2 hx1)) (mul_pos
      (abs_pos.2 (sub_ne_zero.2 hx2.ne)) (abs_pos.2 (sub_ne_zero.2 (hx2.trans hab).ne)))).ne h3
  exact exists_norm_le_of_mem_PW_two hψ2 hx₀

/-- The symmetrized product over the zeros, ordered by their moduli. -/
theorem tendsto_prod_zeros (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t)
    {μ : ℝ} (hμ : φ μ ≠ 0) (y : ℝ) :
    Tendsto (fun N ↦ (∏ k ∈ Finset.range N, (1 - y ^ 2 / (μ - t k) ^ 2)) *
        ∏ k ∈ Finset.range N, (1 - y ^ 2 / (μ + t k) ^ 2)) atTop
      (𝓝 ((φ (μ - y : ℝ)).re * (φ (μ + y : ℝ)).re / (φ μ).re ^ 2)) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hreal : ∀ x : ℝ, φ x = ((φ x).re : ℂ) := fun x ↦ (ofReal_re_apply hp0 hφ x).symm
  have h := hasProd_symmetrization hφ.1.1 hφ.1.2.1
    (fun z hz ↦ hφ.im_eq_zero_of_apply_eq_zero hp0 hz) hμ (y : ℂ)
  have hz1 : ∀ k, (t k) ∈ realZeros φ := fun k ↦ ht.apply_eq_zero k
  have hz2 : ∀ k, (-t k) ∈ realZeros φ := fun k ↦ by
    change φ ((-t k : ℝ) : ℂ) = 0
    rw [Complex.ofReal_neg]
    exact (ht.2.2.2 _).2 ⟨k, Or.inr rfl⟩
  set e : ℕ ⊕ ℕ → realZeros φ :=
    Sum.elim (fun k ↦ ⟨t k, hz1 k⟩) (fun k ↦ ⟨-t k, hz2 k⟩) with he
  have hinj : Function.Injective e := by
    rintro (i | i) (j | j) hij <;> have := congrArg Subtype.val hij <;>
      simp only [he, Sum.elim_inl, Sum.elim_inr] at this
    · rw [ht.1.injective this]
    · linarith [ht.pos i, ht.pos j]
    · linarith [ht.pos i, ht.pos j]
    · rw [ht.1.injective (neg_injective this)]
  have hsurj : Function.Surjective e := by
    rintro ⟨x, hx⟩
    obtain ⟨k, hk | hk⟩ := (ht.2.2.2 _).1 hx
    · exact ⟨Sum.inl k, Subtype.ext (Complex.ofReal_injective hk).symm⟩
    · rw [← Complex.ofReal_neg] at hk
      exact ⟨Sum.inr k, Subtype.ext (Complex.ofReal_injective hk).symm⟩
  have h' := (Equiv.ofBijective e ⟨hinj, hsurj⟩).hasProd_iff.2 h
  have hS : Tendsto (fun N ↦ (Finset.range N).disjSum (Finset.range N)) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun m n hmn ↦ Finset.disjSum_mono
      (Finset.range_mono hmn) (Finset.range_mono hmn)) fun k ↦ ?_
    rcases k with k | k
    · exact ⟨k + 1, Finset.inl_mem_disjSum.2 (Finset.self_mem_range_succ k)⟩
    · exact ⟨k + 1, Finset.inr_mem_disjSum.2 (Finset.self_mem_range_succ k)⟩
  have hmult : ∀ x : ℝ, φ x = 0 → analyticOrderNatAt φ x = 1 := by
    intro x hx
    have h1 := (hφ.1.1.analyticAt (x : ℂ)).analyticOrderAt_sub_eq_one_of_deriv_ne_zero
      (hφ.deriv_ne_zero hp hx)
    simp only [hx, sub_zero] at h1
    rw [analyticOrderNatAt, h1, ENat.toNat_one]
  have h'' := Tendsto.comp h' hS
  have e1 : φ (μ - y : ℂ) * φ (μ + y : ℂ) / φ μ ^ 2 =
      (((φ (μ - y : ℝ)).re * (φ (μ + y : ℝ)).re / (φ μ).re ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, ← hreal, ← hreal, ← hreal]
  rw [e1] at h''
  refine Filter.tendsto_ofReal_iff.1 (h''.congr fun N ↦ ?_)
  rw [Function.comp_apply, Finset.prod_disjSum]
  push_cast
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Function.comp_apply, Equiv.ofBijective_apply, he, Sum.elim_inl]
    rw [hmult _ (hz1 k), pow_one]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Function.comp_apply, Equiv.ofBijective_apply, he, Sum.elim_inr]
    rw [hmult _ (hz2 k), pow_one, Complex.ofReal_neg, sub_neg_eq_add]

/-- The regrouping of the product: the zeros of `ψ` on the two sides of `μ`. -/
theorem prod_regroup (Fp Fm R L : ℕ → ℝ) {c d : ℝ} {n : ℕ} (hn : Fp n = c)
    (hn1 : Fp (n + 1) = c) (hR : ∀ j, Fp (n + 2 + j) = R j) (hL1 : ∀ k < n, L (n - 1 - k) = Fp k)
    (hL2 : L n = d) (hL3 : ∀ k, L (n + 1 + k) = Fm k) (N : ℕ) :
    ((∏ k ∈ Finset.range (n + 2 + N), Fp k) * ∏ k ∈ Finset.range (n + 2 + N), Fm k) * d =
      c ^ 2 * ((∏ j ∈ Finset.range N, R j) * ∏ j ∈ Finset.range (N + (2 * n + 3)), L j) := by
  have h1 : ∏ k ∈ Finset.range n, Fp k = ∏ k ∈ Finset.range n, L k := by
    rw [← Finset.prod_range_reflect L n]
    exact Finset.prod_congr rfl fun k hk ↦ (hL1 k (Finset.mem_range.1 hk)).symm
  have h2 : ∏ k ∈ Finset.range (n + 2 + N), Fp k =
      (∏ k ∈ Finset.range n, L k) * c ^ 2 * ∏ j ∈ Finset.range N, R j := by
    rw [Finset.prod_range_add, Finset.prod_range_succ, Finset.prod_range_succ, h1, hn, hn1]
    simp only [hR]
    ring
  have h3 : ∏ j ∈ Finset.range (N + (2 * n + 3)), L j =
      (∏ k ∈ Finset.range n, L k) * d * ∏ k ∈ Finset.range (n + 2 + N), Fm k := by
    rw [show N + (2 * n + 3) = (n + 1) + (n + 2 + N) by ring, Finset.prod_range_add,
      Finset.prod_range_succ, hL2]
    simp only [hL3]
  rw [h2, h3]
  ring

/-- The comparison of one factor of the product with the factor of `G_α`. -/
theorem factor_compare {δ δ₀ d a x : ℝ} (hδ : 0 ≤ δ) (hδ₀ : 0 < δ₀) (ha : 0 < a)
    (hd : δ₀ * a ≤ d) (hx : x ≤ 1 / 2) (hx0 : 0 ≤ x) :
    (1 - (δ / δ₀ * (1 - x)) ^ 2 / a ^ 2) * (1 - (δ * x) ^ 2 / d ^ 2) ≤
      (1 - (δ * (1 - x)) ^ 2 / d ^ 2) * (1 - (δ / δ₀ * x) ^ 2 / a ^ 2) := by
  have hda : 0 < δ₀ * a := mul_pos hδ₀ ha
  have : 0 < d := hda.trans_le hd
  have e : ∀ z : ℝ, (δ / δ₀ * z) ^ 2 / a ^ 2 = (δ * z) ^ 2 * ((δ₀ * a) ^ 2)⁻¹ := fun z ↦ by
    field_simp
  have hDE : (d ^ 2)⁻¹ ≤ ((δ₀ * a) ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos hda 2) (pow_le_pow_left₀ hda.le hd 2)
  rw [e, e, div_eq_mul_inv, div_eq_mul_inv]
  have key : 0 ≤ (((δ₀ * a) ^ 2)⁻¹ - (d ^ 2)⁻¹) * ((δ * (1 - x)) ^ 2 - (δ * x) ^ 2) :=
    mul_nonneg (sub_nonneg.2 hDE) (sub_nonneg.2 (pow_le_pow_left₀ (mul_nonneg hδ hx0)
      (mul_le_mul_of_nonneg_left (by linarith) hδ) 2))
  linear_combination key

/-- The product of `Ψ` at two points symmetric with respect to the middle of `[a, b]`. -/
theorem psiFun_mul_psiFun {p a b y f0 H c e : ℝ} (hab : a < b)
    (hc : c = 1 - 4 * y ^ 2 / (b - a) ^ 2) (hc0 : c ≠ 0)
    (he : e = 1 - y ^ 2 / ((a + b) / 2) ^ 2) (he0 : 0 < e) (hμ : 0 < (a + b) / 2) (hH : 0 ≤ H)
    (hf : ‖φ ((a + b) / 2 - y : ℝ)‖ * ‖φ ((a + b) / 2 + y : ℝ)‖ = f0 ^ 2 * (H * c ^ 2 / e)) :
    psiFun p φ a b ((a + b) / 2 - y) * psiFun p φ a b ((a + b) / 2 + y) =
      ((f0 ^ 2) ^ p * (16 * ((a + b) / 2) ^ 4 / (b - a) ^ 4)) *
        (H ^ p * |c| ^ (2 * p - 2) * e ^ (2 - p)) := by
  set δ := b - a with hδ
  set μ := (a + b) / 2 with hμ'
  have hδ0 : 0 < δ := sub_pos.2 hab
  have h1 : |μ - y - a| * |μ - y - b| = δ ^ 2 / 4 * |c| := by
    rw [← abs_mul, show (μ - y - a) * (μ - y - b) = -(δ ^ 2 / 4) * c by
      rw [hc, hμ', hδ]; have : b - a ≠ 0 := hδ0.ne'; field_simp; ring,
      abs_mul, abs_neg, abs_of_pos (by positivity : 0 < δ ^ 2 / 4)]
  have h2 : |μ + y - a| * |μ + y - b| = δ ^ 2 / 4 * |c| := by
    rw [← abs_mul, show (μ + y - a) * (μ + y - b) = -(δ ^ 2 / 4) * c by
      rw [hc, hμ', hδ]; have : b - a ≠ 0 := hδ0.ne'; field_simp; ring,
      abs_mul, abs_neg, abs_of_pos (by positivity : 0 < δ ^ 2 / 4)]
  have h3 : (μ - y) ^ 2 * (μ + y) ^ 2 = μ ^ 4 * e ^ 2 := by
    rw [he]; field_simp; ring
  have hc' : 0 < |c| := abs_pos.2 hc0
  have h4 : (f0 ^ 2 * (H * c ^ 2 / e)) ^ p =
      (f0 ^ 2) ^ p * (H ^ p * (|c| ^ (2 * p - 2) * |c| ^ 2) / (e ^ (p - 2) * e ^ 2)) := by
    rw [Real.mul_rpow (sq_nonneg _) (by positivity), Real.div_rpow (by positivity) he0.le,
      Real.mul_rpow hH (sq_nonneg _), ← sq_abs c, ← Real.rpow_natCast_mul hc'.le,
      ← Real.rpow_add_natCast hc'.ne', ← Real.rpow_add_natCast he0.ne']
    push_cast
    rw [show 2 * p - 2 + 2 = 2 * p by ring, show p - 2 + 2 = p by ring]
  have e2 : e ^ (2 - p) = (e ^ (p - 2))⁻¹ := by rw [← Real.rpow_neg he0.le, neg_sub]
  have h5 : psiFun p φ a b (μ - y) * psiFun p φ a b (μ + y) =
      (‖φ (μ - y : ℝ)‖ * ‖φ (μ + y : ℝ)‖) ^ p * ((μ - y) ^ 2 * (μ + y) ^ 2) /
        (δ ^ 2 / 4 * |c|) ^ 2 := by
    rw [psiFun, psiFun, h1, h2, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    ring_nf
  have h6 : e ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos he0 _).ne'
  rw [h5, hf, h3, h4, e2]
  field_simp
  ring

/-- The distances from `μ` to the zeros `t (n + 2 + j)`, to the right of `[t n, t (n + 1)]`. -/
@[expose] def rightDist (t : ℕ → ℝ) (μ : ℝ) (n j : ℕ) : ℝ := t (n + 2 + j) - μ

/-- The distances from `μ` to the zeros of `ψ` to the left of `[t n, t (n + 1)]`: first to
`t (n - 1), …, t 0`, then to `0`, then to `-t 0, -t 1, …`. -/
@[expose] def leftDist (t : ℕ → ℝ) (μ : ℝ) (n j : ℕ) : ℝ :=
  if j < n then μ - t (n - 1 - j) else if j = n then μ else μ + t (j - n - 1)

/-- The distances from the middle `μ` of `[t n, t (n + 1)]` to the other zeros of `ψ`. -/
theorem dist_bounds (ht : IsZeroSeq φ t) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h1 : ∀ n, δ₀ ≤ t (n + 1) - t n) (h2 : δ₀ ≤ t 0) {n : ℕ} {δ μ : ℝ}
    (hδ : δ = t (n + 1) - t n) (hμ : μ = (t n + t (n + 1)) / 2) (h4 : δ ≤ 3 / 2 * δ₀) :
    (∀ j : ℕ, δ₀ * ((j : ℝ) + 3 / 2) ≤ rightDist t μ n j) ∧
      (∀ j : ℕ, δ₀ * ((j : ℝ) + 3 / 2) ≤ leftDist t μ n j) ∧ δ < μ := by
  simp only [rightDist, leftDist]
  have hδδ₀ : δ₀ ≤ δ := hδ ▸ h1 n
  have hsum : ∀ k m : ℕ, t k + m * δ₀ ≤ t (k + m) := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih =>
      have := h1 (k + m)
      rw [← add_assoc k m 1]
      push_cast
      linarith
  have ht0 : ∀ m : ℕ, ((m : ℝ) + 1) * δ₀ ≤ t m := by
    intro m
    have h := hsum 0 m
    rw [zero_add] at h
    linarith
  have ha0 : 0 < t n := ht.pos n
  have hμa : μ - t n = δ / 2 := by rw [hμ, hδ]; ring
  have hμb : μ - t (n + 1) = -(δ / 2) := by rw [hμ, hδ]; ring
  have hμn : ((n : ℝ) + 3 / 2) * δ₀ ≤ μ := by
    have := ht0 n
    linarith
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · have h := hsum (n + 1) (j + 1)
    rw [show n + 1 + (j + 1) = n + 2 + j by ring] at h
    push_cast at h
    linarith
  · split_ifs with hj hj'
    · have h := hsum (n - 1 - j) (j + 1)
      rw [show n - 1 - j + (j + 1) = n by omega] at h
      push_cast at h
      linarith
    · subst hj'
      linarith
    · have h := ht0 (j - n - 1)
      have e : ((j - n - 1 : ℕ) : ℝ) + 1 = (j : ℝ) - n := by
        rw [show j - n - 1 = j - (n + 1) by omega, Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [e] at h
      linarith
  · have h5 := ht0 n
    have h6 : (0 : ℝ) ≤ n * δ₀ := mul_nonneg (Nat.cast_nonneg _) hδ₀.le
    linarith

/-- The four reflected and rescaled copies of an integrable function used to fold `[μ - δ, μ + δ]`
onto `[0, 1/2]` are integrable there. -/
private lemma intervalIntegrable_fold {Ψ : ℝ → ℝ} (hΨ : Integrable Ψ) {δ μ : ℝ} (hδ0 : δ ≠ 0) :
    IntervalIntegrable (fun x ↦ Ψ (μ - δ * x)) volume 0 (1 / 2) ∧
    IntervalIntegrable (fun x ↦ Ψ (μ + δ * x)) volume 0 (1 / 2) ∧
    IntervalIntegrable (fun x ↦ Ψ (μ - δ * (1 - x))) volume 0 (1 / 2) ∧
    IntervalIntegrable (fun x ↦ Ψ (μ + δ * (1 - x))) volume 0 (1 / 2) := by
  refine ⟨((hΨ.comp_sub_left μ).comp_mul_left' hδ0).intervalIntegrable,
    ((hΨ.comp_add_left μ).comp_mul_left' hδ0).intervalIntegrable, ?_, ?_⟩
  · have e : ∀ x, μ - δ * (1 - x) = μ - δ + δ * x := fun x ↦ by ring
    simp only [e]
    exact ((hΨ.comp_add_left (μ - δ)).comp_mul_left' hδ0).intervalIntegrable
  · have e : ∀ x, μ + δ * (1 - x) = μ + δ - δ * x := fun x ↦ by ring
    simp only [e]
    exact ((hΨ.comp_sub_left (μ + δ)).comp_mul_left' hδ0).intervalIntegrable

/-- `∫_I Ψ - ∫_{J∖I} Ψ` as an integral over `[0, 1/2]`. -/
private theorem two_mul_integral_sub {Ψ : ℝ → ℝ} (hΨ : Integrable Ψ) {a b δ μ : ℝ}
    (hδ : δ = b - a) (hμ : μ = (a + b) / 2) (hδ0 : 0 < δ)
    (ho : ∫ x in (Icc a b)ᶜ, Ψ x = ∫ x in Icc a b, Ψ x) :
    ∫ x in (Icc (μ - δ) (μ + δ))ᶜ, Ψ x =
      δ * ∫ x in (0 : ℝ)..(1 / 2), (Ψ (μ - δ * x) + Ψ (μ + δ * x) - Ψ (μ - δ * (1 - x)) -
        Ψ (μ + δ * (1 - x))) := by
  have hi : ∀ u v : ℝ, IntervalIntegrable Ψ volume u v := fun _ _ ↦ hΨ.intervalIntegrable
  have hab : a ≤ b := by linarith
  have hset : ∀ u v : ℝ, u ≤ v → ∫ x in Icc u v, Ψ x = ∫ x in u..v, Ψ x := fun u v h ↦ by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h]
  have h1 := integral_add_compl (measurableSet_Icc (a := a) (b := b)) hΨ
  have h2 := integral_add_compl (measurableSet_Icc (a := μ - δ) (b := μ + δ)) hΨ
  have h3 : ∫ x in (Icc (μ - δ) (μ + δ))ᶜ, Ψ x =
      2 * (∫ x in a..b, Ψ x) - ∫ x in (μ - δ)..(μ + δ), Ψ x := by
    rw [hset _ _ (by linarith)] at h2
    rw [ho, hset _ _ hab] at h1
    linarith
  have ea : a = μ - δ * (1 / 2) := by rw [hμ, hδ]; ring
  have eb : b = μ + δ * (1 / 2) := by rw [hμ, hδ]; ring
  have s1 : δ * ∫ x in (0 : ℝ)..(1 / 2), Ψ (μ - δ * x) = ∫ x in a..μ, Ψ x := by
    have h := intervalIntegral.smul_integral_comp_sub_mul (a := 0) (b := 1 / 2) Ψ δ μ
    rw [smul_eq_mul] at h
    rw [h, mul_zero, sub_zero, ← ea]
  have s2 : δ * ∫ x in (0 : ℝ)..(1 / 2), Ψ (μ + δ * x) = ∫ x in μ..b, Ψ x := by
    have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1 / 2) Ψ δ μ
    rw [smul_eq_mul] at h
    rw [h, mul_zero, add_zero, ← eb]
  have s3 : δ * ∫ x in (0 : ℝ)..(1 / 2), Ψ (μ - δ * (1 - x)) = ∫ x in (μ - δ)..a, Ψ x := by
    have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1 / 2) Ψ δ (μ - δ)
    rw [smul_eq_mul] at h
    have e : ∀ x, μ - δ * (1 - x) = μ - δ + δ * x := fun x ↦ by ring
    simp only [e]
    rw [h, mul_zero, add_zero, show μ - δ + δ * (1 / 2) = a by rw [ea]; ring]
  have s4 : δ * ∫ x in (0 : ℝ)..(1 / 2), Ψ (μ + δ * (1 - x)) = ∫ x in b..(μ + δ), Ψ x := by
    have h := intervalIntegral.smul_integral_comp_sub_mul (a := 0) (b := 1 / 2) Ψ δ (μ + δ)
    rw [smul_eq_mul] at h
    have e : ∀ x, μ + δ * (1 - x) = μ + δ - δ * x := fun x ↦ by ring
    simp only [e]
    rw [h, mul_zero, sub_zero, show μ + δ - δ * (1 / 2) = b by rw [eb]; ring]
  obtain ⟨c1, c2, c3, c4⟩ := intervalIntegrable_fold hΨ (μ := μ) hδ0.ne'
  rw [h3, intervalIntegral.integral_sub ((c1.add c2).sub c3) c4,
    intervalIntegral.integral_sub (c1.add c2) c3, intervalIntegral.integral_add c1 c2,
    mul_sub, mul_sub, mul_add, s1, s2, s3, s4]
  have t1 := intervalIntegral.integral_add_adjacent_intervals (hi (μ - δ) a) (hi a (μ + δ))
  have t2 := intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b (μ + δ))
  have t3 := intervalIntegral.integral_add_adjacent_intervals (hi a μ) (hi μ b)
  linarith

/-- A pointwise bound of the folded integrand bounds the integral of `Ψ` outside `J`. -/
theorem setIntegral_compl_le_of_fold_le {Ψ g : ℝ → ℝ} (hΨ : Integrable Ψ) {a b δ μ : ℝ}
    (hδ : δ = b - a) (hμ : μ = (a + b) / 2) (hδ0 : 0 < δ)
    (ho : ∫ x in (Icc a b)ᶜ, Ψ x = ∫ x in Icc a b, Ψ x)
    (hg : IntervalIntegrable g volume 0 (1 / 2))
    (h : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), Ψ (μ - δ * x) + Ψ (μ + δ * x) - Ψ (μ - δ * (1 - x)) -
      Ψ (μ + δ * (1 - x)) ≤ g x) :
    ∫ x in (Icc (μ - δ) (μ + δ))ᶜ, Ψ x ≤ δ * ∫ x in (0 : ℝ)..(1 / 2), g x := by
  obtain ⟨c1, c2, c3, c4⟩ := intervalIntegrable_fold hΨ (μ := μ) hδ0.ne'
  rw [two_mul_integral_sub hΨ hδ hμ hδ0 ho]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
    (((c1.add c2).sub c3).sub c4) hg h) hδ0.le

end PointEval
