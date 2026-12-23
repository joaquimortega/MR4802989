/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Separated
public import PointEvaluation.Convex
public import PointEvaluation.PsiShape
public import PointEvaluation.DenseAux
public import TauCeti.Analysis.Complex.Hadamard.OrderOne
public import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability

/-!
# The zeros of an extremal function are uniformly dense (Theorem 1.4 (c), Lemmas 4.2, 4.3, 4.4)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-- **Lemma 4.2.** The product converges, its zeros are the points `s i`, and its logarithmic
derivative is strictly decreasing on every interval without points `s i`. The points may be
repeated. -/
theorem weightedProd_logDeriv_strictAntiOn {ι : Type*} [Nonempty ι] {s α : ι → ℝ}
    (hfin : ∀ R : ℝ, {i | |s i| ≤ R}.Finite) (hα : ∀ i, 0 < α i)
    (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) (a : ℝ) :
    (∀ x, Multipliable fun i ↦ if |s i| ≤ 1 then |x - s i| ^ α i
        else |1 - x / s i| ^ α i * Real.exp (α i * x / s i)) ∧
      (∀ x, weightedProd a s α x = 0 ↔ ∃ i, x = s i) ∧
      ∀ u v : ℝ, (∀ i, s i ∉ Ioo u v) →
        DifferentiableOn ℝ (weightedProd a s α) (Ioo u v) ∧
          StrictAntiOn (logDeriv (weightedProd a s α)) (Ioo u v) := by
  have hzero : ∀ x, (∀ i, x ≠ s i) → ∀ i, s i = x → α i = 0 :=
    fun x hx i e ↦ absurd e.symm (hx i)
  refine ⟨fun x ↦ multipliable_wpFactor hfin hsum x, fun x ↦ ⟨fun h ↦ ?_, ?_⟩, fun u v huv ↦ ?_⟩
  · by_contra hx
    exact (weightedProd_pos hfin hsum a (hzero x (not_exists.1 hx))).ne' h
  · rintro ⟨i, rfl⟩
    exact weightedProd_eq_zero a i (hα i).ne'
  have hx : ∀ x ∈ Ioo u v, ∀ i, s i = x → α i = 0 :=
    fun x hx i e ↦ absurd (e ▸ hx) (huv i)
  refine ⟨fun x hxI ↦
    (hasDerivAt_weightedProd hfin hsum a (hx x hxI)).2.differentiableAt.differentiableWithinAt, ?_⟩
  refine (strictAntiOn_wpLogDeriv hfin hsum (fun i ↦ (hα i).le) a (fun i _ ↦ huv i)
    ?_).congr fun x hxI ↦ (logDeriv_weightedProd hfin hsum a (hx x hxI)).symm
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨i, (hα i).ne'⟩

/-- The logarithmic derivative in Lemma 4.2, as a series. -/
theorem hasSum_logDeriv_weightedProd {ι : Type*} {s α : ι → ℝ}
    (hfin : ∀ R : ℝ, {i | |s i| ≤ R}.Finite) (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) (a : ℝ)
    {x : ℝ} (hx : ∀ i, s i ≠ x) :
    HasSum (fun i ↦ α i * (1 / (x - s i) + if |s i| ≤ 1 then 0 else 1 / s i))
      (logDeriv (weightedProd a s α) x - a) := by
  have h : ∀ i, s i = x → α i = 0 := fun i e ↦ absurd e (hx i)
  rw [logDeriv_weightedProd hfin hsum a h, wpLogDeriv, add_sub_cancel_left]
  exact (hasDerivAt_weightedProd hfin hsum a h).1.hasSum

/-! ### The product representation of an extremal function -/

/-- The zeros of an extremal function, `p ≥ 1/2`, are simple. -/
private lemma analyticOrderNatAt_zero (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) {z : ℂ}
    (hz : φ z = 0) : analyticOrderNatAt φ z = 1 := by
  have h := (hφ.1.1.analyticAt z).analyticOrderAt_sub_eq_one_of_deriv_ne_zero
    (hφ.deriv_ne_zero hp hz)
  simp only [hz, sub_zero] at h
  rw [analyticOrderNatAt, h]
  rfl

/-- The Hadamard product of an extremal function, over its (real and simple) zeros. -/
private lemma exists_hasProd_zeros (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) :
    ∃ (κ : ℝ) (P : ℝ → ℝ), (∀ x : ℝ, ‖φ x‖ = Real.exp (κ * x) * P x) ∧ (∀ x, 0 ≤ P x) ∧
      ∀ x : ℝ, HasProd (fun s : realZeros φ ↦ |1 - x / s| * Real.exp (x / s)) (P x) := by
  have hf : Differentiable ℂ φ := hφ.1.1
  have h0 : φ 0 ≠ 0 := by simp [hφ.2.1]
  refine ⟨(logDeriv φ 0).re, fun x ↦ ‖TauCeti.divisorProductOne φ x‖, fun x ↦ ?_,
    fun x ↦ norm_nonneg _, fun x ↦ ?_⟩
  · rw [hadamard_eq hf hφ.1.2.1 h0 x, hφ.2.1, one_mul, norm_mul, Complex.norm_exp,
      Complex.re_mul_ofReal]
  have h := hadamard_hasProd hf hφ.1.2.1 x
  have hinj : Function.Injective fun s : realZeros φ ↦ ((s : ℝ) : ℂ) :=
    Complex.ofReal_injective.comp Subtype.val_injective
  have h' := (hinj.hasProd_iff (fun ρ hρ ↦ ?_)).2 h
  · refine h'.norm.congr_fun fun s ↦ ?_
    simp only [Function.comp_apply]
    rw [analyticOrderNatAt_zero hp hφ s.property, pow_one, norm_mul, Complex.norm_exp,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, inv_mul_eq_div]
  · rw [show analyticOrderNatAt φ ρ = 0 from ?_, pow_zero]
    by_contra hne
    have hz := apply_eq_zero_of_analyticOrderNatAt_ne_zero hne
    have him := hφ.im_eq_zero_of_apply_eq_zero (by linarith) hz
    have e : ((ρ.re : ℝ) : ℂ) = ρ := Complex.ext rfl (by simp [him])
    exact hρ ⟨⟨ρ.re, by simpa only [realZeros, mem_ofPred_eq, e] using hz⟩, e⟩

/-- The zeros of an extremal function are not at the origin. -/
private lemma ne_zero_of_mem_realZeros (hφ : IsExtremal p φ) (s : realZeros φ) : (s : ℝ) ≠ 0 :=
  fun e ↦ by
    have h : φ ((s : ℝ) : ℂ) = 0 := s.property
    rw [e, Complex.ofReal_zero, hφ.2.1] at h
    exact one_ne_zero h

/-- The points of Lemma 4.2 for the function `Ψ`: the origin and the zeros. -/
private def pt (i : Option (realZeros φ)) : ℝ := i.elim 0 fun s ↦ (s : ℝ)

/-- There are finitely many points in a bounded set. -/
private lemma finite_pt (hφ : IsExtremal p φ) (R : ℝ) :
    {i : Option (realZeros φ) | |pt i| ≤ R}.Finite := by
  have h := finite_realZeros_inter_Icc hφ.1.1 (by simp [hφ.2.1]) (-R) R
  have h' : {s : realZeros φ | |(s : ℝ)| ≤ R}.Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) (h.subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s.property, abs_le.1 hs⟩
  refine ((h'.image some).insert none).subset fun i hi ↦ ?_
  cases i with
  | none => exact Set.mem_insert _ _
  | some s => exact Set.mem_insert_of_mem _ ⟨s, hi, rfl⟩

/-- The sum of `1 / (1 + s²)` over the zeros converges. -/
private lemma summable_zeros (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) :
    Summable fun s : realZeros φ ↦ 1 / (1 + (s : ℝ) ^ 2) := by
  have hf : Differentiable ℂ φ := hφ.1.1
  have h := (orderLE_one_of_isExpTypeLE hφ.1.2.1).summable_divisor_toNat_mul_norm_inv_sq hf
    (by norm_num)
  have hmem : ∀ s : realZeros φ, ((s : ℝ) : ℂ) ∈
      (MeromorphicOn.divisor φ Set.univ).support := fun s ↦ by
    rw [Function.mem_support]
    intro h0
    have := hf.divisor_univ_eq_analyticOrderNatAt ((s : ℝ) : ℂ)
    rw [h0, analyticOrderNatAt_zero hp hφ s.property] at this
    exact absurd this (by decide)
  have hinj : Function.Injective fun s : realZeros φ ↦
      (⟨((s : ℝ) : ℂ), hmem s⟩ : (MeromorphicOn.divisor φ Set.univ).support) :=
    fun s t e ↦ Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val e))
  refine Summable.of_nonneg_of_le (fun s ↦ by positivity) (fun s ↦ ?_) (h.comp_injective hinj)
  have hs0 := ne_zero_of_mem_realZeros hφ s
  simp only [Function.comp_apply, hf.divisor_univ_eq_analyticOrderNatAt, Int.toNat_natCast,
    analyticOrderNatAt_zero hp hφ s.property, Nat.cast_one, one_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, one_div]
  exact inv_anti₀ (by positivity) (by linarith)

/-- Bounded exponents satisfy the convergence condition of Lemma 4.2. -/
private lemma summable_pt (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ)
    {β : Option (realZeros φ) → ℝ} {B : ℝ} (hβ : ∀ i, |β i| ≤ B) :
    Summable fun i ↦ β i / (1 + pt i ^ 2) := by
  have h1 : Summable fun i : Option (realZeros φ) ↦ 1 / (1 + pt i ^ 2) := by
    have h : Summable fun i : Option (realZeros φ) ↦
        if i = none then 0 else 1 / (1 + pt i ^ 2) := by
      refine ((Option.some_injective _).summable_iff fun i hi ↦ ?_).1 (summable_zeros hp hφ)
      cases i with
      | none => simp
      | some s => exact absurd ⟨s, rfl⟩ hi
    refine ((hasSum_ite_eq (none : Option (realZeros φ)) (1 : ℝ)).summable.add h).congr
      fun i ↦ ?_
    cases i with
    | none => simp [pt]
    | some s => simp
  refine Summable.of_norm_bounded (h1.mul_left B) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 1 + pt i ^ 2 by positivity), mul_one_div]
  gcongr
  exact hβ i

/-- The product over the zeros with the exponents of `Ψ`, `p` and `p - 1` for `u` and `v`, in terms
of the Hadamard product `P` of `φ`. -/
private lemma exists_hasProd_wpFactor (hp : 0 ≤ p) (hφ : IsExtremal p φ) {u v : ℝ}
    (hu : φ u = 0) (hv : φ v = 0) (huv : u ≠ v) :
    ∃ C D : ℝ, 0 < C ∧ ∀ x P : ℝ, x ≠ u → x ≠ v →
      HasProd (fun s : realZeros φ ↦ |1 - x / s| * Real.exp (x / s)) P →
      HasProd (fun s : realZeros φ ↦
          wpFactor s (if (s : ℝ) = u ∨ (s : ℝ) = v then p - 1 else p) x)
        (P ^ p * (C * Real.exp (D * x)) * (|x - u|⁻¹ * |x - v|⁻¹)) := by
  set I : realZeros φ → Prop := fun s ↦ (s : ℝ) = u ∨ (s : ℝ) = v with hI
  set C : realZeros φ → ℝ := fun s ↦ (if |(s : ℝ)| ≤ 1 then |(s : ℝ)| ^ p else 1) *
    if I s then (if |(s : ℝ)| ≤ 1 then 1 else |(s : ℝ)|) else 1 with hC
  set D : realZeros φ → ℝ := fun s ↦ (if |(s : ℝ)| ≤ 1 then -p / s else 0) +
    if I s then (if |(s : ℝ)| ≤ 1 then 0 else -1 / (s : ℝ)) else 0 with hD
  have hs0 := ne_zero_of_mem_realZeros hφ
  set U : realZeros φ := ⟨u, hu⟩
  set V : realZeros φ := ⟨v, hv⟩
  have hUV : U ≠ V := fun e ↦ huv (congrArg Subtype.val e)
  have hIUV : ∀ s, I s ↔ s = U ∨ s = V := fun s ↦ by
    simp only [hI, U, V, Subtype.ext_iff]
  have hfinT : {s : realZeros φ | |(s : ℝ)| ≤ 1}.Finite := by
    refine ((finite_pt hφ 1).preimage (Option.some_injective _).injOn).subset fun s hs ↦ ?_
    exact hs
  set T : Finset (realZeros φ) := hfinT.toFinset ∪ {U, V}
  have hT : ∀ s ∉ T, ¬ |(s : ℝ)| ≤ 1 ∧ ¬ I s := fun s hs ↦ by
    simp only [T, Finset.mem_union, Set.Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hs
    exact ⟨hs.1, by rw [hIUV, not_or]; exact hs.2⟩
  have hC0 : 0 < ∏ s ∈ T, C s := Finset.prod_pos fun s _ ↦ by
    have h1 : 0 < |(s : ℝ)| := abs_pos.2 (hs0 s)
    refine mul_pos ?_ ?_ <;> split_ifs <;> positivity
  refine ⟨∏ s ∈ T, C s, ∑ s ∈ T, D s, hC0, fun x P hxu hxv hP ↦ ?_⟩
  have hx : ∀ s, I s → x ≠ (s : ℝ) := by
    intro s hs
    rcases hs with h | h <;> rw [h] <;> assumption
  have hbp : HasProd (fun s : realZeros φ ↦ (|1 - x / s| * Real.exp (x / s)) ^ p) (P ^ p) := by
    have h := Filter.Tendsto.rpow_const hP (Or.inr hp)
    exact h.congr fun F ↦ (Real.finsetProd_rpow F _ (fun _ _ ↦ by positivity) p).symm
  have hCD : HasProd (fun s ↦ C s * Real.exp (D s * x))
      ((∏ s ∈ T, C s) * Real.exp ((∑ s ∈ T, D s) * x)) := by
    have e : (∏ s ∈ T, C s) * Real.exp ((∑ s ∈ T, D s) * x)
        = ∏ s ∈ T, C s * Real.exp (D s * x) := by
      rw [Finset.sum_mul, Real.exp_sum, ← Finset.prod_mul_distrib]
    rw [e]
    refine hasProd_prod_of_ne_finset_one fun s hs ↦ ?_
    simp [hC, hD, (hT s hs).1, (hT s hs).2]
  have hI' : HasProd (fun s : realZeros φ ↦ if I s then |x - (s : ℝ)|⁻¹ else 1)
      (|x - u|⁻¹ * |x - v|⁻¹) := by
    have e : |x - u|⁻¹ * |x - v|⁻¹
        = ∏ s ∈ {U, V}, if I s then |x - (s : ℝ)|⁻¹ else 1 := by
      rw [Finset.prod_pair hUV, ite_eq_left ((hIUV U).2 (Or.inl rfl)),
        ite_eq_left ((hIUV V).2 (Or.inr rfl))]
    rw [e]
    refine hasProd_prod_of_ne_finset_one fun s hs ↦ ite_eq_right ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hs
    rwa [hIUV]
  refine ((hbp.mul hCD).mul hI').congr_fun fun s ↦ ?_
  change wpFactor s (if I s then p - 1 else p) x = _
  by_cases h : I s
  · simp only [hC, hD, ite_eq_left h]
    rw [wpFactor_sub_one (hs0 s) (hx s h), wpFactor_eq_rpow_mul (hs0 s), add_mul, Real.exp_add]
    ring
  · simp only [hC, hD, ite_eq_right h, mul_one, add_zero]
    rw [wpFactor_eq_rpow_mul (hs0 s)]

/-- The function `Ψ` of two zeros `u ≠ v` of `φ` is, off `u` and `v`, a constant times a function
of Lemma 4.2: the points are `0`, with exponent `2`, and the zeros, with exponent `p`, or `p - 1`
for `u` and `v`. -/
theorem IsExtremal.exists_psiFun_eq_weightedProd (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) {u v : ℝ}
    (hu : φ u = 0) (hv : φ v = 0) (huv : u ≠ v) :
    ∃ c a : ℝ, 0 < c ∧ ∀ x : ℝ, x ≠ u → x ≠ v → psiFun p φ u v x =
      c * weightedProd a (fun i : Option (realZeros φ) ↦ i.elim 0 fun s ↦ (s : ℝ))
        (fun i ↦ i.elim 2 fun s ↦ if (s : ℝ) = u ∨ (s : ℝ) = v then p - 1 else p) x := by
  have hp0 : (0 : ℝ) ≤ p := by linarith
  obtain ⟨κ, P, hφP, hP0, hP⟩ := exists_hasProd_zeros hp hφ
  obtain ⟨C₀, D₀, hC0, hZ⟩ := exists_hasProd_wpFactor hp0 hφ hu hv huv
  refine ⟨C₀⁻¹, p * κ - D₀, inv_pos.2 hC0, fun x hxu hxv ↦ ?_⟩
  -- add the factor of the origin
  set α : Option (realZeros φ) → ℝ :=
    fun i ↦ i.elim 2 fun s ↦ if (s : ℝ) = u ∨ (s : ℝ) = v then p - 1 else p
  have hsome : HasProd (fun i : Option (realZeros φ) ↦
      if i = none then 1 else wpFactor (pt i) (α i) x)
      (P x ^ p * (C₀ * Real.exp (D₀ * x)) * (|x - u|⁻¹ * |x - v|⁻¹)) := by
    refine ((Option.some_injective _).hasProd_iff fun i hi ↦ ?_).1
      ((hZ x (P x) hxu hxv (hP x)).congr_fun fun s ↦ ?_)
    · cases i with
      | none => simp
      | some s => exact absurd ⟨s, rfl⟩ hi
    · simp [pt, α]
  have hall : HasProd (fun i ↦ wpFactor (pt i) (α i) x)
      (x ^ 2 * (P x ^ p * (C₀ * Real.exp (D₀ * x)) * (|x - u|⁻¹ * |x - v|⁻¹))) := by
    refine ((hasProd_ite_eq (none : Option (realZeros φ)) (x ^ 2)).mul hsome).congr_fun
      fun i ↦ ?_
    cases i with
    | none => simp [pt, α, wpFactor]
    | some s => simp
  have hW : weightedProd (p * κ - D₀) (pt (φ := φ)) α x = Real.exp ((p * κ - D₀) * x) *
      (x ^ 2 * (P x ^ p * (C₀ * Real.exp (D₀ * x)) * (|x - u|⁻¹ * |x - v|⁻¹))) := by
    rw [weightedProd_eq_tprod, hall.tprod_eq]
  change psiFun p φ u v x = C₀⁻¹ * weightedProd (p * κ - D₀) (pt (φ := φ)) α x
  have he : Real.exp (κ * x) ^ p = Real.exp ((p * κ - D₀) * x) * Real.exp (D₀ * x) := by
    rw [← Real.exp_mul, ← Real.exp_add]
    ring_nf
  rw [hW, psiFun, hφP, Real.mul_rpow (Real.exp_pos _).le (hP0 x), he, div_eq_mul_inv, mul_inv]
  field_simp

/-! ### The points of `Ψ_n` for the zero sequence -/

/-- A real zero is one of the numbers `± t n`. -/
private lemma eq_or_eq_neg_of_zero (ht : IsZeroSeq φ t) {x : ℝ} (hx : φ x = 0) :
    ∃ n, x = t n ∨ x = -t n := by
  obtain ⟨n, h | h⟩ := (ht.2.2.2 _).1 hx
  · exact ⟨n, Or.inl (by exact_mod_cast h)⟩
  · exact ⟨n, Or.inr (by exact_mod_cast h)⟩

/-- No point lies in a gap of the zero sequence. -/
private lemma pt_notMem_Ioo (ht : IsZeroSeq φ t) (n : ℕ) (i : Option (realZeros φ)) :
    pt i ∉ Ioo (t n) (t (n + 1)) := by
  have h0 := ht.pos
  rintro ⟨h1, h2⟩
  cases i with
  | none =>
    simp only [pt, Option.elim_none] at h1
    linarith [h0 n]
  | some s =>
    simp only [pt, Option.elim_some] at h1 h2
    obtain ⟨m, h | h⟩ := eq_or_eq_neg_of_zero ht s.property
    · rw [h] at h1 h2
      have h3 := ht.1.lt_iff_lt.1 h1
      have h4 := ht.1.lt_iff_lt.1 h2
      omega
    · rw [h] at h1
      linarith [h0 n, h0 m]

/-- The origin and the zeros are separated. -/
private lemma exists_sep (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∀ i j : Option (realZeros φ), i ≠ j → σ ≤ |pt i - pt j| := by
  obtain ⟨δ, hδ, hsep⟩ := hφ.uniformlyDiscrete hp
  have h0 : ∀ s : realZeros φ, t 0 ≤ |(s : ℝ)| := by
    intro s
    obtain ⟨m, h | h⟩ := eq_or_eq_neg_of_zero ht s.property
    all_goals
      have h1 := ht.1.monotone (Nat.zero_le m)
      rw [h]
      try rw [abs_neg]
      exact h1.trans (le_abs_self _)
  refine ⟨min (min δ (t 0)) 1, lt_min (lt_min hδ ht.2.1) one_pos, min_le_right _ _,
    fun i j hij ↦ (min_le_left _ _).trans ?_⟩
  rcases i with _ | s <;> rcases j with _ | s' <;> simp only [pt, Option.elim_none,
    Option.elim_some]
  · exact absurd rfl hij
  · rw [zero_sub, abs_neg]
    exact (min_le_right _ _).trans (h0 s')
  · rw [sub_zero]
    exact (min_le_right _ _).trans (h0 s)
  · refine (min_le_left _ _).trans (hsep s.property s'.property fun h ↦ hij ?_)
    rw [Subtype.ext h]

/-- A point other than `t n` and `t (n + 1)` is at distance at least `σ` from the gap. -/
private lemma pt_far (ht : IsZeroSeq φ t) {σ : ℝ}
    (hsep : ∀ i j : Option (realZeros φ), i ≠ j → σ ≤ |pt i - pt j|) (n : ℕ)
    (i : Option (realZeros φ)) (h1 : pt i ≠ t n) (h2 : pt i ≠ t (n + 1)) :
    pt i ≤ t n - σ ∨ t (n + 1) + σ ≤ pt i := by
  have h3 := hsep i (some ⟨t n, ht.apply_eq_zero n⟩) fun e ↦ h1 (by rw [e]; rfl)
  have h4 := hsep i (some ⟨t (n + 1), ht.apply_eq_zero (n + 1)⟩) fun e ↦ h2 (by rw [e]; rfl)
  change σ ≤ |pt i - t n| at h3
  change σ ≤ |pt i - t (n + 1)| at h4
  have h5 := pt_notMem_Ioo ht n i
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h5
  rcases h5 with h | h
  · rw [abs_of_nonpos (by linarith)] at h3
    exact Or.inl (by linarith)
  · rw [abs_of_nonneg (by linarith)] at h4
    exact Or.inr (by linarith)

/-- Every gap has length at least the separation constant. -/
private lemma sep_gap (ht : IsZeroSeq φ t) {σ : ℝ}
    (hsep : ∀ i j : Option (realZeros φ), i ≠ j → σ ≤ |pt i - pt j|) (n : ℕ) :
    σ ≤ t (n + 1) - t n := by
  have h1 := ht.1 (Nat.lt_succ_self n)
  have h := hsep (some ⟨t (n + 1), ht.apply_eq_zero (n + 1)⟩)
    (some ⟨t n, ht.apply_eq_zero n⟩) fun e ↦
      h1.ne' (congrArg Subtype.val (Option.some_injective _ e))
  change σ ≤ |t (n + 1) - t n| at h
  rwa [abs_of_pos (sub_pos.2 h1)] at h

/-! ### `Ψ` with the factors of two or three zeros taken out -/

/-- The exponents of `Θ`: those of `Ψ` without the points `u` and `v`. -/
private noncomputable def expo (p u v : ℝ) (i : Option (realZeros φ)) : ℝ :=
  i.elim 2 fun s ↦ if (s : ℝ) = u ∨ (s : ℝ) = v then 0 else p

/-- The exponents of `Θ` lie between `0` and `max 2 p`. -/
private lemma expo_nonneg (hp : 0 ≤ p) (u v : ℝ) (i : Option (realZeros φ)) :
    0 ≤ expo p u v i ∧ expo p u v i ≤ max 2 p := by
  rcases i with _ | s
  · exact ⟨zero_le_two, le_max_left _ _⟩
  · simp only [expo, Option.elim_some]
    split_ifs
    exacts [⟨le_rfl, zero_le_two.trans (le_max_left _ _)⟩, ⟨hp, le_max_right _ _⟩]

/-- A point with nonzero exponent in `Θ` is neither `u` nor `v`. -/
private lemma ne_of_expo_ne_zero {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    {i : Option (realZeros φ)} (h : expo p u v i ≠ 0) : pt i ≠ u ∧ pt i ≠ v := by
  rcases i with _ | s
  · exact ⟨hu.symm, hv.symm⟩
  · simp only [expo, Option.elim_some, ne_eq, ite_eq_left_iff, Classical.not_imp, not_or] at h
    exact h.1

/-- The points and exponents of `Θ` satisfy the hypotheses of the real analysis. -/
private lemma wpData_expo (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) (u v : ℝ) :
    WPData (pt (φ := φ)) (expo p u v) where
  finite := finite_pt hφ
  summable := summable_pt hp hφ (B := max 2 p) fun i ↦ by
    have h := expo_nonneg (φ := φ) (p := p) (by linarith) u v i
    rw [abs_of_nonneg h.1]
    exact h.2
  nonneg i := (expo_nonneg (by linarith) u v i).1

/-- `Ψ` does not depend on the order of the two zeros. -/
private lemma psiFun_comm (p : ℝ) (φ : ℂ → ℂ) (u v x : ℝ) :
    psiFun p φ u v x = psiFun p φ v u x := by
  rw [psiFun, psiFun, mul_comm |x - u|]

/-- For `p > 1`, `Ψ` is `c |x - u|^(p-1) |x - v|^(p-1) Θ` at every `x`. -/
private lemma psiFun_eq_two (hp : 1 < p) (hφ : IsExtremal p φ) {u v : ℝ} (hu : φ u = 0)
    (hv : φ v = 0) (huv : u ≠ v) :
    ∃ c a : ℝ, 0 < c ∧ ∀ x, psiFun p φ u v x =
      c * |x - u| ^ (p - 1) * |x - v| ^ (p - 1) * weightedProd a (pt (φ := φ)) (expo p u v) x := by
  have hp2 : (1 : ℝ) / 2 ≤ p := by linarith
  have hq : p - 1 ≠ 0 := by linarith
  obtain ⟨c, a, hc, h⟩ := hφ.exists_psiFun_eq_weightedProd hp2 hu hv huv
  set α : Option (realZeros φ) → ℝ :=
    fun i ↦ i.elim 2 fun s ↦ if (s : ℝ) = u ∨ (s : ℝ) = v then p - 1 else p with hα
  set iu : Option (realZeros φ) := some ⟨u, hu⟩
  set iv : Option (realZeros φ) := some ⟨v, hv⟩
  have hαB : ∀ i, |α i| ≤ max 2 p := by
    intro i
    rcases i with _ | s
    · rw [show α none = 2 from rfl, abs_two]
      exact le_max_left _ _
    · simp only [hα, Option.elim_some]
      refine le_trans ?_ (le_max_right _ _)
      split_ifs
      · rw [abs_of_pos (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
  have hsum := summable_pt hp2 hφ hαB
  have hivu : iv ≠ iu := fun e ↦ huv (congrArg Subtype.val (Option.some_injective _ e)).symm
  obtain ⟨κ₁, b₁, hκ₁, h1⟩ := exists_weightedProd_eq_mul (finite_pt hφ) hsum a iu
  obtain ⟨κ₂, b₂, hκ₂, h2⟩ := exists_weightedProd_eq_mul (finite_pt hφ)
    (summable_update hsum iu) b₁ iv
  have hu1 : α iu = p - 1 := ite_eq_left (Or.inl rfl)
  have hv1 : Function.update α iu 0 iv = p - 1 := by
    rw [Function.update_of_ne hivu]
    exact ite_eq_left (Or.inr rfl)
  have he : Function.update (Function.update α iu 0) iv 0 = expo p u v := by
    funext i
    rcases eq_or_ne i iv with rfl | hiv
    · rw [Function.update_self]
      exact (ite_eq_left (Or.inr rfl)).symm
    rw [Function.update_of_ne hiv]
    rcases eq_or_ne i iu with rfl | hiu
    · rw [Function.update_self]
      exact (ite_eq_left (Or.inl rfl)).symm
    rw [Function.update_of_ne hiu]
    rcases i with _ | s
    · rfl
    have h3 : ¬ ((s : ℝ) = u ∨ (s : ℝ) = v) := by
      rintro (e | e)
      · exact hiu (congrArg some (Subtype.ext e))
      · exact hiv (congrArg some (Subtype.ext e))
    simp only [hα, expo, Option.elim_some, ite_eq_right h3]
  refine ⟨c * κ₁ * κ₂, b₂, by positivity, fun x ↦ ?_⟩
  rcases eq_or_ne x u with rfl | hxu
  · rw [psiFun, sub_self, abs_zero, Real.zero_rpow hq, zero_mul, div_zero]
    ring
  rcases eq_or_ne x v with rfl | hxv
  · rw [psiFun, sub_self x, abs_zero, Real.zero_rpow hq, mul_zero, div_zero]
    ring
  rw [h x hxu hxv]
  change c * weightedProd a (pt (φ := φ)) α x = _
  rw [h1, h2, he, hu1, hv1]
  change c * (κ₁ * |x - u| ^ (p - 1) * (κ₂ * |x - v| ^ (p - 1) * _)) = _
  ring

/-- `Ψ` for the zeros `u, v` and for the zeros `v, w`, with the same `Θ`. -/
private lemma psiFun_eq_three (hp : 1 < p) (hφ : IsExtremal p φ) {u v w : ℝ} (hu : φ u = 0)
    (hv : φ v = 0) (hw : φ w = 0) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ (c a : ℝ) (β : Option (realZeros φ) → ℝ), 0 < c ∧ WPData (pt (φ := φ)) β ∧
      (∀ i, β i ≤ max 2 p) ∧ (∀ i, β i ≠ 0 → expo p u v i ≠ 0 ∧ pt i ≠ w) ∧
      (∀ x, psiFun p φ u v x = c * |x - u| ^ (p - 1) * |x - v| ^ (p - 1) *
        |x - w| ^ (p - 1 + 1) * weightedProd a (pt (φ := φ)) β x) ∧
      ∀ x, psiFun p φ v w x = c * |x - u| ^ (p - 1 + 1) * |x - v| ^ (p - 1) *
        |x - w| ^ (p - 1) * weightedProd a (pt (φ := φ)) β x := by
  have hp2 : (1 : ℝ) / 2 ≤ p := by linarith
  have hp0 : p ≠ 0 := by linarith
  have hq : p - 1 ≠ 0 := by linarith
  obtain ⟨c, a, hc, h⟩ := psiFun_eq_two hp hφ hu hv huv
  set iw : Option (realZeros φ) := some ⟨w, hw⟩
  have hD := wpData_expo hp2 hφ u v
  obtain ⟨κ, b, hκ, h1⟩ := exists_weightedProd_eq_mul hD.finite hD.summable a iw
  set β := Function.update (expo (φ := φ) p u v) iw 0 with hβ
  have hw1 : expo p u v iw = p - 1 + 1 := by
    rw [sub_add_cancel]
    exact ite_eq_right (not_or.2 ⟨huw.symm, hvw.symm⟩)
  have hβ0 : ∀ i, 0 ≤ β i ∧ β i ≤ max 2 p := by
    intro i
    simp only [hβ, Function.update_apply]
    split_ifs
    · exact ⟨le_rfl, zero_le_two.trans (le_max_left _ _)⟩
    · exact expo_nonneg (by linarith) u v i
  have huv' : ∀ x, psiFun p φ u v x = c * κ * |x - u| ^ (p - 1) * |x - v| ^ (p - 1) *
      |x - w| ^ (p - 1 + 1) * weightedProd b (pt (φ := φ)) β x := by
    intro x
    rw [h x, h1 x, hw1]
    change _ * (κ * |x - w| ^ (p - 1 + 1) * _) = _
    ring
  refine ⟨c * κ, b, β, mul_pos hc hκ, ⟨hD.finite, summable_update hD.summable iw,
    fun i ↦ (hβ0 i).1⟩, fun i ↦ (hβ0 i).2, fun i hi ↦ ?_, huv', fun x ↦ ?_⟩
  · rcases eq_or_ne i iw with rfl | hne
    · rw [hβ, Function.update_self] at hi
      exact absurd rfl hi
    rw [hβ, Function.update_of_ne hne] at hi
    refine ⟨hi, fun e ↦ hne ?_⟩
    rcases i with _ | s
    · have h2 : (0 : ℝ) = w := e
      rw [← h2, Complex.ofReal_zero, hφ.2.1] at hw
      exact absurd hw one_ne_zero
    · exact congrArg some (Subtype.ext e)
  rcases eq_or_ne x u with rfl | hxu
  · rw [psiFun, hu, norm_zero, Real.zero_rpow hp0, sub_self, abs_zero,
      Real.zero_rpow (by rwa [sub_add_cancel])]
    ring
  rcases eq_or_ne x w with rfl | hxw
  · rw [psiFun, sub_self x, abs_zero, Real.zero_rpow hq, mul_zero, div_zero]
    ring
  have h2 : psiFun p φ v w x = psiFun p φ u v x * |x - u| / |x - w| := by
    have h3 : |x - u| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hxu)
    rw [psiFun, psiFun]
    field_simp
  have h4 : ∀ y : ℝ, y ≠ 0 → |y| ^ (p - 1 + 1) = |y| ^ (p - 1) * |y| := fun y hy ↦
    Real.rpow_add_one (abs_ne_zero.2 hy) _
  have h5 : |x - w| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hxw)
  rw [h2, huv', h4 _ (sub_ne_zero.2 hxu), h4 _ (sub_ne_zero.2 hxw)]
  field_simp

/-- The value of `Ψ` at the midpoint of the gap. -/
private lemma psiFun_midpoint (p : ℝ) (φ : ℂ → ℂ) {u v : ℝ} (huv : u < v) :
    psiFun p φ u v ((u + v) / 2) =
      ‖φ ((u + v) / 2 : ℝ)‖ ^ p * ((u + v) / 2) ^ 2 / ((v - u) / 2) ^ 2 := by
  have h1 : |(u + v) / 2 - u| = (v - u) / 2 := by
    rw [abs_of_pos (by linarith)]
    ring
  have h2 : |(u + v) / 2 - v| = (v - u) / 2 := by
    rw [abs_of_neg (by linarith)]
    ring
  rw [psiFun, h1, h2, sq ((v - u) / 2)]

/-- Lemma 3.3 (b) for `Ψ`: it has the same integral on the gap and off the gap. -/
private lemma psiFun_balance (hp : 0 < p) (hφ : IsExtremal p φ) {u v : ℝ} (hu : φ u = 0)
    (hv : φ v = 0) (huv : u < v) :
    Integrable (psiFun p φ u v) ∧
      ∫ x in Ioo u v, psiFun p φ u v x = ∫ x in (Ioo u v)ᶜ, psiFun p φ u v x := by
  obtain ⟨hint, h0⟩ := hφ.integral_mul_sq_div_eq_zero hp hu hv huv.ne
  set F : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ p * (x ^ 2 / ((x - u) * (x - v)))
  have habs : psiFun p φ u v = fun x ↦ |F x| := by
    funext x
    simp only [F, psiFun, abs_mul, abs_div, abs_of_nonneg (sq_nonneg x),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_div_assoc]
  have hin : ∫ x in Ioo u v, psiFun p φ u v x = -∫ x in Ioo u v, F x := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have h1 : (x - u) * (x - v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
    rw [habs]
    exact abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg _) _)
      (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h1))
  have hout : ∫ x in (Ioo u v)ᶜ, psiFun p φ u v x = ∫ x in (Ioo u v)ᶜ, F x := by
    refine setIntegral_congr_fun measurableSet_Ioo.compl fun x hx ↦ ?_
    have h1 : 0 ≤ (x - u) * (x - v) := by
      rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hx
      rcases hx with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    rw [habs]
    exact abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (div_nonneg (sq_nonneg _) h1))
  refine ⟨habs ▸ hint.abs, ?_⟩
  have h2 := integral_add_compl (measurableSet_Ioo (a := u) (b := v)) hint
  rw [hin, hout]
  linarith

/-- For `p > 1`, `Ψ_n` has exactly one maximum point in `(t_n, t_{n+1})`. -/
theorem IsExtremal.existsUnique_isMaxOn_psiFun (hp : 1 < p) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) (n : ℕ) :
    ∃! ξ, ξ ∈ Ioo (t n) (t (n + 1)) ∧
      IsMaxOn (psiFun p φ (t n) (t (n + 1))) (Ioo (t n) (t (n + 1))) ξ := by
  have hp2 : (1 : ℝ) / 2 ≤ p := by linarith
  have h0 : ∀ m, t m ≠ 0 := fun m ↦ (ht.pos m).ne'
  have huv := ht.1 (Nat.lt_succ_self n)
  obtain ⟨σ, hσ, -, hsep⟩ := exists_sep hp2 hφ ht
  obtain ⟨c, a, hc, h⟩ := psiFun_eq_two hp hφ (ht.apply_eq_zero n) (ht.apply_eq_zero (n + 1))
    huv.ne
  refine existsUnique_isMaxOn_two (wpData_expo hp2 hφ _ _) hσ huv (fun i hi ↦ ?_) hc
    (by linarith) h
  have h1 := ne_of_expo_ne_zero (h0 n) (h0 (n + 1)) hi
  exact pt_far ht hsep n i h1.1 h1.2

/-- **Lemma 4.3.** For `p > 1` the maximum points `ξ_n` of `Ψ_n` stay away from the zeros. -/
theorem IsExtremal.exists_forall_isMaxOn_dist (hp : 1 < p) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n, ∀ ξ ∈ Ioo (t n) (t (n + 1)),
      IsMaxOn (psiFun p φ (t n) (t (n + 1))) (Ioo (t n) (t (n + 1))) ξ →
        ε ≤ ξ - t n ∧ ε ≤ t (n + 1) - ξ := by
  have hp2 : (1 : ℝ) / 2 ≤ p := by linarith
  have h0 : ∀ m, t m ≠ 0 := fun m ↦ (ht.pos m).ne'
  have hA : (0 : ℝ) ≤ max 2 p := zero_le_two.trans (le_max_left _ _)
  obtain ⟨σ, hσ, -, hsep⟩ := exists_sep hp2 hφ ht
  refine ⟨wpEps σ (max 2 p) (p - 1), wpEps_pos hσ hA (by linarith), fun n ξ hξ hmax ↦ ?_⟩
  have huv := ht.1 (Nat.lt_succ_self n)
  obtain ⟨c, a, hc, h⟩ := psiFun_eq_two hp hφ (ht.apply_eq_zero n) (ht.apply_eq_zero (n + 1))
    huv.ne
  have hbal := psiFun_balance (by linarith) hφ (ht.apply_eq_zero n) (ht.apply_eq_zero (n + 1)) huv
  refine wpEps_le_dist (wpData_expo hp2 hφ _ _) hσ (sep_gap ht hsep n) hA
    (fun i ↦ (expo_nonneg (by linarith) _ _ i).2) hsep (fun i hi ↦ ?_) hc (by linarith) h
    hbal.1 hbal.2 hξ hmax
  have h1 := ne_of_expo_ne_zero (h0 n) (h0 (n + 1)) hi
  exact pt_far ht hsep n i h1.1 h1.2

/-- The case of Lemma 4.4 where the maximum point is to the left of the midpoint: it uses the next
gap. -/
private lemma psiFun_le_midpoint_of_le (hp : 1 < p) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ i j : Option (realZeros φ), i ≠ j → σ ≤ |pt i - pt j|) {K ε ξ : ℝ} (hK : 1 ≤ K)
    (hε0 : 0 < ε) (hεσ : ε ≤ σ / 2) (n : ℕ)
    (h2 : t (n + 3) - t (n + 2) ≤ K * (t (n + 2) - t (n + 1)))
    (hξ : ξ ∈ Ioo (t (n + 1)) (t (n + 2)))
    (hmax : IsMaxOn (psiFun p φ (t (n + 1)) (t (n + 2))) (Ioo (t (n + 1)) (t (n + 2))) ξ)
    (hmid : ξ ≤ (t (n + 1) + t (n + 2)) / 2)
    (hεu : ε ≤ ξ - t (n + 1)) (hεv : ε ≤ t (n + 2) - ξ) :
    psiFun p φ (t (n + 1)) (t (n + 2)) ξ ≤
      wpMidConst σ (max 2 p) (p - 1) K ε * (t (n + 2) - t (n + 1)) ^ 2 *
        psiFun p φ (t (n + 1)) (t (n + 2)) ((t (n + 1) + t (n + 2)) / 2) := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hq : 0 < p - 1 := by linarith
  have h0 : ∀ m, t m ≠ 0 := fun m ↦ (ht.pos m).ne'
  have hA : (0 : ℝ) ≤ max 2 p := zero_le_two.trans (le_max_left _ _)
  have huv := ht.1 (show n + 1 < n + 2 by omega)
  have hvw := ht.1 (show n + 2 < n + 3 by omega)
  have hu := ht.apply_eq_zero (n + 1)
  have hv := ht.apply_eq_zero (n + 2)
  have hw := ht.apply_eq_zero (n + 3)
  obtain ⟨c, a, β, hc, hD, hβA, hβ, hΨ, hΦ⟩ :=
    psiFun_eq_three hp hφ hu hv hw huv.ne (huv.trans hvw).ne hvw.ne
  have hfar : ∀ i, β i ≠ 0 → pt i ≤ t (n + 1) - σ ∨ t (n + 3) + σ ≤ pt i := by
    intro i hi
    have h3 := ne_of_expo_ne_zero (h0 (n + 1)) (h0 (n + 2)) (hβ i hi).1
    rcases pt_far ht hsep (n + 1) i h3.1 h3.2 with h | h
    · exact Or.inl h
    rcases pt_far ht hsep (n + 2) i h3.2 (hβ i hi).2 with h' | h'
    · change t (n + 2) + σ ≤ pt i at h
      linarith
    · exact Or.inr h'
  have hbal' := psiFun_balance hp0 hφ hv hw hvw
  exact le_wpMidConst_mul hD hσ (sep_gap ht hsep (n + 1)) (sep_gap ht hsep (n + 2)) hK h2 hA
    hβA hsep hfar hc hq hΨ hΦ hbal'.1 hbal'.2 hξ hmax hmid hε0 hεu hεv hεσ

/-- The case of Lemma 4.4 where the maximum point is to the right of the midpoint: it uses the
previous gap, and is the mirror image of the first case. -/
private lemma psiFun_le_midpoint_of_ge (hp : 1 < p) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ i j : Option (realZeros φ), i ≠ j → σ ≤ |pt i - pt j|) {K ε ξ : ℝ} (hK : 1 ≤ K)
    (hε0 : 0 < ε) (hεσ : ε ≤ σ / 2) (n : ℕ)
    (h1 : t (n + 1) - t n ≤ K * (t (n + 2) - t (n + 1)))
    (hξ : ξ ∈ Ioo (t (n + 1)) (t (n + 2)))
    (hmax : IsMaxOn (psiFun p φ (t (n + 1)) (t (n + 2))) (Ioo (t (n + 1)) (t (n + 2))) ξ)
    (hmid : (t (n + 1) + t (n + 2)) / 2 ≤ ξ)
    (hεu : ε ≤ ξ - t (n + 1)) (hεv : ε ≤ t (n + 2) - ξ) :
    psiFun p φ (t (n + 1)) (t (n + 2)) ξ ≤
      wpMidConst σ (max 2 p) (p - 1) K ε * (t (n + 2) - t (n + 1)) ^ 2 *
        psiFun p φ (t (n + 1)) (t (n + 2)) ((t (n + 1) + t (n + 2)) / 2) := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hq : 0 < p - 1 := by linarith
  have h0 : ∀ m, t m ≠ 0 := fun m ↦ (ht.pos m).ne'
  have hA : (0 : ℝ) ≤ max 2 p := zero_le_two.trans (le_max_left _ _)
  have hzu := ht.1 (show n < n + 1 by omega)
  have huv := ht.1 (show n + 1 < n + 2 by omega)
  have hu := ht.apply_eq_zero (n + 1)
  have hv := ht.apply_eq_zero (n + 2)
  have hz := ht.apply_eq_zero n
  obtain ⟨c, a, β, hc, hD, hβA, hβ, hΨ, hΦ⟩ :=
    psiFun_eq_three hp hφ hv hu hz huv.ne' (hzu.trans huv).ne' hzu.ne'
  have hfar : ∀ i, β i ≠ 0 →
      -pt i ≤ -t (n + 2) - σ ∨ -t n + σ ≤ -pt i := by
    intro i hi
    have h3 := ne_of_expo_ne_zero (h0 (n + 2)) (h0 (n + 1)) (hβ i hi).1
    rcases pt_far ht hsep (n + 1) i h3.2 h3.1 with h | h
    · rcases pt_far ht hsep n i (hβ i hi).2 h3.2 with h' | h'
      · exact Or.inr (by linarith)
      · change pt i ≤ t (n + 1) - σ at h
        linarith
    · change t (n + 2) + σ ≤ pt i at h
      exact Or.inl (by linarith)
  have hbal' := psiFun_balance hp0 hφ hz hu hzu
  have hrefl : ∀ y, weightedProd (-a) (fun i ↦ -pt (φ := φ) i) β y =
      weightedProd a (pt (φ := φ)) β (-y) := fun y ↦ by
    have e := weightedProd_neg a (pt (φ := φ)) β (-y)
    rwa [neg_neg] at e
  have habs : ∀ y z : ℝ, |y - -z| = |-y - z| := fun y z ↦ by
    rw [← abs_neg]
    congr 1
    ring
  have key := le_wpMidConst_mul (s := fun i ↦ -pt (φ := φ) i) (β := β) (a := -a) (c := c)
    (q := p - 1) (u := -t (n + 2)) (v := -t (n + 1)) (w := -t n) (σ := σ) (A := max 2 p)
    (Ψ := fun y ↦ psiFun p φ (t (n + 1)) (t (n + 2)) (-y))
    (Φ := fun y ↦ psiFun p φ (t n) (t (n + 1)) (-y)) (K := K) (ε := ε) (ξ := -ξ)
    hD.neg hσ (by linarith [sep_gap ht hsep (n + 1)]) (by linarith [sep_gap ht hsep n]) hK
    (by linarith) hA hβA
    (fun i j hij ↦ by rw [neg_sub_neg, abs_sub_comm]; exact hsep i j hij) hfar hc hq
    (fun y ↦ by rw [psiFun_comm, hΨ, hrefl, habs, habs, habs])
    (fun y ↦ by rw [psiFun_comm, hΦ, hrefl, habs, habs, habs])
    hbal'.1.comp_neg
    (setIntegral_balance_comp_neg hbal'.2)
    ⟨neg_lt_neg hξ.2, neg_lt_neg hξ.1⟩
    (fun y hy ↦ by
      change psiFun p φ (t (n + 1)) (t (n + 2)) (-y) ≤
        psiFun p φ (t (n + 1)) (t (n + 2)) (- -ξ)
      rw [neg_neg]
      exact hmax (a := -y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    (by linarith) hε0 (by linarith [hεv]) (by linarith [hεu]) hεσ
  have e1 : (-t (n + 2) + -t (n + 1)) / 2 = -((t (n + 1) + t (n + 2)) / 2) := by ring
  have e2 : -t (n + 1) - -t (n + 2) = t (n + 2) - t (n + 1) := by ring
  simpa only [e1, e2, neg_neg] using key

/-- **Lemma 4.4**, for `p > 1` and with neighbouring gaps at most `K` times the gap (`K = 1` in the
paper, which needs the general case in Theorem 8.6): `Ψ_n ≤ C τ_n² Ψ_n(μ_n)` on `(t_n, t_{n+1})`. -/
theorem IsExtremal.exists_psiFun_le_midpoint (hp : 1 < p) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      t (n + 1) - t n ≤ K * (t (n + 2) - t (n + 1)) →
      t (n + 3) - t (n + 2) ≤ K * (t (n + 2) - t (n + 1)) →
      ∀ x ∈ Ioo (t (n + 1)) (t (n + 2)), psiFun p φ (t (n + 1)) (t (n + 2)) x ≤
        C * (t (n + 2) - t (n + 1)) ^ 2 *
          psiFun p φ (t (n + 1)) (t (n + 2)) ((t (n + 1) + t (n + 2)) / 2) := by
  have hp2 : (1 : ℝ) / 2 ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hq : 0 < p - 1 := by linarith
  have h0 : ∀ m, t m ≠ 0 := fun m ↦ (ht.pos m).ne'
  have hA : (0 : ℝ) ≤ max 2 p := zero_le_two.trans (le_max_left _ _)
  obtain ⟨σ, hσ, -, hsep⟩ := exists_sep hp2 hφ ht
  set ε := wpEps σ (max 2 p) (p - 1) with hε
  have hε0 : 0 < ε := wpEps_pos hσ hA hq
  have hεσ : ε ≤ σ / 2 := (wpEps_le _ _ _).trans (by linarith)
  refine ⟨wpMidConst σ (max 2 p) (p - 1) K ε, wpMidConst_pos hK hε0, fun n h1 h2 x hx ↦ ?_⟩
  have huv := ht.1 (show n + 1 < n + 2 by omega)
  have hu := ht.apply_eq_zero (n + 1)
  have hv := ht.apply_eq_zero (n + 2)
  obtain ⟨ξ, ⟨hξ, hmax⟩, -⟩ := hφ.existsUnique_isMaxOn_psiFun hp ht (n + 1)
  refine (hmax hx).trans ?_
  -- the maximum point is far from the zeros
  have hbal := psiFun_balance hp0 hφ hu hv huv
  obtain ⟨c₀, a₀, hc₀, h₀⟩ := psiFun_eq_two hp hφ hu hv huv.ne
  have hdist := wpEps_le_dist (wpData_expo hp2 hφ _ _) hσ (sep_gap ht hsep (n + 1)) hA
    (fun i ↦ (expo_nonneg (by linarith) _ _ i).2) hsep (fun i hi ↦ by
      have h3 := ne_of_expo_ne_zero (h0 (n + 1)) (h0 (n + 2)) hi
      exact pt_far ht hsep (n + 1) i h3.1 h3.2) hc₀ hq h₀ hbal.1 hbal.2 hξ hmax
  rw [← hε] at hdist
  rcases le_total ξ ((t (n + 1) + t (n + 2)) / 2) with hmid | hmid
  · exact psiFun_le_midpoint_of_le hp hφ ht hσ hsep hK hε0 hεσ n h2 hξ hmax hmid hdist.1 hdist.2
  · exact psiFun_le_midpoint_of_ge hp hφ ht hσ hsep hK hε0 hεσ n h1 hξ hmax hmid hdist.1 hdist.2

/-! ### No long run of large gaps -/

/-- There is no infinite run of gaps larger than `M > 1`: otherwise `φ` has type less than `π`. -/
private lemma exists_gap_le (hp : 1 ≤ p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t) {M : ℝ}
    (hM : 1 < M) (n₀ : ℕ) : ∃ n, n₀ ≤ n ∧ t (n + 1) - t n ≤ M := by
  by_contra hcon
  push Not at hcon
  have hp0 : 0 < p := by linarith
  have : 0 < M := by linarith
  have h0 : ∀ m, t 0 ≤ t m := fun m ↦ ht.1.monotone (Nat.zero_le m)
  have htail : ∀ j : ℕ, M * ((j : ℝ) + 1) ≤ t (n₀ + 1 + j) := by
    intro j
    induction j with
    | zero =>
      have h1 := hcon n₀ le_rfl
      have h2 := ht.2.1.trans_le (h0 n₀)
      simp only [Nat.cast_zero, zero_add, mul_one, add_zero]
      linarith
    | succ j ih =>
      have h1 := hcon (n₀ + 1 + j) (by omega)
      rw [show n₀ + 1 + (j + 1) = n₀ + 1 + j + 1 by omega, Nat.cast_succ]
      linarith
  have hprod := hasProd_one_sub_sq_div_sq (t := Real.pi) hφ.1.1 hφ.1.2.1 hφ.2.1 (hφ.even hp)
    ht.1 ht.2.1 ht.2.2.2 (fun n ↦ hφ.deriv_ne_zero (by linarith) (ht.apply_eq_zero n))
  have hbound : ∀ z : ℂ, ‖φ z‖ ≤
      (1 + ‖z‖ ^ 2 / t 0 ^ 2) ^ (n₀ + 1) * Real.exp (Real.pi / M * ‖z‖) := by
    intro z
    set r := ‖z‖
    set b : ℕ → ℝ := fun k ↦ 1 + r ^ 2 / t k ^ 2
    have hb1 : ∀ k, 1 ≤ b k := fun k ↦ le_add_of_nonneg_right (by positivity)
    have hN : ∀ m, ∏ k ∈ Finset.range (n₀ + 1 + m), b k ≤
        (1 + r ^ 2 / t 0 ^ 2) ^ (n₀ + 1) * Real.exp (Real.pi / M * r) := by
      intro m
      rw [Finset.prod_range_add]
      refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun k _ ↦ zero_le_one.trans (hb1 _))
        (by positivity)
      · refine (Finset.prod_le_prod₀ (fun k _ ↦ zero_le_one.trans (hb1 k)) fun k _ ↦ ?_).trans_eq
          (by rw [Finset.prod_const, Finset.card_range])
        exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos ht.2.1 2)
          (pow_le_pow_left₀ ht.2.1.le (h0 k) 2))
      · have h1 := prod_one_add_div_sq_le (y := r / M) (by positivity) m
        rw [show Real.pi * (r / M) = Real.pi / M * r by ring] at h1
        refine (Finset.prod_le_prod₀ (fun k _ ↦ zero_le_one.trans (hb1 _)) fun j _ ↦ ?_).trans h1
        refine add_le_add le_rfl ?_
        rw [div_pow, div_div, ← mul_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (pow_le_pow_left₀ (by positivity) (htail j) 2)
    refine le_of_tendsto (hprod z).norm (.of_forall fun F ↦ ?_)
    have hF : F ⊆ Finset.range (n₀ + 1 + (F.sup id + 1)) := fun k hk ↦ by
      have h1 : k ≤ F.sup id := Finset.le_sup (f := id) hk
      rw [Finset.mem_range]
      omega
    refine (Finset.prod_le_prod₀ (g := b) (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_).trans
      ((Finset.prod_le_prod_of_subset_of_one_le₀ hF
        (fun k _ ↦ zero_le_one.trans (hb1 k)) fun k _ _ ↦ hb1 k).trans (hN _))
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hτ : Real.pi / M < Real.pi := div_lt_self Real.pi_pos hM
  refine hφ.not_isExpTypeLE hp0 hτ fun ε hε ↦ ?_
  obtain ⟨C, hC⟩ := one_add_sq_div_pow_le ht.2.1 hε (Nat.succ_pos n₀)
  refine ⟨C, fun z ↦ (hbound z).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (hC _ (norm_nonneg z)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- If the gaps are not bounded, then there are large gaps, far from the origin, that are not
smaller than their neighbours. -/
private lemma exists_large_gap (hp : 1 ≤ p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t)
    (h : ∀ G : ℝ, ∃ n, G < t (n + 1) - t n) {M : ℝ} (hM : 1 < M) :
    ∃ n, M < t (n + 2) - t (n + 1) ∧ t (n + 1) - t n ≤ t (n + 2) - t (n + 1) ∧
      t (n + 3) - t (n + 2) ≤ t (n + 2) - t (n + 1) := by
  set g : ℕ → ℝ := fun n ↦ t (n + 1) - t n
  obtain ⟨n₀, -, hn₀⟩ := exists_gap_le hp hφ ht hM 0
  obtain ⟨B, hB⟩ : BddAbove (g '' Iic n₀) := ((finite_Iic n₀).image g).bddAbove
  obtain ⟨n₁, hn₁⟩ := h (max M B)
  have h01 : n₀ < n₁ := by
    by_contra hc
    have := hB ⟨n₁, not_lt.1 hc, rfl⟩
    exact (hn₁.trans_le (this.trans (le_max_right _ _))).false
  obtain ⟨n₂, h12, hn₂⟩ := exists_gap_le hp hφ ht hM (n₁ + 1)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.Icc n₀ n₂) g
    ⟨n₁, Finset.mem_Icc.2 ⟨h01.le, by omega⟩⟩
  rw [Finset.mem_Icc] at hm
  have hMm : M < g m := ((le_max_left _ _).trans_lt hn₁).trans_le
    (hmax n₁ (Finset.mem_Icc.2 ⟨h01.le, by omega⟩))
  have hm0 : m ≠ n₀ := fun e ↦ (hMm.trans_le (e ▸ hn₀)).false
  have hm2 : m ≠ n₂ := fun e ↦ (hMm.trans_le (e ▸ hn₂)).false
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact ⟨k, hMm, hmax k (Finset.mem_Icc.2 ⟨by omega, by omega⟩),
    hmax (k + 2) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)⟩

/-! ### The gaps are bounded -/

/-- The inequality that Theorem 3.6 gives on a gap, for a nonnegative function `f ∈ PW^p`: `φ`
has constant sign there. -/
private lemma gap_inequality (hp : 1 ≤ p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t) (n : ℕ)
    {f : ℂ → ℂ} (hf : f ∈ PW p) {F : ℝ → ℝ} (hF : ∀ x : ℝ, f x = F x) (hF0 : ∀ x, 0 ≤ F x) :
    ∃ G : ℝ → ℝ, Integrable G ∧
      (∀ x : ℝ, φ x ≠ 0 → G x = F x * ‖φ x‖ ^ (p - 1)) ∧ (∀ x : ℝ, φ x = 0 → G x = 0) ∧
      ∫ x in Ioo (t n) (t (n + 1)), G x ≤
        normPow p φ * F 0 + ∫ x in (Ioo (t n) (t (n + 1)))ᶜ, G x := by
  have hp0 : 0 < p := by linarith
  have hφ0 : φ ≠ 0 := fun h ↦ by
    have := hφ.2.1
    rw [h] at this
    exact zero_ne_one this
  have hN : 0 < normPow p φ := by
    have h1 := hφ.pointConst_eq hp0
    have h2 := pointConst_pos hp0
    rw [h1] at h2
    exact inv_pos.1 h2
  have hre : ∀ x : ℝ, ((φ x).re : ℂ) = φ x := fun x ↦
    Complex.ext rfl (by simp [hφ.im_ofReal_eq_zero hp0 x])
  have hnorm : ∀ x : ℝ, |(φ x).re| = ‖φ x‖ := fun x ↦ by
    rw [← Complex.norm_real (φ x).re |>.trans (Real.norm_eq_abs _), hre]
  set H : ℝ → ℝ := fun x ↦ F x * (‖φ x‖ ^ (p - 2) * (φ x).re) with hH
  have hfΦ : ∀ x : ℝ, f x * dualFun p φ x = ((H x / normPow p φ : ℝ) : ℂ) := fun x ↦ by
    rw [dualFun, hF]
    conv_lhs => arg 2; arg 2; rw [← hre x]
    rw [hre x]
    conv_lhs => arg 2; arg 2; rw [← hre x]
    simp only [hH]
    push_cast
    ring
  have hHint : Integrable H := by
    have h1 := (integrable_mul_dualFun hp hφ.1 hf).re.mul_const (normPow p φ)
    refine h1.congr (.of_forall fun x ↦ ?_)
    simp only [hfΦ, RCLike.re_to_complex, Complex.ofReal_re]
    exact div_mul_cancel₀ _ hN.ne'
  have hHtot : ∫ x, H x = normPow p φ * F 0 := by
    have h1 := (isExtremal_iff_forall_integral_mul_dualFun hp hφ.1 hφ0).1 hφ f hf
    simp only [hfΦ] at h1
    have h2 : f 0 = F 0 := by simpa using hF 0
    rw [integral_complex_ofReal, h2, Complex.ofReal_inj, integral_div, div_eq_iff hN.ne'] at h1
    rw [h1, mul_comm]
  have habs : ∀ x, |H x| = F x * (‖φ x‖ ^ (p - 2) * ‖φ x‖) := fun x ↦ by
    simp only [hH, abs_mul, abs_of_nonneg (hF0 x),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hnorm]
  refine ⟨fun x ↦ |H x|, hHint.abs, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have h1 : 0 < ‖φ x‖ := norm_pos_iff.2 hx
    change |H x| = _
    rw [habs, show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one h1.ne']
  · change |H x| = 0
    rw [habs, hx, norm_zero, mul_zero, mul_zero]
  set I := Ioo (t n) (t (n + 1)) with hI
  have hno : ∀ x ∈ I, (φ x).re ≠ 0 := by
    intro x hx h
    have h1 : φ x = 0 := by rw [← hre x, h, Complex.ofReal_zero]
    exact pt_notMem_Ioo ht n (some ⟨x, h1⟩) hx
  have hcont : Continuous fun x : ℝ ↦ (φ x).re :=
    Complex.continuous_re.comp (hφ.1.1.continuous.comp Complex.continuous_ofReal)
  have hsign : (∀ x ∈ I, 0 ≤ H x) ∨ ∀ x ∈ I, H x ≤ 0 := by
    have h1 : (∀ x ∈ I, 0 ≤ (φ x).re) ∨ ∀ x ∈ I, (φ x).re ≤ 0 := by
      by_contra h
      rw [not_or] at h
      push Not at h
      obtain ⟨⟨a, ha, ha0⟩, ⟨b, hb, hb0⟩⟩ := h
      obtain ⟨c, hc, hc0⟩ := isPreconnected_Ioo.intermediate_value ha hb hcont.continuousOn
        (show (0 : ℝ) ∈ Icc (φ a).re (φ b).re from ⟨ha0.le, hb0.le⟩)
      exact hno c hc hc0
    have h2 : ∀ x, 0 ≤ F x * ‖φ x‖ ^ (p - 2) := fun x ↦
      mul_nonneg (hF0 x) (Real.rpow_nonneg (norm_nonneg _) _)
    simp only [hH, ← mul_assoc]
    exact h1.imp (fun h x hx ↦ mul_nonneg (h2 x) (h x hx))
      fun h x hx ↦ mul_nonpos_of_nonneg_of_nonpos (h2 x) (h x hx)
  have h1 : ∫ x in I, |H x| = |∫ x in I, H x| := by
    rcases hsign with h | h
    · rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo h)]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ abs_of_nonneg (h x hx)
    · have h2 : ∫ x in I, H x ≤ 0 := setIntegral_nonpos measurableSet_Ioo h
      rw [abs_of_nonpos h2, ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ abs_of_nonpos (h x hx)
  have h2 := integral_add_compl (measurableSet_Ioo (a := t n) (b := t (n + 1))) hHint
  rw [← hI, hHtot] at h2
  have h3 : |∫ x in Iᶜ, H x| ≤ ∫ x in Iᶜ, |H x| := abs_integral_le_integral_abs
  rw [h1, show ∫ x in I, H x = normPow p φ * F 0 - ∫ x in Iᶜ, H x by linarith]
  refine (abs_sub _ _).trans (add_le_add ?_ h3)
  rw [abs_of_nonneg (mul_nonneg hN.le (hF0 0))]

/-- The gaps are bounded for `p = 1`. -/
private lemma exists_gap_bound_one (hφ : IsExtremal 1 φ) (ht : IsZeroSeq φ t) :
    ∃ G : ℝ, ∀ n, t (n + 1) - t n ≤ G := by
  refine ⟨max 4 (2 * Real.sqrt (normPow 1 φ)), fun n ↦ ?_⟩
  rcases le_total (t (n + 1) - t n) 4 with hτ4 | hτ4
  · exact hτ4.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  set u := t n with hu
  set v := t (n + 1) with hv
  set μ := (u + v) / 2 with hμ
  have hu0 : 0 < u := ht.pos n
  have huv : u < v := ht.1 (Nat.lt_succ_self n)
  have hτ2 : (0 : ℝ) < Real.pi / 2 := by positivity
  obtain ⟨g, hg, hgx, hgint⟩ := exists_sinc hτ2 μ
  set F : ℝ → ℝ := fun x ↦ Real.sinc (Real.pi / 2 * (x - μ)) ^ 2 with hFdef
  have : ENNReal.HolderTriple 2 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  have hf : g * g ∈ PW 1 := by
    have h := AnalysisToolkit.mul_mem_paleyWienerLp (r := 1) hg hg
    rwa [add_halves, ← ENNReal.ofReal_one] at h
  have hF : ∀ x : ℝ, (g * g) x = F x := fun x ↦ by
    simp only [Pi.mul_apply, hgx, hFdef]
    push_cast
    ring
  have hF0 : ∀ x, 0 ≤ F x := fun x ↦ sq_nonneg _
  obtain ⟨G, hGint, hG1, hG0, hineq⟩ := gap_inequality le_rfl hφ ht n hf hF hF0
  rw [← hu, ← hv] at hineq
  have hFtot : ∫ x, F x = 2 := by
    rw [hFdef, hgint]
    field_simp
  have hFint : Integrable F := by
    by_contra h
    rw [integral_undef h] at hFtot
    exact two_ne_zero hFtot.symm
  have hGF : ∀ x, G x ≤ F x := fun x ↦ by
    by_cases h : φ x = 0
    · rw [hG0 x h]
      exact hF0 x
    · rw [hG1 x h, sub_self, Real.rpow_zero, mul_one]
  have hGI : ∫ x in Ioo u v, G x = ∫ x in Ioo u v, F x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have h : φ x ≠ 0 := fun h ↦ pt_notMem_Ioo ht n (some ⟨x, h⟩) hx
    change G x = F x
    rw [hG1 x h, sub_self, Real.rpow_zero, mul_one]
  have hGc : ∫ x in (Ioo u v)ᶜ, G x ≤ ∫ x in (Ioo u v)ᶜ, F x :=
    setIntegral_mono hGint.integrableOn hFint.integrableOn hGF
  have htail : ∫ x in (Ioo u v)ᶜ, F x ≤ 1 / 2 := by
    have h1 := setIntegral_compl_Ioo_le (B := 4 / Real.pi ^ 2) (r := 2) huv one_lt_two hFint
      (fun x hx ↦ by
        have hxμ : x - μ ≠ 0 := by
          intro h
          exact hx ⟨by linarith, by linarith⟩
        have h2 : Real.pi / 2 * (x - μ) ≠ 0 := mul_ne_zero hτ2.ne' hxμ
        rw [← hμ, hFdef]
        simp only
        rw [Real.sinc_of_ne_zero h2, div_pow, Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs,
          show 4 / Real.pi ^ 2 * ((x - μ) ^ 2)⁻¹ = 1 / (Real.pi / 2 * (x - μ)) ^ 2 by
            field_simp
            ring]
        exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _))
    refine h1.trans ?_
    rw [show (1 : ℝ) - 2 = -1 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, div_one,
      Real.rpow_neg_one, inv_div]
    have h3 : 2 / (v - u) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h4 : 4 / Real.pi ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    have h5 : 0 ≤ 2 / (v - u) := div_nonneg zero_le_two (by linarith)
    have : 0 ≤ 4 / Real.pi ^ 2 := by positivity
    nlinarith [mul_le_mul h4 h3 h5 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsum := integral_add_compl (measurableSet_Ioo (a := u) (b := v)) hFint
  have h1 : 1 ≤ normPow 1 φ * F 0 := by
    rw [hFtot] at hsum
    linarith
  have hμ0 : 0 < μ := by linarith
  have h2 : F 0 ≤ 1 / μ ^ 2 := by
    have h3 : Real.pi / 2 * (0 - μ) ≠ 0 := mul_ne_zero hτ2.ne' (by linarith)
    simp only [hFdef]
    rw [Real.sinc_of_ne_zero h3, div_pow]
    refine (div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)).trans ?_
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [show (Real.pi / 2 * (0 - μ)) ^ 2 = (Real.pi / 2) ^ 2 * μ ^ 2 by ring]
    refine le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ?_)
    linarith [Real.pi_gt_three]
  have hN : 0 ≤ normPow 1 φ := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have h3 : μ ^ 2 ≤ normPow 1 φ := by
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 hN)
    rwa [mul_one_div, one_le_div (by positivity)] at h4
  have h5 : μ ≤ Real.sqrt (normPow 1 φ) := Real.le_sqrt_of_sq_le h3
  linarith

/-- On the middle of a large gap, the integral of `|φ|^q` is at least `|φ(μ)|^q` times a
constant. -/
private lemma mul_norm_rpow_le_integral (hp : 1 < p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t)
    {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ i j : Option (realZeros φ), i ≠ j → σ ≤ |pt i - pt j|) (n : ℕ) :
    σ / 2 * ((2 / Real.pi) ^ (p - 1) * ‖φ ((t n + t (n + 1)) / 2 : ℝ)‖ ^ (p - 1)) ≤
      ∫ y in (-(σ / 4))..(σ / 4), ‖φ ((t n + t (n + 1)) / 2 + y : ℝ)‖ ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hp2 : (1 : ℝ) / 2 ≤ p := by linarith
  have hq : 0 < p - 1 := by linarith
  set μ := (t n + t (n + 1)) / 2 with hμ
  have hgap := sep_gap ht hsep n
  have hcount : ∀ a : ℝ, zeroCount φ (Icc a (a + σ / 2)) ≤ 1 := by
    intro a
    have hsub : ∀ x ∈ {x : ℝ | x ∈ Icc a (a + σ / 2) ∧ φ x = 0},
        ∀ y ∈ {x : ℝ | x ∈ Icc a (a + σ / 2) ∧ φ x = 0}, x = y := by
      intro x hx y hy
      by_contra h
      have h1 := hsep (some ⟨x, hx.2⟩) (some ⟨y, hy.2⟩) fun e ↦
        h (congrArg Subtype.val (Option.some_injective _ e))
      change σ ≤ |x - y| at h1
      have h2 : |x - y| ≤ σ / 2 := abs_le.2
        ⟨by linarith [hx.1.1, hy.1.2], by linarith [hx.1.2, hy.1.1]⟩
      linarith
    unfold zeroCount
    rcases Set.eq_empty_or_nonempty {x : ℝ | x ∈ Icc a (a + σ / 2) ∧ φ x = 0} with h | ⟨x, hx⟩
    · rw [h, finsum_mem_empty]
      exact zero_le_one
    · rw [show {x : ℝ | x ∈ Icc a (a + σ / 2) ∧ φ x = 0} = {x} from
        Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy ↦ hsub y hy x hx⟩, finsum_mem_singleton,
        analyticOrderNatAt_zero hp2 hφ hx.2]
  have hdist : ∀ s ∈ realZeros φ, σ / 2 ≤ |μ - s| := by
    intro s hs
    have h1 := pt_notMem_Ioo ht n (some ⟨s, hs⟩)
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at h1
    change s ≤ t n ∨ t (n + 1) ≤ s at h1
    rw [le_abs]
    rcases h1 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  set w : ℝ → ℝ := fun y ↦ ‖φ (μ + y : ℝ)‖ ^ (p - 1)
  have hw : Continuous w := (hφ.1.1.continuous.comp (Complex.continuous_ofReal.comp
    (continuous_const.add continuous_id))).norm.rpow_const fun _ ↦ Or.inr hq.le
  have hwn : Continuous fun y ↦ w (-y) := hw.comp continuous_neg
  set m := (2 / Real.pi) ^ (p - 1) * ‖φ μ‖ ^ (p - 1) with hm
  have hm0 : 0 ≤ m := mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (norm_nonneg _) _)
  have hpt : ∀ y ∈ Icc (-(σ / 4)) (σ / 4), 2 * m ≤ w y + w (-y) := by
    intro y hy
    have h1 := symmetrization_lower_bound (ψ := φ) (t := Real.pi) (η := σ / 2) (ξ := μ) (y := y)
      (m := 1) hφ.1.1 hφ.1.2.1 (fun z hz ↦ hφ.im_eq_zero_of_apply_eq_zero hp0 hz) (by positivity)
      hcount hdist (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ (p - 1) / 2 by linarith)
    have h3 : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ ((p - 1) / 2) = x ^ (p - 1) := fun x hx ↦ by
      rw [← Real.rpow_natCast_mul hx]
      congr 1
      push_cast
      ring
    rw [Real.mul_rpow (by positivity) (sq_nonneg _), mul_one, h3 _ (by positivity),
      h3 _ (norm_nonneg _), ← hm, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at h2
    have h4 : w (-y) = ‖φ (μ - y : ℝ)‖ ^ (p - 1) := by
      simp only [w, ← sub_eq_add_neg]
    have h5 : ∀ x : ℝ, 0 ≤ x → (x ^ ((p - 1) / 2)) ^ 2 = x ^ (p - 1) := fun x hx ↦ by
      rw [← Real.rpow_mul_natCast hx]
      congr 1
      push_cast
      ring
    have h6 : m ^ 2 ≤ w y * w (-y) := by
      have h7 := pow_le_pow_left₀ hm0 h2 2
      rw [mul_pow (‖φ (μ - y : ℝ)‖ ^ ((p - 1) / 2)), h5 _ (norm_nonneg _),
        h5 _ (norm_nonneg _)] at h7
      rw [h4, mul_comm]
      exact h7
    have h8 : 0 ≤ w y := Real.rpow_nonneg (norm_nonneg _) _
    have h9 : 0 ≤ w (-y) := Real.rpow_nonneg (norm_nonneg _) _
    nlinarith [sq_nonneg (w y - w (-y))]
  have hle : -(σ / 4) ≤ σ / 4 := by linarith
  have h1 := intervalIntegral.integral_mono_on hle
    (intervalIntegrable_const (μ := volume) (c := 2 * m))
    ((hw.intervalIntegrable _ _).add (hwn.intervalIntegrable _ _)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add
    (hw.intervalIntegrable _ _) (hwn.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg, neg_neg] at h1
  change σ / 2 * m ≤ ∫ y in (-(σ / 4))..(σ / 4), w y
  linarith

/-- The lower bound of the last step of Theorem 1.4 (c): the integral of
`x² sinc⁴(π(x - μ)/4) |φ x|^(p-1)` over a gap of length at least `4`. -/
private lemma le_setIntegral_gap (hp : 1 < p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hsep : ∀ i j : Option (realZeros φ), i ≠ j → σ ≤ |pt i - pt j|) (n : ℕ)
    (hτ : 4 < t (n + 2) - t (n + 1)) {μ : ℝ} (hμ : μ = (t (n + 1) + t (n + 2)) / 2)
    {G : ℝ → ℝ} (hGint : Integrable G)
    (hGF : ∀ x : ℝ, G x = x ^ 2 * Real.sinc (Real.pi / 4 * (x - μ)) ^ 4 * ‖φ x‖ ^ (p - 1)) :
    σ * (2 / Real.pi) ^ (p - 1) / 128 * μ ^ 2 * ‖φ μ‖ ^ (p - 1) ≤
      ∫ x in Ioo (t (n + 1)) (t (n + 2)), G x := by
  have hq : 0 < p - 1 := by linarith
  set u := t (n + 1) with hu
  set v := t (n + 2) with hv
  have hu0 : 0 < u := ht.pos _
  have hμ2 : 2 ≤ μ := by linarith
  have : 0 < μ := by linarith
  have hG0 : ∀ x, 0 ≤ G x := fun x ↦ by
    rw [hGF]
    positivity
  have h1 := mul_norm_rpow_le_integral hp hφ ht hσ hsep (n + 1)
  rw [← hu, ← hv, ← hμ] at h1
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ ‖φ x‖ ^ (p - 1))] at h1
  set l := μ + -(σ / 4) with hl
  set r := μ + σ / 4
  have hlr : l ≤ r := by linarith
  have hpow : Continuous fun x : ℝ ↦ ‖φ x‖ ^ (p - 1) :=
    (hφ.1.1.continuous.comp Complex.continuous_ofReal).norm.rpow_const fun _ ↦ Or.inr hq.le
  have h2 : μ ^ 2 / 64 * ∫ x in l..r, ‖φ x‖ ^ (p - 1) ≤ ∫ x in l..r, G x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hlr
      ((hpow.intervalIntegrable _ _).const_mul _) hGint.intervalIntegrable fun x hx ↦ ?_
    rw [hGF]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    have h3 : |x - μ| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h4 : μ / 2 ≤ x := by linarith [(abs_le.1 h3).1]
    have h5 : 1 / 2 ≤ Real.sinc (Real.pi / 4 * (x - μ)) := by
      refine half_le_sinc ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
      exact (mul_le_mul (by linarith [Real.pi_lt_four] : Real.pi / 4 ≤ 1) h3 (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    have h8 : (μ / 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    have h9 : (1 / 2 : ℝ) ^ 4 ≤ Real.sinc (Real.pi / 4 * (x - μ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h5 4
    refine le_trans (le_of_eq (by ring)) (mul_le_mul h8 h9 (by positivity) (sq_nonneg _))
  have h10 : ∫ x in l..r, G x ≤ ∫ x in Ioo u v, G x := by
    rw [intervalIntegral.integral_of_le hlr]
    refine setIntegral_mono_set hGint.integrableOn (.of_forall fun x ↦ ?_)
      (.of_forall fun x hx ↦ ?_)
    · exact hG0 x
    · have : σ ≤ v - u := by linarith
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h1
    (show 0 ≤ μ ^ 2 / 64 by positivity)).trans (h2.trans h10))
  ring

/-- The upper bound of the last step of Theorem 1.4 (c): Hölder's inequality off the gap. -/
private lemma setIntegral_compl_le_holder (hp : 1 < p) (hφ : IsExtremal p φ) {u v : ℝ}
    (hu : φ u = 0) (hv : φ v = 0) (hu0 : 0 ≤ u) (huv : 4 ≤ v - u) {G : ℝ → ℝ}
    (hGF : ∀ x : ℝ,
      G x = x ^ 2 * Real.sinc (Real.pi / 4 * (x - (u + v) / 2)) ^ 4 * ‖φ x‖ ^ (p - 1)) :
    ∫ x in (Ioo u v)ᶜ, G x ≤ (∫ x in (Ioo u v)ᶜ, psiFun p φ u v x) ^ ((p - 1) / p) *
      (∫ x in (Ioo u v)ᶜ, gapWeight p u v x) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < p - 1 := by linarith
  set Ψ := psiFun p φ u v with hΨdef
  set W : ℝ → ℝ := gapWeight p u v
  have hbal := psiFun_balance hp0 hφ hu hv (by linarith)
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x ↦ by
    simp only [hΨdef, psiFun]
    positivity
  have hmul : ∀ x, G x = Ψ x ^ ((p - 1) / p) * W x ^ (1 / p) := by
    intro x
    by_cases hx : φ x = 0
    · have h1 : Ψ x = 0 := by
        simp only [hΨdef, psiFun, hx, norm_zero, Real.zero_rpow hp0.ne', zero_mul, zero_div]
      rw [hGF, hx, norm_zero, Real.zero_rpow hq.ne', mul_zero, h1,
        Real.zero_rpow (div_pos hq hp0).ne', zero_mul]
    have hxu : x - u ≠ 0 := sub_ne_zero.2 fun e ↦ hx (e ▸ hu)
    have hxv : x - v ≠ 0 := sub_ne_zero.2 fun e ↦ hx (e ▸ hv)
    rw [hGF]
    exact mul_rpow_eq_rpow_mul_rpow hp (norm_nonneg _)
      (mul_pos (abs_pos.2 hxu) (abs_pos.2 hxv))
  simp only [hmul]
  exact setIntegral_rpow_mul_rpow_le hp hbal.1 (integrable_gapWeight hp hu0 huv) hΨ0
    (gapWeight_nonneg p u v) _

/-- The gaps are bounded for `p > 1`. -/
private lemma exists_gap_bound (hp : 1 < p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t) :
    ∃ G : ℝ, ∀ n, t (n + 1) - t n ≤ G := by
  by_contra hcon
  push Not at hcon
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := hp.le
  have hp2 : (1 : ℝ) / 2 ≤ p := by linarith
  have hq : 0 < p - 1 := by linarith
  obtain ⟨σ, hσ, hσ1, hsep⟩ := exists_sep hp2 hφ ht
  obtain ⟨C, hC, h44⟩ := hφ.exists_psiFun_le_midpoint hp ht le_rfl
  set c₁ := σ * (2 / Real.pi) ^ (p - 1) / 128
  set c₂ := 8 * (2 : ℝ) ^ (4 * p + 2 * (p - 1)) * 2 ^ (2 * p - 1) / (2 * p - 1)
  have hc₁0 : 0 < c₁ := by positivity
  have h2p : 0 < 2 * p - 1 := by linarith
  have : 0 < c₂ := by positivity
  set K₀ := (4 * C) ^ (p - 1) * c₂ / c₁ ^ p
  have : 0 < K₀ := by positivity
  set M := max 4 (K₀ ^ p⁻¹)
  have hM4 : 4 ≤ M := le_max_left _ _
  obtain ⟨n, hn, hleft, hright⟩ := exists_large_gap hp1 hφ ht hcon (M := M) (by linarith)
  set u := t (n + 1)
  set v := t (n + 2)
  set τ := v - u
  set μ := (u + v) / 2 with hμ
  have hτ4 : 4 < τ := hM4.trans_lt hn
  have hτ0 : 0 < τ := by linarith
  have hu0 : 0 < u := ht.pos _
  have huv : u < v := ht.1 (Nat.lt_succ_self _)
  have hμ2 : 2 ≤ μ := by linarith
  have hμ0 : 0 < μ := by linarith
  have hzu : φ u = 0 := ht.apply_eq_zero (n + 1)
  have hzv : φ v = 0 := ht.apply_eq_zero (n + 2)
  have hI : ∀ x ∈ Ioo u v, φ x ≠ 0 := fun x hx h ↦
    pt_notMem_Ioo ht (n + 1) (some ⟨x, h⟩) hx
  have hμI : μ ∈ Ioo u v := ⟨by linarith, by linarith⟩
  set a := ‖φ μ‖
  have ha0 : 0 < a := norm_pos_iff.2 (hI μ hμI)
  -- the function of Theorem 3.6
  set F : ℝ → ℝ := fun x ↦ x ^ 2 * Real.sinc (Real.pi / 4 * (x - μ)) ^ 4 with hFdef
  obtain ⟨f, hf, hfF⟩ := exists_sq_mul_sinc_pow hp1 μ
  have hF0 : ∀ x, 0 ≤ F x := fun x ↦ by
    simp only [hFdef]
    positivity
  obtain ⟨G, hGint, hG1, hG0, hineq⟩ := gap_inequality hp1 hφ ht (n + 1) hf hfF hF0
  have hF00 : F 0 = 0 := by simp [hFdef]
  change ∫ x in Ioo u v, G x ≤ normPow p φ * F 0 + ∫ x in (Ioo u v)ᶜ, G x at hineq
  rw [hF00, mul_zero, zero_add] at hineq
  have hGF : ∀ x : ℝ, G x = F x * ‖φ x‖ ^ (p - 1) := fun x ↦ by
    by_cases h : φ x = 0
    · rw [hG0 x h, h, norm_zero, Real.zero_rpow hq.ne', mul_zero]
    · exact hG1 x h
  have hlow : c₁ * μ ^ 2 * a ^ (p - 1) ≤ ∫ x in Ioo u v, G x :=
    le_setIntegral_gap hp hφ ht hσ hσ1 hsep n hτ4 hμ hGint hGF
  -- the upper bound
  set Ψ := psiFun p φ u v with hΨdef
  have hbal := psiFun_balance hp0 hφ hzu hzv huv
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x ↦ by
    simp only [hΨdef, psiFun]
    positivity
  set W : ℝ → ℝ := gapWeight p u v
  set W : ℝ → ℝ := gapWeight p u v
  have hW0 : ∀ x, 0 ≤ W x := gapWeight_nonneg p u v
  have hτ4' : 4 ≤ v - u := hτ4.le
  set H₁ := ∫ x in (Ioo u v)ᶜ, Ψ x
  set H₂ := ∫ x in (Ioo u v)ᶜ, W x
  have hΨμ : Ψ μ = a ^ p * μ ^ 2 / (τ / 2) ^ 2 := psiFun_midpoint p φ huv
  have hΨμ0 : 0 ≤ Ψ μ := hΨ0 μ
  have hH₁le : H₁ ≤ C * τ ^ 3 * Ψ μ := by
    rw [← hbal.2]
    have h1 : ∀ x ∈ Ioo u v, Ψ x ≤ C * τ ^ 2 * Ψ μ := fun x hx ↦
      h44 n (by rw [one_mul]; exact hleft) (by rw [one_mul]; exact hright) x hx
    have h2 := setIntegral_mono_on (μ := volume) hbal.1.integrableOn
      (integrableOn_const (by simp) (C := C * τ ^ 2 * Ψ μ)) measurableSet_Ioo h1
    rw [setIntegral_const, Real.volume_real_Ioo_of_le huv.le, smul_eq_mul] at h2
    exact h2.trans_eq (by ring)
  have hH₂le : H₂ ≤ c₂ * μ ^ 2 * τ ^ (1 - 2 * p) := setIntegral_compl_gapWeight_le hp hu0.le hτ4'
  have hup : ∫ x in (Ioo u v)ᶜ, G x ≤ H₁ ^ ((p - 1) / p) * H₂ ^ (1 / p) :=
    setIntegral_compl_le_holder hp hφ hzu hzv hu0.le hτ4' hGF
  -- conclusion
  have hH₁0 : 0 ≤ H₁ := setIntegral_nonneg measurableSet_Ioo.compl fun x _ ↦ hΨ0 x
  have hH₂0 : 0 ≤ H₂ := setIntegral_nonneg measurableSet_Ioo.compl fun x _ ↦ hW0 x
  have hmain : (c₁ * μ ^ 2 * a ^ (p - 1)) ^ p ≤
      (C * τ ^ 3 * Ψ μ) ^ (p - 1) * (c₂ * μ ^ 2 * τ ^ (1 - 2 * p)) := by
    have h1 := hlow.trans (hineq.trans hup)
    have h2 := Real.rpow_le_rpow (by positivity) h1 hp0.le
    rw [Real.mul_rpow (Real.rpow_nonneg hH₁0 _) (Real.rpow_nonneg hH₂0 _), ← Real.rpow_mul hH₁0,
      ← Real.rpow_mul hH₂0, div_mul_cancel₀ _ hp0.ne', one_div_mul_cancel hp0.ne',
      Real.rpow_one] at h2
    exact h2.trans (mul_le_mul (Real.rpow_le_rpow hH₁0 hH₁le hq.le) hH₂le hH₂0
      (Real.rpow_nonneg (by positivity) _))
  have hτp : τ ^ p ≤ K₀ :=
    rpow_le_of_gap_estimates hp hC hc₁0 hτ0 hμ0 ha0 hΨμ hmain
  have h1 : τ ≤ K₀ ^ p⁻¹ := by
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hτ0.le _) hτp (inv_nonneg.2 hp0.le)
    rwa [Real.rpow_rpow_inv hτ0.le hp0.ne'] at h2
  exact (hn.trans_le (h1.trans (le_max_right _ _))).false

/-- A sequence with bounded gaps gives a uniformly dense set of zeros. -/
private lemma uniformlyDense_of_gap_le (ht : IsZeroSeq φ t) {G : ℝ}
    (hG : ∀ n, t (n + 1) - t n ≤ G) : UniformlyDense (realZeros φ) := by
  have h0 := ht.2.1
  have hG0 : 0 < G := lt_of_lt_of_le (sub_pos.2 (ht.1 Nat.zero_lt_one)) (hG 0)
  set L := 2 * t 0 + G
  -- the intervals that are not to the left of the origin
  have key : ∀ a : ℝ, -(L / 2) ≤ a → ∃ n, t n ∈ Icc a (a + L) := by
    intro a ha
    rcases le_or_gt a (t 0) with h | h
    · exact ⟨0, h, by linarith⟩
    have hex : ∃ n, a ≤ t n := (ht.2.2.1.eventually_ge_atTop a).exists
    have h1 := Nat.find_spec hex
    have h2 : Nat.find hex ≠ 0 := fun e ↦ by
      rw [e] at h1
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h2
    have h3 := Nat.find_min hex (show m < Nat.find hex by omega)
    rw [not_le] at h3
    rw [hm] at h1
    refine ⟨m + 1, h1, ?_⟩
    linarith [hG m]
  refine ⟨L, by positivity, fun a ↦ ?_⟩
  rcases le_or_gt (-(L / 2)) a with ha | ha
  · obtain ⟨n, hn⟩ := key a ha
    exact ⟨t n, ht.apply_eq_zero n, hn⟩
  · obtain ⟨n, hn⟩ := key (-a - L) (by linarith)
    refine ⟨-t n, (ht.2.2.2 _).2 ⟨n, Or.inr (by push_cast; rfl)⟩, ?_, ?_⟩
    · linarith [hn.2]
    · linarith [hn.1]

/-- **Theorem 1.4 (c).** If `p ≥ 1`, the zero set of the extremal function is uniformly dense. -/
theorem IsExtremal.uniformlyDense (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    UniformlyDense (realZeros φ) := by
  obtain ⟨t, ht, -⟩ := hφ.exists_zeros hp
  rcases hp.eq_or_lt with rfl | h1
  · obtain ⟨G, hG⟩ := exists_gap_bound_one hφ ht
    exact uniformlyDense_of_gap_le ht hG
  · obtain ⟨G, hG⟩ := exists_gap_bound h1 hφ ht
    exact uniformlyDense_of_gap_le ht hG

end PointEval
