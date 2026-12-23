/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Duality

/-!
# The de Branges space of an extremal function (Section 8.2)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-- The measure `dm_p = |φ(x)|^{p-2} dx`. -/
noncomputable def dBMeasure (p : ℝ) (φ : ℂ → ℂ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (‖φ x‖ ^ (p - 2))

/-- The space `B_p`: the entire functions of exponential type at most `π` that are limits in
`L²(m_p)` of functions of `PW^p ∩ L²(m_p)`. By `dBSpace_complete` it is the closure of
`PW^p ∩ L²(m_p)` in `L²(m_p)`. -/
def dBSpace (p : ℝ) (φ : ℂ → ℂ) : Set (ℂ → ℂ) :=
  {F | Differentiable ℂ F ∧ AnalysisToolkit.IsExpTypeLE Real.pi F ∧
    MemLp (fun x : ℝ ↦ F x) 2 (dBMeasure p φ) ∧
    ∀ ε : ℝ, 0 < ε → ∃ f ∈ PW p, MemLp (fun x : ℝ ↦ f x) 2 (dBMeasure p φ) ∧
      ∫ x : ℝ, ‖F x - f x‖ ^ 2 ∂dBMeasure p φ < ε}

/-- The functions `e_0 = φ` and `e_s(z) = z φ(z) / (z - s)` for the zeros `s` of `φ`. -/
noncomputable def dBBasis (φ : ℂ → ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  if s = 0 then φ z else z * dslope φ s z

/-- **Lemma 8.4.** For `1 ≤ p < ∞` and `ω` entire of exponential type `0`, not constant,
`∫ |ω|² |φ|^p = ∞`. -/
theorem IsExtremal.lintegral_normSq_mul_eq_top (hp : 1 ≤ p) (hφ : IsExtremal p φ) {ω : ℂ → ℂ}
    (hω : Differentiable ℂ ω) (h0 : AnalysisToolkit.IsExpTypeLE 0 ω)
    (hc : ¬ ∃ c, ∀ z, ω z = c) :
    ∫⁻ x : ℝ, ENNReal.ofReal (‖ω x‖ ^ 2 * ‖φ x‖ ^ p) = ∞ := by
  sorry

/-- The space `B_1` is trivial (remark before Theorem 8.5). -/
theorem mem_dBSpace_one_iff (hφ : IsExtremal 1 φ) {F : ℂ → ℂ} :
    F ∈ dBSpace 1 φ ↔ ∃ c : ℂ, F = c • φ := by
  sorry

/-- **Theorem 8.5**: `B_p` is a linear space. -/
theorem dBSpace_add_smul_mem {F G : ℂ → ℂ} (hF : F ∈ dBSpace p φ) (hG : G ∈ dBSpace p φ) (c : ℂ) :
    F + c • G ∈ dBSpace p φ := by
  sorry

/-- **Theorem 8.5**: `B_p` is complete, so it is the closure of `PW^p ∩ L²(m_p)`. -/
theorem deBranges_complete (hp : 1 < p) (hφ : IsExtremal p φ) {f : ℕ → ℂ → ℂ}
    (hf : ∀ k, f k ∈ PW p ∧ MemLp (fun x : ℝ ↦ f k x) 2 (dBMeasure p φ))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ x : ℝ, ‖f k x - f l x‖ ^ 2 ∂dBMeasure p φ < ε) :
    ∃ F ∈ dBSpace p φ,
      Tendsto (fun k ↦ ∫ x : ℝ, ‖F x - f k x‖ ^ 2 ∂dBMeasure p φ) atTop (𝓝 0) := by
  sorry

/-- **Theorem 8.5**: `B_p` is complete. -/
theorem dBSpace_complete (hp : 1 < p) (hφ : IsExtremal p φ) {F : ℕ → ℂ → ℂ}
    (hF : ∀ k, F k ∈ dBSpace p φ)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ x : ℝ, ‖F k x - F l x‖ ^ 2 ∂dBMeasure p φ < ε) :
    ∃ G ∈ dBSpace p φ,
      Tendsto (fun k ↦ ∫ x : ℝ, ‖G x - F k x‖ ^ 2 ∂dBMeasure p φ) atTop (𝓝 0) := by
  sorry

/-- **Theorem 8.5**: the functions `e_s`, `s ∈ Z(φ) ∪ {0}`, are in `B_p`, are not zero and are
orthogonal. -/
theorem dBBasis_orthogonal (hp : 1 < p) (hφ : IsExtremal p φ) {s r : ℝ}
    (hs : s = 0 ∨ φ s = 0) (hr : r = 0 ∨ φ r = 0) :
    dBBasis φ s ∈ dBSpace p φ ∧ 0 < ∫ x : ℝ, ‖dBBasis φ s x‖ ^ 2 ∂dBMeasure p φ ∧
      (s ≠ r → ∫ x : ℝ, dBBasis φ s x * starRingEnd ℂ (dBBasis φ r x) ∂dBMeasure p φ = 0) := by
  sorry

/-- (8.10), with the explicit bound of the proof. -/
theorem IsExtremal.tsum_inv_norm_dBBasis_le (hp : 1 < p) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) :
    Summable (fun n : ℕ ↦ ((∫ x : ℝ, ‖dBBasis φ (t n) x‖ ^ 2 ∂dBMeasure p φ) * t n ^ 2)⁻¹) ∧
      ∑' n : ℕ, ((∫ x : ℝ, ‖dBBasis φ (t n) x‖ ^ 2 ∂dBMeasure p φ) * t n ^ 2)⁻¹ ≤
        (∫ x in (0 : ℝ)..t 0, x ^ 2 * ‖φ x‖ ^ p)⁻¹ := by
  sorry

/-- **Theorem 8.5**: the functions `e_s` span a dense subspace of `B_p`. -/
theorem dBBasis_dense (hp : 1 < p) (hφ : IsExtremal p φ) {F : ℂ → ℂ} (hF : F ∈ dBSpace p φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℝ) (c : ℝ → ℂ), (∀ s ∈ S, s = 0 ∨ φ s = 0) ∧
      ∫ x : ℝ, ‖F x - ∑ s ∈ S, c s * dBBasis φ s x‖ ^ 2 ∂dBMeasure p φ < ε := by
  sorry

/-- **Theorem 8.5**, axiom (H1): division by a nonreal zero. -/
theorem dBSpace_H1 (hp : 1 < p) (hφ : IsExtremal p φ) {F : ℂ → ℂ} (hF : F ∈ dBSpace p φ) {w : ℂ}
    (hw : w.im ≠ 0) (h0 : F w = 0) :
    (fun z ↦ (z - starRingEnd ℂ w) * dslope F w z) ∈ dBSpace p φ ∧
      ∫ x : ℝ, ‖((x : ℂ) - starRingEnd ℂ w) * dslope F w x‖ ^ 2 ∂dBMeasure p φ =
        ∫ x : ℝ, ‖F x‖ ^ 2 ∂dBMeasure p φ := by
  sorry

/-- **Theorem 8.5**, axiom (H2): point evaluations are continuous (at every point). -/
theorem dBSpace_H2 (hp : 1 < p) (hφ : IsExtremal p φ) (w : ℂ) :
    ∃ C : ℝ, ∀ F ∈ dBSpace p φ, ‖F w‖ ^ 2 ≤ C * ∫ x : ℝ, ‖F x‖ ^ 2 ∂dBMeasure p φ := by
  sorry

/-- **Theorem 8.5**, axiom (H3): the reflection `F*(z) = conj F(conj z)`. -/
theorem dBSpace_H3 {F : ℂ → ℂ} (hF : F ∈ dBSpace p φ) :
    (fun z ↦ starRingEnd ℂ (F (starRingEnd ℂ z))) ∈ dBSpace p φ ∧
      ∫ x : ℝ, ‖starRingEnd ℂ (F (starRingEnd ℂ (x : ℂ)))‖ ^ 2 ∂dBMeasure p φ =
        ∫ x : ℝ, ‖F x‖ ^ 2 ∂dBMeasure p φ := by
  sorry

/-- **Theorem 8.6**, corrected: `∑ 1 / (|φ(μ_n)|^p n⁴) < ∞`, `μ_n` the midpoints between the zeros.
The paper has `n²`, which is false: `IsExtremal.not_summable_midpoint`. -/
theorem IsExtremal.summable_midpoint (hp : 1 < p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t) :
    Summable fun n : ℕ ↦
      (‖φ ((t n + t (n + 1)) / 2 : ℝ)‖ ^ p * ((n : ℝ) + 1) ^ 4)⁻¹ := by
  sorry

/-- The series (8.12) of the paper, with `n²`, diverges for every `p`. -/
theorem IsExtremal.not_summable_midpoint (hp : 1 ≤ p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t) :
    ¬ Summable fun n : ℕ ↦
      (‖φ ((t n + t (n + 1)) / 2 : ℝ)‖ ^ p * ((n : ℝ) + 1) ^ 2)⁻¹ := by
  sorry

end PointEval
