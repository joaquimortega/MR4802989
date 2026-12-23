/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Variation

/-!
# The zeros of an extremal function are separated (Theorem 1.4 (a), (b), and Lemma 4.1)
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ ψ : ℂ → ℂ}

/-- **Lemma 4.1.** `ψ` of exponential type with real zeros, at most `m` of them, with
multiplicities, in an interval of length `η`. If `0 < η ≤ dist(ξ, Z(ψ))` and `|y| ≤ η/2`, then
`|ψ(ξ - y) ψ(ξ + y)| ≥ (2/π)^{2m} |ψ(ξ)|²`. (The paper has an additional factor `3/4`.) -/
theorem symmetrization_lower_bound {t : ℝ} (hψ : Differentiable ℂ ψ)
    (ht : AnalysisToolkit.IsExpTypeLE t ψ) (hz : ∀ z, ψ z = 0 → z.im = 0) {η ξ y : ℝ} {m : ℕ}
    (hη : 0 < η) (hm : ∀ a : ℝ, zeroCount ψ (Icc a (a + η)) ≤ m)
    (hξ : ∀ s ∈ realZeros ψ, η ≤ |ξ - s|) (hy : |y| ≤ η / 2) :
    (2 / Real.pi) ^ (2 * m) * ‖ψ ξ‖ ^ 2 ≤ ‖ψ ((ξ - y : ℝ) : ℂ)‖ * ‖ψ ((ξ + y : ℝ) : ℂ)‖ := by
  sorry

/-- The quantitative form of Theorem 1.4 (a): for `k ≥ max(2, 4/p)`, `k` distinct zeros in `[1, ∞)`
are not in an interval shorter than a number `δ` that depends only on `p` and `k`. -/
theorem exists_forall_zeros_spread (hp : 0 < p) {k : ℕ} (hk : 2 ≤ k) (hkp : 4 / p ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ, IsExtremal p φ → ∀ s : Fin k → ℝ, StrictMono s → (∀ i, 1 ≤ s i) →
      (∀ i, φ (s i) = 0) → ∀ i j, (∀ l, s i ≤ s l ∧ s l ≤ s j) → δ ≤ s j - s i := by
  sorry

/-- The number of zeros in the intervals of length `1` is bounded, with multiplicities. -/
theorem IsExtremal.exists_zeroCount_le (hp : 0 < p) (hφ : IsExtremal p φ) :
    ∃ d : ℕ, ∀ a : ℝ, zeroCount φ (Icc a (a + 1)) ≤ d := by
  sorry

/-- **Theorem 1.4 (a).** The zero set of an extremal function is a finite union of uniformly
discrete sets. (The zeros are real: `IsExtremal.im_eq_zero_of_apply_eq_zero`.) -/
theorem IsExtremal.exists_iUnion_uniformlyDiscrete (hp : 0 < p) (hφ : IsExtremal p φ) :
    ∃ (N : ℕ) (Λ : Fin N → Set ℝ), (∀ i, UniformlyDiscrete (Λ i)) ∧ realZeros φ = ⋃ i, Λ i := by
  sorry

/-- **Theorem 1.4 (b).** If `p ≥ 1/2`, the zero set is uniformly discrete. -/
theorem IsExtremal.uniformlyDiscrete (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) :
    UniformlyDiscrete (realZeros φ) := by
  sorry

end PointEval
