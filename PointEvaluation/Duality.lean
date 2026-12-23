/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Dense

/-!
# Traces of duality for `1/2 ≤ p < 1`, and the size of an extremal function (Section 8.1)
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-- **Lemma 8.2.** For a set `Λ` with separation constant at least `δ`,
`∑_{λ ∈ Λ} |f'(λ)|^p ≤ C ‖f‖_p^p` for `f ∈ PW^p`, with `C = C(p, δ)`. -/
theorem exists_tsum_norm_deriv_rpow_le (hp : 0 < p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : Set ℝ, IsSeparated δ Λ → ∀ f ∈ PW p,
      Summable (fun a : Λ ↦ ‖deriv f (a : ℝ)‖ ^ p) ∧
        ∑' a : Λ, ‖deriv f (a : ℝ)‖ ^ p ≤ C * normPow p f := by
  sorry

/-- An extremal function grows like `e^{π|Im z|}` off the real axis. -/
theorem IsExtremal.le_log_norm_of_mul_norm_le (hp : 0 < p) (hφ : IsExtremal p φ) {θ ε : ℝ}
    (hθ : 0 < θ) (hε : 0 < ε) : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → θ * ‖z‖ ≤ |z.im| →
      (Real.pi - ε) * |z.im| ≤ Real.log ‖φ z‖ := by
  sorry

/-- The zeros of an extremal function are not lacunary: for every `κ > 0` and `R` large there is a
zero in `(R, (1 + κ) R)` and one in `(-(1 + κ) R, -R)`. -/
theorem IsExtremal.exists_zero_mem_Ioo (hp : 0 < p) (hφ : IsExtremal p φ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      (∃ s ∈ Ioo R ((1 + κ) * R), φ s = 0) ∧ ∃ s ∈ Ioo R ((1 + κ) * R), φ (-s : ℝ) = 0 := by
  sorry

/-- **Lemma 8.3.** For `1/2 ≤ p < ∞`, `|φ(x)| ≥ C dist(x, Z(φ)) / (1 + |x|)^γ` on `ℝ`. -/
theorem IsExtremal.exists_infDist_le (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ x : ℝ,
      C * Metric.infDist x (realZeros φ) / (1 + |x|) ^ γ ≤ ‖φ x‖ := by
  sorry

/-- (8.4): for `1 ≤ p < ∞` one can take `γ = 4/p`. -/
theorem IsExtremal.exists_infDist_le_of_one_le (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      C * Metric.infDist x (realZeros φ) / (1 + |x|) ^ (4 / p) ≤ ‖φ x‖ := by
  sorry

/-- (8.5): `dist(x, Z(φ)) / |φ(x)| = o((1 + |x|)^{4/p})` as `x → ±∞`, for `1 ≤ p < ∞`. -/
theorem IsExtremal.tendsto_infDist_div (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    Tendsto (fun x : ℝ ↦ Metric.infDist x (realZeros φ) / ‖φ x‖ / (1 + |x|) ^ (4 / p))
      (cocompact ℝ) (𝓝 0) := by
  sorry

/-- **Theorem 8.1**, first part: for `1/2 ≤ p < 1`, `Φ` is a tempered distribution, since it is
integrable with a weight `(1 + |x|)^{-N}`. -/
theorem IsExtremal.exists_integrable_dualFun_mul (hp : p ∈ Ico (1 / 2 : ℝ) 1)
    (hφ : IsExtremal p φ) :
    ∃ N : ℕ, Integrable fun x : ℝ ↦ ‖dualFun p φ x‖ * ((1 + |x|) ^ N)⁻¹ := by
  sorry

/-- **Theorem 8.1.** For `1/2 ≤ p < 1`, `f(0) = ∫ f Φ` for every function `f` in `PW²` whose
restriction to `ℝ` is a Schwartz function. -/
theorem IsExtremal.integral_mul_dualFun_of_schwartz (hp : p ∈ Ico (1 / 2 : ℝ) 1)
    (hφ : IsExtremal p φ) {f : ℂ → ℂ} (hf : f ∈ PW 2) (g : SchwartzMap ℝ ℂ)
    (hg : ∀ x : ℝ, f x = g x) : ∫ x : ℝ, f x * dualFun p φ x = f 0 := by
  sorry

end PointEval
