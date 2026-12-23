/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Separated
public import PointEvaluation.Convex

/-!
# The zeros of an extremal function are uniformly dense (Theorem 1.4 (c), Lemmas 4.2, 4.3, 4.4)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-- The function `Ψ` of Lemma 4.2, for real numbers `s i` with exponents `α i`. -/
noncomputable def weightedProd {ι : Type*} (a : ℝ) (s α : ι → ℝ) (x : ℝ) : ℝ :=
  Real.exp (a * x) * ∏' i, if |s i| ≤ 1 then |x - s i| ^ α i
    else |1 - x / s i| ^ α i * Real.exp (α i * x / s i)

/-- **Lemma 4.2.** The product converges, its zeros are the points `s i`, and its logarithmic
derivative is strictly decreasing on every interval without points `s i`. -/
theorem weightedProd_logDeriv_strictAntiOn {ι : Type*} [Countable ι] [Nonempty ι] {s α : ι → ℝ}
    (hs : Function.Injective s) (hfin : ∀ R : ℝ, {i | |s i| ≤ R}.Finite) (hα : ∀ i, 0 < α i)
    (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) (a : ℝ) :
    (∀ x, Multipliable fun i ↦ if |s i| ≤ 1 then |x - s i| ^ α i
        else |1 - x / s i| ^ α i * Real.exp (α i * x / s i)) ∧
      (∀ x, weightedProd a s α x = 0 ↔ ∃ i, x = s i) ∧
      ∀ u v : ℝ, (∀ i, s i ∉ Ioo u v) →
        DifferentiableOn ℝ (weightedProd a s α) (Ioo u v) ∧
          StrictAntiOn (logDeriv (weightedProd a s α)) (Ioo u v) := by
  sorry

/-- The logarithmic derivative in Lemma 4.2, as a series. -/
theorem hasSum_logDeriv_weightedProd {ι : Type*} [Countable ι] {s α : ι → ℝ}
    (hfin : ∀ R : ℝ, {i | |s i| ≤ R}.Finite) (hsum : Summable fun i ↦ α i / (1 + s i ^ 2)) (a : ℝ)
    {x : ℝ} (hx : ∀ i, s i ≠ x) :
    HasSum (fun i ↦ α i * (1 / (x - s i) + if |s i| ≤ 1 then 0 else 1 / s i))
      (logDeriv (weightedProd a s α) x - a) := by
  sorry

/-- The function `Ψ` of two zeros `u ≠ v` of `φ` is, off `u` and `v`, a constant times a function
of Lemma 4.2: the points are `0`, with exponent `2`, and the zeros, with exponent `p`, or `p - 1`
for `u` and `v`. -/
theorem IsExtremal.exists_psiFun_eq_weightedProd (hp : 1 / 2 ≤ p) (hφ : IsExtremal p φ) {u v : ℝ}
    (hu : φ u = 0) (hv : φ v = 0) (huv : u ≠ v) :
    ∃ c a : ℝ, 0 < c ∧ ∀ x : ℝ, x ≠ u → x ≠ v → psiFun p φ u v x =
      c * weightedProd a (fun i : Option (realZeros φ) ↦ i.elim 0 fun s ↦ (s : ℝ))
        (fun i ↦ i.elim 2 fun s ↦ if (s : ℝ) = u ∨ (s : ℝ) = v then p - 1 else p) x := by
  sorry

/-- For `p > 1`, `Ψ_n` has exactly one maximum point in `(t_n, t_{n+1})`. -/
theorem IsExtremal.existsUnique_isMaxOn_psiFun (hp : 1 < p) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) (n : ℕ) :
    ∃! ξ, ξ ∈ Ioo (t n) (t (n + 1)) ∧
      IsMaxOn (psiFun p φ (t n) (t (n + 1))) (Ioo (t n) (t (n + 1))) ξ := by
  sorry

/-- **Lemma 4.3.** For `p > 1` the maximum points `ξ_n` of `Ψ_n` stay away from the zeros. -/
theorem IsExtremal.exists_forall_isMaxOn_dist (hp : 1 < p) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n, ∀ ξ ∈ Ioo (t n) (t (n + 1)),
      IsMaxOn (psiFun p φ (t n) (t (n + 1))) (Ioo (t n) (t (n + 1))) ξ →
        ε ≤ ξ - t n ∧ ε ≤ t (n + 1) - ξ := by
  sorry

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
  sorry

/-- **Theorem 1.4 (c).** If `p ≥ 1`, the zero set of the extremal function is uniformly dense. -/
theorem IsExtremal.uniformlyDense (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    UniformlyDense (realZeros φ) := by
  sorry

end PointEval
