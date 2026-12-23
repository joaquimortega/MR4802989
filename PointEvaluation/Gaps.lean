/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Prolate
public import PointEvaluation.Convex

/-!
# Numerical bounds for the zeros (Section 5, Theorem 1.5)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p : ℝ} {φ : ℂ → ℂ} {t : ℕ → ℝ}

/-- **Theorem 5.1 (a)**: `|t| ≥ 1/2` for every zero `t` of an extremal function, `0 < p < ∞`. -/
theorem IsExtremal.half_le_abs_of_apply_eq_zero (hp : 0 < p) (hφ : IsExtremal p φ) {x : ℝ}
    (hx : φ x = 0) : 1 / 2 ≤ |x| := by
  sorry

/-- **Theorem 5.1 (b)**: `t_{n+1} - t_n ≥ 3/5` for `p > 2`. -/
theorem IsExtremal.three_fifths_le_sub (hp : 2 < p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t)
    (n : ℕ) : 3 / 5 ≤ t (n + 1) - t n := by
  sorry

/-- The function `G_α` of (5.10). -/
noncomputable def gFun (α x : ℝ) : ℝ := Real.cos (Real.pi * α * x) / (1 - 4 * (α * x) ^ 2)

/-- The ratio in Lemmas 5.2 and 5.3. -/
noncomputable def ratioFun (α p x : ℝ) : ℝ :=
  ((3 - 2 * x) / (1 + 2 * x)) ^ (p - 1) * (gFun α (1 - x) / gFun α x) ^ p

/-- The number `A` of Lemma 5.2. -/
noncomputable def constA (α p : ℝ) : ℝ :=
  4 / 3 * ∫ x in (0 : ℝ)..(1 / 2), (1 / 4 - x ^ 2) * (2 - min 1 (2 * ratioFun α p x))

/-- The number `B` of Lemma 5.2. -/
noncomputable def constB (β : ℝ) : ℝ :=
  (16 / 3 - 4 * Real.log 3 + β ^ 2 * ((4 + 3 * Real.log 3) / 3)) *
    (1 / (√(4 - β ^ 2) + 2)) ^ 2

/-- **Lemma 5.2.** `Λ` stands for a bound `λ₀(πδ) ≤ Λ` of the concentration on the intervals of
length `2δ`. -/
theorem IsExtremal.one_sub_le_mul_max (hp : 2 < p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t)
    {δ₀ γ : ℝ} (hδ₀ : 0 < δ₀) (h1 : ∀ n, δ₀ ≤ t (n + 1) - t n) (h2 : γ ≤ t 0) (h3 : δ₀ ≤ γ) {n : ℕ}
    {δ Λ : ℝ} (hδ : δ = t (n + 1) - t n) (h4 : δ ≤ 3 / 2 * δ₀) (hΛ : Λ ≤ 1)
    (hconc : ∀ f ∈ PW 2, ∀ μ : ℝ,
      ∫ x in Icc (μ - δ) (μ + δ), ‖f x‖ ^ 2 ≤ Λ * ∫ x : ℝ, ‖f x‖ ^ 2) :
    1 - Λ ≤ δ * max (constA (δ / δ₀) p) (constB (δ / (γ + δ / 2))) := by
  sorry

/-- **Lemma 5.3**, in `α`. (The points where a denominator of `G_α` vanishes are excluded.) -/
theorem ratioFun_antitoneOn_left {p x : ℝ} (hp : 0 < p) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    AntitoneOn (fun α ↦ ratioFun α p x)
      {α | α ∈ Icc (1 : ℝ) (3 / 2) ∧ α * (1 - x) ≠ 1 / 2 ∧ α * x ≠ 1 / 2} := by
  sorry

/-- **Lemma 5.3**, in `p`. -/
theorem ratioFun_antitoneOn_right {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) (3 / 2))
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (h1 : α * (1 - x) ≠ 1 / 2) (h2 : α * x ≠ 1 / 2) :
    AntitoneOn (fun p ↦ ratioFun α p x) (Ioi 0) := by
  sorry

/-- **Theorem 1.5 (a).** `t_1 ≥ 2/π` for `2 ≤ p ≤ 4`. -/
theorem IsExtremal.two_div_pi_le (hp : p ∈ Icc (2 : ℝ) 4) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) : 2 / Real.pi ≤ t 0 := by
  sorry

/-- **Theorem 1.5 (b).** `t_{n+1} - t_n ≥ 2/3` for `2 ≤ p ≤ 4`. -/
theorem IsExtremal.two_thirds_le_sub (hp : p ∈ Icc (2 : ℝ) 4) (hφ : IsExtremal p φ)
    (ht : IsZeroSeq φ t) (n : ℕ) : 2 / 3 ≤ t (n + 1) - t n := by
  sorry

end PointEval
