/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Basic

/-!
# Concentration of the functions of `PW²` on an interval (Section 3.3)

The paper quotes the largest eigenvalue `λ₀(c)` of the time–frequency concentration operator from
tables. Here `∫_I |f|² ≤ Λ ∫ |f|²` is proved with `Λ` the Hilbert–Schmidt norm of the operator on
even functions: a little larger than `λ₀`, and enough for Section 5.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {f : ℂ → ℂ}

/-- The even and odd parts (`s = 1`, `s = -1`) of the kernel `sin(π(x-y))/(π(x-y))`. -/
noncomputable def parityKernel (s x y : ℝ) : ℝ :=
  (Real.sinc (Real.pi * (x - y)) + s * Real.sinc (Real.pi * (x + y))) / 2

/-- Concentration on an interval, with the Hilbert–Schmidt norms of the two parts of the kernel. -/
theorem setIntegral_normSq_le_of_hilbertSchmidt (hf : f ∈ PW 2) {δ H : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H)
    (h : ∀ s ∈ ({1, -1} : Set ℝ),
      ∫ x in Icc (-δ) δ, ∫ y in Icc (-δ) δ, parityKernel s x y ^ 2 ≤ H ^ 2) (μ : ℝ) :
    ∫ x in Icc (μ - δ) (μ + δ), ‖f x‖ ^ 2 ≤ H * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  sorry

/-- `λ₀(3π/5) ≤ 0.8595` (Table 1: `0.85899…`). -/
theorem concentration_three_fifths (hf : f ∈ PW 2) {δ : ℝ} (hδ : δ ≤ 3 / 5) (μ : ℝ) :
    ∫ x in Icc (μ - δ) (μ + δ), ‖f x‖ ^ 2 ≤ 0.8595 * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  sorry

/-- `λ₀(2) ≤ 0.8813` (Table 1: `0.88055…`). -/
theorem concentration_two_div_pi (hf : f ∈ PW 2) {δ : ℝ} (hδ : δ ≤ 2 / Real.pi) (μ : ℝ) :
    ∫ x in Icc (μ - δ) (μ + δ), ‖f x‖ ^ 2 ≤ 0.8813 * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  sorry

/-- `λ₀(2π/3) ≤ 0.8973` (Table 1: `0.89610…`). -/
theorem concentration_two_thirds (hf : f ∈ PW 2) {δ : ℝ} (hδ : δ ≤ 2 / 3) (μ : ℝ) :
    ∫ x in Icc (μ - δ) (μ + δ), ‖f x‖ ^ 2 ≤ 0.8973 * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  sorry

end PointEval
