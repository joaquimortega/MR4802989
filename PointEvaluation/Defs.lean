/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.PaleyWiener.PlancherelPolyaBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Definitions of the paper

`PW p` is the Paley–Wiener space `PW^p`, `0 < p < ∞`: the entire functions of exponential type at
most `π` whose restriction to `ℝ` is in `L^p(ℝ)`. `pointConst p` is the smallest constant `C_p` in
`|f(0)|^p ≤ C_p ∫ |f|^p`, and the solutions of the extremal problem (1.6) are the functions with
`IsExtremal p φ`. The numbers are those of the paper (J. Anal. Math. 153 (2024), 595–670).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PointEval

/-- The Paley–Wiener space `PW^p` of the paper: entire functions of exponential type at most `π`
with restriction to the real line in `L^p`. -/
noncomputable def PW (p : ℝ) : Submodule ℂ (ℂ → ℂ) :=
  AnalysisToolkit.paleyWienerLp Real.pi (ENNReal.ofReal p)

/-- The integral `‖f‖_p^p = ∫ |f(x)|^p dx` over the real line. -/
noncomputable def normPow (p : ℝ) (f : ℂ → ℂ) : ℝ := ∫ x : ℝ, ‖f x‖ ^ p

/-- The constant `C_p` of (1.1): the infimum of the constants `C ≥ 0` such that
`|f(0)|^p ≤ C ‖f‖_p^p` for all `f ∈ PW^p`. -/
noncomputable def pointConst (p : ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ f ∈ PW p, ‖f 0‖ ^ p ≤ C * normPow p f}

/-- `φ` is a solution of the extremal problem (1.6): `φ ∈ PW^p`, `φ(0) = 1`, and the norm of `φ` is
the smallest one among the functions of `PW^p` with value `1` at the origin. -/
def IsExtremal (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  φ ∈ PW p ∧ φ 0 = 1 ∧ ∀ f ∈ PW p, f 0 = 1 → normPow p φ ≤ normPow p f

/-- The number of zeros of `f` in the set `S` of real numbers, with multiplicities (`0` if there
are infinitely many). -/
noncomputable def zeroCount (f : ℂ → ℂ) (S : Set ℝ) : ℕ :=
  ∑ᶠ t ∈ {t : ℝ | t ∈ S ∧ f t = 0}, analyticOrderNatAt f t

/-- The separation constant `σ(Λ)` is at least `δ`: distinct points of `Λ` are at distance at least
`δ`. -/
def IsSeparated (δ : ℝ) (Λ : Set ℝ) : Prop := Λ.Pairwise fun a b ↦ δ ≤ |a - b|

/-- `Λ` is uniformly discrete: its separation constant is positive. -/
def UniformlyDiscrete (Λ : Set ℝ) : Prop := ∃ δ : ℝ, 0 < δ ∧ IsSeparated δ Λ

/-- `Λ` is uniformly dense: for some `L > 0`, every interval of length `L` meets `Λ`. -/
def UniformlyDense (Λ : Set ℝ) : Prop := ∃ L : ℝ, 0 < L ∧ ∀ a : ℝ, (Λ ∩ Icc a (a + L)).Nonempty

/-- The real zeros of `φ`. -/
def realZeros (φ : ℂ → ℂ) : Set ℝ := {t : ℝ | φ t = 0}

/-- The dual function `Φ = |φ|^{p-2} φ / ‖φ‖_p^p` of (3.4), on the real line. -/
noncomputable def dualFun (p : ℝ) (φ : ℂ → ℂ) (x : ℝ) : ℂ :=
  ((‖φ x‖ ^ (p - 2) / normPow p φ : ℝ) : ℂ) * φ x

/-- `t 0 < t 1 < …` are the positive zeros of `φ`, the zeros of `φ` are the points `± t n`, and
`t n → ∞`. The zeros `t_1, t_2, …` of the paper are `t 0, t 1, …`. -/
def IsZeroSeq (φ : ℂ → ℂ) (t : ℕ → ℝ) : Prop :=
  StrictMono t ∧ 0 < t 0 ∧ Filter.Tendsto t Filter.atTop Filter.atTop ∧
    ∀ z : ℂ, φ z = 0 ↔ ∃ n, z = t n ∨ z = -t n

/-- The function `Ψ(x) = |φ(x)|^p x² / (|x - a| |x - b|)` of Sections 4, 5 and 8. -/
noncomputable def psiFun (p : ℝ) (φ : ℂ → ℂ) (a b x : ℝ) : ℝ :=
  ‖φ x‖ ^ p * x ^ 2 / (|x - a| * |x - b|)

end PointEval
