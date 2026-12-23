/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Basic
public import TauCeti.Analysis.Complex.Hadamard.OrderOne

/-!
# Entire functions of exponential type with real zeros

The consequences of Hadamard's factorization theorem that the paper uses.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p t : ℝ} {f g : ℂ → ℂ}

/-- A nonzero entire function has finitely many zeros in a bounded set of real numbers. -/
theorem finite_realZeros_inter_Icc (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (a b : ℝ) :
    (realZeros f ∩ Icc a b).Finite := by
  sorry

/-- Real on `ℝ`: `f(conj z) = conj f(z)`. -/
theorem conj_apply_conj_of_real (hf : Differentiable ℂ f) (hr : ∀ x : ℝ, (f x).im = 0) (z : ℂ) :
    starRingEnd ℂ (f (starRingEnd ℂ z)) = f z := by
  sorry

/-- For a function of exponential type, real on `ℝ` and with real zeros, `|f(x)| ≤ |f(x + iy)|`. -/
theorem norm_ofReal_le_norm_add_mul_I (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE t f) (h0 : f 0 ≠ 0) (hr : ∀ x : ℝ, (f x).im = 0)
    (hz : ∀ z, f z = 0 → z.im = 0) (x y : ℝ) : ‖f x‖ ≤ ‖f (x + y * Complex.I)‖ := by
  sorry

/-- Two functions of exponential type with the same zeros, with multiplicities, differ by a factor
`c e^{az}`. -/
theorem exists_eq_mul_exp_mul (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (htf : AnalysisToolkit.IsExpTypeLE t f) (htg : AnalysisToolkit.IsExpTypeLE t g)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) (h : ∀ z, analyticOrderAt f z = analyticOrderAt g z) :
    ∃ a : ℂ, ∀ z, g z = g 0 / f 0 * Complex.exp (a * z) * f z := by
  sorry

/-- A function of exponential type with real zeros is, up to a factor `f(0) e^{iaz}` with `a` real,
a function that is real on `ℝ`; if `f` is bounded on `ℝ`, the type of this function is not
larger. -/
theorem exists_real_factor {τ M : ℝ} (hf : Differentiable ℂ f)
    (hτ : AnalysisToolkit.IsExpTypeLE τ f) (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (h0 : f 0 ≠ 0)
    (hz : ∀ z, f z = 0 → z.im = 0) :
    ∃ (a : ℝ) (g : ℂ → ℂ), Differentiable ℂ g ∧ AnalysisToolkit.IsExpTypeLE τ g ∧ g 0 = 1 ∧
      (∀ x : ℝ, (g x).im = 0) ∧ ∀ z, f z = f 0 * Complex.exp (Complex.I * a * z) * g z := by
  sorry

/-- The logarithmic derivative of an even function of exponential type whose zeros are the simple
zeros `±t_n`: `f'(x)/f(x) = ∑ 2x / (x² - t_n²)`; and the product representation. -/
theorem hasProd_one_sub_sq_div_sq (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE t f) (h0 : f 0 = 1) (he : ∀ z, f (-z) = f z)
    {s : ℕ → ℝ} (hs : StrictMono s) (hs0 : 0 < s 0)
    (hz : ∀ z : ℂ, f z = 0 ↔ ∃ n, z = s n ∨ z = -s n) (h1 : ∀ n, deriv f (s n) ≠ 0) (z : ℂ) :
    HasProd (fun n ↦ 1 - z ^ 2 / (s n : ℂ) ^ 2) (f z) := by
  sorry

/-- Local symmetrization of a function real on `ℝ` with real zeros:
`f(x - y) f(x + y) = f(x)² ∏ (1 - y²/(x - t)²)`, the product over the zeros with multiplicities. -/
theorem hasProd_symmetrization (hf : Differentiable ℂ f)
    (ht : AnalysisToolkit.IsExpTypeLE t f) (hz : ∀ z, f z = 0 → z.im = 0) {x : ℝ} (hx : f x ≠ 0)
    (y : ℂ) :
    HasProd (fun s : realZeros f ↦
        (1 - y ^ 2 / ((x : ℂ) - (s : ℝ)) ^ 2) ^ analyticOrderNatAt f (s : ℝ))
      (f (x - y) * f (x + y) / f x ^ 2) := by
  sorry

end PointEval
