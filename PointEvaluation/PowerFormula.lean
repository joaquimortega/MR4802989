/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Zeros

/-!
# The power trick for positive powers (Theorem 2.4)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PointEval

variable {p q : ℝ} {f : ℂ → ℂ}

/-- The number of zeros between `0` and `x`, with multiplicities. -/
noncomputable def zerosBetween (f : ℂ → ℂ) (x : ℝ) : ℕ := zeroCount f (uIoc 0 x)

/-- The kernel of Theorem 2.4 is integrable. -/
theorem integrable_norm_rpow_mul_sin_div (hp : 0 < p) (hq : 0 < q) (hf : f ∈ PW p) (h0 : f 0 ≠ 0)
    (hz : ∀ z, f z = 0 → z.im = 0) :
    Integrable fun x : ℝ ↦ ‖f x‖ ^ q *
      (Real.sin (Real.pi * q * (|x| - zerosBetween f x)) / (Real.pi * |x|)) := by
  sorry

/-- **Theorem 2.4.** For `f ∈ PW^p` with real zeros and `f(0) ≠ 0`, and every `0 < q < ∞`,
`|f(0)|^q = ∫ |f(x)|^q sin(πq(|x| - n(x))) / (π|x|) dx`, where `n(x)` is the number of zeros between
`0` and `x`. On `(t_n, t_{n+1})` and on `(t_{-n-1}, t_{-n})` one has `n(x) = n`: this is the sum of
integrals of the paper. -/
theorem norm_rpow_eq_integral_zerosBetween (hp : 0 < p) (hq : 0 < q) (hf : f ∈ PW p)
    (h0 : f 0 ≠ 0) (hz : ∀ z, f z = 0 → z.im = 0) :
    ‖f 0‖ ^ q = ∫ x : ℝ, ‖f x‖ ^ q *
      (Real.sin (Real.pi * q * (|x| - zerosBetween f x)) / (Real.pi * |x|)) := by
  sorry

end PointEval
