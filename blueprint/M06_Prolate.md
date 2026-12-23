# M06 — Concentration on an interval  (`Prolate.lean`)
Paper: Section 3.3 and Table 1. Depends on: M01. **Numerical part of the paper.** The paper takes `λ₀(c)` from a Fortran program and from Mathematica. *We do not prove the digits of Table 1.* We prove upper bounds that are enough for Section 5:
| interval `[μ-δ, μ+δ]`, `c = πδ` | Table 1 | proved | needed (M10) |
|---|---|---|---|
| `δ = 3/5` | 0.858991 | 0.8595 | `1-Λ > 2/15`: `Λ < 0.8666` |
| `δ = 2/π` | 0.880560 | 0.8813 | `Λ < 0.88262` (Theorem 1.5(a)) |
| `δ = 2/3` | 0.896107 | 0.8973 | `Λ < 0.8985` |
The last line of the table (`T₀ ≤ 1.0805`, a remark in the proof of Theorem 1.4(c)) is not needed and not proved.

**`setIntegral_normSq_le_of_hilbertSchmidt`.** Translate: `μ = 0`, `J = [-δ,δ]`. Let `s(u) = sinc πu`. For `f ∈ PW²`: `f(x) = ∫f(y)s(x-y)dy` (M01.13), `∫s(x-y)s(x'-y)dy = s(x-x')`.
Split `f = f₊ + f₋` in even and odd part; `∫_J|f|² = ∫_J|f₊|² + ∫_J|f₋|²` and the same on `ℝ` (the cross terms are odd). So take `f` of parity `σ = ±1`. Then for `x ∈ J`, symmetrizing in `y`, `f(x) = ∫f(y)k_σ(x,y)dy`, `k_σ = parityKernel σ`, and `∫_ℝ k_σ(x,y)k_σ(x',y)dy = k_σ(x,x')`.
Let `G = ∫_J|f|²` and `h(y) = ∫_J f(x)* k_σ(x,y)dx`. Fubini: `G = ∫_ℝ f h ≤ ‖f‖₂‖h‖₂`, and `‖h‖₂² = ∫∫_{J²} f(x)* f(x') k_σ(x,x') ≤ G (∫∫_{J²}k_σ²)^{1/2} ≤ G H`. So `G ≤ ‖f‖₂ (GH)^{1/2}`, `G ≤ H‖f‖₂²`.

**Numerical bounds** (checked in `work/hs.py`): even part `√∬k₊² = 0.859430 (δ=3/5), 0.881290 (2/π), 0.897207 (2/3)`; odd part `≤ 0.3913`. The integral is monotone in `δ` (nonnegative integrand), so `δ` can be replaced by a larger rational multiple of `1/π`.
Substitute `x = δu`: `∬_{J²}k_σ² = ∬_{[-1,1]²}κ²`, `κ(u,v) = δ(sinc c(u-v) + σ sinc c(u+v))/2`, `c = πδ`. With rational `c ∈ {1.885, 2, 2.0944}` (`≥ 3π/5, = 2, ≥ 2π/3`; `π < 3.1416`) and `δ = c/π`, `1/π² ≤ 0.101322`.
Taylor: `sinc w = Σ_{j<N}(-1)^j w^{2j}/(2j+1)! + r`, `|r| ≤ w^{2N}/(2N+1)!`, `|w| ≤ 2c ≤ 4.19`; take `N = 10`: `|r| ≤ 4.1888^{20}/21! < 5.5e-8`, so the total error is `< 1e-7`. (`N = 9` is enough; `N = 8` is not, for `c = 2`, where only `6.3e-6` is left below `0.8813`.) So `κ = δP + r'` with `P` a polynomial with rational coefficients in `u, v`, and `‖κ‖_{L²} ≤ δ‖P‖_{L²} + 2 sup|r'|`; `‖P‖²_{L²}` is a rational number, computed exactly. Do the computation with a lemma on coefficients (lists of rationals and `decide +kernel`, or `norm_num` on the one-variable form
`∬(s(u-v)² + s(u-v)s(u+v))/2`), not with `native_decide`. For the odd part a crude bound is enough: `∬k₋² ≤ ∬k₋²+∬k₊² = ∬s(x-y)² `is *not* enough (it is `λ₀² + λ₁² + …`), so compute it in the same way.

## Implementation notes
All four statements are proved as frozen, in `PointEvaluation/Prolate.lean`.

* **Hilbert–Schmidt bound.** No function `h` and no Fubini on `ℝ`: the abstract lemma
  `setIntegral_norm_inner_sq_le` works with `K x = k_σ(x,·) ∈ L²(ℝ)`, `⟪K x, K y⟫ = k_σ(x,y)`, and
  the Bochner integral `w = ∫_J ⟪K x, v⟫ • K x`. The identity `∫ k_σ(x,y) k_σ(x',y) dy = k_σ(x,x')`
  is the reproducing formula applied to `k_σ(x',·)`.
* **Monotonicity** is used on the set of integration, not on the Hilbert–Schmidt norm: the bound is
  proved for `δ = c/π` with `c ∈ {1.885, 2, 2.0944}` and then restricted to the smaller interval.
* **No change of variables `u - v`, `u + v`.** The moments `∫∫(u-v)^m(u+v)^n`, `m, n` even, have the
  closed form `2^{m+n+3} m! n!/(m+n+2)!` (one integration by parts in `u`; the remaining integral has
  odd exponents and vanishes by the symmetry `u ↔ v`). So `‖P‖²` is a double sum of `N²` rationals.
* **Error term.** No triangle inequality in `L²`: pointwise `R² ≤ Q² + 8e + 4e²`, with `R` the exact
  kernel, `Q` its Taylor polynomial and `e = (2c)^{2N}/(2N+1)!`.
* **Library.** Cauchy–Schwarz is Tau Ceti's; the moment `∫(1-v)^a(1+v)^n` is its beta integral
  `Complex.integral_pow_mul_one_sub_pow` after `v = 2t - 1`; Taylor's bound for `sin` on all of `ℝ`
  is the imaginary part of `Complex.norm_exp_sub_sum_range_le_of_re_nonpos` at `ix`.
* The integral over `[-1,1]²` is the private `sqInt`.
* **Numerics.** `N = 10` for the even part and `N = 6` for the odd part; six `decide +kernel`
  lemmas, between 2.5 s and 3.6 s of kernel time each.
* `kernel_ofReal`, `kernel_mem` and `comp_neg_mem_PW` are those of `Basic.lean`.
* The hypothesis `0 < δ` of `setIntegral_normSq_le_of_hilbertSchmidt` is used (orientation of the
  interval), although the statement would also hold trivially without it.
