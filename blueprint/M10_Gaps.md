# M10 — Section 5: Theorem 5.1, Lemmas 5.2, 5.3, Theorem 1.5  (`Gaps.lean`)
Depends on: M04, M05, M06. `‖φ‖_∞ = φ(0) = 1`. Constants: in Theorem 5.1(b) the paper uses `√2/π = 0.4502` where (a) gives `1/2` (true, but weaker); (E8): in Lemma 5.2 `‖ψ‖_∞` should have the power `p`.

**5.1(a)**: Lemma 3.4 with `ξ = 0`: `|φ(x)| ≥ cos πx > 0` for `|x| < 1/2`.
**5.1(b)**: the paper: (5.2)–(5.9). `ψ = xφ/((x-a)(x-b)) ∈ PW²`, real, `‖ψ‖_∞² ≤ ‖ψ‖₂²` (`C_2 = 1`). With `Λ ≥ λ₀(πδ)`: `∫_{ℝ∖J}ψ² ≥ (1-Λ)‖ψ‖₂²`. Result (5.9): `1 - Λ ≤ δ(2/9)^{2/p}B^{1-2/p}`, `B = constB(δ/μ)`, increasing in `δ/μ`. If `δ < 3/5`: `t_n ≥ 1/2`, so `δ/μ ≤ δ/(1/2+δ/2) < 3/4 < 4/5`, `B ≤ constB(4/5) < 0.17 < 2/9`; so `0.1405 ≤ 1-Λ ≤ (2/9)(3/5) = 0.1334`. Contradiction (`concentration_three_fifths`).
(5.7): on `[0,δ/2]`, `(δ²/4-x²)/(μ-x)` — direct: `(1/4-x²) ≤ (1-βx)/(√(4-β²)+2)`, `β = δ/μ`: it is `x² - βx/(s+2) + 1/(s+2) - 1/4 ≥ 0`, `s = √(4-β²)`, discriminant `β²/(s+2)² - 4/(s+2) + 1 = 0`. Integrals: `∫_1^∞dx/(x²-1/4)² = (16/3-4log3)/2`, `∫_1^∞x²dx/(x²-1/4)² = (4+3log3)/6` (partial fractions).

**Lemma 5.2**: the paper, (5.10)–(5.13), with `λ₀(πδ)` replaced by `Λ`. In (5.13) the product over `Z(ψ)`: `Z(ψ) = (Z(φ)∖{a,b}) ∪ {0}`, `dist(μ, Z(ψ)) ≥ δ/2+δ₀`, and on each side of `μ` the `n`-th zero is at distance `≥ δ/2 + nδ₀ ≥ δ₀(1/2+n)` (`δ ≥ δ₀`; `t_0 ≥ γ ≥ δ₀`, and `2t_0 ≥ δ₀`). Each factor `(1-δ²(1-x)²/r²)/(1-δ²x²/r²)` increases with `r ≥ 3δ₀/2 ≥ δ`. The product over `n ≥ 1` on both sides is `(G_α(1-x)/G_α(x))²`: `cos πu/(1-4u²) = ∏_{n≥1}(1-u²/(n+1/2)²)` (`cos` product from `sin 2πu/(2 sin πu)`). Finite products first, then limits.
The last factor `((μ²-δ²(1-x)²)/(μ²-δ²x²))^{1-p/2} ≥ 1` as `1-p/2 < 0`.
The set `{α x = 1/2 …}`: `G_α` has removable singularities where Lean gives the value 0; they are finitely many `x`, irrelevant for the integral `A`.

**Lemma 5.3**. *New proof in `α`* (E2: the paper uses `f'' ≤ 0` on `[0,3/2]` for `f = cos πy/(1-4y²)`; this is false: `f''` changes sign at `y = 0.8102…`). `G_α(1-x)/G_α(x) = ∏_{n≥1}(a_n²-α²(1-x)²)/(a_n²-α²x²)`, `a_n = n+1/2 ≥ 3/2`. Each factor is nonnegative (`α(1-x) ≤ 3/2`) and decreasing in `α`, as `1-x ≥ x`. In `p`: `R = ratioFun = r₁(r_α/r₁)^p`, `r₁(x) = (1+2x)/(3-2x) = G_1(1-x)/G_1(x)` (direct computation), `r_α ≤ r₁` by the first part.

**Simplification of `A`** (replaces the numerical integration of the paper). For `1 ≤ α`, `r_α/r₁` *increases* in `x ∈ [0,1/2]`: it is `∏ q_n(1-x)/q_n(x)`, `q_n(y) = (a_n²-α²y²)/(a_n²-y²)` decreasing in `y`. So `r_α/r₁ ≥ κ(α) := r_α(0)/r₁(0) = 3G_α(1)`, and for `2 < p ≤ 4`, `R ≥ κ⁴r₁`. κ decreases in `α` (first part). Hence
`constA α p ≤ (4/3)∫_0^{1/2}(1/4-x²)(2 - min(1, 2κ⁴r₁(x)))dx`, and `∫_0^{1/2}(1/4-x²)r₁(x)dx = (40/3 - 32 log(3/2))/8 = 0.0448062…`.
* `α ≤ (2/π)/(3/5) = 10/(3π)`: `κ⁴ > 1/2` (`3G = 0.84067…`, `κ⁴ = 0.4995` — **not** `> 1/2`; use `κ⁴ ≥ 0.499`): `A ≤ (4/3)(1/6 - 0.998·0.0448) < 0.163`.
* `α ≤ (2/3)/(2/π) = π/3`: `κ = 0.87615…`, `κ⁴ ≥ 0.589`. On `[0,2/5]` use `1.178r₁ ≤ 1` (at `2/5` it is `0.9639`), on `[2/5,1/2]` use `min ≥ 0.9638`: `A < 0.1535` (value of the bound `0.15228`). Closed form: `(1/4-x²)r₁ = x²+2x+11/4-8/(3-2x)`, so `∫_0^{2/5}(1/4-x²)r₁ = 961/750+4log(11/15) = 0.0407137…` and `∫_{2/5}^{1/2}(1/4-x²) = 7/1500`; `log(11/15)` to 4 digits is enough.
`cos` near `π`: `-cos πα = cos π(α-1) ≥ 1-(π(α-1))²/2`, `π(α-1) = 10/3-π` resp. `π(π/3-1)`.

**Theorem 1.5(a)**: for `p = 2`, `φ = sinc π·`, `t_1 = 1`. For `2 < p ≤ 4` the paper, (5.15)–(5.22). At the end: if `t_1 < 2/π`, `1 - Λ ≤ t_1√B`, `B = (2log3-8/9)(16log(3/2)-6203/960)`, so `0.1187 ≤ (2/π)√B < 0.1174` (margin `0.0013`; `log 2, log 3, π` to 6 digits). `A = (16/3)log(3/2)-2 = 0.1625 < √B = 0.18438`, and the exponents of `A^{(4-p)/p}(√B)^{2(p-2)/p}` add up to 1.

**Theorem 1.5(b)**: `p = 2` clear. *Step 1*: `δ₀ = 3/5`, `γ = 2/π`. If `3/5 ≤ δ < 2/π`: `α ≤ 10/(3π)`, `β = δ/(γ+δ/2) ≤ 2/3`; `1-Λ ≥ 0.1187`, `δ max(A,B) ≤ (2/π)·0.163 < 0.104`. So all gaps are `≥ 2/π`. *Step 2*: `δ₀ = γ = 2/π`. If `2/π ≤ δ < 2/3`: `α ≤ π/3`, `β ≤ 0.6874`, `B ≤ 0.1389`; `1-Λ ≥ 0.1027`, `δ max(A,B) ≤ (2/3)·0.1535 < 0.1024`.

## Implementation notes
* **Files.** `GapsAux.lean` (Hölder, integral over the complement of an interval, the improper and elementary integrals, the cosine
  product, (5.7), the `min` inequality, the numbers of 1.5(a), and the small facts used twice: `setIntegral_compl_abs_eq`,
  `sq_le_rpow_mul_rpow`, `three_mul_sq_div_four_le_abs`, `integral_quarter_sub_sq`); `GapsCommon.lean` (zero sequences, `ψ`, the lower
  bound, `Ψ` on `[a,b]`, the symmetrized product over the zeros, folding `J` onto `[0,1/2]`); `GapsFirst.lean` (1.5(a) for
  `2 < p ≤ 4`, the zeros for `p = 2`); `Gaps.lean` (the frozen statements and what depends on `gFun`, `ratioFun`, `constA`,
  `constB`).
* **Common argument.** `one_sub_le_of_upper` turns `∫_{ℝ∖J}Ψ ≤ M^p δ^{2p-1} μ^{2-p} m(β)^{p-2} C` into
  `1 - Λ ≤ δ (4C/3)^{2/p} B(β)^{1-2/p}` for any `β ≥ δ/μ`; 5.1(b) takes `β = 4/5`, `C = 1/6`, Lemma 5.2 takes
  `C = 3A/4`. No monotonicity of `B` in `β` is needed there. Both 5.x and 1.5(a) use `one_sub_le_rpow` and
  `one_sub_mul_sq_le_setIntegral_compl` for the lower bound.
* **Cosine product.** `∏_{j<N}(1 - u²/(j+1/2)²) → cos πu` for *every* `u` (`tendsto_prod_cos`), from Euler's sine product at
  `1/2 + u` divided by the one at `1/2`; so no exceptional points (`sin πu = 0`) occur.
* **Lemma 5.2.** The steps are: `tendsto_prod_zeros` (from `hasProd_symmetrization` at `x = μ`); `rightDist`, `leftDist`,
  `dist_bounds`, `prod_regroup` (the zeros of `ψ`); `tendsto_prod_restFun`; `quotProd_mul_prod_le` and `restFun_compare`
  ((5.13)); `psiFun_mul_eq_restFun` and `rpow_factors_le`; `ratio_sq_mul_le`; `fold_psiFun_le` and
  `setIntegral_compl_le_of_fold_le`. At a point where `G_α(x) = 0` (`α x = 1/2`) Lean gives `ratioFun = 0` and the inequality is
  trivial; no a.e. argument is needed there. The geometric mean is bounded by `rpow_mul_rpow_le_max` (also in 5.1(b)).
* **Lemma 5.3 and `A`.** Everything is proved on the finite partial products (`quotProd_anti`, `quotProd_one_mul_le`) and passed to
  the limit. `R ≥ κ⁴ r₁` (`le_ratioFun`) is used off the point `α x = 1/2`; `constA_le` turns it into the bound of `A`.
* **Theorem 1.5(a).** `exists_psi_one`, `integral_psi_one_compl`, `psi_one_apply_mul`, `holder_w` (with the weight `wFun` and the
  constant `holderConst = A₁^θ B₁^{1-θ}`), `setIntegral_le_one_five`, `rpow_le_mul_sqrt`, `one_sub_le_one_five`.
* **Numbers.** `B ≤ 0.15` for all `0 ≤ β ≤ 0.7` (serves both steps of 1.5(b)). For `κ⁴ ≥ 0.499` one needs `κ ≥ 0.8405`
  (`0.8404⁴ < 0.499`), for `κ⁴ ≥ 0.589` one takes `κ ≥ 0.8761`; both through `le_three_mul_gFun_one`. In 1.5(a) only
  `√(C B₁) ≤ 0.186` is used.
* **Black boxes used** (from other modules): `norm_mul_cos_le_norm`, `integral_mul_sq_div_eq_zero`,
  `integral_mul_div_sub_eq_zero`, `concentration_*`, `hasProd_symmetrization`, `im_eq_zero_of_apply_eq_zero`,
  `deriv_ne_zero`, `ofReal_re_apply`, `IsExtremal.even`, `isExtremal_two_iff`.
* **Paper.** NOTEBOOK: only the two mistakes already listed above (the missing power `p` of `‖ψ‖_∞` in Lemma 5.2; the false
  concavity `f'' ≤ 0` on `[0, 3/2]` in Lemma 5.3).
