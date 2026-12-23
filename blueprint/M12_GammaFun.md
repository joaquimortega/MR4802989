# M12 — The functions `g_α`  (`GammaFun.lean`)
Paper: Section 7.1. Depends on: M01. Not formalized: the first equality in (7.1) (the integral of `cos^{2α-2}`, attributed to Ramanujan), which is not used.
**`hasProd_gammaFun`.** Euler's limit `Γ(s) = lim n^s n!/(s(s+1)…(s+n))` (`Complex.GammaSeq_tendsto_Gamma`): `GammaSeq α n²/(GammaSeq(α-z) n · GammaSeq(α+z) n) = ∏_{j≤n}((α-z+j)(α+z+j))/(α+j)² = ∏_{j≤n}(1 - z²/(j+α)²)`. If `α ± z ∈ -ℕ`, a factor is 0 and Lean's value is `0` (`Γ = 0` at the poles). Unconditional: `Σ|z|²/(j+α)² < ∞`.
**`gammaFun_mem_PW`.** `α > 1/2`. Entire: locally uniform product, or `Complex.differentiable_one_div_Gamma`. Type `≤ π`: `j+α ≥ j+1/2`, so `|g_α(z)| ≤ ∏(1+|z|²/(j+1/2)²) = cosh π|z| ≤ e^{π|z|}`. In `L^p`: even; for `x ≥ 2α`, (b) and `(1-α+x) ≤ (α+x)` give `|g_α(x)| ≤ C(α+x)^{(1/2-α+x)-(α-1/2+x)} = C(α+x)^{1-2α}`, and `(2α-1)p > 1`.
**The function `μ`** (*replaces* Binet's formula (7.2)). For `x > 0`, `μ(x) = log Γ(x) - (x-1/2)log x + x - ½log 2π`, `ν(x) = (x+1/2)log(1+1/x) - 1`. Then `μ(x) - μ(x+1) = ν(x)`. `ν ≥ 0`, `ν` decreasing and convex: `ν''(x) = 1/(2x²(x+1)²) > 0` and `ν → 0`, `ν' → 0` at `∞`. `μ(x+N) → 0`: Stirling for `N!` (`Stirling.tendsto_stirlingSeq_sqrt_pi`) and `Γ(x+N)/(Γ(N)N^x) → 1` (Bohr–Mollerup, `Real.BohrMollerup.tendsto_logGammaSeq`). So `μ = Σ_{N≥0}ν(·+N)`: decreasing, convex, `μ(1/2) = ½ - ½log 2` (`Γ(1/2) = √π`).
**7.1(a)**: `log g_α(x) = [2(α-½)log α - (α-x-½)log(α-x) - (α+x-½)log(α+x)] + 2μ(α) - μ(α-x) - μ(α+x)`; the last three terms are `≤ 0` by convexity, and the bracket is the logarithm of the right-hand side. (`x = α` apart: both sides are 0, `Γ(0) = 0` in Lean, `0^{1/2} = 0`.)
**7.1(b)**: reflection formula: `Γ(α)²/(Γ(α-x)Γ(α+x)) = Γ(α)²Γ(1-α+x) sin(π(α-x))/(πΓ(α+x))`. `log(Γ(α)²Γ(1-α+x)/(πΓ(α+x))) = (main terms) + log 2 - 1 + F`, `F = 2μ(α)+μ(1-α+x)-μ(α+x)`. `1-α+x ≤ α+x` and convexity: `F` decreases in `x ≥ α`; so `F ≤ 2μ(α)+μ(1)-μ(2α)`, which decreases in `α` (`2μ'(α) ≤ 2μ'(2α)`); at `α = 1/2` it is `2μ(1/2) = 1 - log 2`. So `F + log 2 - 1 ≤ 0`. Avoid derivatives: for convex `μ`, `x ↦ μ(x+c)-μ(x)` increases; and for `α ≤ β`, `μ(2β)-μ(2α) = [μ(2β)-μ(α+β)]+[μ(α+β)-μ(2α)] ≥ 2(μ(β)-μ(α))`.
**7.1(c)**: `j+α ≤ (2j+1)α` for `j ≥ 0`, `α ≥ 1/2`; `0 ≤ 1-x²/(j+α)² ≤ 1-x²/((2j+1)α)²`; product `cos(πx/(2α))` (`Complex.hasProd_euler_cos_prod`, `TauCeti.Analysis.SpecialFunctions.Trigonometric.EulerCosineProd`).

## Implementation notes

* The plan was followed; `GammaFun.lean` has no `sorry`. `μ`, `ν` are the private `stirlingRem`,
  `stirlingStep`.
* Convexity of `μ` is used in one form only, `stirlingRem_increment_mono`: for `a ≤ b`, `d ≥ 0`,
  `μ(a+d) - μ(a) ≤ μ(b+d) - μ(b)`. The step `μ(2β) - μ(2α) ≥ 2(μ(β) - μ(α))` of (b) is two
  applications of it. That `μ` decreases was not needed.
* `ν ≥ 0` comes directly from `2t/(t+2) ≤ log(1+t)`, and `ν' ≤ 0` from `log y ≤ sinh(log y)`,
  so no limits of `ν`, `ν'` are used.
* `μ(x+N) → 0` follows from `Real.BohrMollerup.tendsto_log_gamma` and Stirling for `N!`.
* `gammaFun` is exposed. Besides the statements above, `GammaFun.lean` has the public lemmas `gammaFun_neg` (evenness),
  `gammaFun_zero` (`g_α 0 = 1`), `differentiable_gammaFun` and `norm_gammaFun_le_rpow_mul_abs_sin`, that is,
  `|g_α(x)| ≤ α^(2α-1) (α+x)^(1-2α) |sin π(α-x)|` for `x ≥ α ≥ 1/2`; Theorem 1.2 and the membership in `PW^p` use the latter.
* In (c) and in the bound `cosh π|z|` the infinite products are compared through their partial
  products (`ℝ` is not an ordered monoid for multiplication).
