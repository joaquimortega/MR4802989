# M08 — Theorem 1.4 (c), Lemmas 4.2–4.4  (`Dense.lean`)
Depends on: M02, M05, M07. `t = (t_n)`, `n ≥ 0`, the zero sequence (`IsZeroSeq`; `t n` is `t_{n+1}` of the paper); `σ > 0`: `t_{n+1}-t_n ≥ σ`, `t_0 ≥ σ`, `σ ≤ 1`.

**Lemma 4.2.** For `|x| ≤ R` and `|s| ≥ 2R+1`: `|log((1-x/s)e^{x/s})| ≤ 2R²/s²`, so the product converges locally uniformly off finitely many factors; `(log)' = α(1/(x-s) + 1/s)`, and `(log)'' = -α/(x-s)²`, both with locally uniformly convergent series on an interval without points `s_i`. Each term `α(1/(x-s)+1/s)` is strictly decreasing there, so the sum is (no second derivative needed: a convergent sum of strictly decreasing functions).
*For `Ψ_n`*: by Lemma 3.5 and `hasProd…`, `Ψ_n = c·weightedProd` with points `0` (exponent 2), `±t_k` (exponent `p`), except `t_n, t_{n+1}` (exponent `p-1`). For the other auxiliary functions below only the exponents change. (`exists_psiFun_eq_weightedProd`, `hasSum_logDeriv_weightedProd`; `a ≠ 0` in general, because the factors `e^{αx/s}` of the pairs with different exponents do not cancel.)
**In Lean define every auxiliary `Θ` below as a `weightedProd` over the remaining points** (points with exponent 0 are dropped), and prove its relation to `Ψ_n` off the points: the literal formulas have junk values at `t_n`, `t_{n+1}`, `b'`.
Write `D_n = (log Ψ_n)'` etc. **Uniform derivative bound** (B): if `x` is at distance `≥ ρ` from all points with positive exponent, `|(log)''| ≤ Σα_i/(x-s_i)² ≤ C(p,σ,ρ)`.

**`existsUnique_isMaxOn_psiFun`**: `p > 1`: `Ψ_n` is continuous on `[t_n,t_{n+1}]`, 0 at the ends, positive inside; `D_n` strictly decreasing.

**Lemma 4.3.** (E13: "right-hand side of (4.12)" should be "left-hand side".) Let `ε = ξ_n - t_n ≤ σ/4` (the other end is symmetric). `Θ = |x-t_n|^{1-p}Ψ_n`: `Θ'/Θ(ξ) = -(p-1)/ε` and `Θ'/Θ` decreases on `(t_{n-1}, t_{n+1})` (`t_{-1} := 0`).
Upper: on `[t_n, t_n+2ε]`, `Ψ ≤ Ψ(ξ)`; for `x ≥ t_n+2ε`, `Ψ'/Ψ ≤ (p-1)/(x-t_n) - (p-1)/ε ≤ -(p-1)/(2ε)`. So `∫_{I_n}Ψ_n ≤ Ψ(ξ)·2pε/(p-1)`.
Lower: on `[t_n - 3σ/4, t_n - σ/4]`: distances to `t_{n-1}` (or 0) and `t_{n+1}` at least `σ/4`; by (B) for `Θ` on `[t_n-3σ/4, ξ]`, `Θ'/Θ(x) ≤ -(p-1)/ε + C`, so for `ε ≤ (p-1)/C`, `Θ(x) ≥ Θ(ξ)`. `|x-t_n| ≥ σ/4 ≥ ε`, so `Ψ(x) ≥ Ψ(ξ)`, and `∫_{ℝ∖I_n}Ψ_n ≥ (σ/2)Ψ(ξ)`.
Lemma 3.3(b): `σ/2 ≤ 2pε/(p-1)`. So `ε ≥ min(σ/4, (p-1)/C, σ(p-1)/(4p))`. The other end: the interval `[t_{n+1}+σ/4, t_{n+1}+3σ/4]` (no problem with 0).

**Lemma 4.4** (stated for `p > 1`: E6; with constant `K`: E15). Fix `n ≥ 1` in our numbering, `I = (a, b)`, `a = t_n`, `b = t_{n+1}`, `τ = b-a`, `μ` the midpoint, `ξ` the maximum point, neighbouring gaps `≤ Kτ`. *Case `ξ ≤ μ`*, `b' = t_{n+2}`, `τ' = b' - b`.
`Θ = Ψ_n(|x-a||x-b|)^{1-p}|x-b'|^{-p}`. At `μ` the terms of `a` and `b` cancel: `Θ'/Θ(μ) = Ψ'/Ψ(μ) + p/(b'-μ) ≤ p/(b'-μ)`. `Θ'/Θ` decreases on `(t_{n-1}, t_{n+3})`, so `Θ(x) ≤ e^pΘ(μ)` on `[μ, b']` (here `e` is Euler's number). Hence there
`Ψ_n(x) ≤ e^pΨ_n(μ)(τ/2)^{2-2p}(|x-a||x-b|)^{p-1}(|x-b'|/|b'-μ|)^p`.
`Ψ_{n+1}(x) = Ψ_n(x)|x-a|/|x-b'|`. On `(b,b')`: `|x-a| ≤ (1+K)τ`, `b'-μ ≥ τ/2`, so `Ψ_{n+1}(x) ≤ CΨ_n(μ)τ^{2-2p}((x-b)(b'-x))^{p-1}` and `∫_b^{b'}Ψ_{n+1} ≤ CΨ_n(μ)τ^{2-2p}τ'^{2p-1}B(p,p) ≤ C'τΨ_n(μ)`.
Lower: `ε` from Lemma 4.3, `ε ≤ σ/2`. On `|x-ξ| ≤ ε/2`: `Ψ_{n+1} = Ψ_n|x-a|/|x-b'| ≥ Ψ_n(x)(ε/2)/((2+K)τ)`; `Ψ_n(ξ-y)Ψ_n(ξ+y) ≥ cΨ_n(ξ)²` by Lemma 4.1 for `φ/((z-a)(z-b))` (`η = ε`, `m = 1`) and `|(ξ-a)²-y²| ≥ ¾(ξ-a)²`, the same for `b` and for `x²`. AM–GM: `∫_{|x-ξ|≤ε/2}Ψ_{n+1} ≥ c'ε²Ψ_n(ξ)/τ`. Lemma 3.3(b) for `I_{n+1}`: `Ψ_n(ξ) ≤ Cτ²Ψ_n(μ)`.
*Case `ξ > μ`*: the mirror image with `t_{n-1}` and `I_{n-1}`; it needs `n ≥ 1`.

**(D) No long run of large gaps.** (Apply `hasProd_one_sub_sq_div_sq` to the given `t`.) For `M > 1` and every `n₀` there is `n ≥ n₀` with `t_{n+1}-t_n ≤ M`. Otherwise `t_{n₀+j} ≥ Mj`; `|φ(z)| ≤ ∏(1+|z|²/t_n²) ≤ C(1+|z|)^{2n₀+2}∏_{j≥1}(1+|z|²/(Mj)²) ≤ C'(1+|z|)^N e^{π|z|/M}`: type `≤ π/M < π`, against `not_isExpTypeLE`.

**Theorem 1.4(c), `p = 1`.** Suppose `I = (t_n,t_{n+1})` has length `τ ≥ 4`, midpoint `μ`. `f(z) = sinc²(π(z-μ)/2) ∈ PW¹`, `f ≥ 0`, `∫f = 2`. `Φ = ±1/‖φ‖₁` has constant sign on `I`: Theorem 3.6 gives `∫_If ≤ ‖φ‖₁f(0) + ∫_{ℝ∖I}f`. `∫_{ℝ∖I}f ≤ 2∫_{τ/2}^∞4/(πu)²du = 16/(π²τ) ≤ 1/2`. So `1 ≤ ‖φ‖₁f(0) ≤ ‖φ‖₁/μ²`: `μ ≤ ‖φ‖₁^{1/2}`. So the gaps are bounded. (The paper gets `limsup ≤ 1.0805` with Table 1; not proved here.)

**Theorem 1.4(c), `p > 1`.** Suppose the gaps are not bounded. By (D), for each `M > 2` there is an `n ≥ 1`, as large as we want, with `τ_n > M` and `τ_n ≥ max(τ_{n-1},τ_{n+1})`: take the maximal run of consecutive gaps `> M` that contains a given one far away — finite by (D) — and its largest gap. (The paper says only "we can assume this since `φ_p` has type `π`".)
`f(z) = z²sinc⁴(π(z-μ)/4)`, `f(0) = 0`, `f ∈ PW^p`, `f ≥ 0` on `ℝ`. Theorem 3.6: `∫_If|φ|^{p-1} ≤ ∫_{ℝ∖I}f|φ|^{p-1}`. (4.21)
Lower: on `|x-μ| ≤ σ/4`: `f ≥ cμ²`; `|φ(μ-y)φ(μ+y)| ≥ c|φ(μ)|²` (Lemma 4.1, `η = σ/2`, `m = 1`). So left `≥ cμ²|φ(μ)|^{p-1}`, and `|φ(μ)|^p = Ψ(μ)μ^{-2}(τ/2)²`.
Upper: Hölder with `f|φ|^{p-1} = Ψ^{(p-1)/p}·x^{2/p}sinc⁴(·)(|x-a||x-b|)^{(p-1)/p}`: `≤ H₁^{(p-1)/p}H₂^{1/p}`. `H₁ = ∫_{ℝ∖I}Ψ = ∫_IΨ ≤ τΨ(ξ) ≤ Cτ³Ψ(μ)`. For `x ∉ I`, `u = |x-μ| ≥ τ/2 ≥ 1`: `|x-a|,|x-b| ≤ 2u`, `x² ≤ (μ+1)²u²`, `sinc^{4p} ≤ (4/(πu))^{4p}`, so `H₂ ≤ C(μ+1)²∫_{τ/2}^∞u^{2+2p-2-4p}du ≤ C'μ²τ^{1-2p}`.
`Ψ(μ)` and `μ` cancel: `τ^{2(p-1)/p} ≤ Cτ^{3(p-1)/p+(1-2p)/p}`, that is `τ ≤ C` (`2(p-1)/p - 3(p-1)/p - (1-2p)/p = 1`). Contradiction for `M` large. For `(0, t_0)` and negative zeros: finite, and symmetry (`φ` even).

## Implementation notes

Files: `WeightedProd.lean` (the products of Lemma 4.2; `weightedProd` was moved there, unchanged), `PsiShape.lean`
(the real analysis of `existsUnique_isMaxOn_psiFun` and Lemmas 4.3, 4.4), `DenseAux.lean` (analysis without `φ`
for Theorem 1.4 (c)), `Dense.lean`.

* **Unused hypotheses.** `weightedProd_logDeriv_strictAntiOn` needs neither `s` injective nor `ι` countable:
  finiteness of `{i | |s i| ≤ R}` already gives finite multiplicities, and the three conclusions hold with
  repeated points. Both hypotheses were removed; `hasSum_logDeriv_weightedProd` does not assume `Countable ι` either.
* **Lemma 4.2.** A point with exponent `0` has factor `1`; the helper lemmas only constrain the points with
  `α i ≠ 0`, so the functions `Θ` are obtained by setting exponents to `0` (`Function.update`), without changing the
  index type.
* **One representation for all `x`.** For `p > 1`, `Ψ = c |x-u|^{p-1} |x-v|^{p-1} Θ` holds for every `x`,
  including `u`, `v` (both sides vanish), so no junk values occur.
* **(B)** is a Lipschitz bound for the logarithmic derivative (`abs_wpLogDeriv_sub_le`); the term of the second zero
  `q/(x-v)` is estimated separately in Lemma 4.3.
* **Right end / case `ξ > μ`.** Both are the mirror image `x ↦ -x` (`weightedProd_neg`), proved once.
* **Lemma 4.4** does not use Lemma 4.1, AM–GM or the Beta function. On `(b, b')` there is the pointwise bound
  `Ψ_{n+1} ≤ C Ψ_n(μ)`. Near `ξ`, `(log Ψ_n)'` vanishes at `ξ` and is `O(1/ε)` on `|x-ξ| ≤ ε/2`, so
  `Ψ_n ≥ c Ψ_n(ξ)` there.
* **Theorem 1.4 (c), `p > 1`.** The exponents give `τ^p ≤ (4C)^{p-1} c₂ / c₁^p`.
* **Representation of `Ψ`.** The product over the zeros is `exists_hasProd_wpFactor`, built from the two factor
  identities `wpFactor_eq_rpow_mul` and `wpFactor_sub_one`.
* **Lemma 4.3** (`wpEps_le_dist`): upper bound of `∫_{I}Ψ` in `setIntegral_Ioo_le_two`, lower bound off `I` in
  `le_setIntegral_compl_two` (with `div_add_wpLogDeriv_nonpos`); right end by `setIntegral_balance_comp_neg`.
* **Lemma 4.4** (`le_wpMidConst_mul`): upper bound `le_mul_midpoint_three` (with `weightedProd_le_exp_mul_midpoint`),
  lower bound near `ξ` in `exp_mul_le_of_isMaxOn_three`. In `Dense.lean` the two cases are
  `psiFun_le_midpoint_of_le` and `psiFun_le_midpoint_of_ge`.
* **Theorem 1.4 (c), `p > 1`** (`exists_gap_bound`): lower bound `le_setIntegral_gap`, upper bound
  `setIntegral_compl_le_holder`.
* `exists_hasProd_zeros` and `summable_zeros` use the Hadamard factorization of `Zeros.lean`.
