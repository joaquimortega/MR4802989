# M02 — Entire functions of exponential type with real zeros  (`Zeros.lean`)
Paper: "the canonical product representation, see [19, Lecture 17]", used in Theorem 2.4 and Lemmas 3.5, 4.1, 4.2, 8.3. Depends on: `TauCeti.Analysis.Complex.Hadamard.OrderOne`.
A function with `IsExpTypeLE t f` has `TauCeti.OrderLE f 1`: `e^{(t+1)|z|} = O(e^{|z|^A})` for `A > 1`. So for `f(0) ≠ 0`
(H) `f(z) = f(0) e^{bz} ∏_ρ E(z/ρ)^{m_ρ}`, `E(w) = (1 - w)e^w`, `b = f'(0)/f(0)`, `Σ m_ρ/|ρ|² < ∞` (`OrderLE.eq_mul_cexp_logDeriv_mul_divisorProductOne`). The product is over the support of the divisor; its unconditional form (`HasProd`, used in 3, 6, 7) is `TauCeti.hasProd_divisorProductOne` with `TauCeti.OrderLE.summable_divisor_toNat_mul_norm_inv_sq` (`GrowthOrder/Zero/Summability`); `m_ρ = analyticOrderNatAt f ρ`.

1. `finite_realZeros_inter_Icc`: isolated zeros on a compact set, `f ≢ 0`.
2. `conj_apply_conj_of_real`: both sides are entire and agree on `ℝ` (identity theorem).
3. `norm_ofReal_le_norm_add_mul_I`. `b` is real because `f` is real on `ℝ`; the zeros `ρ` are real. For real `ρ ≠ 0`: `|E((x+iy)/ρ)| = |1 - (x+iy)/ρ| e^{x/ρ} ≥ |1 - x/ρ| e^{x/ρ} = |E(x/ρ)|`; `|e^{b(x+iy)}| = e^{bx}`. Multiply over finite sets and pass to the limit.
4. `exists_eq_mul_exp_mul`: the divisors agree, so (H) for `f` and `g` has the same product; `a = b_g - b_f`. (If `f` and `g` vanish nowhere the product is 1.)
5. `exists_real_factor`. In (H) the `ρ` are real; `b = β + iα`, `a = α`; put `g(z) = e^{βz} ∏ E(z/ρ)^{m_ρ} = e^{-iαz} f(z)/f(0)`: entire, `g(0) = 1`, real on `ℝ`. Type: with `M' = M/|f(0)|`, `|f(z)/f(0)| ≤ M' e^{τ|y|}`, so for `y > 0`
   `|g(x + iy)| ≤ M' e^{(τ+α)y}` and, by 2, `|g(x + iy)| = |g(x - iy)| ≤ M' e^{(τ-α)y}`. So `|g(x+iy)| ≤ M' e^{(τ-|α|)|y|} ≤ M' e^{τ|y|}`. (`τ ≥ 0`, because `f ≢ 0`.)
6. `hasProd_one_sub_sq_div_sq`. `f` even ⇒ `b = 0`. The zeros `±s_n` are simple, so in (H) all `m = 1`, and `E(z/s)E(-z/s) = 1 - z²/s²`. Regroup the (unconditionally convergent) product over `{±s_n} ≃ ℕ × {±}` (`HasProd.prod_fiberwise` or `HasProd.sigma`).
7. `hasProd_symmetrization`. Translate: `F(z) = f(x + z)` has type `≤ t`, `F(0) ≠ 0`. By (H) for `F`, `F(y)F(-y)/F(0)² = ∏ (E(y/ρ)E(-y/ρ))^{m_ρ} = ∏ (1 - y²/ρ²)^{m_ρ}`, `ρ = s - x`, `s` a zero of `f`; the zeros are real, so the index set is `realZeros f`.

## Implementation notes
All seven statements are proved in `Zeros.lean`, following the plan.
* (H) is used with the factors written as `((1 - ρ⁻¹z) e^{ρ⁻¹z}) ^ analyticOrderNatAt f ρ`, `ρ ∈ ℂ` (private `hadamard_hasProd`);
  it needs no `f(0) ≠ 0`.
* The multiplicities of the divisor are `analyticOrderNatAt` by
  `Differentiable.divisor_univ_eq_analyticOrderNatAt` (Tau Ceti).
* Order at most one: `TauCeti.orderLE_of_forall_exists_norm_le_mul_exp_rpow` (private `orderLE_one_of_isExpTypeLE`).
* Item 5 defines `g(z) = f(z) e^{-iαz} / f(0)` directly and obtains the product form of `g` from (H) afterwards.
* Item 6 reindexes by `ℕ × Bool` (`Function.Injective.hasProd_iff`, then `HasProd.prod_fiberwise`).
