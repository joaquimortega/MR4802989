# M13 — Theorem 1.2  (`LargeP.lean`)
Depends on: M04 (`norm_deriv_le`, `hasSum_riesz`, Lemma 3.4), M05, M12.
**Integrals** (instead of (7.5), (7.9)). `B(s,1/2)`, `Γ(s+1/2)² ≤ Γ(s)Γ(s+1) = sΓ(s)²` and `Γ(s+1/2)² ≥ …`, log-convexity: `√(π/s) ≤ B(s,½) = √πΓ(s)/Γ(s+½) ≤ √(π/(s-½))` for `s > 1/2`. So
`∫_{-1}^1(1-x²)^p dx = B(p+1,½) ≥ √(π/(p+1)) ≥ √(π/p)(1-1/(2p))`; `∫_{-1/2}^{1/2}cos^p(πx)dx = B((p+1)/2,½)/π`, between `√(2/(π(p+1)))` and `√(2/(πp))`.
**Upper bound.** As in the paper. `f = φ_p`: real, even, `f(0) = 1 = ‖f‖_∞`, `f'(0) = 0`. `‖f''‖_∞ ≤ π‖f'‖_∞ ≤ π²`. Put `‖f''‖_∞ = π² - δπ`, `0 ≤ δ ≤ π`. Fix `c = 1/16`, `L = log p/p`.
*Case 1, `δ > cL`.* `|f(x)| ≥ 1-(π²-δπ)x²/2`; if `δ = π`, `f ≡ 1`, not in `L^p`. `‖f‖_p^p ≥ (√2/π)(1-δ/π)^{-1/2}∫(1-x²)^p ≥ √(2/(πp))(1-1/(2p))(1+δ/(2π))`.
*Case 2, `δ ≤ cL`.* `‖f'‖_∞ ≥ π-δ`. The supremum may not be attained: take `x₀` with `|f'(x₀)| ≥ π-2δ'`, `δ' = max(δ, 1/p)` and replace `δ` by `2δ'` below (the paper assumes that it is attained; `f'` tends to 0 at infinity, so it is, but this is not needed). (7.6) and `|f| ≤ 1`: with `M = {n : |f(x₀+n+½)| ≤ 1-2δ₁}` (`δ₁` the new `δ`), `π-δ₁ ≤ π-(8δ₁/π)Σ_M(2n+1)^{-2}`, so `Σ_M ≤ π/8` and `Σ_{n∉M}(2n+1)^{-2} ≥ π²/4-π/8 > 2`; `n = 0, -1` give 2, so there are `≥ 3` integers outside `M`, and one point `y = x₀+n+½` has `|y| ≥ 1`: three points of a unit lattice, of which at most two are in `(-1,1)`. `|f(y)| ≥ 1-2δ₁`.
 Simpler than the two subcases of the paper: `|f'| ≤ π`, so `|f| ≥ 1-2δ₁-π|x-y|`; this loses. Use `f'² + π²f² ≤ π²` (M04): `|f'(y)| ≤ π√(1-(1-2δ₁)²) ≤ 2π√δ₁`, so for `|x-y| ≤ r`, `|f(x)| ≥ 1-2δ₁-2π√δ₁r-π²r²/2`. With `r = p^{-1/2}`, `δ₁ ≤ 2cL+2/p`: `|f(x)|^p ≥ exp(-(2δ₁+2π√δ₁r+5r²)p·(1+o(1)))`; `2δ₁p ≤ 4c log p+4 = ¼log p+4`, and `√δ₁rp = √(δ₁p) = O(√log p)`. So `∫_{|x-y|≤r}|f|^p ≥ p^{-1/2}·p^{-1/4-o(1)} ≥ p^{-5/6}` for large `p`. The interval does not meet `[-½,½]`. Total `≥ √(2/(π(p+1))) + p^{-5/6}`.
*Conclusion.* In both cases `‖f‖_p^p ≥ √(2/(πp))(1+c'L)` for large `p`, `c' > 0`; `C_p = 1/‖f‖_p^p ≤ √(πp/2)(1-c''L)`.
**Lower bound.** The paper. `α = ½ + log p/(p log 4)`, `s = (2α-1)p = log p/log 2 > 1` for large `p`, so `g_α ∈ PW^p` and `C_p ≥ 1/‖g_α‖_p^p`. On `|x| ≤ α`, 7.1(c): the integral is `≤ 2α∫_{-1/2}^{1/2}cos^p(πu)du ≤ 2α√(2/(πp))`. For `x ≥ α`, 7.1(b) and `1-α+x ≤ α+x`: `|g_α(x)| ≤ (1+x/α)^{-(2α-1)}|sin π(α-x)|`.
On `(α+j-1,α+j)`, `1+x/α ≥ 2+(j-1)/α ≥ j+1` (`α ≤ 1`). Total `≤ 2Σ_{j≥1}(j+1)^{-s}√(2/(πp))`, and for `s ≥ 2`, `Σ_{j≥2}j^{-s} ≤ 3·2^{-s} = 3/p`. So `‖g_α‖_p^p ≤ √(2/(πp))(1+2log p/(p log 4)+6/p)` and `C_p ≥ √(πp/2)(1-A'log p/p)` for large `p`.

## Implementation notes

`LargeP.lean` has no `sorry`. The theorem holds with `A = 3√(π/2)` and `B = √(π/2)/(128π)`.

* Upper bound for `C_p`: `eventually_le_normPow` takes the real part of the extremal function on `ℝ`;
  `le_integral_of_bernstein` is the split into the two cases for a real function. Case 1 is `le_integral_case_one`
  (`one_sub_mul_sq_le_abs`, `pos_of_integrable_abs_rpow`, `inv_mul_sqrt_le_integral_abs_rpow`,
  `sqrt_two_div_pi_mul_le_inv_sqrt`, `one_add_le_one_sub_mul_one_add`); Case 2 is `le_integral_case_two`
  (`exists_far_point`, `one_sub_le_abs_of_near`, `rpow_le_setIntegral_of_near`, `sqrt_le_setIntegral_of_cos_le`,
  `sqrt_two_div_mul_add_le_rpow`).
* Lower bound: `eventually_normPow_gammaFun_le`, with the integrals of `|g_α|^p` in
  `integral_norm_gammaFun_rpow_le_near` (`[0, α]`), `..._le_piece` (`[α+j, α+j+1]`) and
  `integral_Ioi_norm_gammaFun_rpow_le` (`(α, ∞)`).
* Integrals: `∫_{-1}^1 (1-u²)^q = √π Γ(q+1)/Γ(q+3/2)` by `u = 2t-1`, the Beta integral and the
  duplication formula; `∫_{-1/2}^{1/2} cos^p(πx)` reduces to it by `u = sin πx`.
* The split between the cases is at `‖f''‖_∞ < π² - π L/16`, `L = log p/p`, with `‖f''‖_∞` itself
  in place of `δ`; `δ = π` is the case `‖f''‖_∞ = 0`.
* Case 2 uses one quantity `η = log p/(16p) + 1/p` (not `δ`, `δ'`): `|f'(x₀)| > π - η` for some
  `x₀`. The counting of the set `M` is replaced by one inequality (`exists_far_point`): if `|f|`
  were `< 1-2η` at all points `x₀+n+½` outside `(-1,1)`, then, the exceptional `n` being among two
  consecutive integers `m, m+1` with weights at most `4/π`, `π - η ≤ π(1-2η) + 16η/π`, impossible
  because `2π - 1 > 16/π` (the margin is small: `5.28 > 5.09`).
* `Σ_{n∈ℤ} 4/(π(2n+1)²) = π` is obtained from `hasSum_riesz` applied to `sin πz`.
* The constant in the tail of the lower bound is `Σ_{j≥2} j^{-s} ≤ 4·2^{-s}` (telescoping), not `3`.
