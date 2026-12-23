# M03 — Theorem 2.4  (`PowerFormula.lean`)
Depends on: M02. Statement with the counting function: `n(x)` = number of zeros in `(0, x]` (`x > 0`) or `[x, 0)`, with multiplicities. (In Lean `uIoc 0 x = (x, 0]` for `x < 0`; the two differ only at zeros of `g`, where the integrand is 0.) On `(t_n, t_{n+1})` it is `n`, and for `x < 0`, `sin πq(x+n)/(πx) = sin πq(|x| - n)/(π|x|)`: it is the formula of the paper.
**Change with respect to the paper** (NOTEBOOK, simplification): only the upper half-plane is used, no theorem on Carleson measures, no Plancherel–Pólya. (E4: (2.2) misses the factor `e^{iaz}`.)

**Step 0, reduction.** By `exists_real_factor` and `paleyWienerLp_le_top`, `f = f(0)e^{iaz}g`, `|f| = |f(0)||g|` on `ℝ`, same zeros. So we may replace `f` by `g`: real on `ℝ`, `g(0) = 1`, `|g(x+iy)| ≤ M e^{π|y|}`, zeros real, `|g|^p` integrable.

**Step 1, integrability.** Near 0 (no zeros, `n = 0`): `|sin(πq|x|)/(π|x|)| ≤ q`. For `|x| ≥ δ`: `|g|^q/(π|x|)`; if `q ≥ p`, `|g|^q ≤ M^{q-p}|g|^p`; if `q < p`, Hölder with exponents `p/q` and `r = p/(p-q) > 1`, `∫_{|x|≥δ}|x|^{-r} < ∞`. Measurable: `n(x)` is locally constant off the discrete zero set.

**Step 2, the power.** `Ω = ℂ ∖ {x real : some zero of g lies in the segment [0,x]}` is open, star-shaped about 0, and `g ≠ 0` on it. So `g = e^L` on `Ω`, `L` holomorphic, `L(0) = 0` (`StarConvex.isSimplyConnected` in `TauCeti.Analysis.Convex.SimplyConnected`, `TauCeti.exists_differentiableOn_eqOn_exp_comp` in `TauCeti.Analysis.Complex.BranchLogRoot`: import both in `PowerFormula.lean`). Put `F(z) = exp(qL(z) + iπqz)` on `Ω`. For `Im z > 0`: `|F(z)| = |g(z)|^q e^{-πq Im z} ≤ M^q`. `F(0) = 1`.

**Step 3, boundary values.** For real `x` with `g(x) ≠ 0`: `F(x + iε) → F_b(x) := |g(x)|^q exp(iπq(x - n(x)))` if `x ≥ 0`, `|g(x)|^q exp(iπq(x + n(x)))` if `x < 0`, as `ε → 0+`.
Proof for `x > 0`. Let `s_1, …, s_k` be the zeros in `(0, x)`, multiplicities `m_i`, `Σm_i = n(x)`. `g(z) = ∏(1 - z/s_i)^{m_i} g₁(z)`, `g₁` entire, real on `ℝ`, `g₁(0) = 1`, no zeros on `[0, x]` (`AnalyticOnNhd.exists_eq_prod_pow_smul` in `TauCeti.Analysis.Analytic.ExtractZeros`, `k = analyticOrderNatAt g` on the finite set of zeros in `(0,x)`; divide by `∏(-s_i)^{m_i}`). `g₁ = e^{L₁}` on `Ω₁ ⊇ Ω ∪ [0,x]` as in Step 2, `L₁(0) = 0`; `L₁` is real on `[0, x]`: `Im L₁` is continuous there, `e^{L₁}` is real, so `Im L₁ ∈ πℤ`, and it is 0 at 0.
On `Ω`: `L(z) = Σ m_i Log(1 - z/s_i) + L₁(z)` (principal branch; `1 - z/s_i` is not in `(-∞, 0]` for `z ∈ Ω`), since both sides are continuous logarithms of `g` that vanish at 0 and `Ω` is connected. For `z = x + iε`, `1 - z/s_i → 1 - x/s_i < 0` with negative imaginary part, so `Log → log|1 - x/s_i| - iπ`. So `L(x + iε) → log|g(x)| - iπ n(x)`. For `x < 0`: `1 - z/s`, `s < 0`, has positive imaginary part, and the limit is `log|g(x)| + iπn(x)`.
So `Im F_b(x)/x = |g(x)|^q sin(πq(|x| - n(x)))/|x|` for all `x ≠ 0` with `g(x) ≠ 0`. (★)

**Step 4, Cauchy.** For `0 < η ≤ 1` let `h(z) = ((e^{2iηz} - 1)/(2iηz))²`, `h(0) = 1` (entire). For `Im z ≥ 0`, `|h(z)| ≤ min(1, 1/(η|z|)²)` (`|e^{iw} - 1| ≤ |w|` and `≤ 2` for `Im w ≥ 0`). Let `k(z) = i/(z + i)`, `k(0) = 1`, `|k(z)| ≤ 1/|z+i|`.
`G(z) = (F(z)h(z) - k(z))/z` on `Ω ∩ {Im z > -1}`, value `F'(0) + h'(0) - k'(0)` at 0, is holomorphic there. Let `0 < δ < 1`, smaller than the distance from 0 to the zeros, so that the closed disc of radius `δ` is in this set. For `Im z > 0`, `|z| ≥ δ` : `|G(z)| ≤ C_η/|z|²`; near 0 bounded. So `|G(x+iε)| ≤ C_η/(1 + x²)` for `0 < ε ≤ 1`.
Cauchy's theorem on the rectangle `[-R,R] × [ε,R]`, `R → ∞` (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`; three sides are `O(1/R)`): `∫ G(x + iε)dx = 0`. `ε → 0`, dominated convergence, Step 3: `∫ (F_b h - k)/x dx = 0`. Imaginary part: `Im k(x)/x = 1/(1+x²)`, so `∫ Im(F_b(x)h(x))/x dx = π`. (★★)

**Step 5, `η → 0`.** `h_η(x) → 1`. Domination of `Im(F_b h_η)/x`, uniform in `η ≤ 1`: for `|x| ≥ δ`, `|g|^q/|x|`, integrable by Step 1; for `|x| < δ`, `F h_η` is holomorphic near 0 with derivative bounded uniformly in `η`, and it is real (`= 1`) at 0, so `|Im(F_b h_η)(x)| ≤ C|x|`. So `∫ Im F_b(x)/x dx = π`, and (★) gives the theorem.

## Implementation notes
Both statements are proved in `PowerFormula.lean`. From `Basic.lean` only `integrable_norm_rpow_of_mem_PW` is used.
* The reduced hypotheses are collected in the private structure `Normalized p M g` (`exists_normalized` is Step 0).
* Step 1: Young's inequality replaces Hölder for `q < p`: `a^q/|x| ≤ (q/p) a^p + (1 - q/p) |x|^{-p/(p-q)}`;
  `|x|^{-r}` at infinity is `TauCeti.integrableOn_norm_rpow_compl_closedBall_iff`.
  Measurability of `n`: it is the sum of the monotone `n(max x 0)` and the antitone `n(min x 0)`.
* Step 2: `Ω(h) = {z | ∀ s ∈ [0,1], h(sz) ≠ 0}` (`segDom`), for any entire `h` with `h(0) = 1`; used for `g` and for `g₁`.
* Step 3: both signs of `x` are treated at once with `σ = ±1`. The zeros removed are those of `uIoc 0 x`
  (`exists_factor`). That `g₁` does not vanish at them follows from the additivity of the order. `g₁` is real on `ℝ`
  by continuity from the complement of the zeros. The splitting of `L` is `eqOn_sum_log_add` (uniqueness of continuous
  logarithms, `ContinuousOn.eqOn_of_eqOn_exp_comp`); the real part of the limit is `log_norm_eq_sum_log_add`; the
  limit is `tendsto_log`.
* Step 4: `G = dslope (F h - k) 0` (`cauchyFun`, on `cauchyDom g`), so the value at 0 needs no computation. Its bound
  is `exists_norm_cauchyFun_le`, its boundary values `tendsto_cauchyFun`. The analytic part is stated for a general
  `G`: `integral_line_eq_zero` (the lines `Im z = ε`) and `integral_boundary_eq_zero` (the limit `ε → 0`, which also
  gives the integrability of the boundary function). The conclusion is `integral_im_bdry_mul_reg`.
* Step 5: near 0, `F h_η` has derivative bounded uniformly in `η ≤ 1` on a closed disc
  (`exists_norm_deriv_mul_reg_le`), so `|Im(F_b h_η)(x)/x| ≤ C` (`exists_abs_im_bdry_mul_reg_div_le`, mean value
  theorem). The conclusion is `integral_im_bdry_div`. The final identity holds for all `x`, including the zeros of `g`
  and `x = 0`.
