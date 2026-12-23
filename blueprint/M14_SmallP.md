# M14 — Theorem 1.3  (`SmallP.lean`)
Depends on: M01 (`pointConst_mono`, `pointConst_nat_mul_le`), M03, M04 (Lemma 3.2), M12. **Theorem 1.3(b) is a numerical result.**
**Lemma 7.2.** Jensen's formula with multiplicities (Mathlib, `AnalyticOnNhd.circleAverage_log_norm`, `Analysis/Complex/JensenFormula`; the lemma of the library counts distinct zeros only) and `|f(z)| ≤ |f(0)|e^{π|Im z|}`: `Σ_{|z|≤r}m_z log(r/|z|) ≤ 2r` for all `r > 0`. Let `N` be the number of zeros in `(0,s]`.
(a) If `N > 2es`, take `r = N/2 > s`: `N log(r/s) ≤ 2r = N`, `N/2 ≤ es`. Contradiction. (b) `2N` zeros in `|z| ≤ s`; if `N > es`, `r = N`: `2N log(N/s) ≤ 2N`. Contradiction.
**Pointwise bound** (7.17)/(7.23), for `Q = p/q` (`q = 2` in 7.3): if `0 < x ≤ 1/(2Q)` and `n(x) ≤ 1/Q+2x`, then `sin(πQ(x-n)) ≤ sin(πQx)`: with `a = πQx ∈ (0,π/2]`, `πQ(x-n) ∈ [-π-a, a]`, where `sin ≤ sin a`. For all `x`, `≤ 1`.
**Lemma 7.3.** Let `φ` be extremal for `p`; zeros real. Theorem 2.4 with `q = p/2` and Cauchy–Schwarz **on the whole line** (*simplification*: the paper doubles the larger half, and gets twice the constant): `1 ≤ ‖φ‖_p^p·2∫_0^∞k²`, `k = sin(pπx/2)/(πx)` on `(0,1/(2p)]` and `1/(πx)` after. Hypothesis for `x ≤ 1/(2p)`: by 7.2(a) for `φ` and `φ(-·)`, `n ≤ 2ex = 2x+2(e-1)x ≤ 2x+(e-1)/p ≤ 2x+2/p`. `2∫k² ≤ 2(p/8+2p/π²) < 25p/18`. (It gives `C_p ≤ 0.66p`.)
**Theorem 1.3(a).** By 7.3, `c₀ = sup_k 2kC_{1/k} ≤ 25/9`, finite. *Simplification*: no divisibility chain. `c₀ ≥ 2C_1 > 0` first. Lower: given `0 < ε < c₀`, `K` with `2KC_{1/K} ≥ c₀-ε`, `q = 1/K`. For `0 < p ≤ q` let `k = ⌈q/p⌉`: `C_p ≥ C_{q/k} ≥ C_q/k`, so `(2/p)C_p ≥ (c₀-ε)q/(pk) ≥ (c₀-ε)q/(q+p)`. Upper: for `p < 1`, `k = ⌊1/p⌋`: `C_p ≤ C_{1/k} ≤ c₀/(2k)`, `(2/p)C_p ≤ c₀/(pk) ≤ c₀/(1-p)`.
**Corollary 7.4.** The paper: `C_{p,e} ≤ C_p`, and with `φ` extremal for `2p`, `f(x) = φ(x/2)φ(-x/2)` is even, in `PW^p`, `f(0) = 1`, `‖f‖_p^p ≤ 2/C_{2p}`: `C_{2p} ≤ 2C_{p,e} ≤ 2C_p`.
**Theorem 7.5.** (E3: the proof of the paper applies Lemma 7.2(b) and Theorem 2.4 to an even function "whose zeros are all real"; for an *even extremal* function neither `‖f‖_∞ = |f(0)|` nor real zeros are known.) Apply the argument to the function `f` of Corollary 7.4: its zeros are `±2t`, `t ∈ Z(φ_{2p})`, real; `|f| ≤ 1 = f(0)`; even. 7.2(b): for `x ≤ q/(2p)`, `n ≤ ex ≤ 2x+(e-2)q/(2p) ≤ 2x+q/p`. Theorem 2.4 with exponent `p/q`, Hölder on the line with exponents `q, q'`:
`1 ≤ ‖f‖_p^p(2∫_0^∞k^{q'})^{q-1}`, so `C_{2p}/2 ≤ 2^{q-1}(∫_0^∞k^{q'})^{q-1} = 2^{q-1}(p/q)X^{q-1}`, `X` the bracket of the theorem (`x = qu/p`, `(q'-1)(q-1) = 1`). So `(2/(2p))C_{2p} ≤ (2^q/q)X^{q-1}`; `p → 0`.
**Theorem 7.6.** The paper: `α = ½+γ/p`, `(2α-1)p = 2γ > 1`; `C_p ≥ 1/‖g_α‖_p^p`, `(p/2)‖g_α‖_p^p = p∫_0^α|g_α|^p+p∫_α^∞|g_α|^p`; 7.1(a), (b), `x = αu`. First part `≤ (p/2+γ)∫_0^1`. Second `≤ (p/2+γ)∫_1^∞(u-c_p)^{γ(u-1)}(1+u)^{-γ(1+u)}du`, `c_p = (2γ-p)/(2γ+p) → 1`; dominated by `(1+u)^{-2γ}`: the integrand is `((u-c_p)/(1+u))^{γ(u-1)}(1+u)^{-2γ}`, `-1 ≤ c_p < 1`, `2γ > 1`. (`(x-1)^{γ(1-x)}` in the denominator is `(x-1)^{-γ(x-1)}`.)
**Theorem 1.3(b), numerical.** The paper: `[1.1393830, 1.1481785]`, from SciPy, `q = 1.784`, `γ = 0.935`. We recomputed: the upper bound is right (`1.14817848`); the lower bound `1.1393830` is right, but it is reached for `γ = 0.9325`, not `0.935`, which gives `1.1393745` (E18). The margins are `2·10^{-8}` and `3·10^{-8}`, so a proof needs integrals with 9 digits of functions with a singularity at 1 and an infinite range. We prove `1.13 ≤ c₀ ≤ 1.149` from Theorems 7.5 and 7.6 with simple parameters (values in `work/c0_simple.py`), and say in the README that the last digits are not formalized.
Proof of the numerical bounds (`work/c0_check.py`).
*Upper*, `q = 9/5`, `q' = 9/4`, needed `∫_0^{1/2}sinc^{9/4}(πx)dx ≤ 0.37659` (exact 0.376232). `log sinc πx ≤ -π²x²/6-π⁴x⁴/180-π⁶x⁶/2835` (three terms are necessary) and `e^{-y} ≤ Σ_{k≤6}(-y)^k/k!`, `y ≥ 0`: integral `≤ 0.376304`, `c₀ ≤ 1.148485`.
*Lower*, `γ = 1`, needed `a+b ≤ 1/1.13 = 0.884955`, `a = ∫_0^1`, `b = ∫_1^∞`. `-(1-t)log(1-t)-(1+t)log(1+t) = -Σ_{k≥1}t^{2k}/(k(2k-1))`; drop `k > 5`, `e^{-y} ≤` Taylor of degree 6: `a ≤ 0.72461`. With `x = 1/s`, `b = e^{-2}∫_0^1exp(Σ_{k≥1}s^{2k}/(k(2k+1)))ds` (the sum at `s = 1` is `2-2log 2`); keep `k ≤ 5`, the rest is `≤ c s^{12}`, `c` = the rest at 1: `b ≤ 0.15922` (upper Taylor bound of `exp` with remainder on `[0, 0.62]`). Sum `0.88383`.

## Implementation notes
All nine statements are proved; no hypothesis is unused and no statement was changed.
Results used from other modules: `finite_realZeros_inter_Icc` (M04), `integrable_norm_rpow_mul_sin_div` and
`norm_rpow_eq_integral_zerosBetween` (M05), `IsExtremal.im_eq_zero_of_apply_eq_zero` (M03).
* **Lemma 7.2.** Jensen is applied to `f/‖f 0‖`, so that `log ‖g z‖ ≤ π|Im z|` holds also at the zeros.
* **Lemmas 7.3 and 7.5** share one lemma (`one_le_normPow_mul`): Theorem 2.4, the pointwise bound and Hölder, with a split
  point `δ ≤ 1/(2Q)`. The split must be free: 7.3 splits at `1/(2p)` (not at `1/(2Q) = 1/p`, where `n ≤ 2ex` is too weak),
  7.5 at `1/(2Q)`. In 7.3 we bound `∫_0^{1/4} sinc² ≤ 1/4` and use `π > 3`.
* **Corollary 7.4.** `‖f‖_p^p ≤ 2‖φ‖_{2p}^{2p}` by `ab ≤ (a² + b²)/2`, without Cauchy–Schwarz.
* **Theorem 7.6.** Lemma 7.1 (a), (b) raised to the power `p` are `norm_gammaFun_rpow_le_of_lt_one` and
  `..._of_one_lt`. The two integrands are `nearIntegrand γ` and `farIntegrand γ c`, the latter with the singularity at `c`;
  the inequality for fixed `p` is `inv_two_div_mul_pointConst_le`, and the limit `c = 1 - p/(p/2+γ) → 1` is
  `tendsto_integral_farIntegrand` (dominated convergence).
* **Theorem 1.3 (b)** is in `SmallPNumerics.lean` (about 5 s to elaborate). Upper bound as in the plan: the integral of
  `sinc^{9/4}` is `≤ 0.37631`. The bound of `log sinc` is obtained from its derivative and the Taylor bounds of `sin`, `cos`.
  Lower bound: four terms of each series (not five), the tail of the second one bounded by `(2/19) s^{10}` with a
  telescoping sum (no value of `log 2`), and `exp` by its cubic Taylor bound with remainder. Then `a ≤ 0.725334`,
  `b ≤ 0.159461`, `a + b ≤ 0.884794 < 1/1.13 = 0.884956`.
