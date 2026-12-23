# M07 — Theorem 1.4 (a), (b), Lemma 4.1  (`Separated.lean`)
Depends on: M02, M04. `φ` extremal for `p`: real on `ℝ`, `‖φ‖_∞ = φ(0) = 1`, zeros real, `≠ 0`. `z ↦ φ(-z)` is also extremal, so it is enough to treat the zeros `t > 0`.

**Lemma 4.1.** *Statement sharpened* (the paper has `(3/4)(2/π)^{2m}`; the grouping below gives the bound without `3/4`, and takes care of a zero at `ξ - η`). `hasProd_symmetrization`: `ψ(ξ-y)ψ(ξ+y)/ψ(ξ)² = ∏_s(1 - y²/(ξ-s)²)^{m_s}`. Put a zero `s` in the class `(±, j)`, `j ≥ 1`, if `ηj ≤ ±(s-ξ) < η(j+1)`: every zero is in one class since `|s-ξ| ≥ η`. A class has at most `m` zeros with multiplicity. Each factor is in `[1 - y²/(η²j²), 1] ⊂ [1 - 1/(4j²), 1]`. So the product is `≥ ∏_{j≥1}(1 - 1/(4j²))^{2m} = (2/π)^{2m}` (Wallis, or `Real.tendsto_euler_sin_prod` at `1/2`).

**Theorem 1.4(a), quantitative** (`exists_forall_zeros_spread`). As in the paper, for `k` *distinct* zeros `1 ≤ s_1 < … < s_k` (no multiplicities needed), `S = s_k`, `I = [s_1, s_k]`; suppose `|I| ≤ 1/3`. `ψ = φ/∏(x-s_i)`, `Ψ = |φ|^p x²/|(x-s_1)(x-s_k)| = |ψ|^p x² ∏|x-s_i|^p/|(x-s_1)(x-s_k)|`. Lemma 3.3(b): `∫_{ℝ∖I}Ψ = ∫_IΨ`.
Right: `≤ ‖ψ‖^p S²|I|^{p(k-2)}∫_I((x-s_1)(s_k-x))^{p-1} = ‖ψ‖^pS²|I|^{pk-1}B(p,p)`, `pk - 1 ≥ 3`.
Left (E: (4.4) needs `x` away from 0): `ψ` is bounded, real, of type `≤ π`, tends to 0 at `±∞`; let `|ψ(ξ)| = ‖ψ‖_∞`. By Lemma 3.4 `|ψ| ≥ ‖ψ‖_∞/2` on `[ξ-1/3, ξ+1/3]`. The points of this interval with `dist(x, I) ≥ 1/12` and `|x| ≥ 1/48` have measure `≥ 2/3 - (1/3+1/6) - 1/24 = 1/8`. At such `x`, `W(x) = x²∏|x-s_i|^p/|(x-s_1)(x-s_k)| ≥ c S²`, `c = c(p,k)`:
if `|x| ≥ S/2`, all `|x-s_i| ≥ 1/12` and for `kp ≥ 4` — write `∏|x-s_i|^p/(|x-s_1||x-s_k|)`; the points `s_i` are in `I`, `|I| ≤ 1/3`, so `|x-s_i| ≤ 5 dist(x,I)` and `≥ dist(x,I) =: d`; the quotient is `≥ d^{kp-2}/25 ≥ 12^{-(kp-2)}/25`, and `x² ≥ S²/4`;
if `|x| < S/2`, `d ≥ S/2 - 1/3 ≥ S/6`, the quotient is `≥ (S/6)^{kp-2}/25 ≥ c S²` (`kp - 2 ≥ 2`, `S ≥ 1`) and `x² ≥ 48^{-2}`.
So `|I|^{pk-1} ≥ c' > 0`.

**`exists_zeroCount_le`.** By (a) with `k = max(2, ⌈4/p⌉)` an interval of length 1 in `[1,∞)` has at most `(k-1)(1/δ+1)` distinct zeros; the same on `(-∞,-1]` for `φ(-z)`; `[-1,1]` has finitely many. Multiplicities are bounded (Lemma 3.2: `≤ max(1, 1/p)`).

**`exists_iUnion_uniformlyDiscrete`.** Zeros `x ∈ [1,∞)`: the class of `x` is `#(Z ∩ [1,x))` mod `k-1` (finite by `finite_realZeros_inter_Icc`; no enumeration): two different zeros of one class have at least `k` zeros in the closed interval between them, so they are `δ` apart. The same for `(-∞,-1]`; and finitely many singletons.

**Theorem 1.4(b).** *Direct proof*, with an explicit constant; the choice (4.5) of the paper is not needed. (E14: in the last display of the paper the integral should be over `ℝ∖I_j`.) Let `2 ≤ t < s` be zeros, `δ = s - t ≤ 1/4`, not necessarily consecutive. `ψ = φ/((x-t)(x-s))`, `Ψ = |ψ|^px²(|x-t||x-s|)^{p-1}`, `ξ ∈ [t,s]` with `|ψ(ξ)|` maximal on `[t,s]` (`> 0`).
Right side of 3.3(b): `∫_tˢΨ ≤ s²|ψ(ξ)|^pδ^{2p-1}B(p,p)`.
Left side: for `2δ ≤ y ≤ 1`, AM–GM, `Ψ(ξ-y)+Ψ(ξ+y) ≥ 2(Ψ(ξ-y)Ψ(ξ+y))^{1/2}`. Here `y/2 ≤ |ξ±y-t|, |ξ±y-s| ≤ 3y/2`, `(ξ²-y²) ≥ ξ²-1 ≥ s²/4`. So the sum is `≥ c s²y^{2(p-1)}|ψ(ξ)|^p|g(y)|^{p/2}`, `g(y) = ∏_{r∈Z(ψ)}(1 - y²/(ξ-r)²)^{m_r}`.
Lower bound of `|g|`, `0 ≤ y ≤ 1`, with `d = max(d', 1)`, `d'` from `exists_zeroCount_le`: zeros with `|ξ-r| ≥ 2`, classes `j ≤ |ξ-r| < j+1`: product `≥ ∏_{j≥2}(1-1/j²)^{2d} = 2^{-2d}`. At most `D = 5d` zeros have `|ξ-r| < 2`. Let `E = ⋃_r{y : |y/|ξ-r| - 1| ≤ θ}`, `θ = 1/(20D)`. For `y ∉ E` each factor is `≥ 1-(1-θ)² ≥ θ` in absolute value. So `|g| ≥ c > 0` on `[0,1]∖E`.
`p > 1/2`: `|E ∩ [0,1]| ≤ Σ2θ|ξ-r| ≤ D·2θ·2 ≤ 1/5`, so `∫_{[1/2,1]∖E}y^{2(p-1)} ≥ c`. We get `c ≤ Cδ^{2p-1}`.
`p = 1/2`: `∫_{[2δ,1]∖E}dy/y ≥ log(1/(2δ)) - D log((1+θ)/(1-θ)) ≥ log(1/(2δ)) - 1`. We get `c(log(1/(2δ)) - 1) ≤ C`.
In both cases `δ ≥ δ₁ > 0`. Zeros in `[-3,3]` are finitely many; negative zeros by symmetry.

## Implementation notes
All five theorems of `Separated.lean` are proved; the results of `Zeros.lean` and `Variation.lean` are used through their statements.
Differences from the plan:
* `SeparatedAux.lean` imports `AnalysisToolkit.PaleyWiener.Zeros` (`dslope_mem_paleyWienerLp`). The quotients `φ/∏(z - t)` are built by iterating `dslope`, so they stay in `PW^p`.
* The classes of Lemma 4.1 and of the far zeros in 1.4(b) are one lemma (`pow_le_prod_of_classes`), applied to the Wallis factors and to `1 - 1/j²` (product `≥ 1/2`).
* The finiteness of the zeros of `ψ` in Lemma 4.1 (where `ψ 0 = 0` is possible) is `finite_realZeros_inter_Icc` for `z ↦ ψ(z + ξ)`.
* 1.4(a), bound of `W`: one constant `c = 12^{-(kp-2)}/57600` for both cases.
* 1.4(b): `D = 4d` (four unit intervals cover `[ξ-2, ξ+2]`), `θ = 1/(80d)`. The exceptional set is the union over the zeros with `|ξ-r| ≤ 2` (closed), the near factors are those with `|ξ-r| < 2`.
* 1.4(b), `p = 1/2`: no logarithm of `(1+θ)/(1-θ)`; on each interval `∫dy/y ≤ 4θ` (maximum of `1/y` times length).
* The zeros `|x| < 2` are not treated separately: two zeros at distance `< 1` are both in `[2, ∞)`, both in `(-∞, -2]`, or both in `[-3, 3]`.

Final names after the quality pass:
* New file `PointEvaluation/SeparatedAux.lean`: products over zeros, division by zeros
  (`exists_eq_prod_mul`, `IsExtremal.exists_quotient`, `analyticOrderNatAt_le_of_eq_mul`),
  `exists_beta_integral`, counting (`sum_le_of_unit_intervals`, `le_prod_zeros`),
  `uniformlyDiscrete_of_finite`, `setIntegral_add_reflect_le`.
* Renamed: `finite_realZeros_inter_Icc_of_apply_ne_zero`, `sum_analyticOrderNatAt_le_zeroCount`,
  `two_div_pi_le_prod_one_sub`, `le_sub_of_le_card`, `half_le_prod_one_sub`.
* Private steps of 1.4(a): `exists_forall_norm_quotient_le`, `setIntegral_psiFun_Icc_le`,
  `le_setIntegral_psiFun_compl`; of 1.4(b): `setIntegral_psiFun_Icc_le_of_two`,
  `le_setIntegral_psiFun_compl_of_two`, `card_le_of_sum_analyticOrderNatAt_le`.
