# M16 — Section 8.2  (`DeBranges.lean`)
Depends on: M02, M04 (Lemma 3.3), M05, M07, M08, M15. `p > 1` except in Lemma 8.4; `m = |φ|^{p-2}dx`, `‖·‖` the norm of `L²(m)`; `Z = Z(φ)`; `e_0 = φ`, `e_s = zφ/(z-s)`. `∫F e_s dm = ∫F·x|φ|^{p-2}φ/(x-s)dx`.
**(P) Lower bound off the axis.** `|φ(x+iy)|² = φ(x)²∏_s(1+y²/(x-s)²)^{…} ≥ φ(x)²(1+y²/dist(x,Z)²)`, so with (8.4) `|φ(x±i)| ≥ |φ(x)|/dist(x,Z) ≥ C(1+|x|)^{-4/p}`, and `|φ(x+iy)| ≥ |φ(x+i)|` for `|y| ≥ 1`. (`φ(x)²∏(1+y²/(x-s)²) = ∏((x-s)²+y²)/s²`: `Zeros.lean`, finite products and limits; at zeros `x`, by continuity.)
**(Q) Quotients.** Let `h` be entire, `|h(z)| ≤ C(1+|z|)^N e^{π|Im z|}` for all `z`, and `h = zφω` (or `h = φω`) with `ω` entire. Then `ω` is a polynomial. Proof: by (P) `|ω| ≤ C(1+|z|)^{N'}e^{π|y|}` for `|y| ≥ 1`, polynomially bounded on `y = ±1`; on the imaginary axis `|φ(iy)| = e^{π|y|-o(|y|)}` (`le_log_norm_of_mul_norm_le`), so `|ω(iy)| ≤ e^{o(|y|)}`. Phragmén–Lindelöf in the half-plane `y ≥ 1` for `ω(z)e^{iεz}/(z+i)^{N'}`, each `ε > 0` (Mathlib `PhragmenLindelof.right_half_plane_of_bounded_on_real` after rotation; the factor `e^{iεz}` gives boundedness on the imaginary axis), then `ε → 0`; the same for `y ≤ -1`: polynomial bound for `|y| ≥ 1`. *Strip `|y| ≤ 1`*: every interval of length `σ` has a point `x` with `dist(x,Z) ≥ σ/4`; for these, `|x| ≥ 1`, `|y| ≤ 1`: `|φ(x+iy)| ≥ |φ(x)| ≥ c(1+|x|)^{-4/p}` by (8.4), so `|ω(x+iy)| ≤ C(1+|x|)^{N'}`. Choose such `x_k`, `x_{k+1}-x_k ≤ 2σ+1`, and use the maximum principle on `[x_k,x_{k+1}] × [-1,1]`. Liouville. (In Lemma 8.4, `ω` has type 0 by hypothesis: `PhragmenLindelof.horizontal_strip`.)
**Lemma 8.4** (E5: in the proof of the paper `x_n` should be a point of *minimum*, and `σ/2` should be `σ/4`, since the set `dist(x,Z) ≥ σ/2` can be of measure 0; *new proof*, without the theorem of Duffin and Schaeffer). Let `∫|ω|²|φ|^p < ∞`, `2k ≥ p`. `|φ| ≤ 1`, so `ωφ^k ∈ L²`, type `≤ kπ`, so `|ωφ^k| ≤ Ce^{kπ|y|}`; `ω` has type 0; by (P) `|ω(x±i)| ≤ C(1+|x|)^{4k/p}`; Phragmén–Lindelöf as in (Q): `ω` is a polynomial. Not constant: `|ω(x)|² ≥ cx²` for `|x| ≥ R`, and Corollary 3.7 gives `∫ = ∞`. Contradiction.
**`B_1`** (`mem_dBSpace_one_iff`). `F ∈ B_1`: `|φ| ≤ 1`, so `F ∈ PW²` and `|F| ≤ Ce^{π|y|}`; `∫|F|²/|φ| < ∞` and simple zeros: `F = 0` on `Z`, `F = φω`; (Q): `ω` polynomial; `∫|ω|²|φ| < ∞`: Lemma 8.4 gives `ω` constant. Conversely `∫|φ|²|φ|^{-1} = ∫|φ|`.
**Basis.** `e_s ∈ PW^p` (`e_s = φ+sφ/(z-s)`) and `∫|e_s|²dm = ∫x²|φ|^p/(x-s)² < ∞`: near `s` it is `O(|x-s|^{p-2})`, `p > 1`. Positive. Orthogonal: Lemma 3.3. `e_s ∈ B_p` clear.
**(8.10)** (`tsum_inv_norm_dBBasis_le`): `Σ_{s>0}1/(‖e_s‖²s²) ≤ (∫_0^{t_1}x²|φ|^p)^{-1}`: the paper; `‖e_{-s}‖ = ‖e_s‖` (`φ` even).
**Expansion.** For `f ∈ PW^p ∩ L²(m)`: `a_s = ⟨f,e_s⟩/‖e_s‖² = f(s)/e_s(s)`. *Proof for `s ≠ 0`*: `e_s(s) = sφ'(s) ≠ 0`. `g(z) = f(z)-(f(s)/e_s(s))e_s(z)` vanishes at `s`, `G = z g/(z-s) ∈ PW^p` (`dslope`), `G(0) = 0`, so by Theorem 3.6 `0 = ∫G|φ|^{p-2}φ = ⟨g,e_s⟩`. For `s = 0`: Theorem 3.6. Bessel: `Σ|a_s|²‖e_s‖² ≤ ‖f‖²`.
`Σ_s|a_s|/|s| ≤ ‖f‖(Σ1/(‖e_s‖²s²))^{1/2}`. `|z/(z-s)| ≤ |z|(1+|z|)/|s|·…`: for `|Im z| ≥ 1`, `|s|/|z-s| ≤ 1+|z|`. For all `z`: `|e_s(z)| ≤ C(1+|z|)²e^{π|Im z|}/|s|` (if `|z-s| ≥ 1`, `|s|/|z-s| ≤ 1+|z|`; if `|z-s| < 1`, `|φ(z)/(z-s)| ≤ sup|φ'| ≤ Ce^{π|y|}` and `|s| ≤ 1+|z|`). So `H = Σa_se_s` converges locally uniformly to an entire function, `|H(z)| ≤ C‖f‖(1+|z|)²e^{π|y|}` (E1), also in `L²(m)` (orthogonal series), with the same limit a.e. `h = f-H` vanishes at all zeros of `zφ` (`e_r(s) = 0` for `r ≠ s`, `e_r(0) = 0` for `r ≠ 0`), simple; `h = zφω`, by (Q) `ω` is a polynomial, and `∫|ω|²x²|φ|^p = ‖h‖² < ∞`. If `ω ≠ 0`, `|ω| ≥ c` for large `|x|`: contradiction with Corollary 3.7. So `f = H`. In particular
(E2) `|f(w)| ≤ C(1+|w|)²e^{π|Im w|}‖f‖` for `f ∈ PW^p ∩ L²(m)`.
**`deBranges_complete`**: by (E2) a Cauchy sequence converges locally uniformly to an entire `F` with the bound (E2), type `≤ π`; the `L²(m)`-limit (completeness of `L²`) equals `F` a.e. (subsequence); so `‖F-f_k‖ → 0` and `F ∈ B_p`. (E2) holds in `B_p` by approximation: **H2**. **`dBSpace_complete`**: choose `f_k ∈ PW^p ∩ L²(m)` with `‖F_k-f_k‖² < 1/(k+1)` and apply the previous result. **`dBSpace_add_smul_mem`**: triangle inequality.
**`dBBasis_dense`**: the expansion for `f ∈ PW^p ∩ L²(m)`, and approximation. **H3**: `PW^p` is invariant and `|F*| = |F|` on `ℝ`.
**H1** (*argument missing in the paper: "trivially satisfied"*). `F ∈ B_p`, `F(w) = 0`, `w ∉ ℝ`, `f_k → F`; `f_k(w) → 0` by (E2); `φ(w) ≠ 0`; `g_k = f_k-(f_k(w)/φ(w))φ → F`, `g_k(w) = 0`. `g̃_k = (z-w̄)g_k/(z-w) ∈ PW^p` (`sub_mul_dslope_mem_paleyWienerLp`), and `|g̃_k-F̃| = |g_k-F|`, `|F̃| = |F|` on `ℝ`.
**Theorem 8.6** (**E21: the statement of the paper is false**; `n²` must be `n⁴`). **False for every `p ≥ 1`** (`not_summable_midpoint`): the `μ_n` are separated (Theorem 1.4(b)), so with `a_n = |φ(μ_n)|^p > 0`, `Σa_n < ∞` (Plancherel–Pólya, `IsExpTypeLE.tsum_enorm_rpow_le_lintegral`); `2/(n+1) ≤ a_n+1/(a_n(n+1)²)`, so (8.12) would make `Σ1/n` converge. (For `p = 2` the terms tend to `π²`.) The slip: `‖e_n‖²` is comparable to `μ_n²|φ(μ_n)|^p`, not to `|φ(μ_n)|^p`. *Proof of the corrected statement*: `a = t_n`, `b = t_{n+1}`; gaps are between `σ` and `L`.
Take `n ≥ 1` (one term does not matter; for `n = 0` the point 0 can be in `|x-a| ≤ σ/2`). (i) `‖e_a‖² = ∫Ψ_n|x-b|/|x-a|dx`. Where `|x-a| ≥ σ/4` the quotient is `≤ 1+4L/σ`. For `|x-a| ≤ σ/4`: `Θ = Ψ_n|x-a|^{1-p}`; by (B) of M08 `|(log Θ)''| ≤ C` on `|x-a| ≤ σ/2`, so `sup_{|x-a|≤σ/4}Θ ≤ C∫_{|x-a|≤σ/2}Ψ_n` (near the maximum point, go in the direction of nonnegative derivative: `Θ ≥ M e^{-Cu²/2}`, for a length `σ/8` away from `a`). So `∫_{|x-a|≤σ/4}Θ|x-a|^{p-2}|x-b| ≤ C∫Ψ_n`, `p > 1`.
(ii) `∫_ℝΨ_n = 2∫_{I_n}Ψ_n` (Lemma 3.3(b)) `≤ 2LCL²Ψ_n(μ_n)` (Lemma 4.4 with `K = L/σ`, `n ≥ 1`), and `Ψ_n(μ_n) ≤ (4/σ²)μ_n²|φ(μ_n)|^p`.
So `1/|φ(μ_n)|^p ≤ Cμ_n²/‖e_a‖²`, `μ_n, t_n ≤ 2L(n+1)`, and `Σ1/(|φ(μ_n)|^p(n+1)⁴) ≤ C'Σ1/(‖e_{t_n}‖²t_n²) < ∞`.

## Implementation notes
All the statements of the module are proved as frozen. The proofs use results of M01–M05, M07, M08 and M15 through their statements.
* **Files.** `Quotient.lean` ((P), (Q)); `DeBrangesBasis.lean` (the definitions `dBMeasure`, `dBSpace`, `dBBasis`, moved there with
  unchanged statements; the measure; the functions `e_s`; (8.10)); `DeBrangesExpansion.lean` (expansion, (E2), limits);
  `DeBrangesMidpoint.lean` (Theorem 8.6); `DeBranges.lean` (the theorems).
* **(P)** comes from the product `∏(1-z²/t_n²)` (`IsExtremal.exists_zeros`), not from `Zeros.lean`, and is stated as
  `c ≤ |φ(x+iy)|(1+|x|)^4` for `|y| ≥ 1` (natural exponent, since `4/p ≤ 4`; `exists_le_norm_mul`, from
  `exists_infDist_le_mul_pow`).
* **(Q), steps.** Phragmén–Lindelöf is applied to `plAux` (`exists_norm_le_of_halfPlane`); then `exists_norm_le_off_strip`,
  `exists_norm_le_strip`, and Liouville in the form of Mathlib's `exists_eq_polynomial_eval_of_isBigO_pow`. The quotient by a function
  with simple zeros (`exists_eq_mul_of_simple_zeros`) uses `TauCeti.differentiableAt_ite_deriv_div`.
* **(Q) and Lemma 8.4** are one theorem, `IsExtremal.exists_polynomial_of_norm_mul_le`: `ω` entire with
  `|ω||φ|^k ≤ C(1+|z|)^N e^{kπ|y|}` is a polynomial. In Lemma 8.4 the type 0 of `ω` is used only to give `ωφ^k` type `≤ kπ`;
  `PhragmenLindelof.horizontal_strip` is not needed. The strip uses points at distance `≥ σ/4` from `Z`, with no condition `|x| ≥ 1`.
* **(8.10)** is Bessel's inequality for `xφ·1_{(0,t_1)}`.
* **Expansion.** The bounds are uniform: `∑|a_s|/|s| ≤ K‖f‖` with `K` independent of `f` (`exists_coeff_bound`), so (E2) is
  obtained with the expansion. The vanishing of `f - H` is `eq_zero_of_apply_dBIndex`; the coefficient bound of (8.10) is
  `sq_div_le_sq_norm_inner`.
* **Theorem 8.6 (i).** Neither (B) of M08 nor the maximum of `Θ` is used. With `ψ = φ/(x-a)`, Lemma 4.1
  (`symmetrization_lower_bound`, at most one zero of `ψ` in an interval of length `3σ/4`) and
  `u^p + v^p ≥ 2(uv)^{p/2}` give, for `|x₀-a| ≤ σ/8`, `|ψ(x₀)|^p ≤ C∫_{σ/4}^{3σ/8}(|ψ(x₀-y)|^p+|ψ(x₀+y)|^p)dy ≤ C'a^{-2}∫Ψ_n`
  (`rpow_dslope_le`, pointwise step `rpow_dslope_le_psiFun`). The near region is `|x-a| ≤ σ/8`
  (`weight_dBBasis_le_of_near`, `weight_dBBasis_le_of_far`).
* **`B_1`.** That `F` vanishes on `Z(φ)` is `apply_eq_zero_of_integrable_dBWeight`.
* **`L²` lemmas** (namespace `MeasureTheory.MemLp`, in `DeBrangesBasis.lean`): `norm_toLp_sq`, `inner_toLp_toLp`, `norm_toLp_sub_sq`,
  `integral_normSq_add_le`.
