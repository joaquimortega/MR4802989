# Review rv1_D — M15, M16, and fidelity of the whole formalization
Referee D, 2026-12-23. The PDF pages 595–668 were read as page images, not through the text extraction. Numerics: mpmath/numpy (floating point). The Lean texts proposed below elaborate (`scratch/rvD_x.lean`, `sorry` proofs).

The review was made on the tag `scaffold-draft`. The commits `af6c2ee` and `bb91e36` (corrections of M01–M10) came during the review; the changes of the Lean statements of the paper in them were read, and the table is for `bb91e36`. M15 and M16 did not change.

## 1. Verdicts
| Module | Statements | Written proofs | Verdict |
|---|---|---|---|
| M15 `Duality` | all true as written, faithful | correct; the Harnack argument checked line by line; small gaps (D7, D8) | **accept with minor changes** |
| M16 `DeBranges` | all true as written; Theorem 8.5 incomplete (D2) | correct, except one step of (Q) with a missing a priori bound (D3) | **accept after D1–D3** |
| Whole formalization | no numbered theorem, lemma or corollary without a counterpart, except Examples 6.2, 6.3 and the listed Lemmas 6.4–6.6 | – | **README list incomplete** (D4) |

No blocker.

**Theorem 8.6: both claims of the blueprint are right.** Decided independently:
1. *False as printed, for `p = 2`.* The image of p. 661 has `Σ 1/(|φ_p(μ_n)|^p n²) < ∞`. With `φ_2 = sinc π·`, `μ_n = n+1/2`: `|φ_2(μ_n)|² n² = n²/(π²(n+1/2)²) → 1/π²`, so the terms tend to `π²`.
2. *False for EVERY `1 < p < ∞`* (new, stronger than the blueprint). The points `μ_n` are separated (Theorem 1.4(b)), so `Σ|φ_p(μ_n)|^p < ∞` by Plancherel–Pólya. If (8.12) held, Cauchy–Schwarz would give `Σ 1/n ≤ (Σ|φ_p(μ_n)|^p)^{1/2} (Σ 1/(|φ_p(μ_n)|^p n²))^{1/2} < ∞`.
3. *The slip*: p. 660 says that `‖e_n‖²` is comparable to `|φ_p(μ_n)|^p`. For `p = 2`, `‖e_n‖² = 1` and `|φ_2(μ_n)|² ~ 1/(π²n²)`. The factor `μ_n²` is missing.
4. *Corrected statement with `n⁴`*: the proof in M16 is correct. It also agrees with the sentence after the theorem ("(8.5) merely says that the terms tend to 0"), which is true with `n⁴` and not with `n²`.

## 2. Points that were asked for
* **`exists_zero_mem_Ioo`**: correct. Checked: Harnack constant on the half-plane, `(1+r)/(1-r) = (|z-z̄₁|+|z-z₁|)²/(4 Im z Im z₁)`; `⨍π|Im z| = 2·radius = ρ` on the circle of radius `ρ/2`; the proportion of `|sin ϑ| < θ₁` is `(2/π)arcsin θ₁ ≤ θ₁`; the circle meets `ℝ` only inside the zero-free interval. Explicit constants: Harnack on `D` from `|z₀-x₀| = ρ/4` to `|z-x₀| ≤ ρ/2` has the factor `3·(5/3) = 5`, so `C₂ = 5π`, and `θ₁ = 1/(20π)`, `ε = 1/4` is a possible choice.
* **Theorem 8.1**: the domination is correct. `||a+b|^p-|a|^p| ≤ C|b||a|^{p-1}` for `p ≤ 1`, `a ≠ 0` is what M04 proves; `|φ|^{p-1}|f|` is integrable by the first part; `φ ≠ 0` a.e.; `f ∈ PW^p` because `f` is Schwartz of type `≤ π`. The minimum is two-sided, so `N'(0) = 0`.
* **`dBMeasure` at the zeros**: for `p < 2` Lean's density at a zero is `0` (`0^(p-2) = 0`), not `∞`. The zeros are countable, so the measure is the one of the paper. For `p = 2`, `0^0 = 1`: also harmless.
* **`dBSpace` is the space `B_p`**: yes, for `1 < p`. By (E2) each class in the closure has a representative that is entire of type `≤ π`; it is unique, because `dm_p` and `dx` have the same null sets and entire functions that agree a.e. on `ℝ` agree. Both functions in the approximation clause are `MemLp 2`, so the Bochner integral there is a true norm.
* **Bochner integrals**: in every statement of M16 the integrands are integrable by the `MemLp` clauses or by `p > 1` (`|e_s|²|φ|^{p-2} = O(|x-s|^{p-2})` near `s`). No junk value is used. In (8.5) the value at a zero is `0/0 = 0`: harmless.
* **Phragmén–Lindelöf (Q)**: correct in the half-planes `|Im z| ≥ 1`; incomplete in the strip (D3).
* **Expansion, completeness, (E2), H1, H2, H3**: correct. Formula for `a_s`, bound `|e_s(z)| ≤ C(1+|z|)²e^{π|y|}/|s|` in both cases, `h = zφω`, and the use of Corollary 3.7 all checked.
* **Library names**: `tsum_enorm_deriv_rpow_le_lintegral`, `sub_mul_dslope_mem_paleyWienerLp`, `PhragmenLindelof.right_half_plane_of_bounded_on_real` exist. No `norm_le…strip` was found in the toolkit by `grep`; Mathlib has `PhragmenLindelof.horizontal_strip`.

## 3. Table of fidelity
"same" allows the shift `t_n ↦ t (n-1)` and equivalent forms.

| Paper | Lean | Comparison | Difference |
|---|---|---|---|
| (1.1), all real `x` | `norm_rpow_le_pointConst_mul`, `norm_rpow_ofReal_le_pointConst_mul`, `pointConst_le` | same | |
| (1.2), `C_2 = 1` | `integral_mul_sinc`, `pointConst_two` | same | |
| (1.3) | – | missing | listed |
| (1.4), (1.5), Figure 1, `C_p > p/2` for `1 ≤ p < 2` | – | missing | listed as numerical evidence |
| (1.6), existence, type exactly `π` | `exists_isExtremal`, `IsExtremal.pointConst_eq`, `isExtremal_of_normPow_le`, `IsExtremal.not_isExpTypeLE` | same | |
| (1.7) | with Theorem 3.6 | same | |
| Theorem 1.1 | `pointConst_le_of_mem_Icc` | same | |
| `C_p < p/2`, `p > 2` | `pointConst_lt_half` | same | |
| `C_p ≤ p/2-A(p-2)` | – | missing | listed |
| Theorem 1.2 | `exists_pointConst_sub_sqrt_bounds` | same | |
| Theorem 1.3(a) | `tendsto_two_div_mul_pointConst`, `smallPConst_pos` | same | `c₀` is defined by (7.18) |
| Theorem 1.3(b) | `smallPConst_mem_Icc` | **weaker** | `[1.13, 1.149]` for `[1.1393830, 1.1481785]`; declared |
| Theorem 1.4, zeros real | `im_eq_zero_of_apply_eq_zero` | same | |
| Theorem 1.4(a) | `exists_iUnion_uniformlyDiscrete` | same | the count `⌊4/p⌋+2` of its proof (p. 617) is not stated |
| Theorem 1.4(b), (c) | `uniformlyDiscrete`, `uniformlyDense` | same | |
| `limsup(t_{n+1}-t_n) ≤ 1.0805`, `p = 1` | – | missing | listed |
| Theorem 1.5(a), (b) | `two_div_pi_le`, `two_thirds_le_sub` | same | |
| `2/3` can be `0.6778` (p. 600, no proof) | – | missing | not listed |
| Lemma 2.1 | `pointConst_nat_mul_le` | same | |
| (2.1), Theorem 2.2, Lemma 2.3 | `two_mul_integral_normSq_mul_sinc`, `pointConst_four_le`, `im_ofReal_eq_zero` | same | |
| Theorem 2.4 | `norm_rpow_eq_integral_zerosBetween`, `integrable_norm_rpow_mul_sin_div` | same (slightly stronger) | one absolutely convergent integral for the two series |
| Lemma 3.1 | `integral_mul_rational_eq_zero` | same | `r₂(0) ≠ 0`: `r` is reduced at 0 |
| Lemma 3.2(a), (b) | `deriv_ne_zero`, `analyticOrderNatAt_le` | same | |
| Lemma 3.3(a), (b) | `integral_mul_div_sub_eq_zero`, `integral_mul_sq_div_eq_zero` | stronger | integrability included |
| Lemma 3.4 | `norm_mul_cos_le_norm` | same | |
| Lemma 3.5 | `existsUnique_isExtremal`, `unique`, `even`, `exists_zeros` | same | |
| (3.4), Theorem 3.6 | `dualFun`, `isExtremal_iff_forall_integral_mul_dualFun` | same | |
| Corollaries 3.7, 3.8 | `lintegral_sq_mul_eq_top`, `isExtremal_two_iff` | same | |
| (3.10), `Φ̂ ∈ L^p` for `p ≥ 2` | – | missing | not listed |
| Corollary 3.9 | `isExtremal_iff_forall_schwartz` | same | tested on `f` with `f̂ ∈ C_c^∞` of the open band |
| `Φ*φ_2 = φ_2` (p. 613) | – | missing | not listed |
| Theorem 3.10, `p > 1` | `pointConst_rpow_le_eLpNorm`, `pointConst_rpow_le_of_dual` | same | lower bound only in the second |
| Theorem 3.10, `p = 1` | `pointConst_rpow_le_of_dual` | **different** | norm of the functional on `PW^1`, not on `𝒮 ∩ L¹` (E16); needs a line in the README |
| (3.12) | – | missing | listed |
| (3.13), facts of Landau–Pollak–Slepian | `setIntegral_normSq_le_of_hilbertSchmidt` | **different** | an upper bound; quoted spectral facts not listed |
| Table 1, rows 1–3 | `concentration_two_thirds`, `_two_div_pi`, `_three_fifths` | **weaker** | upper bounds `.8973`, `.8813`, `.8595`; declared |
| Table 1, row 4 | – | missing | used only for the `limsup` remark |
| Lemma 4.1 | `symmetrization_lower_bound` | stronger | no factor `3/4`, any exponential type |
| Lemma 4.2 | `weightedProd_logDeriv_strictAntiOn` | same | "exactly one maximum" only for `Ψ_n` (`existsUnique_isMaxOn_psiFun`) |
| Lemma 4.3 | `exists_forall_isMaxOn_dist` | same | |
| Lemma 4.4 | `exists_psiFun_le_midpoint` | **different** | `p > 1` instead of `p ≥ 1` (E6); any constant `K` instead of `K = 1` |
| Theorem 5.1(a), (b) | `half_le_abs_of_apply_eq_zero`, `three_fifths_le_sub` | same | (a) for all zeros |
| Lemma 5.2 | `one_sub_le_mul_max` | same | `Λ` = any bound of `λ₀(πδ)` |
| Lemma 5.3 | `ratioFun_antitoneOn_left`, `_right` | same | since `bb91e36` for `0 ≤ x ≤ 1/2`; removable points excluded |
| Corollary 6.1 | `pointConst_le_integral_kernelK` | same | |
| **Examples 6.2, 6.3** | – | **missing** | **not listed** (D4) |
| Lemmas 6.4–6.6 | `integral_kernelK_le` | different | listed; the final inequality only |
| (7.1), product | `hasProd_gammaFun` | same | first equality listed as missing |
| `C_1 ≥ 0.53997…` (p. 642) | – | missing | not listed |
| Lemma 7.1(a) | `norm_gammaFun_le_of_lt` | slightly weaker | `x < α`; the paper has `x ≤ α` (D9) |
| Lemma 7.1(b), (c) | `norm_gammaFun_le_of_le`, `norm_gammaFun_le_cos` | same | |
| Lemma 7.2(a), (b) | `zeroCount_le_of_norm_le`, `zeroCount_le_of_even` | same | counting form |
| Lemma 7.3 | `pointConst_le_mul` | same | |
| Corollary 7.4 | `tendsto_two_div_mul_evenPointConst` | same | |
| Theorems 7.5, 7.6 | `smallPConst_le`, `inv_smallPConst_le` | same | for each `q`, `γ`, instead of the infimum |
| Theorem 8.1 | `exists_integrable_dualFun_mul`, `integral_mul_dualFun_of_schwartz` | same | "tempered" in concrete form |
| Lemma 8.2 | `exists_tsum_norm_deriv_rpow_le` | same | |
| Lemma 8.3, (8.4) | `exists_infDist_le`, `exists_infDist_le_of_one_le` | same | |
| (8.5) | `tendsto_infDist_div` | same | both ends |
| Lemma 8.4 | `lintegral_normSq_mul_eq_top` | same | |
| `B_1 = ℂφ_1` (p. 659) | – | missing | not listed |
| Theorem 8.5 | `deBranges_complete`, `dBBasis_orthogonal`, `dBBasis_dense`, `dBSpace_H1`–`H3` | **weaker** | "Hilbert space" is not fully stated (D2); H2 stronger (all `w`) |
| (8.10) and its explicit bound | only inside M16 | **missing** | not listed (D5) |
| Theorem 8.6 | `summable_midpoint`, `not_summable_midpoint_two` | **different** | `n⁴` for the false `n²`; not said in the README (D4) |
| (9.2) (p. 662–663, proved there) | – | missing | not listed: "the conjectures of Section 9" does not cover it |

**The list "Not formalized" is honest in what it says, but not complete**: see D4.

## 4. Findings
**D1 (major, `not_summable_midpoint_two`).** True, but it refutes only `p = 2`, and a reader can think that (8.12) holds for the other `p`. It is false for all of them (Section 1). Add this theorem; the case `p = 2` is a corollary. It does not need `isExtremal_two_iff`.
```lean
/-- The series (8.12) of the paper, with `n²`, diverges for every `p`. -/
theorem IsExtremal.not_summable_midpoint (hp : 1 ≤ p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t) :
    ¬ Summable fun n : ℕ ↦
      (‖φ ((t n + t (n + 1)) / 2 : ℝ)‖ ^ p * ((n : ℝ) + 1) ^ 2)⁻¹
```
Proof: the midpoints are `σ`-separated; `IsExpTypeLE.tsum_enorm_rpow_le_lintegral`; Cauchy–Schwarz (or `2/(n+1) ≤ a_n + 1/(a_n (n+1)²)` with `a_n = |φ(μ_n)|^p`, which needs no square roots); `Real.not_summable_one_div_natCast`, shifted by one. All `φ(μ_n) ≠ 0`.

**D2 (major, `deBranges_complete`, Theorem 8.5).** The theorem says that `B_p` is a Hilbert space of entire functions. Lean has completeness only for Cauchy sequences of `PW^p ∩ L²(m_p)`, and `dBSpace` is a bare `Set`, with no statement that it is a linear space. The content follows easily, but it is not stated. Add (or make `dBSpace` a `Submodule ℂ (ℂ → ℂ)`):
```lean
theorem dBSpace_add_smul_mem {F G : ℂ → ℂ} (hF : F ∈ dBSpace p φ) (hG : G ∈ dBSpace p φ) (c : ℂ) :
    F + c • G ∈ dBSpace p φ

theorem dBSpace_complete (hp : 1 < p) (hφ : IsExtremal p φ) {F : ℕ → ℂ → ℂ}
    (hF : ∀ k, F k ∈ dBSpace p φ)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ x : ℝ, ‖F k x - F l x‖ ^ 2 ∂dBMeasure p φ < ε) :
    ∃ G ∈ dBSpace p φ,
      Tendsto (fun k ↦ ∫ x : ℝ, ‖G x - F k x‖ ^ 2 ∂dBMeasure p φ) atTop (𝓝 0)
```
Proof of the second: choose `f_k ∈ PW^p ∩ L²(m_p)` with `‖F_k-f_k‖² < 1/(k+1)` and apply `deBranges_complete`.

**D3 (major, proof step (Q) of M16, strip `|Im z| ≤ 1`).** "The maximum principle (or `norm_le…strip`)" does not apply: the strip is unbounded, and nothing is known there about the growth of `ω = h/(zφ)`, since `φ` has zeros in it. Replace by: "Assume the bound of `h` for all `z` (true for `f` and `H`). Every interval of length `σ` has a point `x` with `dist(x,Z) ≥ σ/4`. For such `x`, `|x| ≥ 1`, and `|y| ≤ 1`: `|φ(x+iy)| ≥ |φ(x)| ≥ c(1+|x|)^{-4/p}` by (8.4), so `|ω(x+iy)| ≤ C(1+|x|)^{N'}`. Take such points `x_k` with `x_{k+1}-x_k ≤ 2σ+1` and use the maximum principle on the rectangles `[x_k,x_{k+1}] × [-1,1]`." In Lemma 8.4 there is no problem: `ω` has type 0 by hypothesis, so `PhragmenLindelof.horizontal_strip` applies.
In the half-planes the text should say that `right_half_plane_of_bounded_on_real` is applied to `ω(z)e^{iεz}/(z+i)^{N'}` (upper half-plane) for each `ε > 0`, and then `ε → 0`: with `|ω(iy)| ≤ e^{o(|y|)}` alone the hypothesis `hre` is not satisfied.

**D4 (major, README).** Add to "Not formalized": Examples 6.2 and 6.3; (3.10), `Φ̂ ∈ L^p` for `p ≥ 2`, and `Φ*φ_2 = φ_2`; the spectral facts of Section 3.3 and the last row of Table 1; `C_1 ≥ 0.53997…` (p. 642); the remark `0.6778` (p. 600); `B_1 = ℂφ_1` (p. 659); **(9.2), which the paper proves**. Add a section "Statements that differ from the paper": Theorem 8.6 (false as printed, `n⁴`), Theorem 1.3(b), Lemma 4.4 (`p > 1`, constant `K`), Theorem 3.10 for `p = 1`, Lemma 4.1 (better constant), Lemma 7.1(a) (end point, if D9 is not applied).

**D5 (minor, (8.10)).** A numbered display with an explicit bound, used three times in M16. State it:
```lean
/-- (8.10), with the explicit bound. -/
theorem IsExtremal.tsum_inv_norm_dBBasis_le (hp : 1 < p) (hφ : IsExtremal p φ) (ht : IsZeroSeq φ t) :
    Summable (fun n : ℕ ↦ ((∫ x : ℝ, ‖dBBasis φ (t n) x‖ ^ 2 ∂dBMeasure p φ) * t n ^ 2)⁻¹) ∧
      ∑' n : ℕ, ((∫ x : ℝ, ‖dBBasis φ (t n) x‖ ^ 2 ∂dBMeasure p φ) * t n ^ 2)⁻¹ ≤
        (∫ x in (0 : ℝ)..t 0, x ^ 2 * ‖φ x‖ ^ p)⁻¹
```

**D6 (minor, interface M15 → M16).** (Q) uses Step 1 of `exists_zero_mem_Ioo`, but no declaration gives it. Add to `Duality.lean`:
```lean
theorem IsExtremal.le_log_norm_of_mul_norm_le (hp : 0 < p) (hφ : IsExtremal p φ) {θ ε : ℝ}
    (hθ : 0 < θ) (hε : 0 < ε) : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → θ * ‖z‖ ≤ |z.im| →
      (Real.pi - ε) * |z.im| ≤ Real.log ‖φ z‖
```

**D7 (minor, Lemma 8.3, `1/2 ≤ p < 1`).** The proof cites Lemma 4.2 through M08. In `scaffold-draft` `φ = c·weightedProd` was derived only for even `φ` (`p ≥ 1`); `exists_psiFun_eq_weightedProd` (`af6c2ee`/`bb91e36`) now has `p ≥ 1/2`, but for `Ψ_n`, not for `ψ_n` and `ψ̃_n`. Simpler and valid for all `p`: apply `hasProd_symmetrization` to `ψ̃_n` (`dslope` three times): for real `y` with `|y| < dist(x, Z(ψ̃_n))` every factor is in `(0,1]`, so `|ψ̃_n(x-y)ψ̃_n(x+y)| ≤ |ψ̃_n(x)|²`. So `log|ψ̃_n|` is concave on `(t_{n-1},t_{n+3})` and its minimum on `[ξ_n,ξ_{n+1}]` is at an end point. Uniqueness of `ξ_n` is not needed. (`|ψ̃_n|^{-1}` in the text should be `|ψ̃_n|`, with *decreasing* logarithmic derivative.)

**D8 (minor, `exists_zero_mem_Ioo`, Step 1).** If `c > 0`, use `not_isExpTypeLE` with `τ = max(π-c, 0)`: for `c > π` the bound `e^{(π-c)|y|}` is not of the form `IsExpTypeLE (π-c)` on the real axis.

**D9 (minor, `norm_gammaFun_le_of_lt`).** It holds for `x ≤ α` too: at `x = α` both sides are `0` in Lean (`Γ(0) = 0`; `0^(1/2) = 0`). Replace `(hx : x < α)` by `(hx : x ≤ α)` to have the statement of the paper.

**D10 (minor, `dBSpace_H3`).** `hφ` is not used (`|F*| = |F|` on `ℝ` is enough). Remove it.

**D11 (minor, Theorem 8.6, proof).** Say at the start that `n ≥ 1` (one term does not matter): for `n = 0` the zero of `x²` at `0` can be at the end of the interval `|x-t_0| ≤ σ/2`, and (B) fails. Also `t_{n+1} ≤ L(n+2)`, so `μ_n, t_n ≤ 2L(n+1)`, not `L(n+1)`; only the constant changes.

**D12 (minor, dependencies).** M15 uses M01 and M02; M16 uses M04 (Lemma 3.3). Add them to the headers.

## 5. Candidate errata against the page images
| | Page | Verdict |
|---|---|---|
| E1 | 608–609 | **real**: the gain is `cε²log(1/ε)`, with remainder `O(ε²)`; the conclusion holds |
| E2 | 631 | **real**: `f'' > 0` from `y ≈ 0.810`; `f''(1.4) = 1.174`. The lemma is true |
| E3 | 651–652 | **real gap**: real zeros and `‖f‖_∞ = |f(0)|` are not known for the even function; the repair is right |
| E4 | 604 | **real**: (2.2) misses a factor `e^{iaz}`; the theorem is true |
| E5 | 658 | **real**, both parts (max for min; `σ/2` can give a null set) |
| E6 | 622 | **real**: stated for `1 ≤ p`, the proof uses Lemma 4.3 (`p > 1`); for `p = 1` the point `ξ_n` is not defined |
| E7 | 627 | not an error; rightly withdrawn |
| E8 | 629–631 | **real** (misprint): `‖ψ‖_∞` for `‖ψ‖_∞^p` |
| E9 | 660 | not an error; the parentheses are printed |
| E10 | 607 | **real**: factor `p` missing, and `εr` is only bounded by `Cδ^{-m}` off `E_j`; the lemma is true |
| E11 | 650 | **real gap** (easy): monotonicity of `C_p` used without proof |
| E12 | 617 | **real but only in the proof**: the factor `1-y²/η²` must have the multiplicity of the zero `ξ-η`. The printed statement is true |
| E13 | 622 | **real** (misprint): "right-hand side of (4.12)" is the left one; for `n = 1` the interval can contain 0 |
| E14 | 619 | **first half real**: `∫_{I_j}` must be `∫_{ℝ∖I_j}`. **Second half not an error**: a lower bound of `|g_j|^p` and one of `|g_j|^{p/2}` are the same thing |
| E15 | 660 | **real gap**: Lemma 4.4 is used for every `n` |
| E16 | 613 | **real, an imprecision**: `Φ*φ_2` cannot be paired with every `f ∈ 𝒮` if `Φ` is only bounded |
| E17 | 641 | **real** (misprint), twice in (iii): `ξ_k = …` must be `ξ_{k+1} = …` |
| E18 | 653 | **real**: `γ = 0.935` gives `1.1393745`; `γ = 0.9325045` gives `1.13938303`. The printed interval is right |
| E19, E22 | – | there is no text for them in `MATH_NOTES.md` (only "withdrawn" in `STATE.md`). From `work/large_p.py`, E22 seems to be about `α = 1/2+log p/(p log 4)` on p. 648: that choice is right |
| E20 | 618, 655 | **not an error**: `t_n/n → 1` is true (Levinson, Cartwright class); only a reference is missing |
| E21 | 660–661 | **real and serious**; false for every `p > 1`, not only `p = 2` |

**New misprints, not in the notes** (Section 3.3, p. 615, no consequence for the paper), checked numerically at `c = 2` and `c = 2π/3`:
* N1: the commuting operator must have `-c²x²`, not `-cx²`. With `c²` the eigenfunction `ψ_0` satisfies the equation to `10^{-9}`; with `c` it does not.
* N2: `λ_0(c) = (2c/π)R_{0,0}²(c,1)`, not `(2π/c)R_{0,0}²(c,1)`. For `c = 2`: `R_{0,0} = 0.83162`; the right formula gives `0.880560` (Table 1), the printed one `2.17`.

Other numbers recomputed and correct: Table 1 (4 rows); `A`, `B` of p. 634 (`.14404`, `.13378`, `.138799`, `.138810`); `B(4/5) = .169841`; `1.1481785`; `0.76547…`; `0.5399751567…`; the final identity in Lemma 6.4 (at `p = 2.5, 3, 4`, up to the truncation of the integrals).
