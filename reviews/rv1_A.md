# Referee report rv1_A — modules M01–M05 (`Defs`, `Basic`, `Zeros`, `PowerFormula`, `Variation`, `Convex`)

Read: the TeX of Sections 1–3, and pages 607–609 on the page images (Lemmas 3.1–3.4); all Lean statements and proofs of the
five documents; signatures of the library lemmas. The mathematics below was checked by hand; floating-point tests are marked as such.

## Verdicts

| Module | Statements | Written proof |
|---|---|---|
| M01 `Defs`, `Basic` | all true and faithful | correct and complete |
| M02 `Zeros` | all true and faithful | correct and complete (remarks 7, 8) |
| M03 `PowerFormula` | both true; Theorem 2.4 faithful | correct; every step checked (remarks 5, 6) |
| M04 `Variation` | all true and faithful | correct; **two lemmas used by M13 have no Lean statement** (finding 1) |
| M05 `Convex` | all true and faithful | correct; one tool is said to be in the libraries and I did not find it (finding 2) |

No blocker. No Lean statement of M01–M05 has to be changed to become true.

## Findings

**1. (major, interface) M04: `norm_deriv_le`, `hasSum_riesz` have no Lean statement.** M13 depends on them by name ("Depends on: M04
(`norm_deriv_le`, `hasSum_riesz`, Lemma 3.4)"), and `Variation.lean` does not contain them. If the statements are frozen now, the implementer
of M13 has nothing to import. M13 applies `norm_deriv_le` also to `f'`. Fix: add to `Variation.lean`, before
`sq_deriv_add_sq_le` (both elaborate; the series was tested numerically on `sinc π(x-.2) + .3e^{iπx}`, agreement 6·10⁻⁷):
```lean
/-- Bernstein's inequality (7.7), with the sharp constant. -/
theorem norm_deriv_le (hf : Differentiable ℂ f) (ht : AnalysisToolkit.IsExpTypeLE Real.pi f)
    {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) : ‖deriv f x‖ ≤ Real.pi * M := by
  sorry

/-- The formula (7.6) of M. Riesz. -/
theorem hasSum_riesz (hf : Differentiable ℂ f) (ht : AnalysisToolkit.IsExpTypeLE Real.pi f)
    {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) :
    HasSum (fun n : ℤ ↦ ((4 / Real.pi * (-1) ^ n / (2 * n + 1) ^ 2 : ℝ) : ℂ) *
      f ((x + n + 1 / 2 : ℝ) : ℂ)) (deriv f x) := by
  sorry
```
(This is `θ = π/2` with `n` replaced by `n + 1`: the document's points are `x + n - 1/2`, the ones of M13 are `x + n + 1/2`.)
In the same way M15 cites "`||a+b|^p-|a|^p| ≤ C_p|b||a|^{p-1}`, `p ≤ 1` (M04)". Add the elementary lemma, public:
```lean
theorem abs_one_add_rpow_sub_one_le {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ (∀ u : ℝ, |(|1 + u| ^ p - 1)| ≤ C * (|u| + |u| ^ p)) ∧
      (p ≤ 1 → ∀ u : ℝ, |(|1 + u| ^ p - 1)| ≤ C * |u|) := by
  sorry
```

**2. (minor) M05, Corollary 3.7 and approximation lemma (A): continuity of dilations in `L^p`.** The text says "density of `C_c`; or Tau
Ceti/Mathlib". By grep I found only continuity of translations by a group with an invariant measure
(`MemLp.tendsto_eLpNorm_comp_mul_left_sub`); Lebesgue measure is not invariant under dilations. Say that it must be proved, and give the lemma (used twice):
```lean
theorem tendsto_eLpNorm_comp_mul_sub {p : ℝ} (hp : 1 ≤ p) {w : ℝ → ℂ}
    (hw : MemLp w (ENNReal.ofReal p)) :
    Tendsto (fun a : ℝ ↦ eLpNorm (fun x ↦ w (a * x) - w x) (ENNReal.ofReal p)) (𝓝 1) (𝓝 0) := by
  sorry
```
Proof: `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` gives `c` continuous with compact support, `‖w - c‖_p ≤ η`; for `a ∈ [1/2, 2]`,
`‖w(a·) - c(a·)‖_p = a^{-1/p}‖w - c‖_p ≤ 2η`; `c(a·) → c` uniformly, with supports in a fixed compact set.

**3. (minor) M05, (A) deserves a statement.** Corollary 3.9 (⇐) and `pointConst_rpow_le_eLpNorm` both use it. It elaborates as
```lean
theorem exists_schwartz_approx {p : ℝ} (hp : 1 ≤ p) (hf : f ∈ PW p) :
    ∃ (F : ℕ → ℂ → ℂ) (s : ℕ → 𝓢(ℝ, ℂ)), (∀ n, F n ∈ PW p) ∧ (∀ n (x : ℝ), F n x = s n x) ∧
      (∀ n, tsupport (𝓕 (s n : ℝ → ℂ)) ⊆ Ioo (-(1 / 2)) (1 / 2)) ∧ (∀ n, F n 0 = f 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun x : ℝ ↦ F n x - f x) (ENNReal.ofReal p)) atTop (𝓝 0) := by
  sorry
```
Make the constant explicit: "`supp κ̂` in a small ball" and "`cε`". In Mathlib's normalization take `supp κ̂ ⊆ [-1/2, 1/2]`, so `κ` has type `≤ π`,
`κ(ε·/2)` type `≤ επ/2`, and `f_n` type `≤ (1-ε/2)π < π`. `κ ≥ 0` is not needed: take `κ` the inverse Fourier transform of a bump
function `≥ 0` with integral 1, then `|κ| ≤ 1 = κ(0)`. For the support of `f̂_n` use `fourier_eq_zero_of_mem_paleyWienerLp_one` (`f_n ∈ L¹`).

**4. (minor) M05, `exists_zeros`: infinitely many zeros, and the enumeration.** `hasProd_one_sub_sq_div_sq` needs an infinite sequence, so it cannot give the
finite case; "by `hasProd…`/(H)" should be replaced by: if the positive zeros are `s_1, …, s_k`, put `P(z) = ∏(1 - z²/s_j²)`;
`exists_eq_mul_exp_mul` gives `φ = e^{az}P`; both are even, so `e^{2az} = 1` near 0 and `a = 0`; a nonzero polynomial is not in `L^p(ℝ)`.
Enumeration: the text leaves the lemma open (`exists_strictMono_…`). Either `orderIsoNatOfLinearSuccPredArch` (exists; the instances on the subtype
must be supplied), or the recursion `t (n+1) = sInf {zeros > t n}` of the text, with `finite_realZeros_inter_Icc` for attainment and `t n → ∞`.

**5. (minor) M03, Step 2: names and imports.** `StarConvex.isSimplyConnected` exists (root namespace, file `TauCeti.Analysis.Convex.SimplyConnected`). The
logarithm is `TauCeti.exists_differentiableOn_eqOn_exp_comp` (`TauCeti.Analysis.Complex.BranchLogRoot`); `Hadamard/OrderOne.lean` uses a different lemma, on divisors.
`OrderOne` imports the first file non-publicly: `PowerFormula.lean` must import both itself. Both are compiled.

**6. (minor) M03, Step 3: the factorization `g = ∏(1 - z/s_i)^{m_i} g₁`.** No source is given. Use `AnalyticOnNhd.exists_eq_prod_pow_smul`
(`TauCeti.Analysis.Analytic.ExtractZeros`, compiled), with `k = analyticOrderNatAt g` on the finite set of the zeros in `(0, x)`; then
`g₁(s_i) ≠ 0` by additivity of the order, and divide by `∏(-s_i)^{m_i}`. Add in Step 4: `δ < 1` and `δ` smaller than the distance from 0 to the zeros, so the closed disc
of radius `δ` is in `Ω ∩ {Im z > -1}`. Also: `zerosBetween` uses `uIoc 0 x = (x, 0]` for `x < 0`, not `[x, 0)` as in the document. The two differ only
when `g(x) = 0`, where the integrand is 0 (`q > 0`): the statement is not affected; correct the text.

**7. (minor) M02, docstring of `hasProd_one_sub_sq_div_sq`.** It announces the formula `f'/f = Σ 2x/(x² - t_n²)`, which is not in the statement. Delete
"The logarithmic derivative … `∑ 2x/(x² - t_n²)`; and", or add the statement if a later module wants it.

**8. (minor) M02, (H).** The passage from the library form to an unconditional product needs `TauCeti.hasProd_divisorProductOne`, whose summability hypothesis is
`TauCeti.OrderLE.summable_divisor_toNat_mul_norm_inv_sq` (`GrowthOrder/Zero/Summability`). Cite both: items 3, 6 and 7 use the `HasProd` form.

**9. (minor) M04, Step 1.** `has_pointwise_sum_fourier_series_of_summable` is deprecated: the name is `AddCircle.hasSum_fourier_series_apply_of_summable`. `H` must be put on the
circle with `AddCircle.liftIco` and `AddCircle.liftIco_continuous` (hypothesis `H(-π) = H(π)`, true). In Step 4 say that `f'(x)` is real for real `x`.

**10. (minor) M05, Corollary 3.9 (⇒).** `exists_mem_paleyWienerLp_ae_eq_of_isVanishingOn` is in `AnalysisToolkit.PaleyWiener.Spectrum`, which the project does not import, and the
hypothesis is about a tempered distribution. Shorter: by Fourier inversion `f` is the restriction of
`paleyWienerFunction π ψ`, `ψ(s) = f̂(s/2π)/2π`; it is in `PW²` by `mem_paleyWienerLp_two_iff`, which gives entire and type `≤ π`; `f ∈ L^p` because it is Schwartz.
(A) also needs this import, for `fourier_eq_zero_of_mem_paleyWienerLp_one`.

**11. (minor, optional) Superfluous hypotheses.** (a) `h0 : φ ≠ 0` in `isExtremal_iff_forall_integral_mul_dualFun` and `isExtremal_iff_forall_schwartz`: if `φ = 0`, then
`dualFun p φ = 0`, the right side says `f(0) = 0` for all `f`, false, and the left side is false. It is the paper's "nontrivial", so it may stay.
(b) `hD : 0 ≤ D` in `pointConst_rpow_le_of_dual` follows from `h` at a function with `f(0) = 1`. (c) `hk` in `pointConst_nat_mul_le`: for `k = 0` the left side is `x/0 = 0`.

**12. (minor) M05, docstrings.** `existsUnique_isExtremal` says that the solution is a product; only `exists_zeros` states it. `pointConst_rpow_le_eLpNorm`: add that the lower bound of (3.11) is in the previous theorem.

## What was checked

* **Junk values.** `PW p = ⊥` for `p ≤ 0`; every theorem that needs it has `0 < p` or `1 ≤ p`. `pointConst_le` is true for every real `p` (set bounded below by 0). `dualFun` at a zero of `φ` is 0 for
  every `p`. `zeroCount` in `zerosBetween` is finite because `f(0) ≠ 0`. The kernel of Theorem 2.4 at `x = 0` is `0/0 = 0`, a null set. Lemma 3.1 at the poles: null set. All Bochner integrals in
  equalities are of integrable functions (integrability is stated in Theorem 2.4, Lemmas 3.3, 3.6, and is a hypothesis in 3.1); the inner integral of `pointConst_rpow_le_eLpNorm` converges for every `x` since `sinc ∈ L^p`, `p > 1`. `eLpNorm` is `∞` for non-measurable functions in this Mathlib: the convolution is continuous, no problem.
* **`HasProd` over subtypes.** `hasProd_symmetrization`: true also without zeros (`F(y)F(-y) = F(0)²`) and when a factor vanishes. `hasProd_one_sub_sq_div_sq`: true at the zeros; `s n → ∞` is automatic.
* **Theorem 2.4.** Branch: `1 - z/s ∉ (-∞, 0]` on `Ω`; limits `∓iπ` for `x > 0`, `x < 0`; `Im F_b(x)/x` even in the sense of (★). `|h| ≤ min(1, 1/(η|z|)²)`, `Im k(x)/x = 1/(1+x²)`, the three sides `O(1/R)`,
  domination `C_η/(1+x²)` uniform in `0 < ε ≤ 1`, domination uniform in `η ≤ 1`: all correct. Numerical test with multiplicities and asymmetric zeros, `q = 0.6, 1, 1.7, 3`: `sinc²(π(x-.3)/2)` (double zeros) and
  `sinc(πx/3) sinc(π(x-.4)/2)` (type `5π/6`), integrals cut at 600: agreement `10⁻⁹` or better for `q ≥ 1`, `5·10⁻⁵` and `7·10⁻⁹` for `q = 0.6`.
* **M04.** `H(±π) = -π`; `c_n = -π(-1)^n sin²θ/(θ-πn)²` recomputed; `Σ|c_n| = π` and the identity of Step 2 tested numerically (`θ = 1.1`). Step 3: type `(1-δ)π + δπ`. Step 4: the sign makes `sin θ > 0`. Lemma 3.4: correct, also for `M = 0`.
  Lemma 3.1: for `p < 1` the bound `C|φ|^p|r|` must be used (the term `|ε|^{p-1}|g|^p` is not bounded): the text does it.
* **Lemma 3.2, `p = 1/2`.** The factor is `(1-ε²/ξ²)/(1-ε²/t²)`; loss `O(ε²)`, gain `≥ cε² log(ρ/ε)`. Correct. The model integral divided by `ε² log(1/ε)` is `1.08, 1.04, 1.03` for `ε = .1, .01, .001`.
* **M05.** Uniqueness for `p = 1`: correct (sign change at simple zeros; the midpoint vanishes at `iπ/a`). Theorem 3.6: `φ(0) = 1` from `f = φ*`: correct. Theorem 3.10: correct; Fubini with `Φ ∈ L^q`, `φ₂ ∈ L^p`, `f ∈ L¹` holds.
* **NOTEBOOK candidates.** E1 and E10 confirmed on the page images (pp. 607–609). E4 confirmed: `e^{iπz/2} sinc²(πz/4)` has real zeros and (2.2) fails for it, while Theorem 2.4 is true. E16 agreed.
  I did not check E11 (Section 7).
