# Review B, round 1: M06, M07, M08, M10

Read: the four documents, the four Lean files, `Defs`, and the statements of `Basic`, `Zeros`, `Variation`, `Convex`; the paper pp. 614–634 in the TeX, and the page images of pp. 615, 616, 618, 620, 622, 624, 625, 626, 628–633 (the other pages of the range only in the TeX).
All numbers below were recomputed with my own scripts (floating point: numpy Gauss–Legendre, mpmath, and exact rational arithmetic for the Taylor polynomials). They are checks, not proofs.

## Verdicts
| Module | Statements | Proofs |
|---|---|---|
| M06 Prolate | correct | correct except the Taylor tolerance (finding 1, **major**) |
| M07 Separated | correct | correct; minor points |
| M08 Dense | correct | correct; one wrong exponent and two missing interface lemmas, minor |
| M10 Gaps | correct; Lemma 5.3 narrower than the paper | correct, but it uses Lemma 5.3 at `x = 0`, which the Lean statement excludes (finding 2, **major**) |

No blocker. No Lean statement is false.

## Findings

### Major
**1. M06, "Numerical bounds": the tolerance `|r| ≤ 1e-5` is too large for `δ = 2/π`.**
The target is `0.8813`. The value is `0.8812901`; with `1/π² ≤ 0.101322` it is `0.8812937`. So only `6.3e-6` is left, and the error term `2 sup|r'| ≤ 2δ|r|` is `1.27e-5` for `|r| = 1e-5`. Total bound `δ‖P‖ + 2δ|r|`, `P` integrated exactly over ℚ:

| c | N=7 | N=8 | N=9 | N=10 | target |
|---|---|---|---|---|---|
| 1.885 | 0.859541 | 0.859439 | 0.859434 | 0.859433 | 0.8595 |
| 2 | 0.881556 | **0.881309** | 0.881294 | 0.881294 | 0.8813 |
| 2.0944 | 0.897735 | 0.897244 | 0.897212 | 0.897210 | 0.8973 |

`N = 8` fails for `c = 2`; `N = 9` and `N = 10` work for all three. The remark "`4.19^20/21! < 6e-8·10²`, choose `N` with `|r| ≤ 1e-5`" contradicts the correct value `|r| ≤ 5.5e-8` before it.
*Fix (text only)*: "Take `N = 10`: `|r| ≤ 4.1888^20/21! < 5.5e-8`, so the error is `< 1e-7`. (`N = 9` is enough; `N = 8` is not, for `c = 2`.)"
*Alternative, cheaper for the kernel*: weaken the statements to `0.86`, `0.882`, `0.898`. Then `N = 7` is enough in all three cases, and M10 still closes: 5.1(b) `0.14 > 0.1334`; 1.5(a) `0.118 > 0.1174`; 1.5(b) step 1 `0.118 > 0.104`, step 2 `0.102 > 0.1016`. The margins in M10 become `6e-4` and `4e-4`. If this is chosen, change the numerals in M06, M10 and the three Lean statements together:
```lean
theorem concentration_three_fifths (hf : f ∈ PW 2) {δ : ℝ} (hδ : δ ≤ 3 / 5) (μ : ℝ) :
    ∫ x in Icc (μ - δ) (μ + δ), ‖f x‖ ^ 2 ≤ 0.86 * ∫ x : ℝ, ‖f x‖ ^ 2
theorem concentration_two_div_pi (hf : f ∈ PW 2) {δ : ℝ} (hδ : δ ≤ 2 / Real.pi) (μ : ℝ) :
    ∫ x in Icc (μ - δ) (μ + δ), ‖f x‖ ^ 2 ≤ 0.882 * ∫ x : ℝ, ‖f x‖ ^ 2
theorem concentration_two_thirds (hf : f ∈ PW 2) {δ : ℝ} (hδ : δ ≤ 2 / 3) (μ : ℝ) :
    ∫ x in Icc (μ - δ) (μ + δ), ‖f x‖ ^ 2 ≤ 0.898 * ∫ x : ℝ, ‖f x‖ ^ 2
```

**2. M10, `ratioFun_antitoneOn_left` and `ratioFun_antitoneOn_right`: `x ∈ Ioo 0 (1/2)` should be `x ∈ Icc 0 (1/2)`.**
The paper has `0 ≤ x ≤ 1/2`. The blueprint itself needs `x = 0`: "`κ(α) = 3G_α(1)` decreases in `α` (first part)" is the first part at `x = 0`. The closed version is true with the existing exclusions. At `x = 0`: the value is `3^{p-1} G_α(1)^p`, no denominator vanishes for `α ≥ 1`, and at `α = 3/2` it is `0^p = 0`. At `x = 1/2`: the exclusion removes `α = 1`, and the value is `1`. The proof is unchanged (`1-x ≥ x`). 20000 random cases including both endpoints: no violation. Both statements below elaborate:
```lean
theorem ratioFun_antitoneOn_left {p x : ℝ} (hp : 0 < p) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    AntitoneOn (fun α ↦ ratioFun α p x)
      {α | α ∈ Icc (1 : ℝ) (3 / 2) ∧ α * (1 - x) ≠ 1 / 2 ∧ α * x ≠ 1 / 2}
theorem ratioFun_antitoneOn_right {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) (3 / 2))
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (h1 : α * (1 - x) ≠ 1 / 2) (h2 : α * x ≠ 1 / 2) :
    AntitoneOn (fun p ↦ ratioFun α p x) (Ioi 0)
```
For the second one treat `x = 1/2` apart (constant 1), because there `G_1` has the excluded point.

### Minor
**3. M08, proof of 1.4(c), `p > 1`, last line.** The exponents give `2(p-1)/p - 3(p-1)/p - (1-2p)/p = 1`, so the conclusion is `τ ≤ C`, not `τ ≤ C^p`. The contradiction is the same.

**4. M08, Lemma 4.2 does not export what Lemmas 4.3 and 4.4 use.** They need (i) the formula of the logarithmic derivative, for bound (B), and (ii) `Ψ_n = c · weightedProd` for a suitable `a`. Add to the plan:
`logDeriv (weightedProd a s α) x = a + ∑' i, α i * (1/(x - s i) + if |s i| ≤ 1 then 0 else 1/s i)` for `x ∉ range s`, and a lemma that writes `psiFun p φ (t n) (t (n+1))` as a positive constant times `weightedProd`. Say that `a ≠ 0` in general: the factors `e^{αx/s}` of `±t_n`, `±t_{n+1}` no longer cancel.

**5. M08, Lemmas 4.3 and 4.4: do not define `Θ` by the literal formula in Lean.** `Θ = |x-t_n|^{1-p}Ψ_n` is used across `t_n` (4.3), and `Θ` of Lemma 4.4 across `b` up to `e`. There Lean gives a junk value (`psiFun` is `y/0 = 0`), so the literal function is not continuous. Define `Θ` as `weightedProd` over the remaining points (exponent 0 = point dropped, since `α i > 0` is required) and prove the relation to `Ψ_n` off the points.

**6. M08, Lemma 4.4: the letter `e`** is both `t_{n+2}` and Euler's number (`e^pΘ(μ)`). Rename the point, for example `b' = t_{n+2}`.

**7. M08, Lemma 4.4, lower bound.** From `|x-a|/|x-e| ≥ (ε/2)/((2+K)τ)` and the integral over `|x-ξ| ≤ ε/2` the bound is `c'ε²Ψ_n(ξ)/τ`; the text has `c'εΨ_n(ξ)/τ`. Harmless, because `ε` depends only on `φ`, `p`.

**8. M08, (D).** `exists_zeros` gives *some* zero sequence. Apply `hasProd_one_sub_sq_div_sq` directly to the given `ht : IsZeroSeq φ t` (even, simple zeros), or add a lemma that `IsZeroSeq φ` determines `t`.

**9. M07, 1.4(b): `θ = 1/(20D)`, `D = 5d`, needs `d ≥ 1`.** `exists_zeroCount_le` can return `d = 0` when there are no zeros. Replace `d` by `max d 1`.

**10. M07, `exists_iUnion_uniformlyDiscrete`: easier to implement without an enumeration.** For `x ∈ Z ∩ [1,∞)` use the class of `r(x) = #(Z ∩ [1,x))` mod `k-1` (a finite number by `finite_realZeros_inter_Icc`). Two different zeros of one class have at least `k` zeros in the closed interval between them. This avoids the case distinction finite/infinite.

**11. M07, Lemma 4.1, "Statement corrected (E12)".** The statement of the paper is true, only weaker. Write "sharpened". It should not be listed as an error.

**12. M07, E14.** First half confirmed (p. 618–619: the last display must have `ℝ∖I_j`). Second half is not an error: "`|g_j|^p` is bounded below by a constant" is equivalent to the same for `|g_j|^{p/2}`, and the displays have the exponent `p/2`. Delete it from the NOTEBOOK candidates.

**13. M10, "clarification E7".** `MATH_NOTES` withdraws E7. Remove the label, keep the remark that `1/2` is used in place of `√2/π`.

**14. M10, bound of `A` in step 2: give the closed form.** The claim `A < 0.1523` has margin `2.3e-5` (value `0.1522777`), and no formula is written for the integral on `[0,2/5]`. Use
`(1/4-x²)(1+2x)/(3-2x) = x² + 2x + 11/4 - 8/(3-2x)`, so
`∫_0^{2/5} = 961/750 + 4 log(11/15) = 0.0407137…` and `∫_{2/5}^{1/2}(1/4-x²)dx = 7/1500`.
Only `A < 0.15405` is needed (`(2/3)A < 0.1027`), so `log(11/15)` to 4 digits is enough if the target is relaxed to `A < 0.1535`.

**15. M10, `κ⁴`.** With `cos π(α-1) ≥ 1-(π(α-1))²/2` I get `κ⁴ ≥ 0.499359` and `0.589227`. The claims `0.499` and `0.589` hold with room for the bounds on `π`.

## What was checked and is correct
**M06.** The Hilbert–Schmidt argument, including the kernel identities for `k_σ`, the split in parities, and `‖h‖² ≤ GH`. Junk cases: `δ ≤ 0` in the three numerical statements (the integral is over a null set). `setIntegral_normSq_le_of_hilbertSchmidt`: the outer integral is over `Icc (-δ) δ` (checked with `pp.notation false`). Even parts `0.859430, 0.881290, 0.897207`; odd parts `0.31307, 0.35564, 0.39123`; eigenvalues agree with Table 1. `c/π ≥ δ` in the three cases. The remark that `∬s(x-y)²` is not enough is right.

**M07.** `symmetrization_lower_bound`: `ψ ≡ 0` is excluded by `hz`, `zeroCount` is finite on bounded intervals, `m = 0` is fine; the classes and Wallis give `(2/π)^{2m}`. `exists_forall_zeros_spread`: the quantifiers say what is intended; `δ` depends only on `p, k`. The right side `|I|^{pk-1}B(p,p)`; the measure `2/3 - 1/2 - 1/24 = 1/8`; `|x-s_i| ≤ 5d`; both cases of `W ≥ cS²` (`S/2-1/3 ≥ S/6` exactly for `S ≥ 1`; `kp-2 ≥ 2`). 1.4(b): `ξ²-1 ≥ s²/4`, the distances `y/2 … 3y/2` (both signs of `p-1`), the exponent `2(p-1)`, the product `2^{-2d}`, `|E| ≤ 1/5`, the logarithmic case `p = 1/2`; zeros between `t` and `s` or near `ξ` do no harm.

**M08.** Lemma 4.2 (`Nonempty` is needed for strictness; zeros at the points and `|s| ≤ 1` are fine). Lemma 4.3 with `t_{-1} := 0` and `t_0 ≥ σ`; the constants `2pε/(p-1)`, `σ/2`. Lemma 4.4 with `K`, index shift (`n+1` in Lean is `n ≥ 2` of the paper), the case `ξ > μ` for the smallest index. (D). Case `p = 1`: `∫f = 2`, `16/(π²τ) ≤ 1/2`, `1 ≤ ‖φ‖₁/μ²`. Case `p > 1`: choice of the gap, `H₁`, `H₂ ≤ Cμ²τ^{1-2p}`, cancellation of `μ` and `Ψ(μ)`.

**M10.** (5.9) and Lemma 5.2 rederived, with the power `p` of `‖ψ‖_∞` (E8 confirmed, p. 629). `J ⊂ (0,∞)`, since `t_n - δ/2 ≥ δ₀/4`. Distances of `Z(ψ)` on both sides, also for `n = 0`. The points where `gFun` is `y/0` are finitely many, and the integrand of `constA` is bounded, so it is integrable. `ratioFun ≥ 0` for `α ≤ 3/2`. E2 confirmed (`f''` changes sign at `0.81024`). `r_α/r₁` increases in `x`, and `κ ≤ 1`, so `(r_α/r₁)^p ≥ κ⁴` for `p ≤ 4`: this is the only use of `p ≤ 4` in 1.5(b); in 1.5(a) it is used in the sup and in Hölder.
Values: `B(4/5) = 0.169841`, `B(2/3) = 0.133776`, `B(0.6874) = 0.138830`; `A = 0.144042, 0.138799` at `p = 4`; bounds of `A` `0.162608 < 0.163`, `0.152278 < 0.1523`; `δ·max`: `0.10377 < 0.1187`, `0.10152 < 0.1027`; `√B = 0.184377`, `2√B/π = 0.117378 < 0.1187`; `A = 0.162481 < √B`. All closed forms agree with quadrature.
