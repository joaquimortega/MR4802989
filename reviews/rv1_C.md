# Referee report rv1_C — modules M11–M14 (`UpperBound`, `GammaFun`, `LargeP`, `SmallP`)

Read: `Defs`, the four Lean files, the four documents, the statements of M01–M05 and M10 that they use, the TeX of Sections 6 and 7,
and the page images of pp. 597, 636, 643, 647, 652. Everything below was checked by hand. Numerical tests are floating point, not proofs.

## Verdicts

| Module | Statements | Written proof |
|---|---|---|
| M11 `UpperBound` | all true, faithful | **one step does not apply as written** (finding 1, one-line repair); otherwise correct and exhaustive |
| M12 `GammaFun` | all true, faithful | correct (remarks 7, 8) |
| M13 `LargeP` | true, faithful | correct; all constants checked (remark 9) |
| M14 `SmallP` | all true; 1.3(b) weaker than the paper, as announced | 7.2–7.6, 1.3(a), 7.4 correct; **the recipe for the upper bound in 1.3(b) fails** (finding 2); the one for the lower bound is incomplete (finding 3) |

No blocker. Two majors (1, 2). **No Lean statement has to be changed to become true.**

## Major

**1. (major, proof step) M11, claim (Z), used in case 2 of (R).** (Z) assumes `t_n ≤ x ≤ t_{n+1} < x+h`. Case 2 of (R) has `z+1 ≤ s = t_{m+1} < z+2h` and
applies (Z) at `x = z+1`, `n = m+1`. There `t_n = s ≥ x`, so the hypothesis `t_n ≤ x` fails (except for `s = z+1`). A literal implementer is stuck.
The case is not rare: 3616 occurrences in my random test, at which the inequality itself was always true.
*Fix*: delete `t_n ≤ x`. The proof of (Z) never uses it: `P(x,b)` is an integral of `S(y-x)w(y)`, not of `K₊²`, and the rest only sees levels `≥ n+1`. New text:
> (Z) `x ∈ n+2hℤ`, `x ≤ t_{n+1} < x+h` ⇒ `P(x,t_{n+1}) + T(max(t_{n+1}, x+1-h)) ≤ V(x)`. (No hypothesis on `t_n`.)

And in case 2: "`T(z+h) = ∫_s^{s'}K₊² + T(s') ≤ P(z+1,s') + T(max(s', z+2-h))`, (Z) at `z+1` (here `t_{m+1} = s ≥ z+1`)".
The old test `work/alg2.py` only tried (Z) with `t_n ≤ x`; mine tests it without.

**2. (major, numerical) M14, upper bound of Theorem 1.3(b).** The recipe is `q = 9/5`, `log sinc πx ≤ -π²x²/6-π⁴x⁴/180`, then Taylor for `e^{-y}`. It cannot give `1.149`:
even with the exact exponential, Theorem 7.5 then gives `1.1491812 > 1.149` (the true value for `q = 9/5` is `1.1483592`). `q = 7/4` is worse (`1.14978`).
With `q = 9/5` one needs `∫_0^{1/2}sinc^{9/4}(πx)dx ≤ 0.37659`; the exact integral is `0.376232`.
*Fix*: use three terms, `log sinc πx ≤ -π²x²/6 - π⁴x⁴/180 - π⁶x⁶/2835`, and `e^{-y} ≤ Σ_{k≤6}(-y)^k/k!` (`y ≥ 0`). The integral is then `≤ 0.376304` and the bound `1.148485`.
Degree 4 is not enough (`1.149054`), degree 6 with two terms neither (`1.149191`). The statement `smallPConst ≤ 1.149` is true and can stay.

## Minor

**3. (minor, incomplete) M14, lower bound of Theorem 1.3(b).** "Monotone or convex pieces" says nothing about the infinite range or the singular derivative at 1. The margin is small: for `γ = 1`
one needs `a+b ≤ 1/1.13 = 0.884956`, and `a+b = 0.723227+0.158582 = 0.881809`. *Proposed proof with `γ = 1`*, on finite ranges with power series:
`-(1-t)log(1-t)-(1+t)log(1+t) = -Σ_{k≥1}t^{2k}/(k(2k-1))`, and with `x = 1/s`: `∫_1^∞ (x-1)^{x-1}(x+1)^{-(x+1)}dx = e^{-2}∫_0^1 exp(Σ_{k≥1}s^{2k}/(k(2k+1)))ds`
(the sums at 1 are `2log 2` and `2-2log 2`). First integral: drop the terms `k > 5`, Taylor of degree 6: `≤ 0.72461`. Second: keep `k ≤ 5`, replace the rest by `c s^{12}`, `c` = the rest at `s = 1`: `≤ 0.15922`. Sum `0.88383 < 0.88495`.

**4. (minor, formulation) M11, (R), (Z) and (5).** The end of the proof uses "the proofs" of (R) and (Z) at `z = 0`, `x = 0`, and the refinement (5), not the claims. Make this part of the statements, for all `x, z ≥ 0`
(nothing breaks at 0: `S(y)w(y) ≤ 1/h²`, and (4) holds for `x = 0`):
 * (R'): `T(z+h) ≤ V(z+1)`, unless `h < 2/3` and `t_{m+1} < z+1 ≤ t_{m+2} < z+2-h`; in that case `T(z+h) ≤ V(z+2-2h)`.
 * (Z'): `P + T(…) ≤ J(x)+V(x+1)`, unless `t_{n+2} < x+1`, or `h < 2/3` and `x+1 ≤ t_{n+2} < x+2-h`; always `≤ V(x)`.

I checked that the case analysis gives exactly this.

**5. (minor, wording) M11.** (a) `T` is cut at `X`, so the decompositions "`T = P + arr + T(…)`" are `≤`, with equality if the points are `≤ X`; only `≤` is used.
(b) Remark (A) is truncated ("`t_m ≤ y+h`… and"). Write: "if `y ∈ m+2hℤ`, `t_m ≤ y+h ≤ t_{m+1}` and `K₊ = 0` on `(a,y)` or `a ≥ y`, then `T(a) ≤ J(y)+T(y+h) ≤ V(y)`, by (R) at `y`".
(c) In (4), second form, `b` is a length, in the first form a point; rename it `ℓ`.
(d) Gaps (3) hold for `m ≥ 1` only (`t_1 - t_0 ≥ 2/π < 2/3`); no use at `m = 0` occurs, say so.
(e) Case c, `b' ≥ x+2-2h`: the reason for `b'+2/3 ≥ x+2-h` needs both cases: from `b' ≥ x+2-2h` if `h ≤ 2/3`, from `b' ≥ x+2/3` if `h ≥ 2/3`.
(f) The end needs integrability of `K₊²` (`≤ (p/2)²` on `(0,t_1)`, `≤ 1/(πx)²` after) and measurability of `level t`; for Cauchy–Schwarz in 6.1 too.

**6. (minor, hypotheses) `integral_kernelK_le`.** `hmono : StrictMono t` follows from `h1` (checked in `scratch/rvC_1.lean`). It can be dropped:
```lean
theorem integral_kernelK_le (hp : p ∈ Ioc (2 : ℝ) 4)
    (h0 : 2 / Real.pi ≤ t 0) (h1 : ∀ n, 2 / 3 ≤ t (n + 1) - t n) :
```

**7. (minor) `norm_gammaFun_le_of_lt`.** The statement is also true at `x = α`, as in the paper: the left side is 0 (`Γ(0) = 0` in Lean) and `0^{1/2} = 0`. For fidelity use `(hx : x ≤ α)`, with that case apart, and rename it `norm_gammaFun_le_left`.

**8. (minor, library) M12.** 7.1(c): the product of the cosine is `Complex.hasProd_euler_cos_prod` in `TauCeti.Analysis.SpecialFunctions.Trigonometric.EulerCosineProd`; I found no compiled `.olean` for it in the store
(`scripts/build_tauceti_module`). 7.1(b) without derivatives: `μ(2β)-μ(2α) = [μ(2β)-μ(α+β)]+[μ(α+β)-μ(2α)] ≥ 2(μ(β)-μ(α))` for `α ≤ β`, twice the increment property.

**9. (resolved during the review) M13 used `norm_deriv_le`, `hasSum_riesz` without a Lean statement.** They were added in commit `af6c2ee`; the sign and the points `x+n+1/2` are those that M13 needs.

**10. (minor, simplification) M14, Theorem 7.6.** Domination for all `p` at once: `(u-c_p)^{γ(u-1)}(1+u)^{-γ(1+u)} = ((u-c_p)/(1+u))^{γ(u-1)}(1+u)^{-2γ} ≤ (1+u)^{-2γ}`, as `-1 ≤ c_p < 1`; integrable since `2γ > 1`. No `p₀` and no asymptotics are needed.

**11. (minor) M14, Theorem 1.3(a).** Take `ε < c₀` in the lower estimate (the last step multiplies by `c₀-ε ≥ 0`); so prove `c₀ ≥ 2C_1 > 0` first.

## What was checked

**M11, `integral_kernelK_le`.** (1), (2), (4) by hand. Cases of (R): `s ≥ z+2h`, `[z+1,z+2h)`, `[z+h,z+1)`; of (Z): `b' ≥ x+1+h`, `[x+1,x+1+h)`, `[x+2-2h,x+1)`, `< x+2-2h`: exhaustive. At each recursive use the residue class, the inequalities on `t`,
the lengths in (4) and the next jump were verified; the only failure is finding 1.
*Induction*: the shifts are `1`, `2h`, `2-2h`, and `3-4h` (only for `h < 5/9`, so `> 7/9`); all `≥ c = min(1/2, 2-2h) > 0` for each fixed `p ∈ (2,4]`. For `p → 2`, `c → 0`, but `p` is fixed. `p = 4`: `h = 1/2`, `c = 1/2`, all inequalities hold (some with equality).
*Special case `t_2 < 2-h`*: correct. `t_2 > 1.303 ≥ (3-h)/2`, `t_4 > 2.636 ≥ 4-3h`, `3-2h ≥ 1+h` as `h < 2/3`.
*Numerics*: random sequences with gaps from `2/3`, `h ∈ [1/2,1)` with extra weight at `1/2`, `2/3`, near 1; `V` in closed form (sine and cosine integrals). About 390000 checks of the individual inequalities (each gluing, each splitting, each recursive bound, the final one). Every branch was visited. No counterexample; the least margins are 0 up to rounding (`10^{-17}`), where equality is possible. Final inequality: 23524 cases, least margin `0.007`.
**Rest of M11**: 6.1, the change of variables, `p-4pu²/(2u+p-2)² = p(p-2)(4u+p-2)/(2u+p-2)²`, `p/⌈p/4⌉ ∈ (2,4]` for `p > 4`: correct.
**M12**: `ν'' = 1/(2x²(x+1)²)`, `μ(1/2) = ½-½log 2`, the linear terms in (a), (b): correct. Numerically (200000 points) (a), (b), (c) hold up to rounding; (b), (c) are equalities for `α = ½`. Poles: value 0 is right.
**M13**: beta bounds; case 1; `Σ_M ≤ π/8`, so `Σ_{n∉M} ≥ 2.0747 > 2` and three lattice points, not all in an open interval of length 2; `δ₁ ≤ 2cL+2/p` gives `2δ₁p ≤ ¼log p+4`, so `p^{-1/2-1/4-o(1)} ≥ p^{-5/6}` (true for large `p` only; at `p = 10^{100}` my crude constants do not give it yet, at `10^{300}` they do: harmless for `∀ᶠ`). Lower bound: `Σ_{j≥2}j^{-s} ≤ 3·2^{-s}` for `s ≥ 2`, correct (`2.58` at `s = 2`).
**M14**: Jensen with multiplicities, both contradictions; the pointwise bound; `0.655p < 25p/18`; `⨆` over a bounded family; `HolderConjugate` gives `q, q' > 1`; 7.5 with the function of Corollary 7.4 (the repair E3 is right); exponents in 7.6. Recomputed: `1.14817848` (`q = 1.784`), `1.13938303` (`γ = 0.9325`), `1.1393745` (`γ = 0.935`), so E18 is confirmed; `γ = 1`: `1.13403`, `γ = 14/15`: `1.13938`.
Test script (not in the project): `/tmp/claude-1000/s/208201818936/scratchpad/rvC/m11.py`; Lean: `scratch/rvC_1.lean`.
