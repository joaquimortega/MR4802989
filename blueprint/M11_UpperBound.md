# M11 — Section 6: Theorem 1.1  (`UpperBound.lean`)
Depends on: M03, M05, M10. `h = 2/p ∈ [1/2,1)`, `S(u) = sin²(πu/h)` (period `h`), `w(x) = 1/(πx)²`.
**Corollary 6.1**: the paper; Theorem 2.4 with `q = p/2` and `φ` even: `1 = 2∫_0^∞|φ|^{p/2}K`, `K ≤ K₊`, Cauchy–Schwarz, `2∫_0^∞|φ|^p = ‖φ‖_p^p = 1/C_p`.

**Examples 6.2, 6.3**: `sin(π(x-n)) = (-1)^n sin πx`; for `t_n = n` the level is `⌊x⌋`; `sin(2π(x-n)) = sin 2πx`.

**`integral_kernelK_le`.** *New proof*: the algorithm of the paper (Rules 1–5, Figures 4–7, two cases `p < 3`, `p ≥ 3`) is replaced by one induction. (Reasons: easier to check; in the paper (iii) of the case `p < 3` has a misprint, `ξ_k = ξ_k + 2`, E17.) Lemmas 6.4–6.6 are contained in it.
Level `n` on `(t_n, t_{n+1})`, `t_0 := 0`; in this document `t_1, t_2, …` as in the paper. `K₊² = S(x-n)w(x)` if `x ∈ (ξ, ξ+h)` for some `ξ ∈ n+2hℤ` ("interval at level `n`"), 0 otherwise.
If `ξ` starts an interval at level `n`, then `ξ+1` and `ξ+1-2h` start intervals at level `n+1`; `ξ+1-2h ≤ ξ < ξ+1-h ≤ ξ+h ≤ ξ+1`. (1)
`V(x) = ∫_x^∞S(y-x)w(y)dy = ∫_0^∞S(u)w(x+u)du`: decreasing in `x > 0`; `J(x) = ∫_x^{x+h}S(y-x)w(y)dy`, decreasing; `V(x) = J(x)+V(x+h)`. (2)
`T(a) = ∫_a^XK₊²` for a fixed (large) `X`; `T(a) = 0` for `a ≥ X`. Gaps `t_{m+1}-t_m ≥ 2/3` for `m ≥ 1` (`t_1 ≥ 2/π` only; (3) is never used at `m = 0`). (3) The decompositions of `T` below are `≤` (equality if the points are `≤ X`). `K₊²` is integrable: `≤ (p/2)²` on `(0,t_1)`, `≤ 1/(πx)²` after; `level t` is measurable (monotone).
**Gluing** (Lemma 6.6): if `x ≤ b ≤ a ≤ η`, `η ≥ x+h` and `(b-x)+(η-a) ≤ h`, then `∫_x^bS(y-x)w + ∫_a^ηS(η-y)w ≤ J(x)`: move the second piece to `[x+h-(η-a), x+h]`, to the left, `S(η-y) = S(y-η)`, `w` decreasing. The same if the first piece starts at `x' ≥ x`: `∫_{x'}^{x'+ℓ}S(y-x')w + ∫_a^ηS(η-y)w ≤ J(x)` if `ℓ+(η-a) ≤ h`, `η ≥ x+h`, `x' ≥ x`. (4)

**Claims.** For all `x, z ≥ 0` (nothing breaks at 0: `S(y)w(y) ≤ 1/h²`):
(R) `z ∈ m+2hℤ`, `t_m ≤ z+h ≤ t_{m+1}` ⇒ `T(z+h) ≤ V(z+h)`.
(Z) `x ∈ n+2hℤ`, `x ≤ t_{n+1} < x+h` ⇒ `P(x,t_{n+1}) + T(max(t_{n+1}, x+1-h)) ≤ V(x)`, `P(x,b) = ∫_x^bS(y-x)w`. (**No hypothesis on `t_n`**: case 2 of (R) uses it with `t_n > x`; `P` is an integral of `S(y-x)w`, not of `K₊²`.)
Refined forms, to be proved together with them:
(R') `T(z+h) ≤ V(z+1)`, unless `h < 2/3` and `t_{m+1} < z+1 ≤ t_{m+2} < z+2-h`; in that case `T(z+h) ≤ V(z+2-2h)`.
(Z') `P + T(…) ≤ J(x)+V(x+1)`, unless `t_{n+2} < x+1`, or `h < 2/3` and `x+1 ≤ t_{n+2} < x+2-h`.
Induction on `⌈(X - x)/c⌉`, resp. `⌈(X-z)/c⌉`, `c = min(1/2, 2-2h) > 0` (every use below is at a point larger by at least `c`); clear if the point is `≥ X`.
*Remark* (A). If `y ∈ m+2hℤ`, `t_m ≤ y+h ≤ t_{m+1}`, and `K₊ = 0` on `(a,y)` or `a ≥ y`, then `T(a) ≤ J(y)+T(y+h) ≤ V(y)`, by (R) at `y`.

*Proof of (R).* `s = t_{m+1} ≥ z+h`.
1. `s ≥ z+2h`, next interval starts at `z+2h`. If `s ≥ z+3h`: (A) at `z+2h`. If `s < z+3h`: `T = P(z+2h,s) + arr + T(max(s,z+1+h))`, `arr = ∫_s^{z+1+h}` over the interval `(z+1,z+1+h)` of level `m+1` (0 if `s ≥ z+1+h`; the next jump is `≥ s+2/3 ≥ z+1+h`). If `arr = 0`: (Z) at `z+2h`. If not: by (4), `P + arr ≤ J(z+1)` (`(s-z-2h)+(z+1+h-s) = 1-h ≤ h`, `z+2h ≥ z+1`), and (R) at `z+1`: total `≤ V(z+1)`.
2. `z+1 ≤ s < z+2h`: level `m+1`, inside `(z+1,z+1+h)` (`2h < 1+h`). Next jump `s' ≥ s+2/3`. If `s' ≥ z+1+h`: (A) at `z+1`. If not: `T(z+h) = ∫_s^{s'}K₊² + T(s') ≤ P(z+1,s') + T(max(s',z+2-h))`, as `s' ≥ z+5/3 ≥ z+2-h`: (Z) at `z+1` (here `t_{m+1} = s ≥ z+1`).
3. `z+h ≤ s < z+1`: in a gap of level `m+1` (`s ≥ z+h ≥ z+1-h`), next interval starts at `z+1`. Next jump `s' ≥ s+2/3 ≥ z+h+2/3 ≥ z+1`. If `s' ≥ z+1+h`: (A) at `z+1`. If not: `T(z+1) = P(z+1,s')+arr+T(max(s',z+2-h))`, `arr` in the interval `(z+2-2h,z+2-h)` of level `m+2`. If `arr = 0`: (Z) at `z+1`. If not, `s' < z+2-h`, so `h < 2/3`; by (4) `P+arr ≤ J(z+2-2h)` (lengths `1-h ≤ h`, `z+1 ≥ z+2-2h`), (R) at `z+2-2h` (next jump `≥ s'+2/3 ≥ z+2-h`): total `≤ V(z+2-2h)`, and `2-2h ≥ h`.
In all cases the bound is `V(y)` with `y ≥ z+h`; more precisely `y ≥ z+1`, except in 3 with `arr ≠ 0`, `h < 2/3`, `s < z+1 ≤ s' < z+2-h`, where `y = z+2-2h`. (5)

*Proof of (Z).* `b = t_{n+1} ∈ [x,x+h)`, `b' = t_{n+2} ≥ b+2/3`. After `max(b,x+1-h)` we are at level `n+1` in a gap, next interval starts at `x+1` (`b' ≥ x+2/3 ≥ x+1-h`).
a. `b' ≥ x+1+h`: `P(x,b) ≤ J(x)`, (A) at `x+1`: total `≤ J(x)+V(x+1) ≤ V(x)`.
b. `x+1 ≤ b' < x+1+h`: `T(…) = P(x+1,b')+arr+T(max(b',x+2-h))`, `arr` in `(x+2-2h,x+2-h)`, level `n+2`. If `arr = 0`: `J(x)` + (Z) at `x+1`. If `h ≥ 2/3`: `P(x,b)+arr ≤ J(x)` by (4) (`(b-x)+(x+2-h-b') ≤ 4/3-h ≤ h`, `x+2-h ≥ x+h`), and (Z) at `x+1`. If `h < 2/3` and `arr ≠ 0`: `P(x+1,b')+arr ≤ J(x+2-2h)` by (4), (R) at `x+2-2h`: total `≤ J(x)+V(x+2-2h) ≤ V(x)`, as `2-2h ≥ h`.
c. `b' < x+1`: level `n+2`. If `b' ≥ x+2-2h`: `arr = ∫_{b'}^{x+2-h}` (next jump `≥ b'+2/3 ≥ x+2-h`: from `b' ≥ x+2-2h` if `h ≤ 2/3`, from `b' ≥ x+2/3` if `h ≥ 2/3`), then (R) at `x+2-2h`. If `h ≥ 2/3`, `P(x,b)+arr ≤ J(x)` by (4) and the rest is `≤ V(x+2-h) ≤ V(x+h)`. If `h < 2/3`: `J(x)+J(x+2-2h)+V(x+2-h) = J(x)+V(x+2-2h)`.
   If `b' < x+2-2h` (then `h < 2/3`): gap of level `n+2` (`b' ≥ x+2/3 ≥ x+2-3h`), next interval starts at `y = x+2-2h ≥ x+h`, next jump `b'' ≥ b'+2/3 ≥ x+4/3 ≥ y`. If `b'' ≥ y+h`: (A) at `y`. If not: `P(y,b'')+arr+T`, `arr` in `(y+1-2h,y+1-h)`; if `arr = 0`, (Z) at `y`; if not, `x+4/3 ≤ b'' < y+1-h = x+3-3h`, so `h < 5/9`, `P+arr ≤ J(y+1-2h)` by (4), (R) at `y+1-2h` (next jump `≥ b''+2/3 ≥ y+1-h`), and `y+1-2h = x+3-4h ≥ x+h`. Total `≤ J(x)+V(x+h)`.

**End of the proof.** We need `T(0) ≤ J(0)+V(1)` (`J(0) = ∫_0^hS(y)w(y)dy`); then `X → ∞`. `t_1 ≥ 2/π > 1/2 ≥ 1-h`, `t_2 ≥ 2/π+2/3 > 1.3`.
(Z') at `x = 0` (if `t_1 < h`) and (R') at `z = 0` (if `t_1 ≥ h`; plus `J(0)`) give a bound `J(0)+V(y)` with `y ≥ 1`, except in the cases with `h < 2/3` and `1 ≤ t_2 < 2-h`, `t_1 < 1`, `arr ≠ 0` (case b, resp. 3; case c does not occur as `t_2 > 1`). There, `T(0) ≤ J(0)+P(1,t_2)+arr+T(2-h)`, `arr = ∫_{t_2}^{2-h}S(y-2)w`.
 * `P(1,t_2)+arr ≤ J(1)`: `2-h ≤ 1+h`, and for `t_2 ≤ y ≤ 2-h`, `S(y-2) ≤ S(y-1)`: `y ≥ 5/4 ≥ (3-h)/2`, the midpoint of `(1,2-h)`, so `sin(π(y-1)/h)`, `|sin(π(y-2)/h)| = sin(π(2-h-y)/h)`, with `0 ≤ 2-h-y ≤ y-1` and `(y-1)+(2-h-y) = 1-h ≤ h`: `sin a ≤ sin b` if `0 ≤ a ≤ b`, `a+b ≤ π`.
 * `T(2-h) ≤ V(1+h)`: (R') at `z = 2-2h`: the bound is `V(y)`, `y ≥ z+1 = 3-2h ≥ 1+h`, unless `t_3 < z+1` and `z+1 ≤ t_4 < z+2-h = 4-3h`; but `t_4 ≥ t_2+4/3 > 2.63 ≥ 4-3h` for `h ≥ 1/2`.
 Total `J(0)+J(1)+V(1+h) = J(0)+V(1)`. ∎
Tested numerically, each inequality of each case and the final one: no counterexample.

**Theorem 1.1**: `p = 2`: `C_2 = 1`. `2 < p ≤ 4`: `C_p ≤ 2(J(0)+V(1))`; the last display of Lemma 6.4: with `x = u/…`: `2∫_0^{2/p}sin²(pπx/2)/(πx)²dx = p∫_0^1sinc²(πu)du = (p/2)(1-2∫_1^∞sinc²πu du)` and `V(1)`: `x = 1+2(u-1)/p`, `sin²(pπ(x-1)/2) = sin²πu`, `x = (2u+p-2)/p`, `2V(1) = 2·(2/p)∫_1^∞sin²(πu)p²/(π²(2u+p-2)²)du = 4p∫_1^∞sinc²(πu)u²/(2u+p-2)²du`. And `p - 4pu²/(2u+p-2)² = p(p-2)(4u+p-2)/(2u+p-2)²`. ✓.
**`pointConst_lt_half`**: `2 < p ≤ 4`: the integral is positive. `p > 4`: `k = ⌈p/4⌉`, `2 < p/k ≤ 4`, Lemma 2.1.

## Implementation notes
* The written proof is correct as it stands (after the corrections of `reviews/rv1_C.md`); no step failed.
* `integral_kernelK_le` is proved in the new file `PointEvaluation/Combinatorics.lean`, in abstract form (`Comb.Data.integral_le`): data
  `h`, `τ` (`τ 0 = 0`, `τ (n+1) = t n`) and a function `g` given on each level, to be instantiated with `g = K_+²`. It does not use `level`.
* Integrals with `S(u - x)` are written `D.F x`; the reflected pieces "arr" `∫ S(η - y) w` are `∫ F (η - h)`, by periodicity. The gluing (4)
  is one lemma (`glue`) covering both forms.
* `UpperBound.lean` uses only `Comb.Data`, `h_pos`, `F`, `P`, `J`, `V` and `integral_le`; the other declarations of
  `Combinatorics.lean` are private.
* The integrability of the integrand of Theorem 1.1, used in the theorem and in `pointConst_lt_half`, is
  `integrableOn_sq_sinc_mul_weight`.
* (R') and (Z') are the predicates `R`, `Z`; cases: `R_case1`–`R_case3`, `Z_caseAB` (a, b), `Z_caseC1`, `Z_caseC2` (c). The induction is on a
  natural number `N` with `X ≤ x + N c`, `c = min(1/2, 2 - 2h)`. The step of size `3 - 4h` (case c) is `≥ c` since it exceeds `1/2`.
* End of the proof: both `t_1 < h` and `t_1 ≥ h` lead to the same lemma `T_zero_le_special`; it uses `∫_0^{t_1} g ≤ J(0)` in both situations.
  Of (R') at `z = 2 - 2h` only the first alternative survives, as in the plan.
* The definitions of `PowerFormula.lean` are exposed, so that `zerosBetween` can be unfolded here.
* Theorem 1.1: `∫_0^∞ sinc²(πu) du = 1/2` is obtained from `isExtremal_two_iff` and `pointConst_two` (Corollary 3.8), not from the Dirichlet
  integral.
