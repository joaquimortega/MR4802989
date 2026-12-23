# Notebook
Mistakes, clarifications and simplifications found while formalizing O. F. Brevig, A. Chirre, J. Ortega-Cerdà, K. Seip, *Point evaluation in Paley–Wiener spaces*, J. Anal. Math. 153 (2024), 595–670. Page and equation numbers are those of the journal. All the numbered results of the paper are true as stated, except Theorem 8.6 (A.1). The proof of Lemma 4.4 does not cover `p=1` (A.7), where the lemma is not used; we do not know a counterexample. The independent audits are in `reviews/`.

## A. Mistakes
1. **Theorem 8.6, (8.12), pp. 660–661, is false.** It says that `∑ 1/(|φ_p(μ_n)|^p n²) < ∞`. This fails for every `1 < p < ∞`: the midpoints `μ_n` are separated, so `∑|φ_p(μ_n)|^p < ∞` by the theorem of Plancherel and Pólya, and by the Cauchy–Schwarz inequality `∑ 1/n` would converge. For `p=2` the terms tend to `π²`. The slip is on p. 660: `‖e_n‖²` is comparable to `μ_n²|φ_p(μ_n)|^p`, not to `|φ_p(μ_n)|^p`, since `e_n(z)=zφ_p(z)/(z-t_n)`.
   *Correction.* `∑ 1/(|φ_p(μ_n)|^p n⁴) < ∞`, with the same proof. The comment after the theorem (that (8.5) only says that the terms tend to 0) is right with `n⁴`. Both facts are formalized (`IsExtremal.summable_midpoint`, `IsExtremal.not_summable_midpoint`).
2. **Theorem 7.5, pp. 651–652.** The proof applies Theorem 2.4 (which needs real zeros) and Lemma 7.2 (b) (which needs `‖f‖_∞=|f(0)|`) to "an even function whose zeros are all real". For an extremal function *among the even functions* neither property is known. *Correction.* Use the function `f(x)=φ_{2p}(x/2)φ_{2p}(-x/2)` of the proof of Corollary 7.4: it is even, its zeros are real, `f(0)=‖f‖_∞=1` and `‖f‖_p^p≤2/C_{2p}`.
3. **Lemma 5.3, p. 631.** For `f(y)=cos πy/(1-4y²)` the paper uses `f''≤0` on `[0,3/2]`. It is false: `f''` changes sign at `y=0.8102…`, and `f''(1.4)=1.17…`. The lemma is true. *Correction.* `f(y)=∏_{n≥1}(1-y²/(n+½)²)`, so `yf'(y)/f(y)` is decreasing. In the formalization each factor of the quotient of the two products is decreasing in `α`.
4. **Lemma 8.4, p. 658.** The point `x_n` must be a point where `|ω|` is *minimal*, not maximal; and the set where `dist(x,Z(φ_p))≥σ/2` can be a null set: use `σ/4`.
5. **Lemma 4.1, p. 617.** In the proof the zero `ξ-η` can have multiplicity larger than one, and then one factor `1-y²/η²` is not enough. *Correction.* Group the zeros symmetrically, `ηj≤±(t-ξ)<η(j+1)`. This gives the lemma with the better constant `(2/π)^{2m}`, without the factor `3/4`.
6. **Theorem 2.4, (2.2), p. 604.** The representation misses a factor `e^{iaz}`, `a` real, for instance for `f(z)=e^{iπz/2}sinc²(πz/4)`. The theorem is true, because this factor changes neither the zeros nor `|f|` on the real line, and `e^{-iaz}f` has again type at most `π`.
7. **Lemma 4.4, p. 622.** It is stated for `1≤p<∞`, but the proof uses Lemma 4.3, which needs `p>1`; for `p=1` the maximum point `ξ_n` is not defined. It is used only for `p>1`. In Theorem 8.6 it is used for all `n`, not only when `τ_n` is the largest of three gaps. *Correction.* State it for gaps `τ_{n±1}≤Kτ_n`, with a constant that depends on `K`; the proof is the same.
8. **Lemma 3.2, `p=1/2`, pp. 608–609.** The gain is `cε²log(1/ε)`, with an error `O(ε²)`; the paper has `ε` in both places. The conclusion is the same.

## B. Clarifications and misprints
1. Lemma 5.2, pp. 629–631: the power `p` of `‖ψ‖_∞` is missing in five places.
2. Lemma 3.1, p. 607: the factor `p` is missing in the expansion of `F(ε)`. Off the sets `E_j` the function `εr` is bounded, but not small, so the error term needs dominated convergence.
3. Theorem 1.3 (a), p. 650: it is used that `p↦C_p` is increasing. Proof: `‖φ_p‖_∞=φ_p(0)=1`, so `‖φ_p‖_r^r≤‖φ_p‖_p^p` for `p<r`.
4. Lemma 4.3, pp. 620–622: "lower bound for the right-hand side of (4.12)" is for the left-hand side. For `n=1` one needs `t_1≥σ`, so that `0` is not in the interval that is used; the separation of `±t_1` gives only `2t_1≥σ`. Replace `σ` by a smaller number.
5. Theorem 1.4 (b), p. 619: in the last display the integral is over `ℝ∖I_j`.
6. Theorem 3.10 for `p=1`, p. 613: the paper understands the last norm as the norm of a functional on `𝒮∩L¹`. It is enough to take the norm of `f↦f(0)-(Φ*f)(0)` on `PW^1`, which is not larger; the formalization has this form.
7. Case `2<p<3` of Theorem 1.1, (iii), p. 641: `ξ_{k+1}` instead of `ξ_k` in the left-hand sides.
8. After Theorem 7.6, p. 653: `γ=0.935` gives only `c_0≥1.1393745`. The printed bound `1.1393830` is right, and it is obtained for `γ=0.9325` (our computation, in floating point).
9. Section 3.3, p. 615: the differential operator that commutes with the concentration operator is `d/dx(1-x²)d/dx-c²x²`.
10. Section 3.3, p. 615: `λ_0(c)=(2c/π)R_{0,0}²(c,1)`. For `c=2` this gives the value `0.880560` of Table 1; the printed formula gives `2.17`.
11. Pages 618 and 655: "since `φ` has exponential type `π`, `t_n/n→1`" is a theorem of Levinson. On p. 618 it gives (4.5): start from a small gap and move to a neighbouring gap while it is smaller; this never turns back, and since `t_n/n→1` it stops, far from the origin. On p. 655 only `t_{n+2}≤2t_n` for large `n` is needed. The formalization avoids the theorem in both places; see C.4 and C.7.
12. Theorem 8.5, p. 660: axiom (H1) needs an argument. If `f(w)=0` and `f_k→f`, `f_k∈PW^p∩L²(m_p)`, replace `f_k` by `f_k-(f_k(w)/φ_p(w))φ_p`.
13. Theorem 5.1 (b), p. 627: the proof uses `t_n≥√2/π=0.450…` although part (a) gives `t_n≥1/2`. This is not a mistake.
14. Theorem 3.6: the implication `⇐` includes `φ(0)=1`, which the paper does not say; take `f(z)=conj φ(conj z)`.

## C. Simplifications and changes in the proofs
1. *Theorem 2.4.* Only one half-plane is used, with the regularizing factor `((e^{2iηz}-1)/(2iηz))²` and `η→0`. The theorem on Carleson measures for `H¹` and the theorem of Plancherel and Pólya are not needed.
2. *Lemma 3.4, (7.6), (7.7).* One Fourier series gives `f'(x)sin θ-πf(x)cos θ=∑c_n f(x+n-θ/π)`, `∑|c_n|=π`. So `f'²+π²f²≤π²‖f‖_∞²`, and Bernstein's inequality and Riesz's formula are the case `θ=π/2`.
3. *Section 3.3.* We do not use prolate spheroidal functions. The Hilbert–Schmidt norms of the even and of the odd part of the kernel give upper bounds of `λ_0` that are enough: `0.8595`, `0.8813`, `0.8973` for `0.858991`, `0.880560`, `0.896107`.
4. *Theorem 1.4 (b).* A direct proof with an explicit constant; the choice (4.5) of a sequence of pairs is not needed.
5. *Theorem 1.5 (b).* The integral `A` of Lemma 5.2 is not computed numerically: the quotient `𝒢_α(1-x)/𝒢_α(x)` divided by its value for `α=1` is increasing in `x`, and this bounds `A` by an integral with logarithms.
6. *Theorem 1.1.* The algorithm of Section 6 (Rules 1–5, two cases) is replaced by two inequalities for the tails of the integral of `K_+²`, which are proved together by induction. The gluing of Lemma 6.6 is the main tool, as in the paper.
7. *Lemma 8.3 for `1/2≤p<1`.* `t_{n+2}≤2t_n` follows from Harnack's inequality for `π|Im z|-log|φ(z)|`, without the theorem of Levinson.
8. *Lemma 7.1.* Binet's formula is replaced by the series `log Γ(x)-(x-½)log x+x-½log 2π=∑_{n≥0}((x+n+½)log(1+1/(x+n))-1)`, whose terms are convex and decreasing.
9. *Lemma 7.3.* Applying the Cauchy–Schwarz inequality on the whole line gives half of the constant of the paper.
10. *Theorem 1.3 (a).* The chain of divisors is not needed: one `K` with `2K C_{1/K}≥c_0-ε` is enough.
11. *Theorem 8.1.* Dominated convergence, with `||a+b|^p-|a|^p|≤C|b||a|^{p-1}` for `p≤1`, instead of the expansion with an error `O(ε^{p+1})`. Lemma 8.2 is not needed for it.
12. *Lemma 8.4.* The theorem of Duffin and Schaeffer is not needed: `ωφ_p^k` is in `L²` for `2k≥p`, so `ω` has polynomial growth off the real axis, and it is a polynomial by the theorem of Phragmén and Lindelöf.
13. *Lemma 4.2.* The points need not be distinct: it is enough that every bounded interval contains finitely many, with repetitions.
14. *Lemma 4.4.* Lemma 4.1, the inequality of the arithmetic and geometric means, and the Beta function are not needed: there is a pointwise bound of `Ψ_{n+1}` by `Ψ_n(μ_n)`, and `Ψ_n≥cΨ_n(ξ_n)` near `ξ_n`, because the logarithmic derivative of `Ψ_n` vanishes at `ξ_n` and is bounded there. The cases `ξ_n>μ_n` and `ξ_n<μ_n` are the reflection of each other.
15. *Theorem 1.2, upper bound.* When `‖f''‖_∞` is close to `π²`, counting the points where `|f|` is close to `1` is replaced by one inequality. If `|f'(x_0)|>π-η`, the formula of M. Riesz (7.7) at `x_0` gives a point `x_0+n+½` outside `(-1,1)` where `|f|≥1-2η`.
16. *Corollary 7.4.* `2ab≤a²+b²` is enough in place of the Cauchy–Schwarz inequality.
17. *Theorem 8.6, corrected.* Near a zero `a` of `φ_p`, Lemma 4.1 for `φ_p(x)/(x-a)` compares its value with its mean over a neighbourhood. The maximum of `Ψ_n` is not needed.
