# M05 — Consequences of convexity  (`Convex.lean`)
Paper: Section 3.2. Depends on: M01, M02, M04. `1 ≤ p < ∞`; `Φ = dualFun p φ`; `|Φ| = |φ|^{p-1}/‖φ‖_p^p`.

**Uniqueness.** *`p > 1`*: if `φ ≠ ψ` are extremal, `(φ+ψ)/2 ∈ PW^p` has value 1 at 0, and `|(a+b)/2|^p ≤ (|a|^p+|b|^p)/2`, strict for `a ≠ b` (`strictConvexOn_rpow` and the triangle inequality; `φ, ψ` are real on `ℝ`). `φ ≠ ψ` at a point of `ℝ`, so on an open interval; the integral is strictly smaller. Contradiction.
*`p = 1`* (the paper quotes [20], [5], [13]): `χ = (φ+ψ)/2` is extremal and `|φ+ψ| = |φ|+|ψ|` a.e., so everywhere on `ℝ` (continuity): `φψ ≥ 0` on `ℝ`. At a zero `t` of `φ` (real and simple, M04) `φ` changes sign, so `ψ(t) = 0`. By symmetry the zeros agree, all simple. `exists_eq_mul_exp_mul`: `ψ = e^{az}φ` (value 1 at 0), `a` real (both real on `ℝ`; look at `x` with `φ(x) ≠ 0` near 0). If `a ≠ 0`, `χ = φ(1 + e^{az})/2` vanishes at `iπ/a`, not real: contradiction with Lemma 3.2 for `χ`. So `a = 0`.
**Even**: `comp_neg` and uniqueness. **`existsUnique_isExtremal`**: with `exists_isExtremal`.
**`exists_zeros`**: the zeros are real, simple, symmetric, not 0, and finite in number on bounded sets. There are infinitely many positive ones: otherwise by `hasProd…`/(H) `φ` is a polynomial, not in `L^p` and nonzero. `t = Nat.nth`-type enumeration of an infinite, locally finite set of positive reals (`Nat.orderEmbeddingOfSet` does not apply; use e.g. `exists_strictMono_…`/`Set.Infinite` with `t (n+1) = sInf {zeros > t n}`). Then `hasProd_one_sub_sq_div_sq`.

**`integrable_mul_dualFun`**: Hölder, `|f| ∈ L^p`, `|φ|^{p-1} ∈ L^{p/(p-1)}`; `p = 1`: `|φ|^{0} = 1` off a null set.

**Theorem 3.6.** ⇐: for `f(0) = 1`, Hölder: `1 ≤ ∫|f||φ|^{p-1}/‖φ‖_p^p ≤ ‖f‖_p/‖φ‖_p`, so `‖φ‖_p ≤ ‖f‖_p`. It remains `φ(0) = 1` (not said in the paper): take `f = φ*`; on `ℝ`, `φ* = conj φ`, so `conj φ(0) = ∫|φ|^p/‖φ‖_p^p = 1`.
⇒: let `g ∈ PW^p` be real on `ℝ`, `g(0) = 0`, `N(ε) = ∫|φ + εg|^p`, minimum at 0. `||a+εb|^p - |a|^p| ≤ p|ε||b|(|a|+|b|)^{p-1}` for `|ε| ≤ 1` (mean value), integrable by Hölder; the quotient tends to `p|φ|^{p-2}φ g` where `φ ≠ 0`. So `∫|φ|^{p-2}φ g = 0`. For real `f` take `g = f - f(0)φ`; `∫|φ|^{p-2}φ² = ‖φ‖_p^p`. For general `f`: `f = u + iv`, `u = (f+f*)/2`, `v = (f-f*)/(2i)`.

**Corollary 3.7.** For `0 < ε < 1/2`, `F_ε(z) = z² sinc²(πεz) φ((1-2ε)z) = sin²(πεz) φ((1-2ε)z)/(πε)²` is in `PW^p`, `F_ε(0) = 0`: by 3.6 `∫F_ε|φ|^{p-2}φ = 0`. Suppose `∫x²|φ|^p < ∞`. Let `u(x) = |x|^{2/p}|φ(x)|∈ L^p`, `v = |x|^{2(p-1)/p}|φ|^{p-1} ∈ L^{q}`. Write `φ_ε(x) = φ((1-2ε)x)`: `|x|^{2/p}φ_ε(x) = (1-2ε)^{-2/p} w((1-2ε)x)`, `w = |x|^{2/p}φ ∈ L^p`; dilations are continuous in `L^p`, `1 ≤ p < ∞` (density of `C_c`; or Tau Ceti/Mathlib), so `|x|^{2/p}φ_ε → w` in `L^p`; and `sinc² ≤ 1`, `→ 1` pointwise. So `0 = ∫F_ε|φ|^{p-2}φ → ∫x²|φ|^p > 0`. Contradiction. (For `p = 1`, `v = 1`.)

**Corollary 3.8.** `sinc π·` is extremal: value 1 at 0 and `∫sinc² = 1 = 1/C_2` (M01). Uniqueness. An entire function is determined by its values on `ℝ`.

**Approximation lemma** (A). For `f ∈ PW^p` there are Schwartz functions `f_n`, restrictions of entire functions of `PW^p`, with `supp f̂_n` in a compact subset of the open band, `f_n(0) → f(0)`, `f_n → f` in `L^p`. Take `f_n(x) = f((1-ε)x) κ(εx/2)`, `κ` Schwartz, `κ(0) = 1`, `supp κ̂` in a small ball, `κ ≥ 0`, `κ ≤ 1` (e.g. `κ = |η|²`-type, or a square of an inverse Fourier transform). `f((1-ε)·)` is bounded with all derivatives (`deriv_mem_paleyWienerLp`), so the product is Schwartz; type `≤ (1-ε)π + cε < π`; convergence by continuity of dilations and dominated convergence.

**Corollary 3.9.** ⇒: a Schwartz `f` with `supp f̂` compact in the open band is the restriction of a function of `PW^p` (`exists_mem_paleyWienerLp_ae_eq_of_isVanishingOn`, or directly the inversion formula); 3.6. ⇐: by (A) and Hölder the formula extends to `PW^p`; 3.6.

**Theorem 3.10.** `pointConst_rpow_le_of_dual`: lower bound, (1.1) with `f = φ`. Upper: `|f(0)| ≤ |∫Φ(x)f(-x)dx| + D‖f‖_p ≤ ‖Φ‖_q‖f‖_p + D‖f‖_p`, `‖Φ‖_q = 1/‖φ‖_p` (`p = 1`: `‖Φ‖_∞ ≤ 1/‖φ‖_1`); then `pointConst_le`. This is the interpretation of the paper for `p = 1` (E16: the functional `φ₂ - Φ*φ₂` is defined on `PW¹`, not on all of `S`).
`pointConst_rpow_le_eLpNorm`: if the norm `D` is infinite, nothing to prove. For `f` as in (A), `f ∈ PW²` and `φ₂ * f = f` (`integral_mul_sinc` translated), so by Fubini (`Φ ∈ L^q`, `φ₂ ∈ L^p`, `f ∈ L¹`) `((φ₂ - Φ*φ₂) * f)(0) = f(0) - (Φ*f)(0)`, and Hölder gives the hypothesis of the first theorem for these `f`; both sides are continuous for `f ↦ (f(0), f ∈ L^p)`, so (A) gives it for all `f ∈ PW^p`.
Not formalized: (3.12) (Hausdorff–Young) and the remarks after Corollary 3.7.
