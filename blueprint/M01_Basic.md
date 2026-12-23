# M01 — The constant `C_p` and the extremal problem  (`Defs.lean`, `Basic.lean`)
Paper: (1.1), (1.2), (1.6), Lemma 2.1, Theorem 2.2, Lemma 2.3. Depends on: library only.
`PW p = paleyWienerLp π (ENNReal.ofReal p)`, `normPow p f = ∫|f|^p`, `C_p = pointConst p`, `S_p` = the set of the constants in the definition of `C_p`.

1. `integrable_norm_rpow_of_mem_PW`: `MemLp.integrable_norm_rpow` (`p ≠ 0, ∞`).
2. `S_p ≠ ∅`: `IsExpTypeLE.enorm_rpow_le_lintegral` with `z = 0`, `r = 1/(pπ)`, passed to real integrals. `S_p` is bounded below by 0, and it is closed (each condition is a closed condition on `C`), so `C_p ∈ S_p`: this is `norm_rpow_le_pointConst_mul`.
   For a point `x` apply it to `f(· + x)` (`comp_add_ofReal_mem_paleyWienerLp`, translation invariance of the integral). `pointConst_le` is `csInf_le`.
3. `pointConst_pos`: let `k` be a natural number with `kp > 1` and `s(z) = sinc(πz/k)^k` (entire: `dslope sin 0` composed; type `≤ π`; `|s(x)|^p ≤ min(1, (k/(π|x|))^{kp})` is integrable). `s(0) = 1`, so `1 ≤ C_p ∫|s|^p`.
4. `normPow_pos`: `|f|^p` is continuous, nonnegative and not zero at 0.
5. `exists_isExtremal`. Let `m = inf {∫|f|^p : f ∈ PW^p, f(0) = 1}` (nonempty by 3) and `f_n` with `∫|f_n|^p → m`. By 2, `|f_n(x)| ≤ M` for real `x`, `M` independent of `n`; so `|f_n(z)| ≤ M e^{π|Im z|}` (`IsExpTypeLE.norm_le_mul_exp_abs_im`).
   `TauCeti.montel` on `ℂ` gives a subsequence that converges locally uniformly to an entire `φ`; `φ(0) = 1`, `|φ(z)| ≤ M e^{π|Im z|}` (so the type is `≤ π`, `isExpTypeLE_of_norm_le_im`), and by Fatou `∫|φ|^p ≤ m`. So `φ ∈ PW^p` and `φ` is extremal.
6. `IsExtremal.pointConst_eq`: `1 ≤ C_p ∫|φ|^p` by 2. Conversely, `C = (∫|φ|^p)^{-1}` is in `S_p`: if `f(0) = 0` clear; if not, apply extremality to `f/f(0)`. `isExtremal_of_normPow_le`: `∫|f|^p ≥ 1/C_p` if `f(0) = 1`.
7. `norm_ofReal_le_one`: `|φ(x)|^p ≤ C_p ∫|φ|^p = 1`.
8. `pointConst_mono` (E11: used without proof in the paper). Let `φ` be extremal for `p`. `|φ| ≤ 1` on `ℝ`, so `|φ|^q ≤ |φ|^p`, `φ ∈ PW^q` and `1 ≤ C_q ∫|φ|^q ≤ C_q ∫|φ|^p = C_q / C_p`.
9. `pointConst_nat_mul_le`: the paper. For `f ∈ PW^{kp}`, `g(z) = f(z/k)^k` is in `PW^p` (`IsExpTypeLE.pow`, `comp_const_mul`), `∫|g|^p = k ∫|f|^{kp}`; so `C_{kp} ≤ k C_p`.
10. `not_isExpTypeLE`. Suppose the type is `≤ τ < π`; we may take `0 < τ`. `ψ(z) = φ(πz/τ) ∈ PW^p`, `ψ(0) = 1`, `∫|ψ|^p = (τ/π)∫|φ|^p < ∫|φ|^p`. Contradiction.
11. `im_ofReal_eq_zero` (Lemma 2.3). `φ*(z) = conj φ(conj z)` is in `PW^p` (`conj_conj_mem_paleyWienerLp`), `ψ = (φ + φ*)/2`, `ψ(x) = Re φ(x)`, `ψ(0) = 1`. If `Im φ(x₀) ≠ 0`, then `|ψ| ≤ |φ|` on `ℝ` with strict inequality near `x₀`, so `∫|ψ|^p < ∫|φ|^p` (continuous functions). Contradiction.
12. `comp_neg`: change of variable.
13. `integral_mul_sinc`. For `f ∈ PW²` write `f = paleyWienerFunction π ψ` (`mem_paleyWienerLp_two_iff`), and use `TauCeti.paleyWienerFunction_eq_integral_mul_conj_paleyWienerKernel` at `z = 0`; the kernel at 0 is `sinc πx` up to the normalization of Tau Ceti. (Other proof: polarization of `hasSum_norm_sq_lattice_of_mem_paleyWienerLp_two`.)
14. `pointConst_two`: `≤` by 13, Cauchy–Schwarz and `∫ sinc²(πx) dx = 1`; `≥` with `f(z) = sinc πz`, `f(0) = 1`. The integral is `integral_norm_paleyWienerKernel_ofReal_sq`, or 13 with `f = sinc π·`.
15. `two_mul_integral_normSq_mul_sinc`: for `f ∈ PW⁴`, `g(z) = f(z/2) f*(z/2) ∈ PW²` (`mul_mem_paleyWienerLp`), `g(x) = |f(x/2)|²`; 13 and `x = 2u`.
16. `pointConst_four_le`. Let `s₊ = max(sinc 2πx, 0)`. By 15 and Cauchy–Schwarz `|f(0)|⁴ ≤ 4 ∫|f|⁴ ∫ s₊²`. `∫ sinc²(2πx) = 1/2`; `sinc 2πx < 0` on `(k + 1/2, k + 1)`, `k ≥ 0`, and symmetric, and there `x ≤ k + 1`:
    `4∫s₊² ≤ 2 - 2 Σ_k ∫_{k+1/2}^{k+1} sin²(2πx)/(π²(k+1)²) dx = 2 - 2 Σ_k 1/(4π²(k+1)²) = 2 - 1/12` (`hasSum_zeta_two`).

## Implementation notes
All 19 theorems of `Basic.lean` are proved. Differences from the plan:
* 2: nonemptiness of `S_p` uses `enorm_rpow_le_lintegral` with `r = 1` (the value of the constant is irrelevant).
* 3: no `dslope` is needed. With `K` the reproducing kernel of `PW^2` at 0 (`sinc πz`) and `k > 2/p`,
  `z ↦ K(z/k)^k` is in `PW^{2/k} ⊆ PW^p`. The private lemma `comp_div_pow_mem` (power trick) serves 3 and 9.
* Public helpers also used by later modules: `continuous_norm_rpow`, `normPow_nonneg`, `kernel_ofReal`,
  `kernel_mem`, and `comp_neg_mem_PW` (`PW^p` is stable under `z ↦ -z`), which serves 12 and M06.
* Cauchy–Schwarz is `TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq`.
* 4: `normPow_pos` follows from the inequality of 2, not from continuity.
* 13: the reproducing property of Tau Ceti (`paleyWienerFunction_eq_integral_mul_conj_paleyWienerKernel`).
* 16: `∫ min(sinc 2πx, 0)² ≥ 1/48` is proved first for the intervals `[-N, N]` and then by the limit in `N`.
* `IsExtremal.comp_neg` does not need `0 < p` (change of variable only): the hypothesis was removed.
