# Final review rv2: trusted file and documents

## Summary

The 38 statements of `PointEvaluationChallenge.lean` agree with the paper in ranges of `p`, constants, inequalities,
index shifts and Fourier normalisation. I found no false statement and no vacuity through junk values. The errata of
section A of the notebook are real errors or real gaps of the paper.

The problems are in what the documents claim, and in two facts that the trusted file leaves out.
Findings: 1 major, 6 minor, 7 remarks. I did not run Lean; claims about the build, the linters and the axioms were
not re-run (I read `comparator/last_run.log`, and a text search found no `sorry`, `axiom` or `native_decide` in
`PointEvaluation/`).

## Findings

### Major

**M1. README overclaims: Lemma 4.4 is not proved as stated.**
Place: `README.md`, "What is proved" (also `formalization.yaml`, "Proved here" and "Different from the paper").
The README says that all the lemmas of Sections 1–8 are proved with complete proofs, and names Theorem 8.6, the
numerics and Lemmas 6.4–6.6 as the only exceptions. Lemma 4.4 (p. 622) is stated for `1 ≤ p < ∞`, and
`IsExtremal.exists_psiFun_le_midpoint` needs `1 < p`. Only `blueprint/README.md` and the notebook (A.7) say so.
Correction: add "Lemma 4.4 is proved for `p > 1`, the range in which it is used" to both files.

### Minor

**m1. The trusted file does not state that the zeros are real.**
Place: Challenge, Theorem 1.4 (a)–(c) (`realZeros`), and `comparator/config.json`.
"The zeros of φ are all real" is the first assertion of Theorem 1.4 (and of Lemma 3.2). Without it the three
statements speak only about the real zeros. The docstring points to `IsExtremal.im_eq_zero_of_apply_eq_zero`, which
exists in `Variation.lean` but is not checked by the comparator. The README table and `formalization.yaml` do not
list it either.
Correction: add it to the challenge, the README table and the yaml.

**m2. The trusted file does not show that `IsZeroSeq` can be satisfied.**
Place: Theorems 5.1 (b), 1.5 (a), (b), Corollary 6.1, `summable_midpoint`, `not_summable_midpoint`.
All have the hypothesis `IsZeroSeq φ t`. The existence of `t` is `IsExtremal.exists_zeros` (`Convex.lean`, `p ≥ 1`),
so the statements are not vacuous, but a reader of the challenge cannot see it.
Correction: add `IsExtremal.exists_zeros` to the challenge.

**m3. Wrong entry in the README table: Lemma 2.3.**
`two_mul_integral_normSq_mul_sinc` is formula (2.1). Lemma 2.3 (p. 603, the solutions of (1.6) are real on `ℝ`) is
`IsExtremal.im_ofReal_eq_zero`.
Correction: list that theorem for Lemma 2.3, and label the other one (2.1).

**m4. Stale or dead references.**
- `README.md`, "Checks": `blueprint/QUALITY_PASS.md` does not exist.
- `formalization.yaml`, `status.scope`: "About 15500 lines in PointEvaluation/ (22 files)". There are 32 `.lean`
  files with about 24600 lines.
Correction: add the file or delete the sentence; update the numbers.

**m5. "Not formalized" is incomplete for Section 9.**
Place: `blueprint/README.md`; also the summaries in README and yaml ("conjectures, and an asymptotic formula").
Section 9 also proves things that are neither conjectures nor (9.2):
- the statement before Conjecture 9.11 (p. 664) that the uniqueness-set property "has been verified for p ≥ 2"
  by Lemma 8.4;
- Section 9.4 (pp. 667–669): for `p = 2(k+1)` an even admissible solution of the convolution equation is a multiple of `φ_p`, and
  there is no real even solution for odd `n`.
I found no Lean theorem for either.
Correction: add both to the list.

**m6. Notebook, first paragraph: "Lemma 4.4 for p = 1" is not shown to be false.**
"All the numbered results of the paper are true as stated, except Theorem 8.6, and Lemma 4.4 for p=1 (A.7)".
A.7 shows only that the proof does not cover `p = 1`: it uses Lemma 4.3, and the maximum need not be an interior
point. No counterexample is given. (With a supremum in place of `Ψ_n(ξ_n)`, separated zeros and bounded gaps make
the inequality expected for `p = 1` too.)
Correction: "except Theorem 8.6. The proof of Lemma 4.4 does not cover p = 1, where it is not used."

### Remarks

**r1. Notebook B.6 is already in the paper.** Page 613, before Theorem 3.10, says that for `p = 1` the norm is that of
a (possibly unbounded) linear functional on `S ∩ L¹`. What is new is only the choice of `PW^1` as domain (which
gives a stronger statement, since that norm is not larger). Say so in B.6, and in the sentence that `fixed/` inserts,
which now repeats the paper.

**r2. Notebook B.11 is inexact for p. 618.** There `t_n/n → 1` is used to get (4.5) (the neighbouring gaps are at least
`δ_j`), not `t_{n+2} ≤ 2t_n`; and `t_n/n → 1` does not give (4.5). It follows from Theorem 1.4 (a): inside a finite
cluster, move to a smaller neighbouring gap until none is smaller. C.4 avoids the step. The remark "only
`t_{n+2} ≤ 2t_n` is needed" fits p. 655 only.

**r3. Notebook B.4.** "For n = 1 one needs t_1 ≥ σ": say why one may assume it (the separation of `±t_n` gives only
`2t_1 ≥ σ`; replace `σ` by `min(σ, t_1)`).

**r4. README table, row "Theorem 8.1, Lemmas 8.2, 8.3, (8.4), (8.5)".** (8.4) and (8.5) are proved, in
`IsExtremal.exists_infDist_le_of_one_le` and `IsExtremal.tendsto_infDist_div`, but these names are missing. Also
missing: Lemma 7.1 (a), `norm_gammaFun_le_left`; the `p = 1` case of Theorem 3.10, `pointConst_rpow_le_of_dual`
(the comparator checks only `p > 1` and not the lower bound of (3.11)).

**r5. Lemma 5.3.** `ratioFun_antitoneOn_left/right` exclude `α(1-x) = 1/2` and `αx = 1/2`, where Lean's `0/0 = 0`
replaces the continuous value. The docstring of the first says so; the list of differences does not.

**r6. Theorem 8.5 in the trusted file.** `dBSpace` is a `Set`, and no checked statement says that it is closed under
sums and multiples (`dBSpace_add_smul_mem` does). Adding it would make "B_p is a de Branges space" complete.

**r7. "for every p" for the divergence of (8.12).** The docstring of `not_summable_midpoint`, the README and the
blueprint say "for every p"; the theorem is for `p ≥ 1`. This covers the range `1 < p < ∞` of Theorem 8.6, so write
"for every p in the range of the theorem".

## Checked and found right

### Trusted file
- All 38 statements against the paper: Lemma 2.1, `C_2 = 1`, Theorems 1.1, 1.2, 1.3, 1.4, 1.5, 2.2, 2.4, 3.6, 3.10
  (`p > 1`), 5.1 (b), 7.5, 7.6, 8.1, 8.5, 8.6, Lemmas 3.2, 3.5, Corollaries 3.7, 3.9, 6.1, 7.4.
- Junk values. `pointConst` cannot be 0 without contradicting the statements themselves: `C_2 = 1` with monotonicity,
  `c_0 ≥ 1.13`, and Lemma 2.1 give `C_p > 0` for all `p`. So the upper bounds, `smallPConst` and its inverse are not
  vacuous. Junk integrals on the right sides of Theorems 7.5 and 7.6 could only make the statements stronger.
  `0^(p-2) = 0` in `dualFun` and `dBMeasure` occurs on a null set.
- Theorem 2.4: the sign and the variable `|x| - n(x)` agree with the two sums of the paper; the integrand is
  absolutely integrable.
- Index shifts: `t 0 = t_1`; the weight `(n+1)^4` belongs to the midpoint of `t n`, `t (n+1)`.
- Fourier: band `|ξ| < π` of the paper is `|ξ| < 1/2` for `𝓕`; the test-function form of Corollary 3.9 is right.
- `dBSpace` is the closure of the paper, given `dBSpace_complete`.
- `config.json` lists the 38 names, and the last log ends with "Your solution is okay!".

### Notebook
- A.1: p. 661 has `n²` (page image); divergence argument, limit `π²` for `p = 2`, and the slip on p. 660 are right.
- A.2: the proof on p. 651 uses properties that are not known for extremals among even functions.
- A.3: `f''(0.8102) ≈ 0`, `f''(1.4) = 1.17` (computed).
- A.4: the printed `max` must be `min`; `σ/4` gives a set of positive measure.
- A.5: the multiplicity gap is real and the symmetric grouping gives `(2/π)^{2m}`.
- A.6: the example is a counterexample to (2.2), not to Theorem 2.4.
- A.7: the gap in the proof is real (but see m6). A.8: the gain is `ε² log(1/ε)`.
- B.1 (five places, pp. 629, 631), B.2, B.3, B.5, B.7 (page image), B.9, B.10 (page image), B.12, B.13, B.14.
- B.8: computed `1/F(0.935) = 1.13937449`, `1/F(0.9325) = 1.13938303`.
- C.3 constants agree with `Prolate.lean`; C.9 is right.

### Other
- Lean, Mathlib and Tau Ceti versions in the README agree with `lean-toolchain` and `lake-manifest.json`.
- The page numbers of the notebook that I sampled (604, 613, 615, 618, 619, 622, 641, 653, 655, 661) are right.
- Numbering (8.4), (8.5), (8.12) agrees with the printed paper.

## Outcome (coordinator)
All the findings were applied, with one exception. **r2**: `t_n/n → 1` does give (4.5) on p. 618: start from a small gap and move to a neighbouring gap while it is smaller; the walk never turns back, and the limit forces it to stop, far from the
origin. So the paper is right, and note B.11 of the notebook, which was inexact, was corrected. **r1**: the sentence was removed from the corrected paper. **m1, m2, r4, r6**: four theorems were added to the challenge file (42 in total). **m4**: the file and the numbers are updated with the last version.
