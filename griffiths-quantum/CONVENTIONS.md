# Formalisation conventions

This project formalises *Introduction to Quantum Mechanics* (3rd ed.) by
D. J. Griffiths and D. F. Schroeter in Lean 4 + Mathlib (v4.36.0).

Book PDF page numbers: PDF page = book page + 8 for Part I (Chapters 1–6) and
PDF page = book page + 6 for Part II (Chapters 7–12 and the Appendix).

## Layout

```
GriffithsQuantum/
  Core/            shared framework (wave mechanics, probability, Hilbert space,
                   postulates, constants) — later moved to /quantum
  Ch01/ … Ch12/    one file per section, e.g. Ch02/Sec02_InfiniteSquareWell.lean
  Ch02/Problems_A.lean …   "Further Problems" chunks
  Appendix/        Appendix A (linear algebra)
```

Each file starts with `import Mathlib` and/or `import GriffithsQuantum.Core.*`
(and may import earlier chapters' modules if they are already built). Use
`namespace Griffiths.ChN` (e.g. `Griffiths.Ch2`) for section content and
`namespace Griffiths.ChN.ProblemN_M` for each problem (e.g.
`Griffiths.Ch2.Problem2_4`). Core lives in `namespace Quantum`.

Always put `noncomputable section` after the imports and `open Complex`,
`open scoped ComplexConjugate InnerProductSpace` etc. as needed.

## What to formalise

For every section: the definitions introduced, every numbered equation that is
a mathematical claim, the worked Examples, and the Problems located in that
section. Each declaration gets a docstring citing the book:

```lean
/-- Griffiths Eq. (2.30): the stationary states of the infinite square well are
orthonormal, `∫₀ᵃ ψₘ ψₙ dx = δₘₙ`. -/
theorem infiniteWell_orthonormal ...
```

Physical constants (`ħ`, `m`, `a`, `ω`, …) are real variables with positivity
hypotheses (`(hħ : 0 < ħ)`). Wave functions are `ℝ → ℂ` (time independent) or
`ℝ → ℝ → ℂ` (`Ψ x t`). Use the Core definitions (`Quantum.TISE`,
`Quantum.hamiltonian`, `Quantum.stationaryState`, `Quantum.expect`,
`Quantum.variance`, `Quantum.IsHermitian`, …) whenever they fit.

### Faithfulness rules (important)

* **Never weaken a statement to make it provable.** Do not add hypotheses that
  assume the conclusion, do not replace the claim by `True`, and do not prove a
  special case while claiming the general one. If you prove only a special case,
  say so in the docstring.
* Hypotheses that are standard regularity/integrability side conditions
  (differentiability, integrability, decay at infinity) are fine; state them
  explicitly.
* If a result cannot be proved with reasonable effort (missing Mathlib
  infrastructure: spherical harmonics, scattering asymptotics, numerical
  solutions, …), formalise the **statement only** as a proposition:

  ```lean
  /-- Griffiths Eq. (10.12) (statement only; proof needs …). -/
  def partialWaveExpansion_statement : Prop := ∀ …, …
  ```

  This type-checks the claim without proving it. Record it as `statement` in
  your coverage report.
* Purely numerical problems ("use a computer…") and discursive questions
  ("explain…", "comment…") may be skipped; record them as `skipped` with a
  reason. Exact closed forms that the numbers come from should still be proved
  when possible.
* If the book's claim is **false** as printed (wrong sign, factor, index,
  hypothesis), formalise the corrected version, add a docstring note
  `ERRATUM CANDIDATE: …`, and report it (see below).

### Forbidden

`sorry`, `admit`, `axiom`, `native_decide`, `set_option ... in` hacks that
disable checking, editing files that are not yours (in particular Core files
during chapter work). `set_option maxHeartbeats 400000 in` before a heavy
declaration is allowed.

## Checking and committing

* Compile a file: `scripts/check.sh GriffithsQuantum/Ch02/Sec02_InfiniteSquareWell.lean`
  (prints errors; ends with `CHECK OK` or `CHECK FAILED`).
* **Commit after every completed proof** (the file must compile with no
  `sorry`):

  ```bash
  scripts/commit-proof.sh "Ch02 §2.2: prove orthonormality of infinite-well states (Eq. 2.30)" \
      GriffithsQuantum/Ch02/Sec02_InfiniteSquareWell.lean
  ```

  The script refuses files that do not compile or contain `sorry`. So keep the
  file sorry-free: develop a new theorem at the end of the file, and if the
  proof is not finished yet, either keep working, or turn it into a
  `_statement : Prop` definition, or comment it out, before committing.
* Never run `git add -A`, `git commit` directly, `git push`, `git reset`,
  `git checkout`, `git stash` — other agents are working in the same tree.

## Lean/Mathlib tips

* Mathlib's inner product `⟪x, y⟫_ℂ` (needs `open scoped InnerProductSpace`) is
  conjugate-linear in the **first** argument, like Griffiths' `⟨f|g⟩`.
* Useful lemmas: `integral_gaussian`, `integral_sin_sq`, `integral_cos_sq`,
  `integral_sin_pow`, `intervalIntegral.integral_comp_mul_deriv`,
  `integral_rpow_mul_exp_neg_mul_rpow`, `Real.Gamma_nat_eq_factorial`,
  `integral_sqrt_one_sub_sq`, `Complex.exp_add`, `Complex.ext_iff`,
  `Complex.normSq_apply`, `HasDerivAt.mul`, `HasDerivAt.cexp`,
  `HasDerivAt.comp`, `hasDerivAt_id`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`.
* Tactics: `simp`, `ring`, `field_simp`, `norm_num`, `linarith`, `nlinarith`,
  `positivity`, `fin_cases`, `ext i j`, `Matrix.mul_apply`, `Fin.sum_univ_two`,
  `push_cast`, `linear_combination`, `fun_prop`, `exact?`, `apply?`.
  Use `exact?`/`apply?` to discover lemma names, then paste the result.
* Concrete matrices: `!![a, b; c, d]`; prove matrix identities with
  `ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring`.
* For complex-number identities: `Complex.ext_iff`, `simp [Complex.ext_iff]`
  then `constructor <;> ring`, or `push_cast; ring`.
* Search Mathlib sources with
  `grep -rn "theorem integral_sin" .lake/packages/mathlib/Mathlib | head`.

## Coverage and errata reporting

Every agent returns a coverage list (item id such as `Eq 2.30`,
`Example 2.2`, `Problem 2.4(b)`; status `proved` / `statement` / `skipped`;
the Lean declaration names; a note) and any erratum candidates (location,
what the book says, what is correct, how the formalisation exposed it).
Known errata are listed in `errata/known_errata.md`; do not report those.
