# Griffiths, *Introduction to Quantum Mechanics* (3rd ed.) in Lean 4

A Lean 4 + Mathlib formalisation of D. J. Griffiths and D. F. Schroeter,
*Introduction to Quantum Mechanics*, 3rd edition (Cambridge, 2018).

* `GriffithsQuantum/Core/` — shared framework (wave mechanics, probability,
  abstract Hilbert-space formalism, postulates).
* `GriffithsQuantum/ChNN/` — one file per section of the book, plus
  "Further Problems" files.
* `CONVENTIONS.md` — how statements are written, checked and committed.
* `COVERAGE.md` — item-by-item status (proved / statement only / skipped).
* `errata/` — the publisher's known errata and `unlisted_errata.tex`, the
  errata discovered during formalisation that are not on the known list.

## Building

```bash
lake exe cache get   # download prebuilt Mathlib
lake build
```

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`.
