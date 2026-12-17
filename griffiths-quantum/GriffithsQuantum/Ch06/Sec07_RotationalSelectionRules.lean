import Mathlib

/-!
# Section 6.7 — Rotational Selection Rules (Griffiths & Schroeter, 3rd ed., pp. 255–262)

Selection rules for matrix elements `⟨n'ℓ'm'| Ô |nℓm⟩` of scalar and vector operators, using only how
the operators commute with the angular momentum `L̂`.

Contents (book numbering):

* §6.7.1 scalar operators: the commutators (6.40)–(6.42); the selection rules `Δℓ = 0` and
  `Δm = 0` (6.43)–(6.44); the ladder relations (6.45)–(6.46); the summary (6.47) with the
  reduced matrix element; Example 6.4 (`⟨r²⟩` for the `n = 2` hydrogen states, Eqs. (6.48)–(6.49)).
* §6.7.2 vector operators: the commutators (6.50)–(6.54) (from Eq. (6.33), Problem 6.22(a));
  the `m`-selection rules (6.55)–(6.58); the Wigner–Eckart form (6.59)–(6.61); the rule (6.62);
  Example 6.5.
* Problems 6.20–6.25 are in the namespaces `Griffiths.Ch6.Problem6_N` (below).

Conventions. Operators are `ℂ`-linear endomorphisms `H →ₗ[ℂ] H` of a complex inner product space
`H` (the Hilbert space). `L̂x, L̂y, L̂z` are symmetric (Hermitian) operators. The eigenstates
`|n ℓ m⟩` are modelled by a family `ψ : ℕ → ℕ → ℤ → H` (`n`, `ℓ`, `m`); the principal quantum
number `n` is only a label. The ladder relations (Griffiths Eqs. 4.118, 4.120 and Problem 4.21)
are hypotheses of `AngMomBasis`, and the matrix elements are `⟪ψ' , Ô ψ⟫_ℂ`. Griffiths' `⟨·|·⟩`
is Mathlib's `⟪·,·⟫_ℂ`, conjugate-linear in the first slot.

Planck's constant is a real `ħ > 0`. Quantum numbers: `ℓ : ℕ`, `m : ℤ`.
-/

noncomputable section

open Complex
open scoped InnerProductSpace ComplexConjugate

namespace Griffiths.Ch6

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Griffiths §4.3 (used in §6.7): the raising operator `L̂₊ = L̂x + i L̂y`. -/
def Lp (Lx Ly : H →ₗ[ℂ] H) : H →ₗ[ℂ] H := Lx + Complex.I • Ly

/-- Griffiths §4.3 (used in §6.7): the lowering operator `L̂₋ = L̂x − i L̂y`. -/
def Lm (Lx Ly : H →ₗ[ℂ] H) : H →ₗ[ℂ] H := Lx - Complex.I • Ly

/-- The Casimir operator `L̂² = L̂x² + L̂y² + L̂z²`. -/
def L2 (Lx Ly Lz : H →ₗ[ℂ] H) : H →ₗ[ℂ] H := Lx * Lx + Ly * Ly + Lz * Lz

/-- Griffiths Problem 4.21: `A_ℓ^m = ħ √(ℓ(ℓ+1) − m(m+1))`, the coefficient in `L̂₊ |ℓm⟩`. -/
def Aup (ħ : ℝ) (ℓ : ℕ) (m : ℤ) : ℝ :=
  ħ * Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1))

/-- Griffiths Problem 4.21: `B_ℓ^m = ħ √(ℓ(ℓ+1) − m(m−1))`, the coefficient in `L̂₋ |ℓm⟩`. -/
def Bdn (ħ : ℝ) (ℓ : ℕ) (m : ℤ) : ℝ :=
  ħ * Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) - 1))

/-- Griffiths Eqs. (6.40)–(6.42): a scalar operator `f̂` commutes with the three components of `L̂`
(Eq. (6.34) rewritten in the ladder basis). -/
def IsScalarOp (Lx Ly Lz f : H →ₗ[ℂ] H) : Prop :=
  Commute Lx f ∧ Commute Ly f ∧ Commute Lz f

/-- The angular-momentum data of Griffiths §6.7: the Hermitian components `L̂x, L̂y, L̂z` and a family
of simultaneous eigenstates `ψ n ℓ m = |n ℓ m⟩` of `L̂²` and `L̂z` with the ladder relations
(Griffiths Eqs. 4.118, 4.120 and Problem 4.21, with `ħ`). The states need not be eigenstates of any
Hamiltonian. -/
structure AngMomBasis (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ħ : ℝ) where
  /-- The Hermitian operator `L̂x`. -/
  Lx : H →ₗ[ℂ] H
  /-- The Hermitian operator `L̂y`. -/
  Ly : H →ₗ[ℂ] H
  /-- The Hermitian operator `L̂z`. -/
  Lz : H →ₗ[ℂ] H
  sx : Lx.IsSymmetric
  sy : Ly.IsSymmetric
  sz : Lz.IsSymmetric
  /-- The states `|n ℓ m⟩`. -/
  ψ : ℕ → ℕ → ℤ → H
  /-- `L̂z |nℓm⟩ = m ħ |nℓm⟩`. -/
  hLz : ∀ n ℓ m, Lz (ψ n ℓ m) = (((m : ℝ) * ħ : ℝ) : ℂ) • ψ n ℓ m
  /-- `L̂² |nℓm⟩ = ℓ(ℓ+1) ħ² |nℓm⟩`. -/
  hL2 : ∀ n ℓ m, L2 Lx Ly Lz (ψ n ℓ m) = (((ℓ : ℝ) * ((ℓ : ℝ) + 1) * ħ ^ 2 : ℝ) : ℂ) • ψ n ℓ m
  /-- `L̂₊ |nℓm⟩ = A_ℓ^m ħ |nℓ(m+1)⟩` (the coefficient is `Aup ħ ℓ m`). -/
  hLp : ∀ n ℓ m, Lp Lx Ly (ψ n ℓ m) = ((Aup ħ ℓ m : ℝ) : ℂ) • ψ n ℓ (m + 1)
  /-- `L̂₋ |nℓm⟩ = B_ℓ^m |nℓ(m−1)⟩` (the coefficient is `Bdn ħ ℓ m`). -/
  hLm : ∀ n ℓ m, Lm Lx Ly (ψ n ℓ m) = ((Bdn ħ ℓ m : ℝ) : ℂ) • ψ n ℓ (m - 1)

variable {ħ : ℝ}

/-! ### Basic commutator and adjoint algebra -/

/-- Griffiths Eqs. (6.40)–(6.42): for a scalar operator, `[L̂±, f̂] = 0` (Eq. (6.41)). -/
theorem scalar_commute_Lpm {Lx Ly Lz f : H →ₗ[ℂ] H} (h : IsScalarOp Lx Ly Lz f) :
    Commute (Lp Lx Ly) f ∧ Commute (Lm Lx Ly) f :=
  ⟨h.1.add_left (h.2.1.smul_left _), h.1.sub_left (h.2.1.smul_left _)⟩

/-- Griffiths Eq. (6.42): for a scalar operator, `[L̂², f̂] = 0`. -/
theorem scalar_commute_L2 {Lx Ly Lz f : H →ₗ[ℂ] H} (h : IsScalarOp Lx Ly Lz f) :
    Commute (L2 Lx Ly Lz) f :=
  ((h.1.mul_left h.1).add_left (h.2.1.mul_left h.2.1)).add_left (h.2.2.mul_left h.2.2)

/-- The square of a symmetric operator is symmetric. -/
theorem isSymm_mul_self {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric) : (T * T).IsSymmetric := by
  intro x y
  simp only [Module.End.mul_apply]
  rw [hT, hT]

/-- `L̂²` is symmetric when its three components are. -/
theorem isSymm_L2 {Lx Ly Lz : H →ₗ[ℂ] H} (sx : Lx.IsSymmetric) (sy : Ly.IsSymmetric)
    (sz : Lz.IsSymmetric) : (L2 Lx Ly Lz).IsSymmetric :=
  ((isSymm_mul_self sx).add (isSymm_mul_self sy)).add (isSymm_mul_self sz)

/-- Hermitian conjugate of the lowering operator: `⟪L̂₋ u, v⟫ = ⟪u, L̂₊ v⟫` (footnote 27 of §6.7). -/
theorem adjoint_Lm {Lx Ly : H →ₗ[ℂ] H} (sx : Lx.IsSymmetric) (sy : Ly.IsSymmetric) (u v : H) :
    ⟪Lm Lx Ly u, v⟫_ℂ = ⟪u, Lp Lx Ly v⟫_ℂ := by
  have hx := sx u v
  have hy := sy u v
  simp only [Lm, Lp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I, hx, hy]
  ring

/-- Hermitian conjugate of the raising operator: `⟪L̂₊ u, v⟫ = ⟪u, L̂₋ v⟫`. -/
theorem adjoint_Lp {Lx Ly : H →ₗ[ℂ] H} (sx : Lx.IsSymmetric) (sy : Ly.IsSymmetric) (u v : H) :
    ⟪Lp Lx Ly u, v⟫_ℂ = ⟪u, Lm Lx Ly v⟫_ℂ := by
  have hx := sx u v
  have hy := sy u v
  simp only [Lm, Lp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I, hx, hy]
  ring

/-- Eigenvector sandwich: if `T` is symmetric and commutes with `g`, and `u`, `v` are eigenvectors of
`T` with real eigenvalues `a`, `b`, then `(a − b) ⟪u, g v⟫ = 0`. This is the common step behind
Eqs. (6.43) and (6.44). -/
theorem eigen_sandwich {T g : H →ₗ[ℂ] H} (hT : T.IsSymmetric) (hc : Commute T g) {u v : H}
    {a b : ℝ} (hu : T u = (a : ℂ) • u) (hv : T v = (b : ℂ) • v) :
    ((a - b : ℝ) : ℂ) * ⟪u, g v⟫_ℂ = 0 := by
  have h1 : ⟪T u, g v⟫_ℂ = ⟪u, T (g v)⟫_ℂ := hT u (g v)
  have h2 : T (g v) = g (T v) := by
    have := congrArg (fun S : H →ₗ[ℂ] H => S v) hc.eq
    simpa [Module.End.mul_apply] using this
  rw [hu, inner_smul_left, Complex.conj_ofReal, h2, hv, map_smul, inner_smul_right] at h1
  push_cast
  linear_combination h1

/-! ### §6.7.1 Scalar operators -/

/-- Griffiths Eq. (6.43): the matrix elements of a scalar operator vanish unless `m' − m = 0`:
`(m' − m) ħ ⟨n'ℓ'm'| f̂ |nℓm⟩ = 0`. Uses Hermiticity of `L̂z` and `[L̂z, f̂] = 0` (Eq. 6.40). -/
theorem eq_6_43 (B : AngMomBasis H ħ) {f : H →ₗ[ℂ] H} (hf : Commute B.Lz f)
    (n n' ℓ ℓ' : ℕ) (m m' : ℤ) :
    ((((m' : ℝ) - m) * ħ : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', f (B.ψ n ℓ m)⟫_ℂ = 0 := by
  have h := eigen_sandwich (T := B.Lz) (g := f) B.sz hf (u := B.ψ n' ℓ' m') (v := B.ψ n ℓ m)
    (a := (m' : ℝ) * ħ) (b := (m : ℝ) * ħ) (B.hLz n' ℓ' m') (B.hLz n ℓ m)
  push_cast at h ⊢
  linear_combination h

/-- Griffiths Eq. (6.44): `[ℓ'(ℓ'+1) − ℓ(ℓ+1)] ħ² ⟨n'ℓ'm'| f̂ |nℓm⟩ = 0`, from `[L̂², f̂] = 0`
(Eq. 6.42). -/
theorem eq_6_44 (B : AngMomBasis H ħ) {f : H →ₗ[ℂ] H} (hf : IsScalarOp B.Lx B.Ly B.Lz f)
    (n n' ℓ ℓ' : ℕ) (m m' : ℤ) :
    ((((ℓ' : ℝ) * ((ℓ' : ℝ) + 1) - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) * ħ ^ 2 : ℝ) : ℂ) *
      ⟪B.ψ n' ℓ' m', f (B.ψ n ℓ m)⟫_ℂ = 0 := by
  have h := eigen_sandwich (T := L2 B.Lx B.Ly B.Lz) (g := f) (isSymm_L2 B.sx B.sy B.sz)
    (scalar_commute_L2 hf) (u := B.ψ n' ℓ' m') (v := B.ψ n ℓ m)
    (a := (ℓ' : ℝ) * ((ℓ' : ℝ) + 1) * ħ ^ 2) (b := (ℓ : ℝ) * ((ℓ : ℝ) + 1) * ħ ^ 2)
    (B.hL2 n' ℓ' m') (B.hL2 n ℓ m)
  push_cast at h ⊢
  linear_combination h

/-- Griffiths Eq. (6.44) (consequence, the rule `ℓ' = ℓ`): if `ℓ' ≠ ℓ` then `⟨n'ℓ'm'| f̂ |nℓm⟩ = 0`.
(The other root `ℓ' = −(ℓ+1)` of the quadratic is excluded since `ℓ'` is a non-negative integer,
footnote 26.) Requires `ħ ≠ 0`. -/
theorem scalar_vanish_of_l_ne (B : AngMomBasis H ħ) {f : H →ₗ[ℂ] H}
    (hf : IsScalarOp B.Lx B.Ly B.Lz f) (hħ : ħ ≠ 0) (n n' ℓ ℓ' : ℕ) (m m' : ℤ) (hℓ : ℓ' ≠ ℓ) :
    ⟪B.ψ n' ℓ' m', f (B.ψ n ℓ m)⟫_ℂ = 0 := by
  have h := eq_6_44 B hf n n' ℓ ℓ' m m'
  have hne : ((ℓ' : ℝ) * ((ℓ' : ℝ) + 1) - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) * ħ ^ 2 ≠ 0 := by
    intro h0
    have hsq : ħ ^ 2 ≠ 0 := pow_ne_zero 2 hħ
    have h1 : (ℓ' : ℝ) * ((ℓ' : ℝ) + 1) - (ℓ : ℝ) * ((ℓ : ℝ) + 1) = 0 :=
      (mul_eq_zero.mp h0).resolve_right hsq
    have h3 : ((ℓ' : ℝ) - ℓ) * ((ℓ' : ℝ) + ℓ + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hℓ (by exact_mod_cast (sub_eq_zero.mp h4))
    · have : (0 : ℝ) ≤ ℓ' := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
      linarith
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hne)

/-- Ladder sandwich (the computation behind Eqs. (6.45), (6.52)–(6.54)): for any operator `T`,
`B_ℓ'^{m'} ⟨n'ℓ'(m'−1)|T̂|nℓm⟩ − A_ℓ^m ⟨n'ℓ'm'|T̂|nℓ(m+1)⟩ = ⟨n'ℓ'm'| [L̂₊, T̂] |nℓm⟩`. -/
theorem sandwich_Lp (B : AngMomBasis H ħ) (T : H →ₗ[ℂ] H) (n n' ℓ ℓ' : ℕ) (m m' : ℤ) :
    ((Bdn ħ ℓ' m' : ℝ) : ℂ) * ⟪B.ψ n' ℓ' (m' - 1), T (B.ψ n ℓ m)⟫_ℂ -
      ((Aup ħ ℓ m : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', T (B.ψ n ℓ (m + 1))⟫_ℂ =
    ⟪B.ψ n' ℓ' m', (Lp B.Lx B.Ly * T - T * Lp B.Lx B.Ly) (B.ψ n ℓ m)⟫_ℂ := by
  have h1 : ⟪B.ψ n' ℓ' m', Lp B.Lx B.Ly (T (B.ψ n ℓ m))⟫_ℂ =
      ((Bdn ħ ℓ' m' : ℝ) : ℂ) * ⟪B.ψ n' ℓ' (m' - 1), T (B.ψ n ℓ m)⟫_ℂ := by
    rw [← adjoint_Lm B.sx B.sy, B.hLm, inner_smul_left, Complex.conj_ofReal]
  have h2 : ⟪B.ψ n' ℓ' m', T (Lp B.Lx B.Ly (B.ψ n ℓ m))⟫_ℂ =
      ((Aup ħ ℓ m : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', T (B.ψ n ℓ (m + 1))⟫_ℂ := by
    rw [B.hLp, map_smul, inner_smul_right]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, inner_sub_right]
  rw [h1, h2]

/-- Ladder sandwich with `L̂₋` (used in Problem 6.20):
`A_ℓ'^{m'} ⟨n'ℓ'(m'+1)|T̂|nℓm⟩ − B_ℓ^m ⟨n'ℓ'm'|T̂|nℓ(m−1)⟩ = ⟨n'ℓ'm'| [L̂₋, T̂] |nℓm⟩`. -/
theorem sandwich_Lm (B : AngMomBasis H ħ) (T : H →ₗ[ℂ] H) (n n' ℓ ℓ' : ℕ) (m m' : ℤ) :
    ((Aup ħ ℓ' m' : ℝ) : ℂ) * ⟪B.ψ n' ℓ' (m' + 1), T (B.ψ n ℓ m)⟫_ℂ -
      ((Bdn ħ ℓ m : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', T (B.ψ n ℓ (m - 1))⟫_ℂ =
    ⟪B.ψ n' ℓ' m', (Lm B.Lx B.Ly * T - T * Lm B.Lx B.Ly) (B.ψ n ℓ m)⟫_ℂ := by
  have h1 : ⟪B.ψ n' ℓ' m', Lm B.Lx B.Ly (T (B.ψ n ℓ m))⟫_ℂ =
      ((Aup ħ ℓ' m' : ℝ) : ℂ) * ⟪B.ψ n' ℓ' (m' + 1), T (B.ψ n ℓ m)⟫_ℂ := by
    rw [← adjoint_Lp B.sx B.sy, B.hLp, inner_smul_left, Complex.conj_ofReal]
  have h2 : ⟪B.ψ n' ℓ' m', T (Lm B.Lx B.Ly (B.ψ n ℓ m))⟫_ℂ =
      ((Bdn ħ ℓ m : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', T (B.ψ n ℓ (m - 1))⟫_ℂ := by
    rw [B.hLm, map_smul, inner_smul_right]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, inner_sub_right]
  rw [h1, h2]

/-- Griffiths Eq. (6.45): the ladder identity for a scalar operator (from `[L̂₊, f̂] = 0`),
`B_ℓ'^{m'} ⟨n'ℓ'(m'−1)| f̂ |nℓm⟩ = A_ℓ^m ⟨n'ℓ'm'| f̂ |nℓ(m+1)⟩`. -/
theorem eq_6_45 (B : AngMomBasis H ħ) {f : H →ₗ[ℂ] H} (hf : IsScalarOp B.Lx B.Ly B.Lz f)
    (n n' ℓ ℓ' : ℕ) (m m' : ℤ) :
    ((Bdn ħ ℓ' m' : ℝ) : ℂ) * ⟪B.ψ n' ℓ' (m' - 1), f (B.ψ n ℓ m)⟫_ℂ =
      ((Aup ħ ℓ m : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', f (B.ψ n ℓ (m + 1))⟫_ℂ := by
  have h := sandwich_Lp B f n n' ℓ ℓ' m m'
  have hc : Lp B.Lx B.Ly * f - f * Lp B.Lx B.Ly = 0 :=
    sub_eq_zero.mpr (scalar_commute_Lpm hf).1.eq
  rw [hc, LinearMap.zero_apply, inner_zero_right] at h
  exact sub_eq_zero.mp h

/-- Griffiths Problem 4.21 consequence used in §6.7: for `−ℓ ≤ m < ℓ` the coefficient `A_ℓ^m` is
nonzero (it is `ħ √(ℓ(ℓ+1) − m(m+1))` with the radicand positive). -/
theorem Aup_ne_zero {ħ : ℝ} (hħ : 0 < ħ) (ℓ : ℕ) (m : ℤ) (h1 : -(ℓ : ℤ) ≤ m) (h2 : m < ℓ) :
    Aup ħ ℓ m ≠ 0 := by
  have hl : (1 : ℤ) ≤ ℓ := by omega
  have hl' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hl
  have h1' : -(ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
  have h2' : (m : ℝ) + 1 ≤ (ℓ : ℝ) := by
    have : m + 1 ≤ (ℓ : ℤ) := by omega
    exact_mod_cast this
  have hpos : 0 < (ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (m : ℝ) + ℓ)
      (by linarith : (0 : ℝ) ≤ (ℓ : ℝ) - 1 - m)]
  unfold Aup
  exact mul_ne_zero hħ.ne' (Real.sqrt_pos.mpr hpos).ne'

/-- Griffiths Eq. (6.46) (one step of the chain): for `ℓ' = ℓ` and `−ℓ ≤ m < ℓ`,
`⟨n'ℓm| f̂ |nℓm⟩ = ⟨n'ℓ(m+1)| f̂ |nℓ(m+1)⟩`. The matrix element is independent of `m`. -/
theorem eq_6_46 (B : AngMomBasis H ħ) {f : H →ₗ[ℂ] H} (hf : IsScalarOp B.Lx B.Ly B.Lz f)
    (hħ : 0 < ħ) (n n' ℓ : ℕ) (m : ℤ) (h1 : -(ℓ : ℤ) ≤ m) (h2 : m < ℓ) :
    ⟪B.ψ n' ℓ m, f (B.ψ n ℓ m)⟫_ℂ = ⟪B.ψ n' ℓ (m + 1), f (B.ψ n ℓ (m + 1))⟫_ℂ := by
  have h := eq_6_45 B hf n n' ℓ ℓ m (m + 1)
  have e : (ℓ : ℝ) * ((ℓ : ℝ) + 1) - ((m + 1 : ℤ) : ℝ) * (((m + 1 : ℤ) : ℝ) - 1) =
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1) := by
    push_cast; ring
  have hB : Bdn ħ ℓ (m + 1) = Aup ħ ℓ m := by
    unfold Bdn Aup
    rw [e]
  simp only [add_sub_cancel_right] at h
  rw [hB] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Aup_ne_zero hħ ℓ m h1 h2)) h

/-- Griffiths Eq. (6.46) for all `m` with `−ℓ ≤ m ≤ ℓ`: the diagonal matrix element of a scalar
operator is independent of `m`, equal to its value at `m = 0`. -/
theorem diag_const (B : AngMomBasis H ħ) {f : H →ₗ[ℂ] H} (hf : IsScalarOp B.Lx B.Ly B.Lz f)
    (hħ : 0 < ħ) (n n' ℓ : ℕ) (m : ℤ) (h1 : -(ℓ : ℤ) ≤ m) (h2 : m ≤ ℓ) :
    ⟪B.ψ n' ℓ m, f (B.ψ n ℓ m)⟫_ℂ = ⟪B.ψ n' ℓ 0, f (B.ψ n ℓ 0)⟫_ℂ := by
  have posk : ∀ k : ℕ, k ≤ ℓ →
      ⟪B.ψ n' ℓ (k : ℤ), f (B.ψ n ℓ (k : ℤ))⟫_ℂ = ⟪B.ψ n' ℓ 0, f (B.ψ n ℓ 0)⟫_ℂ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have e := eq_6_46 B hf hħ n n' ℓ (j : ℤ) (by omega) (by omega)
      push_cast
      rw [← e]
      exact ih (by omega)
  have negk : ∀ k : ℕ, k ≤ ℓ →
      ⟪B.ψ n' ℓ (-(k : ℤ)), f (B.ψ n ℓ (-(k : ℤ)))⟫_ℂ = ⟪B.ψ n' ℓ 0, f (B.ψ n ℓ 0)⟫_ℂ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have e := eq_6_46 B hf hħ n n' ℓ (-((j : ℤ) + 1)) (by omega) (by omega)
      have e2 : -((j : ℤ) + 1) + 1 = -(j : ℤ) := by ring
      rw [e2] at e
      push_cast
      rw [e]
      exact ih (by omega)
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg m
  · subst hk
    exact posk k (by omega)
  · subst hk
    exact negk k (by omega)

/-- Griffiths Eq. (6.47): the selection rule for a scalar operator,
`⟨n'ℓ'm'| f̂ |nℓm⟩ = δ_{ℓℓ'} δ_{mm'} ⟨n'ℓ||f̂||nℓ⟩`, where the reduced matrix element is the value
`⟨n'ℓ0| f̂ |nℓ0⟩` (a constant independent of `m`, by Eq. (6.46)). Stated for the allowed range
`|m| ≤ ℓ` of the magnetic quantum number. Requires `ħ > 0`. -/
theorem eq_6_47 (B : AngMomBasis H ħ) {f : H →ₗ[ℂ] H} (hf : IsScalarOp B.Lx B.Ly B.Lz f)
    (hħ : 0 < ħ) (n n' ℓ ℓ' : ℕ) (m m' : ℤ) (h1 : -(ℓ : ℤ) ≤ m) (h2 : m ≤ ℓ) :
    ⟪B.ψ n' ℓ' m', f (B.ψ n ℓ m)⟫_ℂ =
      if ℓ' = ℓ ∧ m' = m then ⟪B.ψ n' ℓ 0, f (B.ψ n ℓ 0)⟫_ℂ else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact diag_const B hf hħ n n' _ m' h1 h2
  · by_cases hℓ : ℓ' = ℓ
    · have hm : m' ≠ m := fun e => h ⟨hℓ, e⟩
      have key := eq_6_43 B hf.2.2 n n' ℓ ℓ' m m'
      have hne : ((m' : ℝ) - m) * ħ ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hm)) hħ.ne'
      exact (mul_eq_zero.mp key).resolve_left (Complex.ofReal_ne_zero.mpr hne)
    · exact scalar_vanish_of_l_ne B hf hħ.ne' n n' ℓ ℓ' m m' hℓ

/-! ### Problem 6.20 (the `L̂₋` case) -/

namespace Problem6_20

/-- Griffiths Problem 6.20: the commutator `[L̂₋, f̂] = 0` gives the ladder identity
`A_ℓ'^{m'} ⟨n'ℓ'(m'+1)| f̂ |nℓm⟩ = B_ℓ^m ⟨n'ℓ'm'| f̂ |nℓ(m−1)⟩`. -/
theorem ladder_minus (B : AngMomBasis H ħ) {f : H →ₗ[ℂ] H} (hf : IsScalarOp B.Lx B.Ly B.Lz f)
    (n n' ℓ ℓ' : ℕ) (m m' : ℤ) :
    ((Aup ħ ℓ' m' : ℝ) : ℂ) * ⟪B.ψ n' ℓ' (m' + 1), f (B.ψ n ℓ m)⟫_ℂ =
      ((Bdn ħ ℓ m : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', f (B.ψ n ℓ (m - 1))⟫_ℂ := by
  have h := sandwich_Lm B f n n' ℓ ℓ' m m'
  have hc : Lm B.Lx B.Ly * f - f * Lm B.Lx B.Ly = 0 :=
    sub_eq_zero.mpr (scalar_commute_Lpm hf).2.eq
  rw [hc, LinearMap.zero_apply, inner_zero_right] at h
  exact sub_eq_zero.mp h

/-- Griffiths Problem 6.20 (conclusion): the `L̂₋` commutator leads to the same rule as Eq. (6.46),
`⟨n'ℓm| f̂ |nℓm⟩ = ⟨n'ℓ(m−1)| f̂ |nℓ(m−1)⟩`, for `−ℓ ≤ m − 1` and `m ≤ ℓ`. -/
theorem same_rule (B : AngMomBasis H ħ) {f : H →ₗ[ℂ] H} (hf : IsScalarOp B.Lx B.Ly B.Lz f)
    (hħ : 0 < ħ) (n n' ℓ : ℕ) (m : ℤ) (h1 : -(ℓ : ℤ) ≤ m - 1) (h2 : m ≤ ℓ) :
    ⟪B.ψ n' ℓ m, f (B.ψ n ℓ m)⟫_ℂ = ⟪B.ψ n' ℓ (m - 1), f (B.ψ n ℓ (m - 1))⟫_ℂ := by
  have h := ladder_minus B hf n n' ℓ ℓ m (m - 1)
  have e : (ℓ : ℝ) * ((ℓ : ℝ) + 1) - (m : ℝ) * ((m : ℝ) - 1) =
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) - ((m - 1 : ℤ) : ℝ) * (((m - 1 : ℤ) : ℝ) + 1) := by
    push_cast; ring
  have hB : Bdn ħ ℓ m = Aup ħ ℓ (m - 1) := by
    unfold Bdn Aup
    rw [e]
  simp only [sub_add_cancel] at h
  rw [← hB] at h
  have hne : Bdn ħ ℓ m ≠ 0 := by
    rw [hB]
    exact Aup_ne_zero hħ ℓ (m - 1) h1 (by omega)
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hne) h

end Problem6_20

end Griffiths.Ch6
