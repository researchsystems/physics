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

/-! ### §6.7.2 Vector operators (Griffiths pp. 258–262) -/

/-- Griffiths Eq. (6.33) in components: `V̂` is a vector operator when `[L̂ᵢ, V̂ⱼ] = iħ Σₖ εᵢⱼₖ V̂ₖ`.
The nine commutators are written out explicitly (`ε_xyz = ε_yzx = ε_zxy = +1`). -/
def IsVectorOp (ħ : ℝ) (Lx Ly Lz Vx Vy Vz : H →ₗ[ℂ] H) : Prop :=
  Lx * Vx - Vx * Lx = 0 ∧ Lx * Vy - Vy * Lx = (Complex.I * (ħ : ℂ)) • Vz ∧
  Lx * Vz - Vz * Lx = (-(Complex.I * (ħ : ℂ))) • Vy ∧
  Ly * Vx - Vx * Ly = (-(Complex.I * (ħ : ℂ))) • Vz ∧ Ly * Vy - Vy * Ly = 0 ∧
  Ly * Vz - Vz * Ly = (Complex.I * (ħ : ℂ)) • Vx ∧
  Lz * Vx - Vx * Lz = (Complex.I * (ħ : ℂ)) • Vy ∧
  Lz * Vy - Vy * Lz = (-(Complex.I * (ħ : ℂ))) • Vx ∧ Lz * Vz - Vz * Lz = 0

/-- The raising combination `V̂₊ = V̂x + i V̂y` (Griffiths §6.7.2). -/
def vecPlus (Vx Vy : H →ₗ[ℂ] H) : H →ₗ[ℂ] H := Vx + Complex.I • Vy

/-- The lowering combination `V̂₋ = V̂x − i V̂y` (Griffiths §6.7.2). -/
def vecMinus (Vx Vy : H →ₗ[ℂ] H) : H →ₗ[ℂ] H := Vx - Complex.I • Vy

/-- Griffiths Eq. (6.50) (Problem 6.22(a)): `[L̂z, V̂z] = 0`. -/
theorem eq_6_50 {ħ : ℝ} {Lx Ly Lz Vx Vy Vz : H →ₗ[ℂ] H} (h : IsVectorOp ħ Lx Ly Lz Vx Vy Vz) :
    Lz * Vz - Vz * Lz = 0 :=
  h.2.2.2.2.2.2.2.2

/-- Griffiths Eq. (6.51), upper sign (Problem 6.22(a)): `[L̂z, V̂₊] = ħ V̂₊`. -/
theorem eq_6_51_plus {ħ : ℝ} {Lx Ly Lz Vx Vy Vz : H →ₗ[ℂ] H} (h : IsVectorOp ħ Lx Ly Lz Vx Vy Vz) :
    Lz * vecPlus Vx Vy - vecPlus Vx Vy * Lz = ((ħ : ℝ) : ℂ) • vecPlus Vx Vy := by
  obtain ⟨-, -, -, -, -, -, h7, h8, -⟩ := h
  simp only [vecPlus, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  linear_combination (norm := module) h7 + Complex.I • h8 + Complex.I_mul_I • ((-(ħ : ℂ)) • Vx)

/-- Griffiths Eq. (6.51), lower sign (Problem 6.22(a)): `[L̂z, V̂₋] = −ħ V̂₋`. -/
theorem eq_6_51_minus {ħ : ℝ} {Lx Ly Lz Vx Vy Vz : H →ₗ[ℂ] H} (h : IsVectorOp ħ Lx Ly Lz Vx Vy Vz) :
    Lz * vecMinus Vx Vy - vecMinus Vx Vy * Lz = ((-ħ : ℝ) : ℂ) • vecMinus Vx Vy := by
  obtain ⟨-, -, -, -, -, -, h7, h8, -⟩ := h
  simp only [vecMinus, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  push_cast
  linear_combination (norm := module) h7 - Complex.I • h8 + Complex.I_mul_I • ((ħ : ℂ) • Vx)

/-- Griffiths Eq. (6.52), upper sign: `[L̂₊, V̂₊] = 0`. -/
theorem eq_6_52_plus {ħ : ℝ} {Lx Ly Lz Vx Vy Vz : H →ₗ[ℂ] H} (h : IsVectorOp ħ Lx Ly Lz Vx Vy Vz) :
    Lp Lx Ly * vecPlus Vx Vy - vecPlus Vx Vy * Lp Lx Ly = 0 := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -, -⟩ := h
  simp only [Lp, vecPlus, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  linear_combination (norm := module) h1 + Complex.I • h2 + Complex.I • h4 + (Complex.I * Complex.I) • h5

/-- Griffiths Eq. (6.52), lower sign: `[L̂₋, V̂₋] = 0`. -/
theorem eq_6_52_minus {ħ : ℝ} {Lx Ly Lz Vx Vy Vz : H →ₗ[ℂ] H} (h : IsVectorOp ħ Lx Ly Lz Vx Vy Vz) :
    Lm Lx Ly * vecMinus Vx Vy - vecMinus Vx Vy * Lm Lx Ly = 0 := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -, -⟩ := h
  simp only [Lm, vecMinus, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  linear_combination (norm := module) h1 - Complex.I • h2 - Complex.I • h4 + (Complex.I * Complex.I) • h5

/-- Griffiths Eq. (6.53), upper sign: `[L̂₊, V̂z] = −ħ V̂₊`. -/
theorem eq_6_53_plus {ħ : ℝ} {Lx Ly Lz Vx Vy Vz : H →ₗ[ℂ] H} (h : IsVectorOp ħ Lx Ly Lz Vx Vy Vz) :
    Lp Lx Ly * Vz - Vz * Lp Lx Ly = ((-ħ : ℝ) : ℂ) • vecPlus Vx Vy := by
  obtain ⟨-, -, h3, -, -, h6, -, -, -⟩ := h
  simp only [Lp, vecPlus, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  push_cast
  linear_combination (norm := module) h3 + Complex.I • h6 + Complex.I_mul_I • ((ħ : ℂ) • Vx)

/-- Griffiths Eq. (6.53), lower sign: `[L̂₋, V̂z] = ħ V̂₋`. -/
theorem eq_6_53_minus {ħ : ℝ} {Lx Ly Lz Vx Vy Vz : H →ₗ[ℂ] H} (h : IsVectorOp ħ Lx Ly Lz Vx Vy Vz) :
    Lm Lx Ly * Vz - Vz * Lm Lx Ly = ((ħ : ℝ) : ℂ) • vecMinus Vx Vy := by
  obtain ⟨-, -, h3, -, -, h6, -, -, -⟩ := h
  simp only [Lm, vecMinus, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  linear_combination (norm := module) h3 - Complex.I • h6 + Complex.I_mul_I • ((-(ħ : ℂ)) • Vx)

/-- Griffiths Eq. (6.54), upper sign: `[L̂₊, V̂₋] = 2ħ V̂z`. -/
theorem eq_6_54_plus {ħ : ℝ} {Lx Ly Lz Vx Vy Vz : H →ₗ[ℂ] H} (h : IsVectorOp ħ Lx Ly Lz Vx Vy Vz) :
    Lp Lx Ly * vecMinus Vx Vy - vecMinus Vx Vy * Lp Lx Ly = ((2 * ħ : ℝ) : ℂ) • Vz := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -, -⟩ := h
  simp only [Lp, vecMinus, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  push_cast
  linear_combination (norm := module) h1 - Complex.I • h2 + Complex.I • h4 + (-(Complex.I * Complex.I)) • h5
    + Complex.I_mul_I • ((-2 * (ħ : ℂ)) • Vz)

/-- Griffiths Eq. (6.54), lower sign: `[L̂₋, V̂₊] = −2ħ V̂z`. -/
theorem eq_6_54_minus {ħ : ℝ} {Lx Ly Lz Vx Vy Vz : H →ₗ[ℂ] H} (h : IsVectorOp ħ Lx Ly Lz Vx Vy Vz) :
    Lm Lx Ly * vecPlus Vx Vy - vecPlus Vx Vy * Lm Lx Ly = ((-(2 * ħ) : ℝ) : ℂ) • Vz := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -, -⟩ := h
  simp only [Lm, vecPlus, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  push_cast
  linear_combination (norm := module) h1 + Complex.I • h2 - Complex.I • h4 + (-(Complex.I * Complex.I)) • h5
    + Complex.I_mul_I • ((2 * (ħ : ℂ)) • Vz)

/-- Sandwich of `[L̂z, T̂]`: `⟪ψ', [L̂z, T̂] ψ⟫ = (m' − m) ħ ⟪ψ', T̂ ψ⟫` (the computation behind
Eqs. (6.55)–(6.58); uses Hermiticity of `L̂z`). -/
theorem sandwich_Lz (B : AngMomBasis H ħ) (T : H →ₗ[ℂ] H) (n n' ℓ ℓ' : ℕ) (m m' : ℤ) :
    ⟪B.ψ n' ℓ' m', (B.Lz * T - T * B.Lz) (B.ψ n ℓ m)⟫_ℂ =
      ((((m' : ℝ) - m) * ħ : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', T (B.ψ n ℓ m)⟫_ℂ := by
  have hs : ⟪B.Lz (B.ψ n' ℓ' m'), T (B.ψ n ℓ m)⟫_ℂ = ⟪B.ψ n' ℓ' m', B.Lz (T (B.ψ n ℓ m))⟫_ℂ :=
    B.sz _ _
  rw [B.hLz, inner_smul_left, Complex.conj_ofReal] at hs
  have h2 : ⟪B.ψ n' ℓ' m', T (B.Lz (B.ψ n ℓ m))⟫_ℂ =
      (((m : ℝ) * ħ : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', T (B.ψ n ℓ m)⟫_ℂ := by
    rw [B.hLz, map_smul, inner_smul_right]
  simp only [LinearMap.sub_apply, Module.End.mul_apply]
  rw [inner_sub_right, ← hs, h2]
  push_cast
  ring

/-- Selection lemma: if `[L̂z, T̂] = k T̂` (with `k` real) and `(m' − m) ħ ≠ k`, then
`⟪ψ'_{n'ℓ'm'}, T̂ ψ_{nℓm}⟫ = 0`. -/
theorem sel_Lz (B : AngMomBasis H ħ) {T : H →ₗ[ℂ] H} {k : ℝ}
    (hc : B.Lz * T - T * B.Lz = ((k : ℝ) : ℂ) • T) (n n' ℓ ℓ' : ℕ) (m m' : ℤ)
    (hne : ((m' : ℝ) - m) * ħ ≠ k) :
    ⟪B.ψ n' ℓ' m', T (B.ψ n ℓ m)⟫_ℂ = 0 := by
  have h := sandwich_Lz B T n n' ℓ ℓ' m m'
  rw [hc, LinearMap.smul_apply, inner_smul_right] at h
  have h2 : ((((m' : ℝ) - m) * ħ - k : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', T (B.ψ n ℓ m)⟫_ℂ = 0 := by
    push_cast at h ⊢
    linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))

/-- Griffiths Eq. (6.55) (upper sign): `(m' − (m+1)) ħ ⟪ψ', V̂₊ ψ⟫ = 0`. -/
theorem eq_6_55_plus (B : AngMomBasis H ħ) {Vx Vy Vz : H →ₗ[ℂ] H}
    (hV : IsVectorOp ħ B.Lx B.Ly B.Lz Vx Vy Vz) (n n' ℓ ℓ' : ℕ) (m m' : ℤ) :
    ((((m' : ℝ) - ((m + 1 : ℤ) : ℝ)) * ħ : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', vecPlus Vx Vy (B.ψ n ℓ m)⟫_ℂ = 0 := by
  have h := sandwich_Lz B (vecPlus Vx Vy) n n' ℓ ℓ' m m'
  rw [eq_6_51_plus hV, LinearMap.smul_apply, inner_smul_right] at h
  push_cast at h ⊢
  linear_combination -h

/-- Griffiths Eq. (6.55) (lower sign): `(m' − (m−1)) ħ ⟪ψ', V̂₋ ψ⟫ = 0`. -/
theorem eq_6_55_minus (B : AngMomBasis H ħ) {Vx Vy Vz : H →ₗ[ℂ] H}
    (hV : IsVectorOp ħ B.Lx B.Ly B.Lz Vx Vy Vz) (n n' ℓ ℓ' : ℕ) (m m' : ℤ) :
    ((((m' : ℝ) - ((m - 1 : ℤ) : ℝ)) * ħ : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', vecMinus Vx Vy (B.ψ n ℓ m)⟫_ℂ = 0 := by
  have h := sandwich_Lz B (vecMinus Vx Vy) n n' ℓ ℓ' m m'
  rw [eq_6_51_minus hV, LinearMap.smul_apply, inner_smul_right] at h
  push_cast at h ⊢
  linear_combination -h

/-- Griffiths Eq. (6.56): `⟨n'ℓ'm'| V̂₊ |nℓm⟩ = 0` unless `m' = m + 1`. -/
theorem eq_6_56 (B : AngMomBasis H ħ) {Vx Vy Vz : H →ₗ[ℂ] H}
    (hV : IsVectorOp ħ B.Lx B.Ly B.Lz Vx Vy Vz) (hħ : ħ ≠ 0) (n n' ℓ ℓ' : ℕ) (m m' : ℤ)
    (hm : m' ≠ m + 1) : ⟪B.ψ n' ℓ' m', vecPlus Vx Vy (B.ψ n ℓ m)⟫_ℂ = 0 := by
  refine sel_Lz B (k := ħ) (eq_6_51_plus hV) n n' ℓ ℓ' m m' ?_
  intro e
  apply hm
  have h1 : (m' : ℝ) - m = 1 := mul_right_cancel₀ hħ (by rw [one_mul]; exact e)
  have h2 : (m' : ℝ) = ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast h2

/-- Griffiths Eq. (6.57): `⟨n'ℓ'm'| V̂z |nℓm⟩ = 0` unless `m' = m` (Problem 6.22(b)). -/
theorem eq_6_57 (B : AngMomBasis H ħ) {Vx Vy Vz : H →ₗ[ℂ] H}
    (hV : IsVectorOp ħ B.Lx B.Ly B.Lz Vx Vy Vz) (hħ : ħ ≠ 0) (n n' ℓ ℓ' : ℕ) (m m' : ℤ)
    (hm : m' ≠ m) : ⟪B.ψ n' ℓ' m', Vz (B.ψ n ℓ m)⟫_ℂ = 0 := by
  have hc : B.Lz * Vz - Vz * B.Lz = ((0 : ℝ) : ℂ) • Vz := by
    rw [Complex.ofReal_zero, zero_smul]
    exact eq_6_50 hV
  refine sel_Lz B (k := 0) hc n n' ℓ ℓ' m m' ?_
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hm)) hħ

/-- Griffiths Eq. (6.58): `⟨n'ℓ'm'| V̂₋ |nℓm⟩ = 0` unless `m' = m − 1`. -/
theorem eq_6_58 (B : AngMomBasis H ħ) {Vx Vy Vz : H →ₗ[ℂ] H}
    (hV : IsVectorOp ħ B.Lx B.Ly B.Lz Vx Vy Vz) (hħ : ħ ≠ 0) (n n' ℓ ℓ' : ℕ) (m m' : ℤ)
    (hm : m' ≠ m - 1) : ⟪B.ψ n' ℓ' m', vecMinus Vx Vy (B.ψ n ℓ m)⟫_ℂ = 0 := by
  refine sel_Lz B (k := -ħ) (eq_6_51_minus hV) n n' ℓ ℓ' m m' ?_
  intro e
  apply hm
  have h1 : (m' : ℝ) - m = -1 := mul_right_cancel₀ hħ (by rw [e]; ring)
  have h2 : (m' : ℝ) = ((m - 1 : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast h2

/-- Griffiths Eq. (6.62), `m`-part (with Eq. (6.56)–(6.58)): every Cartesian component has
`⟨n'ℓ'm'| V̂_i |nℓm⟩ = 0` unless `m' − m ∈ {−1, 0, +1}`. -/
theorem eq_6_62_m (B : AngMomBasis H ħ) {Vx Vy Vz : H →ₗ[ℂ] H}
    (hV : IsVectorOp ħ B.Lx B.Ly B.Lz Vx Vy Vz) (hħ : ħ ≠ 0) (n n' ℓ ℓ' : ℕ) (m m' : ℤ)
    (h1 : m' ≠ m - 1) (h2 : m' ≠ m) (h3 : m' ≠ m + 1) :
    ⟪B.ψ n' ℓ' m', Vx (B.ψ n ℓ m)⟫_ℂ = 0 ∧ ⟪B.ψ n' ℓ' m', Vy (B.ψ n ℓ m)⟫_ℂ = 0 ∧
      ⟪B.ψ n' ℓ' m', Vz (B.ψ n ℓ m)⟫_ℂ = 0 := by
  have hp := eq_6_56 B hV hħ n n' ℓ ℓ' m m' h3
  have hm := eq_6_58 B hV hħ n n' ℓ ℓ' m m' h1
  refine ⟨?_, ?_, eq_6_57 B hV hħ n n' ℓ ℓ' m m' h2⟩
  · have hsum : vecPlus Vx Vy + vecMinus Vx Vy = (2 : ℂ) • Vx := by
      unfold vecPlus vecMinus; module
    have key : ⟪B.ψ n' ℓ' m', (vecPlus Vx Vy + vecMinus Vx Vy) (B.ψ n ℓ m)⟫_ℂ =
        ⟪B.ψ n' ℓ' m', vecPlus Vx Vy (B.ψ n ℓ m)⟫_ℂ + ⟪B.ψ n' ℓ' m', vecMinus Vx Vy (B.ψ n ℓ m)⟫_ℂ := by
      rw [LinearMap.add_apply, inner_add_right]
    rw [hsum, LinearMap.smul_apply, inner_smul_right, hp, hm, add_zero] at key
    exact (mul_eq_zero.mp key).resolve_left two_ne_zero
  · have hdif : vecPlus Vx Vy - vecMinus Vx Vy = (2 * Complex.I) • Vy := by
      unfold vecPlus vecMinus; module
    have key : ⟪B.ψ n' ℓ' m', (vecPlus Vx Vy - vecMinus Vx Vy) (B.ψ n ℓ m)⟫_ℂ =
        ⟪B.ψ n' ℓ' m', vecPlus Vx Vy (B.ψ n ℓ m)⟫_ℂ - ⟪B.ψ n' ℓ' m', vecMinus Vx Vy (B.ψ n ℓ m)⟫_ℂ := by
      rw [LinearMap.sub_apply, inner_sub_right]
    rw [hdif, LinearMap.smul_apply, inner_smul_right, hp, hm, sub_zero] at key
    exact (mul_eq_zero.mp key).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)

/-- Griffiths Eqs. (6.59)–(6.61) (statement only; proof requires the Clebsch–Gordan tables, which
are not in Mathlib). The Clebsch–Gordan coefficients `C^{j₁ j₂ J}_{m₁ m₂ M}` (Eq. 6.64 convention)
are a parameter `cg j₁ m₁ j₂ m₂ J M`, and the reduced matrix element is some `red n' ℓ' n ℓ`
(it depends only on `n, ℓ, n', ℓ'`). Griffiths' Eqs. (6.59)–(6.61) read:
`⟨n'ℓ'(m+1)|V̂₊|nℓm⟩ = −√2 C^{ℓ1ℓ'}_{m1(m+1)} red`, `⟨n'ℓ'(m−1)|V̂₋|nℓm⟩ = √2 C^{ℓ1ℓ'}_{m(−1)(m−1)} red`,
`⟨n'ℓ'm|V̂z|nℓm⟩ = C^{ℓ1ℓ'}_{m0m} red`. -/
def WignerEckart_statement (B : AngMomBasis H ħ) (Vx Vy Vz : H →ₗ[ℂ] H)
    (cg : ℕ → ℤ → ℕ → ℤ → ℕ → ℤ → ℝ) : Prop :=
  ∃ red : ℕ → ℕ → ℕ → ℕ → ℂ, ∀ n n' ℓ ℓ' (m : ℤ),
    ⟪B.ψ n' ℓ' (m + 1), vecPlus Vx Vy (B.ψ n ℓ m)⟫_ℂ =
        -(Real.sqrt 2 : ℂ) * (cg ℓ m 1 1 ℓ' (m + 1) : ℂ) * red n' ℓ' n ℓ ∧
    ⟪B.ψ n' ℓ' (m - 1), vecMinus Vx Vy (B.ψ n ℓ m)⟫_ℂ =
        (Real.sqrt 2 : ℂ) * (cg ℓ m 1 (-1) ℓ' (m - 1) : ℂ) * red n' ℓ' n ℓ ∧
    ⟪B.ψ n' ℓ' m, Vz (B.ψ n ℓ m)⟫_ℂ = (cg ℓ m 1 0 ℓ' m : ℂ) * red n' ℓ' n ℓ

/-- Griffiths Eq. (6.62), `ℓ`-part (statement only; the `ℓ`-selection needs the Clebsch–Gordan
triangle rule `|j₁ − j₂| ≤ J ≤ j₁ + j₂` of Eq. (4.182)): matrix elements of each component vanish
unless `ℓ' − ℓ ∈ {−1, 0, +1}`. -/
def eq_6_62_l_statement (B : AngMomBasis H ħ) (Vx Vy Vz : H →ₗ[ℂ] H) : Prop :=
  ∀ (n n' ℓ ℓ' : ℕ) (m m' : ℤ), 1 < |(ℓ' : ℤ) - (ℓ : ℤ)| →
    ⟪B.ψ n' ℓ' m', Vx (B.ψ n ℓ m)⟫_ℂ = 0 ∧ ⟪B.ψ n' ℓ' m', Vy (B.ψ n ℓ m)⟫_ℂ = 0 ∧
      ⟪B.ψ n' ℓ' m', Vz (B.ψ n ℓ m)⟫_ℂ = 0

/-! ### Problem 6.21 and Example 6.4 (superpositions of `n = 2` states) -/

/-- Expectation value in a two-term superposition of states whose cross matrix elements of the
operator `f` vanish: `⟪c₁a + c₂b, f(c₁a + c₂b)⟫ = c̄₁c₁⟪a,fa⟫ + c̄₂c₂⟪b,fb⟫`. -/
theorem inner_superpos_expect (a b : H) (f : H →ₗ[ℂ] H) (c₁ c₂ : ℂ)
    (hab : ⟪a, f b⟫_ℂ = 0) (hba : ⟪b, f a⟫_ℂ = 0) :
    ⟪c₁ • a + c₂ • b, f (c₁ • a + c₂ • b)⟫_ℂ =
      (starRingEnd ℂ c₁) * c₁ * ⟪a, f a⟫_ℂ + (starRingEnd ℂ c₂) * c₂ * ⟪b, f b⟫_ℂ := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    hab, hba, mul_zero, add_zero, zero_add]
  ring

/-- The coefficient `1/√2` (as a complex number) used in Problem 6.21 and Example 6.4(b). -/
def cInvSqrt2 : ℂ := (((1 : ℝ) / Real.sqrt 2 : ℝ) : ℂ)

/-- `conj(1/√2) · (1/√2) = 1/2`. -/
theorem conj_cInvSqrt2_mul : starRingEnd ℂ cInvSqrt2 * cInvSqrt2 = 1 / 2 := by
  have hx : ((1 : ℝ) / Real.sqrt 2) * ((1 : ℝ) / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold cInvSqrt2
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, hx]
  norm_num

/-- `conj(−i/√2) · (−i/√2) = 1/2` (the coefficient of `|211⟩` in Example 6.4(b)). -/
theorem conj_neg_I_cInvSqrt2_mul :
    starRingEnd ℂ (-Complex.I * cInvSqrt2) * (-Complex.I * cInvSqrt2) = 1 / 2 := by
  have hx : cInvSqrt2 * cInvSqrt2 = 1 / 2 := by
    have := conj_cInvSqrt2_mul
    unfold cInvSqrt2 at this ⊢
    rwa [Complex.conj_ofReal] at this
  rw [map_mul, map_neg, Complex.conj_I]
  unfold cInvSqrt2 at hx ⊢
  rw [Complex.conj_ofReal]
  linear_combination (-((((1 : ℝ) / Real.sqrt 2 : ℝ) : ℂ) * (((1 : ℝ) / Real.sqrt 2 : ℝ) : ℂ))) *
    Complex.I_mul_I + hx

/-- Griffiths Problem 6.21 (with the `m`-independence of Example 6.4(a)): for
`ψ = (ψ₂₁₁ + ψ₂₁₋₁)/√2` (coefficients `c` with `c̄ c = 1/2`), the expectation value of the scalar
operator `f` (playing the role of `r²`) equals the reduced element `⟨ψ₂₁₁|f|ψ₂₁₁⟩`: the cross terms
vanish by Eq. (6.47) and the diagonal values are equal (`diag_const`). -/
theorem problem6_21 (B : AngMomBasis H ħ) {f : H →ₗ[ℂ] H} (hf : IsScalarOp B.Lx B.Ly B.Lz f)
    (hħ : 0 < ħ) (n : ℕ) (c : ℂ) (hc : starRingEnd ℂ c * c = 1 / 2) :
    ⟪c • B.ψ n 1 1 + c • B.ψ n 1 (-1), f (c • B.ψ n 1 1 + c • B.ψ n 1 (-1))⟫_ℂ =
      ⟪B.ψ n 1 1, f (B.ψ n 1 1)⟫_ℂ := by
  have hab : ⟪B.ψ n 1 1, f (B.ψ n 1 (-1))⟫_ℂ = 0 := by
    rw [eq_6_47 B hf hħ n n 1 1 (-1) 1 (by norm_num) (by norm_num)]; norm_num
  have hba : ⟪B.ψ n 1 (-1), f (B.ψ n 1 1)⟫_ℂ = 0 := by
    rw [eq_6_47 B hf hħ n n 1 1 1 (-1) (by norm_num) (by norm_num)]; norm_num
  have hm1 : ⟪B.ψ n 1 (-1), f (B.ψ n 1 (-1))⟫_ℂ = ⟪B.ψ n 1 1, f (B.ψ n 1 1)⟫_ℂ := by
    rw [diag_const B hf hħ n n 1 (-1) (by norm_num) (by norm_num),
      diag_const B hf hħ n n 1 1 (by norm_num) (by norm_num)]
  rw [inner_superpos_expect _ _ f c c hab hba, hc, hm1]
  ring

/-- Griffiths Example 6.4(b) (Eq. 6.49): for `ψ = (ψ₂₀₀ − i ψ₂₁₁)/√2`, `⟨ψ|r²|ψ⟩ = 36 a²`, given
the diagonal values `⟨ψ₂₀₀|r²|ψ₂₀₀⟩ = 42a²` and `⟨ψ₂₁₁|r²|ψ₂₁₁⟩ = 30a²` (Eq. 6.48; the scalar
operator `f` plays the role of `r²`; the two cross terms vanish by Eq. (6.47)). -/
theorem example6_4b (B : AngMomBasis H ħ) {f : H →ₗ[ℂ] H} (hf : IsScalarOp B.Lx B.Ly B.Lz f)
    (hħ : 0 < ħ) (n : ℕ) (a : ℝ)
    (h200 : ⟪B.ψ n 0 0, f (B.ψ n 0 0)⟫_ℂ = ((42 * a ^ 2 : ℝ) : ℂ))
    (h211 : ⟪B.ψ n 1 1, f (B.ψ n 1 1)⟫_ℂ = ((30 * a ^ 2 : ℝ) : ℂ)) :
    ⟪cInvSqrt2 • B.ψ n 0 0 + (-Complex.I * cInvSqrt2) • B.ψ n 1 1,
      f (cInvSqrt2 • B.ψ n 0 0 + (-Complex.I * cInvSqrt2) • B.ψ n 1 1)⟫_ℂ = ((36 * a ^ 2 : ℝ) : ℂ) := by
  have hab : ⟪B.ψ n 0 0, f (B.ψ n 1 1)⟫_ℂ = 0 := by
    rw [eq_6_47 B hf hħ n n 1 0 1 0 (by norm_num) (by norm_num)]; norm_num
  have hba : ⟪B.ψ n 1 1, f (B.ψ n 0 0)⟫_ℂ = 0 := by
    rw [eq_6_47 B hf hħ n n 0 1 0 1 (by norm_num) (by norm_num)]; norm_num
  rw [inner_superpos_expect _ _ f _ _ hab hba, conj_cInvSqrt2_mul, conj_neg_I_cInvSqrt2_mul, h200, h211]
  push_cast
  ring

/-! ### Problems 6.23 and 6.24 -/

namespace Problem6_23

/-- Griffiths Problem 6.23(a) (Eq. 6.65), abstract core: if the product states `e p`
(`p = (m₁, m₂)`) are orthonormal and `|JM⟩ = Σ C_p |p⟩` (Eq. 6.64), then the coefficient is the
overlap, `C_p = ⟨p|JM⟩`. -/
theorem coeff_eq_inner {ι : Type*} [DecidableEq ι] (e : ι → H)
    (horth : ∀ p q, ⟪e p, e q⟫_ℂ = if p = q then 1 else 0) (s : Finset ι) (C : ι → ℂ) {p : ι}
    (hp : p ∈ s) : ⟪e p, ∑ q ∈ s, C q • e q⟫_ℂ = C p := by
  rw [inner_sum]
  simp only [inner_smul_right, horth]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    rw [if_neg (Ne.symm hq), mul_zero]
  · intro h
    exact absurd hp h

/-- Griffiths Problem 6.23(b), raising relation (Eq. 6.66, first line), statement only: for any
family of Clebsch–Gordan coefficients `cg j₁ m₁ j₂ m₂ J M` (Eq. 6.64 convention), with
`A^M_J = √(J(J+1) − M(M+1))` and `B^j_m = √(j(j+1) − m(m−1))`,
`A^M_J C^{JM+1} = B^{j₁}_{m₁} C^{JM}_{m₁−1,m₂} + B^{j₂}_{m₂} C^{JM}_{m₁,m₂−1}`. -/
def cgRaising_statement (cg : ℕ → ℤ → ℕ → ℤ → ℕ → ℤ → ℝ) : Prop :=
  ∀ (j1 j2 J : ℕ) (m1 m2 M : ℤ),
    Real.sqrt ((J : ℝ) * ((J : ℝ) + 1) - (M : ℝ) * ((M : ℝ) + 1)) * cg j1 m1 j2 m2 J (M + 1) =
      Real.sqrt ((j1 : ℝ) * ((j1 : ℝ) + 1) - (m1 : ℝ) * ((m1 : ℝ) - 1)) * cg j1 (m1 - 1) j2 m2 J M +
      Real.sqrt ((j2 : ℝ) * ((j2 : ℝ) + 1) - (m2 : ℝ) * ((m2 : ℝ) - 1)) * cg j1 m1 j2 (m2 - 1) J M

/-- Griffiths Problem 6.23(b), lowering relation (Eq. 6.66, second line), statement only:
`B^M_J C^{JM−1} = A^{j₁}_{m₁} C^{JM}_{m₁+1,m₂} + A^{j₂}_{m₂} C^{JM}_{m₁,m₂+1}`. -/
def cgLowering_statement (cg : ℕ → ℤ → ℕ → ℤ → ℕ → ℤ → ℝ) : Prop :=
  ∀ (j1 j2 J : ℕ) (m1 m2 M : ℤ),
    Real.sqrt ((J : ℝ) * ((J : ℝ) + 1) - (M : ℝ) * ((M : ℝ) - 1)) * cg j1 m1 j2 m2 J (M - 1) =
      Real.sqrt ((j1 : ℝ) * ((j1 : ℝ) + 1) - (m1 : ℝ) * ((m1 : ℝ) + 1)) * cg j1 (m1 + 1) j2 m2 J M +
      Real.sqrt ((j2 : ℝ) * ((j2 : ℝ) + 1) - (m2 : ℝ) * ((m2 : ℝ) + 1)) * cg j1 m1 j2 (m2 + 1) J M

end Problem6_23

namespace Problem6_24

/-- Griffiths Problem 6.24(a), first relation (Eq. 6.52, upper sign, the example in the problem):
`B_ℓ'^{m'} ⟨n'ℓ'(m'−1)|V̂₊|nℓm⟩ − A_ℓ^m ⟨n'ℓ'm'|V̂₊|nℓ(m+1)⟩ = 0`. -/
theorem rel_52_plus (B : AngMomBasis H ħ) {Vx Vy Vz : H →ₗ[ℂ] H}
    (hV : IsVectorOp ħ B.Lx B.Ly B.Lz Vx Vy Vz) (n n' ℓ ℓ' : ℕ) (m m' : ℤ) :
    ((Bdn ħ ℓ' m' : ℝ) : ℂ) * ⟪B.ψ n' ℓ' (m' - 1), vecPlus Vx Vy (B.ψ n ℓ m)⟫_ℂ -
      ((Aup ħ ℓ m : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', vecPlus Vx Vy (B.ψ n ℓ (m + 1))⟫_ℂ = 0 := by
  have h := sandwich_Lp B (vecPlus Vx Vy) n n' ℓ ℓ' m m'
  rw [eq_6_52_plus hV, LinearMap.zero_apply, inner_zero_right] at h
  exact h

/-- Griffiths Problem 6.24(a), Eq. (6.52) lower sign:
`A_ℓ'^{m'} ⟨n'ℓ'(m'+1)|V̂₋|nℓm⟩ − B_ℓ^m ⟨n'ℓ'm'|V̂₋|nℓ(m−1)⟩ = 0`. -/
theorem rel_52_minus (B : AngMomBasis H ħ) {Vx Vy Vz : H →ₗ[ℂ] H}
    (hV : IsVectorOp ħ B.Lx B.Ly B.Lz Vx Vy Vz) (n n' ℓ ℓ' : ℕ) (m m' : ℤ) :
    ((Aup ħ ℓ' m' : ℝ) : ℂ) * ⟪B.ψ n' ℓ' (m' + 1), vecMinus Vx Vy (B.ψ n ℓ m)⟫_ℂ -
      ((Bdn ħ ℓ m : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', vecMinus Vx Vy (B.ψ n ℓ (m - 1))⟫_ℂ = 0 := by
  have h := sandwich_Lm B (vecMinus Vx Vy) n n' ℓ ℓ' m m'
  rw [eq_6_52_minus hV, LinearMap.zero_apply, inner_zero_right] at h
  exact h

/-- Griffiths Problem 6.24(a), Eq. (6.53) upper sign:
`B_ℓ'^{m'} ⟨n'ℓ'(m'−1)|V̂z|nℓm⟩ − A_ℓ^m ⟨n'ℓ'm'|V̂z|nℓ(m+1)⟩ = −ħ ⟨n'ℓ'm'|V̂₊|nℓm⟩`. -/
theorem rel_53_plus (B : AngMomBasis H ħ) {Vx Vy Vz : H →ₗ[ℂ] H}
    (hV : IsVectorOp ħ B.Lx B.Ly B.Lz Vx Vy Vz) (n n' ℓ ℓ' : ℕ) (m m' : ℤ) :
    ((Bdn ħ ℓ' m' : ℝ) : ℂ) * ⟪B.ψ n' ℓ' (m' - 1), Vz (B.ψ n ℓ m)⟫_ℂ -
      ((Aup ħ ℓ m : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', Vz (B.ψ n ℓ (m + 1))⟫_ℂ =
      -(ħ : ℂ) * ⟪B.ψ n' ℓ' m', vecPlus Vx Vy (B.ψ n ℓ m)⟫_ℂ := by
  have h := sandwich_Lp B Vz n n' ℓ ℓ' m m'
  rw [eq_6_53_plus hV, LinearMap.smul_apply, inner_smul_right] at h
  push_cast at h
  linear_combination h

/-- Griffiths Problem 6.24(a), Eq. (6.53) lower sign:
`A_ℓ'^{m'} ⟨n'ℓ'(m'+1)|V̂z|nℓm⟩ − B_ℓ^m ⟨n'ℓ'm'|V̂z|nℓ(m−1)⟩ = ħ ⟨n'ℓ'm'|V̂₋|nℓm⟩`. -/
theorem rel_53_minus (B : AngMomBasis H ħ) {Vx Vy Vz : H →ₗ[ℂ] H}
    (hV : IsVectorOp ħ B.Lx B.Ly B.Lz Vx Vy Vz) (n n' ℓ ℓ' : ℕ) (m m' : ℤ) :
    ((Aup ħ ℓ' m' : ℝ) : ℂ) * ⟪B.ψ n' ℓ' (m' + 1), Vz (B.ψ n ℓ m)⟫_ℂ -
      ((Bdn ħ ℓ m : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', Vz (B.ψ n ℓ (m - 1))⟫_ℂ =
      (ħ : ℂ) * ⟪B.ψ n' ℓ' m', vecMinus Vx Vy (B.ψ n ℓ m)⟫_ℂ := by
  have h := sandwich_Lm B Vz n n' ℓ ℓ' m m'
  rw [eq_6_53_minus hV, LinearMap.smul_apply, inner_smul_right] at h
  push_cast at h
  linear_combination h

/-- Griffiths Problem 6.24(a), Eq. (6.54) upper sign:
`B_ℓ'^{m'} ⟨n'ℓ'(m'−1)|V̂₋|nℓm⟩ − A_ℓ^m ⟨n'ℓ'm'|V̂₋|nℓ(m+1)⟩ = 2ħ ⟨n'ℓ'm'|V̂z|nℓm⟩`. -/
theorem rel_54_plus (B : AngMomBasis H ħ) {Vx Vy Vz : H →ₗ[ℂ] H}
    (hV : IsVectorOp ħ B.Lx B.Ly B.Lz Vx Vy Vz) (n n' ℓ ℓ' : ℕ) (m m' : ℤ) :
    ((Bdn ħ ℓ' m' : ℝ) : ℂ) * ⟪B.ψ n' ℓ' (m' - 1), vecMinus Vx Vy (B.ψ n ℓ m)⟫_ℂ -
      ((Aup ħ ℓ m : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', vecMinus Vx Vy (B.ψ n ℓ (m + 1))⟫_ℂ =
      2 * (ħ : ℂ) * ⟪B.ψ n' ℓ' m', Vz (B.ψ n ℓ m)⟫_ℂ := by
  have h := sandwich_Lp B (vecMinus Vx Vy) n n' ℓ ℓ' m m'
  rw [eq_6_54_plus hV, LinearMap.smul_apply, inner_smul_right] at h
  push_cast at h
  linear_combination h

/-- Griffiths Problem 6.24(a), Eq. (6.54) lower sign:
`A_ℓ'^{m'} ⟨n'ℓ'(m'+1)|V̂₊|nℓm⟩ − B_ℓ^m ⟨n'ℓ'm'|V̂₊|nℓ(m−1)⟩ = −2ħ ⟨n'ℓ'm'|V̂z|nℓm⟩`. -/
theorem rel_54_minus (B : AngMomBasis H ħ) {Vx Vy Vz : H →ₗ[ℂ] H}
    (hV : IsVectorOp ħ B.Lx B.Ly B.Lz Vx Vy Vz) (n n' ℓ ℓ' : ℕ) (m m' : ℤ) :
    ((Aup ħ ℓ' m' : ℝ) : ℂ) * ⟪B.ψ n' ℓ' (m' + 1), vecPlus Vx Vy (B.ψ n ℓ m)⟫_ℂ -
      ((Bdn ħ ℓ m : ℝ) : ℂ) * ⟪B.ψ n' ℓ' m', vecPlus Vx Vy (B.ψ n ℓ (m - 1))⟫_ℂ =
      -(2 * (ħ : ℂ)) * ⟪B.ψ n' ℓ' m', Vz (B.ψ n ℓ m)⟫_ℂ := by
  have h := sandwich_Lm B (vecPlus Vx Vy) n n' ℓ ℓ' m m'
  rw [eq_6_54_minus hV, LinearMap.smul_apply, inner_smul_right] at h
  push_cast at h
  linear_combination h

end Problem6_24

/-! ### Example 6.4: radial integrals for the hydrogen `n = 2` states (Eq. 6.48) -/

section RadialIntegrals

open MeasureTheory Set

/-- Radial function `R₂₀` of Griffiths Table 4.7: `R₂₀ = (1/√2) a^{−3/2} (1 − r/2a) e^{−r/2a}`. -/
def R20 (a r : ℝ) : ℝ :=
  (1 - r / (2 * a)) * Real.exp (-(r / (2 * a))) * (1 / (Real.sqrt 2 * a * Real.sqrt a))

/-- Radial function `R₂₁` of Griffiths Table 4.7: `R₂₁ = (1/√24) a^{−3/2} (r/a) e^{−r/2a}`. -/
def R21 (a r : ℝ) : ℝ :=
  r * Real.exp (-(r / (2 * a))) * (1 / (Real.sqrt 24 * a ^ 2 * Real.sqrt a))

/-- `∫₀^∞ tᵏ e^{−t/a} dt = k! a^{k+1}` (Gamma integral; core of the radial integrals). -/
theorem integral_pow_mul_exp_core (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-(t / a)) = (k.factorial : ℝ) * a ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := 1 / a)
    (by positivity) (by positivity)
  have e1 : ∀ t : ℝ, t ^ ((k : ℝ) + 1 - 1) * Real.exp (-(1 / a * t)) =
      t ^ k * Real.exp (-(t / a)) := by
    intro t
    rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, Real.rpow_natCast,
      show -(1 / a * t) = -(t / a) by ring]
  simp only [e1] at h
  rw [h, one_div_one_div, Real.Gamma_nat_eq_factorial,
    show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  ring

/-- Integrability of `tᵏ e^{−t/a}` on `(0, ∞)`. -/
theorem integrable_pow_mul_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(t / a))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := 1 / a)
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) one_pos (by positivity)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, Real.rpow_natCast]
  rw [show -(1 / a) * t = -(t / a) by ring]

/-- Pointwise identity `r⁴ |R₂₀(r)|² = (1/2a³)(r⁴ − r⁵/a + r⁶/4a²) e^{−r/a}`. -/
theorem radial_sq_R20 (a r : ℝ) (ha : 0 < a) :
    r ^ 4 * (R20 a r) ^ 2 = (1 / (2 * a ^ 3)) * (r ^ 4 * Real.exp (-(r / a))
      - (1 / a) * (r ^ 5 * Real.exp (-(r / a))) + (1 / (4 * a ^ 2)) * (r ^ 6 * Real.exp (-(r / a)))) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hE : Real.exp (-(r / (2 * a))) ^ 2 = Real.exp (-(r / a)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hc : (1 / (Real.sqrt 2 * a * Real.sqrt a)) ^ 2 = 1 / (2 * a ^ 3) := by
    rw [div_pow, mul_pow, mul_pow, hs2, hsa]; field_simp <;> ring
  unfold R20
  rw [mul_pow, mul_pow, hE, hc]
  field_simp <;> ring

/-- Pointwise identity `r⁴ |R₂₁(r)|² = (1/24a⁵) r⁶ e^{−r/a}`. -/
theorem radial_sq_R21 (a r : ℝ) (ha : 0 < a) :
    r ^ 4 * (R21 a r) ^ 2 = (1 / (24 * a ^ 5)) * (r ^ 6 * Real.exp (-(r / a))) := by
  have hs24 : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hE : Real.exp (-(r / (2 * a))) ^ 2 = Real.exp (-(r / a)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hc : (1 / (Real.sqrt 24 * a ^ 2 * Real.sqrt a)) ^ 2 = 1 / (24 * a ^ 5) := by
    rw [div_pow, mul_pow, mul_pow, hs24, hsa]; field_simp <;> ring
  unfold R21
  rw [mul_pow, mul_pow, hE, hc]
  ring

/-- Griffiths Eq. (6.48), radial part for `ψ₂₀₀` (Example 6.4(a)): `∫₀^∞ r² |R₂₀|² r² dr = 42 a²`
(the angular integral is 1 since `Y₀⁰` is normalised; the 3D reduction is not formalised). -/
theorem eq_6_48_radial_200 {a : ℝ} (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * (R20 a r) ^ 2 * r ^ 2 = 42 * a ^ 2 := by
  have hfun : (fun r : ℝ => r ^ 2 * (R20 a r) ^ 2 * r ^ 2) = fun r => (1 / (2 * a ^ 3)) *
      (r ^ 4 * Real.exp (-(r / a)) - (1 / a) * (r ^ 5 * Real.exp (-(r / a)))
        + (1 / (4 * a ^ 2)) * (r ^ 6 * Real.exp (-(r / a)))) := by
    funext r
    rw [← radial_sq_R20 a r ha]
    ring
  have i4 := integrable_pow_mul_exp 4 ha
  have i5 := integrable_pow_mul_exp 5 ha
  have i6 := integrable_pow_mul_exp 6 ha
  have j1 : IntegrableOn (fun t : ℝ => t ^ 4 * Real.exp (-(t / a)) - (1 / a) * (t ^ 5 * Real.exp (-(t / a))))
      (Ioi 0) := i4.sub (i5.const_mul _)
  have j2 : IntegrableOn (fun t : ℝ => (1 / (4 * a ^ 2)) * (t ^ 6 * Real.exp (-(t / a)))) (Ioi 0) :=
    i6.const_mul _
  have j3 : IntegrableOn (fun t : ℝ => (1 / a) * (t ^ 5 * Real.exp (-(t / a)))) (Ioi 0) :=
    i5.const_mul _
  rw [hfun, integral_const_mul, integral_add j1 j2, integral_sub i4 j3, integral_const_mul,
    integral_const_mul,
    integral_pow_mul_exp_core 4 ha, integral_pow_mul_exp_core 5 ha, integral_pow_mul_exp_core 6 ha]
  norm_num [Nat.factorial]
  field_simp
  ring

/-- Griffiths Eq. (6.48), radial part for `ψ₂₁ₘ` (Example 6.4(a)): `∫₀^∞ r² |R₂₁|² r² dr = 30 a²`. -/
theorem eq_6_48_radial_21 {a : ℝ} (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * (R21 a r) ^ 2 * r ^ 2 = 30 * a ^ 2 := by
  have hfun : (fun r : ℝ => r ^ 2 * (R21 a r) ^ 2 * r ^ 2) =
      fun r => (1 / (24 * a ^ 5)) * (r ^ 6 * Real.exp (-(r / a))) := by
    funext r
    rw [← radial_sq_R21 a r ha]
    ring
  rw [hfun, integral_const_mul, integral_pow_mul_exp_core 6 ha]
  norm_num [Nat.factorial]
  field_simp
  ring

end RadialIntegrals

end Griffiths.Ch6
