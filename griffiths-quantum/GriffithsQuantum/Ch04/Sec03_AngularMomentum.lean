import Mathlib
import GriffithsQuantum.Core.Hilbert

/-!
# Griffiths & Schroeter §4.3 "Angular Momentum" (book pp. 157–165)

Formalises the text of §4.3 (Eqs. 4.95–4.133, Figures 4.11–4.12 discussed in the text)
and Problems 4.21–4.27 that appear in this section.

Strategy.
* The commutator algebra of `L = r × p` (Eqs. 4.96–4.103, Problem 4.22) is derived, as in
  the book, from the canonical commutation relations (Eq. 4.10). These are formalised in an
  arbitrary associative `ℂ`-algebra `R` (the book's operators live in `Module.End ℂ H`),
  so the results hold in any realisation of the Heisenberg algebra.
* The ladder-operator algebra (Eqs. 4.104–4.119) is formalised on an arbitrary `ℂ`-vector
  space `H` with linear operators; the quantisation `ℓ ∈ ℤ/2` is proved from the
  termination of the ladder (Eqs. 4.110–4.119).
* The Hilbert-space facts (Eq. 4.100, Problem 4.21) use the Core `IsHermitian` /
  `uncertainty_principle` results.
* Spherical-coordinate statements (Eqs. 4.124–4.132, Problems 4.24–4.26) are formalised as
  explicit calculus identities on `ℝ → ℝ → ℂ` functions where feasible.
-/

noncomputable section

open Complex
open scoped InnerProductSpace ComplexConjugate

namespace Griffiths.Ch4

section Algebra

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Rewriting rule used to normal-order products: if `u v − v u = d` then
`v (u w) = u (v w) − d w`. -/
theorem ang_swap {u v d : R} (h : u * v - v * u = d) (w : R) :
    v * (u * w) = u * (v * w) - d * w := by
  subst h
  simp only [sub_mul, mul_assoc]
  abel

/-- The same rule for the last factor of a word: `v u = u v − d`. -/
theorem ang_swap1 {u v d : R} (h : u * v - v * u = d) :
    v * u = u * v - d := by
  subst h
  abel

/-- The canonical commutation relations of Griffiths Eq. (4.10) for the position and
momentum operators `x, y, z, p_x, p_y, p_z` of a single particle, in an arbitrary
associative `ℂ`-algebra `R`, with `ħ` real. -/
structure Canonical (R : Type*) [Ring R] [Algebra ℂ R] (ħ : ℝ) where
  x : R
  y : R
  z : R
  px : R
  py : R
  pz : R
  /-- `[x, p_x] = iħ`. -/
  hxpx : x * px - px * x = (I * ħ : ℂ) • (1 : R)
  /-- `[x, p_y] = 0`. -/
  hxpy : x * py - py * x = 0
  /-- `[x, p_z] = 0`. -/
  hxpz : x * pz - pz * x = 0
  /-- `[y, p_x] = 0`. -/
  hypx : y * px - px * y = 0
  /-- `[y, p_y] = iħ`. -/
  hypy : y * py - py * y = (I * ħ : ℂ) • (1 : R)
  /-- `[y, p_z] = 0`. -/
  hypz : y * pz - pz * y = 0
  /-- `[z, p_x] = 0`. -/
  hzpx : z * px - px * z = 0
  /-- `[z, p_y] = 0`. -/
  hzpy : z * py - py * z = 0
  /-- `[z, p_z] = iħ`. -/
  hzpz : z * pz - pz * z = (I * ħ : ℂ) • (1 : R)
  /-- `[x, y] = [x, z] = [y, z] = 0`. -/
  hxy : x * y - y * x = 0
  hxz : x * z - z * x = 0
  hyz : y * z - z * y = 0
  /-- `[p_x, p_y] = [p_x, p_z] = [p_y, p_z] = 0`. -/
  hpxpy : px * py - py * px = 0
  hpxpz : px * pz - pz * px = 0
  hpypz : py * pz - pz * py = 0

namespace Canonical

variable {ħ : ℝ} (C : Canonical R ħ)

/-- Griffiths Eq. (4.96): `L_x = y p_z − z p_y`. -/
def Lx : R := C.y * C.pz - C.z * C.py

/-- Griffiths Eq. (4.96): `L_y = z p_x − x p_z`. -/
def Ly : R := C.z * C.px - C.x * C.pz

/-- Griffiths Eq. (4.96): `L_z = x p_y − y p_x`. -/
def Lz : R := C.x * C.py - C.y * C.px

/-- Griffiths Eq. (4.98)–(4.99), first relation: `[L_x, L_y] = iħ L_z`. -/
theorem comm_Lx_Ly : ⁅C.Lx, C.Ly⁆ = (I * ħ : ℂ) • C.Lz := by
  simp only [Lx, Ly, Lz, Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, zero_mul, mul_zero, sub_zero, zero_sub,
    ang_swap C.hxy, ang_swap C.hxz, ang_swap C.hxpx, ang_swap C.hxpy, ang_swap C.hxpz,
    ang_swap C.hyz, ang_swap C.hypx, ang_swap C.hypy, ang_swap C.hypz, ang_swap C.hzpx,
    ang_swap C.hzpy, ang_swap C.hzpz, ang_swap C.hpxpy, ang_swap C.hpxpz, ang_swap C.hpypz,
    ang_swap1 C.hxy, ang_swap1 C.hxz, ang_swap1 C.hxpx, ang_swap1 C.hxpy, ang_swap1 C.hxpz,
    ang_swap1 C.hyz, ang_swap1 C.hypx, ang_swap1 C.hypy, ang_swap1 C.hypz, ang_swap1 C.hzpx,
    ang_swap1 C.hzpy, ang_swap1 C.hzpz, ang_swap1 C.hpxpy, ang_swap1 C.hpxpz, ang_swap1 C.hpypz]
  module

theorem comm_Ly_Lz : ⁅C.Ly, C.Lz⁆ = (I * ħ : ℂ) • C.Lx := by
  simp only [Lx, Ly, Lz, Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one, zero_mul, mul_zero, sub_zero, zero_sub,
    ang_swap C.hxy, ang_swap C.hxz, ang_swap C.hxpx, ang_swap C.hxpy, ang_swap C.hxpz,
    ang_swap C.hyz, ang_swap C.hypx, ang_swap C.hypy, ang_swap C.hypz, ang_swap C.hzpx,
    ang_swap C.hzpy, ang_swap C.hzpz, ang_swap C.hpxpy, ang_swap C.hpxpz, ang_swap C.hpypz,
    ang_swap1 C.hxy, ang_swap1 C.hxz, ang_swap1 C.hxpx, ang_swap1 C.hxpy, ang_swap1 C.hxpz,
    ang_swap1 C.hyz, ang_swap1 C.hypx, ang_swap1 C.hypy, ang_swap1 C.hypz, ang_swap1 C.hzpx,
    ang_swap1 C.hzpy, ang_swap1 C.hzpz, ang_swap1 C.hpxpy, ang_swap1 C.hpxpz, ang_swap1 C.hpypz]
  module

theorem comm_Lz_Lx : ⁅C.Lz, C.Lx⁆ = (I * ħ : ℂ) • C.Ly := by
  simp only [Lx, Ly, Lz, Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one, zero_mul, mul_zero, sub_zero, zero_sub,
    ang_swap C.hxy, ang_swap C.hxz, ang_swap C.hxpx, ang_swap C.hxpy, ang_swap C.hxpz,
    ang_swap C.hyz, ang_swap C.hypx, ang_swap C.hypy, ang_swap C.hypz, ang_swap C.hzpx,
    ang_swap C.hzpy, ang_swap C.hzpz, ang_swap C.hpxpy, ang_swap C.hpxpz, ang_swap C.hpypz,
    ang_swap1 C.hxy, ang_swap1 C.hxz, ang_swap1 C.hxpx, ang_swap1 C.hxpy, ang_swap1 C.hxpz,
    ang_swap1 C.hyz, ang_swap1 C.hypx, ang_swap1 C.hypy, ang_swap1 C.hypz, ang_swap1 C.hzpx,
    ang_swap1 C.hzpy, ang_swap1 C.hzpz, ang_swap1 C.hpxpy, ang_swap1 C.hpxpz, ang_swap1 C.hpypz]
  module

/-- Griffiths Problem 4.22(a): `[L_z, x] = iħ y`. -/
theorem comm_Lz_x : ⁅C.Lz, C.x⁆ = (I * ħ : ℂ) • C.y := by
  simp only [Lx, Ly, Lz, Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one, zero_mul, mul_zero, sub_zero, zero_sub,
    ang_swap C.hxy, ang_swap C.hxz, ang_swap C.hxpx, ang_swap C.hxpy, ang_swap C.hxpz,
    ang_swap C.hyz, ang_swap C.hypx, ang_swap C.hypy, ang_swap C.hypz, ang_swap C.hzpx,
    ang_swap C.hzpy, ang_swap C.hzpz, ang_swap C.hpxpy, ang_swap C.hpxpz, ang_swap C.hpypz,
    ang_swap1 C.hxy, ang_swap1 C.hxz, ang_swap1 C.hxpx, ang_swap1 C.hxpy, ang_swap1 C.hxpz,
    ang_swap1 C.hyz, ang_swap1 C.hypx, ang_swap1 C.hypy, ang_swap1 C.hypz, ang_swap1 C.hzpx,
    ang_swap1 C.hzpy, ang_swap1 C.hzpz, ang_swap1 C.hpxpy, ang_swap1 C.hpxpz, ang_swap1 C.hpypz]
  module

/-- Griffiths Problem 4.22(a): `[L_z, y] = −iħ x`. -/
theorem comm_Lz_y : ⁅C.Lz, C.y⁆ = (-(I * ħ : ℂ)) • C.x := by
  simp only [Lx, Ly, Lz, Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one, zero_mul, mul_zero, sub_zero, zero_sub,
    ang_swap C.hxy, ang_swap C.hxz, ang_swap C.hxpx, ang_swap C.hxpy, ang_swap C.hxpz,
    ang_swap C.hyz, ang_swap C.hypx, ang_swap C.hypy, ang_swap C.hypz, ang_swap C.hzpx,
    ang_swap C.hzpy, ang_swap C.hzpz, ang_swap C.hpxpy, ang_swap C.hpxpz, ang_swap C.hpypz,
    ang_swap1 C.hxy, ang_swap1 C.hxz, ang_swap1 C.hxpx, ang_swap1 C.hxpy, ang_swap1 C.hxpz,
    ang_swap1 C.hyz, ang_swap1 C.hypx, ang_swap1 C.hypy, ang_swap1 C.hypz, ang_swap1 C.hzpx,
    ang_swap1 C.hzpy, ang_swap1 C.hzpz, ang_swap1 C.hpxpy, ang_swap1 C.hpxpz, ang_swap1 C.hpypz]
  module

/-- Griffiths Problem 4.22(a): `[L_z, z] = 0`. -/
theorem comm_Lz_z : ⁅C.Lz, C.z⁆ = 0 := by
  simp only [Lx, Ly, Lz, Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one, zero_mul, mul_zero, sub_zero, zero_sub,
    ang_swap C.hxy, ang_swap C.hxz, ang_swap C.hxpx, ang_swap C.hxpy, ang_swap C.hxpz,
    ang_swap C.hyz, ang_swap C.hypx, ang_swap C.hypy, ang_swap C.hypz, ang_swap C.hzpx,
    ang_swap C.hzpy, ang_swap C.hzpz, ang_swap C.hpxpy, ang_swap C.hpxpz, ang_swap C.hpypz,
    ang_swap1 C.hxy, ang_swap1 C.hxz, ang_swap1 C.hxpx, ang_swap1 C.hxpy, ang_swap1 C.hxpz,
    ang_swap1 C.hyz, ang_swap1 C.hypx, ang_swap1 C.hypy, ang_swap1 C.hypz, ang_swap1 C.hzpx,
    ang_swap1 C.hzpy, ang_swap1 C.hzpz, ang_swap1 C.hpxpy, ang_swap1 C.hpxpz, ang_swap1 C.hpypz]
  module

/-- Griffiths Problem 4.22(a): `[L_z, p_x] = iħ p_y`. -/
theorem comm_Lz_px : ⁅C.Lz, C.px⁆ = (I * ħ : ℂ) • C.py := by
  simp only [Lx, Ly, Lz, Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one, zero_mul, mul_zero, sub_zero, zero_sub,
    ang_swap C.hxy, ang_swap C.hxz, ang_swap C.hxpx, ang_swap C.hxpy, ang_swap C.hxpz,
    ang_swap C.hyz, ang_swap C.hypx, ang_swap C.hypy, ang_swap C.hypz, ang_swap C.hzpx,
    ang_swap C.hzpy, ang_swap C.hzpz, ang_swap C.hpxpy, ang_swap C.hpxpz, ang_swap C.hpypz,
    ang_swap1 C.hxy, ang_swap1 C.hxz, ang_swap1 C.hxpx, ang_swap1 C.hxpy, ang_swap1 C.hxpz,
    ang_swap1 C.hyz, ang_swap1 C.hypx, ang_swap1 C.hypy, ang_swap1 C.hypz, ang_swap1 C.hzpx,
    ang_swap1 C.hzpy, ang_swap1 C.hzpz, ang_swap1 C.hpxpy, ang_swap1 C.hpxpz, ang_swap1 C.hpypz]
  module

/-- Griffiths Problem 4.22(a): `[L_z, p_y] = −iħ p_x`. -/
theorem comm_Lz_py : ⁅C.Lz, C.py⁆ = (-(I * ħ : ℂ)) • C.px := by
  simp only [Lx, Ly, Lz, Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one, zero_mul, mul_zero, sub_zero, zero_sub,
    ang_swap C.hxy, ang_swap C.hxz, ang_swap C.hxpx, ang_swap C.hxpy, ang_swap C.hxpz,
    ang_swap C.hyz, ang_swap C.hypx, ang_swap C.hypy, ang_swap C.hypz, ang_swap C.hzpx,
    ang_swap C.hzpy, ang_swap C.hzpz, ang_swap C.hpxpy, ang_swap C.hpxpz, ang_swap C.hpypz,
    ang_swap1 C.hxy, ang_swap1 C.hxz, ang_swap1 C.hxpx, ang_swap1 C.hxpy, ang_swap1 C.hxpz,
    ang_swap1 C.hyz, ang_swap1 C.hypx, ang_swap1 C.hypy, ang_swap1 C.hypz, ang_swap1 C.hzpx,
    ang_swap1 C.hzpy, ang_swap1 C.hzpz, ang_swap1 C.hpxpy, ang_swap1 C.hpxpz, ang_swap1 C.hpypz]
  module

/-- Griffiths Problem 4.22(a): `[L_z, p_z] = 0`. -/
theorem comm_Lz_pz : ⁅C.Lz, C.pz⁆ = 0 := by
  simp only [Lx, Ly, Lz, Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one, zero_mul, mul_zero, sub_zero, zero_sub,
    ang_swap C.hxy, ang_swap C.hxz, ang_swap C.hxpx, ang_swap C.hxpy, ang_swap C.hxpz,
    ang_swap C.hyz, ang_swap C.hypx, ang_swap C.hypy, ang_swap C.hypz, ang_swap C.hzpx,
    ang_swap C.hzpy, ang_swap C.hzpz, ang_swap C.hpxpy, ang_swap C.hpxpz, ang_swap C.hpypz,
    ang_swap1 C.hxy, ang_swap1 C.hxz, ang_swap1 C.hxpx, ang_swap1 C.hxpy, ang_swap1 C.hxpz,
    ang_swap1 C.hyz, ang_swap1 C.hypx, ang_swap1 C.hypy, ang_swap1 C.hypz, ang_swap1 C.hzpx,
    ang_swap1 C.hzpy, ang_swap1 C.hzpz, ang_swap1 C.hpxpy, ang_swap1 C.hpxpz, ang_swap1 C.hpypz]
  module

/-- Griffiths Problem 4.22(c): `[L_z, r²] = 0` with `r² = x² + y² + z²`. -/
theorem comm_Lz_r2 : ⁅C.Lz, C.x * C.x + C.y * C.y + C.z * C.z⁆ = 0 := by
  simp only [Lx, Ly, Lz, Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one, zero_mul, mul_zero, sub_zero, zero_sub,
    ang_swap C.hxy, ang_swap C.hxz, ang_swap C.hxpx, ang_swap C.hxpy, ang_swap C.hxpz,
    ang_swap C.hyz, ang_swap C.hypx, ang_swap C.hypy, ang_swap C.hypz, ang_swap C.hzpx,
    ang_swap C.hzpy, ang_swap C.hzpz, ang_swap C.hpxpy, ang_swap C.hpxpz, ang_swap C.hpypz,
    ang_swap1 C.hxy, ang_swap1 C.hxz, ang_swap1 C.hxpx, ang_swap1 C.hxpy, ang_swap1 C.hxpz,
    ang_swap1 C.hyz, ang_swap1 C.hypx, ang_swap1 C.hypy, ang_swap1 C.hypz, ang_swap1 C.hzpx,
    ang_swap1 C.hzpy, ang_swap1 C.hzpz, ang_swap1 C.hpxpy, ang_swap1 C.hpxpz, ang_swap1 C.hpypz]
  module

/-- Griffiths Problem 4.22(c): `[L_z, p²] = 0` with `p² = p_x² + p_y² + p_z²`. -/
theorem comm_Lz_p2 : ⁅C.Lz, C.px * C.px + C.py * C.py + C.pz * C.pz⁆ = 0 := by
  simp only [Lx, Ly, Lz, Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one, zero_mul, mul_zero, sub_zero, zero_sub,
    ang_swap C.hxy, ang_swap C.hxz, ang_swap C.hxpx, ang_swap C.hxpy, ang_swap C.hxpz,
    ang_swap C.hyz, ang_swap C.hypx, ang_swap C.hypy, ang_swap C.hypz, ang_swap C.hzpx,
    ang_swap C.hzpy, ang_swap C.hzpz, ang_swap C.hpxpy, ang_swap C.hpxpz, ang_swap C.hpypz,
    ang_swap1 C.hxy, ang_swap1 C.hxz, ang_swap1 C.hxpx, ang_swap1 C.hxpy, ang_swap1 C.hxpz,
    ang_swap1 C.hyz, ang_swap1 C.hypx, ang_swap1 C.hypy, ang_swap1 C.hypz, ang_swap1 C.hzpx,
    ang_swap1 C.hzpy, ang_swap1 C.hzpz, ang_swap1 C.hpxpy, ang_swap1 C.hpxpz, ang_swap1 C.hpypz]
  module

end Canonical

/-- The angular-momentum algebra of Griffiths Eq. (4.99): operators `L_x, L_y, L_z` with
`[L_x, L_y] = iħ L_z` and cyclic permutations, in an arbitrary `ℂ`-algebra `R`. -/
structure AngAlg (R : Type*) [Ring R] [Algebra ℂ R] (ħ : ℝ) where
  Lx : R
  Ly : R
  Lz : R
  /-- `[L_x, L_y] = iħ L_z` (Eq. 4.99). -/
  hxy : Lx * Ly - Ly * Lx = (I * ħ : ℂ) • Lz
  /-- `[L_y, L_z] = iħ L_x` (Eq. 4.99). -/
  hyz : Ly * Lz - Lz * Ly = (I * ħ : ℂ) • Lx
  /-- `[L_z, L_x] = iħ L_y` (Eq. 4.99), written as `[L_x, L_z] = −iħ L_y`. -/
  hzx : Lx * Lz - Lz * Lx = (-(I * ħ : ℂ)) • Ly

namespace AngAlg

variable {ħ : ℝ} (A : AngAlg R ħ)

/-- The square of the total angular momentum, `L² = L_x² + L_y² + L_z²` (Eq. 4.101). -/
def Lsq : R := A.Lx * A.Lx + A.Ly * A.Ly + A.Lz * A.Lz

/-- The raising operator `L_+ = L_x + i L_y` (Eq. 4.105). -/
def Lp : R := A.Lx + I • A.Ly

/-- The lowering operator `L_- = L_x − i L_y` (Eq. 4.105). -/
def Lm : R := A.Lx - I • A.Ly

/-- Griffiths Eq. (4.102): `[L², L_x] = 0`. -/
theorem comm_Lsq_Lx : ⁅A.Lsq, A.Lx⁆ = 0 := by
  simp only [Lsq, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, one_mul, mul_one, zero_mul, mul_zero,
    sub_zero, zero_sub, ang_swap A.hxy, ang_swap A.hyz, ang_swap A.hzx,
    ang_swap1 A.hxy, ang_swap1 A.hyz, ang_swap1 A.hzx]
  module

/-- Griffiths Eq. (4.102): `[L², L_y] = 0`. -/
theorem comm_Lsq_Ly : ⁅A.Lsq, A.Ly⁆ = 0 := by
  simp only [Lsq, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, one_mul, mul_one, zero_mul, mul_zero,
    sub_zero, zero_sub, ang_swap A.hxy, ang_swap A.hyz, ang_swap A.hzx,
    ang_swap1 A.hxy, ang_swap1 A.hyz, ang_swap1 A.hzx]
  module

/-- Griffiths Eq. (4.102): `[L², L_z] = 0`. -/
theorem comm_Lsq_Lz : ⁅A.Lsq, A.Lz⁆ = 0 := by
  simp only [Lsq, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, one_mul, mul_one, zero_mul, mul_zero,
    sub_zero, zero_sub, ang_swap A.hxy, ang_swap A.hyz, ang_swap A.hzx,
    ang_swap1 A.hxy, ang_swap1 A.hyz, ang_swap1 A.hzx]
  module

/-- Griffiths Eq. (4.112), lowering after raising: `L_- L_+ = L² − L_z² − ħ L_z`. -/
theorem Lm_mul_Lp : A.Lm * A.Lp = A.Lsq - A.Lz * A.Lz - (ħ : ℂ) • A.Lz := by
  have h : A.Lx * A.Ly = A.Ly * A.Lx + (I * ħ : ℂ) • A.Lz := by
    rw [← sub_eq_iff_eq_add']; exact A.hxy
  have hII : I * (I * (ħ : ℂ)) = -(ħ : ℂ) := by rw [← mul_assoc, I_mul_I]; ring
  simp only [Lm, Lp, Lsq, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_add, smul_sub]
  rw [h]
  simp only [smul_add, smul_smul, hII, I_mul_I]
  module

/-- Griffiths Eq. (4.112), raising after lowering: `L_+ L_- = L² − L_z² + ħ L_z`. -/
theorem Lp_mul_Lm : A.Lp * A.Lm = A.Lsq - A.Lz * A.Lz + (ħ : ℂ) • A.Lz := by
  have h : A.Lx * A.Ly = A.Ly * A.Lx + (I * ħ : ℂ) • A.Lz := by
    rw [← sub_eq_iff_eq_add']; exact A.hxy
  have hII : I * (I * (ħ : ℂ)) = -(ħ : ℂ) := by rw [← mul_assoc, I_mul_I]; ring
  simp only [Lm, Lp, Lsq, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_add, smul_sub]
  rw [h]
  simp only [smul_add, smul_smul, hII, I_mul_I]
  module

/-- Griffiths Eq. (4.106): `[L_z, L_+] = ħ L_+`. -/
theorem comm_Lz_Lp : ⁅A.Lz, A.Lp⁆ = (ħ : ℂ) • A.Lp := by
  have e1 : A.Lz * A.Lx = A.Lx * A.Lz + (I * ħ : ℂ) • A.Ly := by
    have h' : (I * ħ : ℂ) • A.Ly = -((-(I * ħ : ℂ)) • A.Ly) := by rw [neg_smul, neg_neg]
    rw [h', ← A.hzx]; abel
  have e2 : A.Lz * A.Ly = A.Ly * A.Lz - (I * ħ : ℂ) • A.Lx := by
    rw [← A.hyz]; abel
  have hII : I * (I * (ħ : ℂ)) = -(ħ : ℂ) := by rw [← mul_assoc, I_mul_I]; ring
  simp only [Lp, Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add,
    smul_smul]
  rw [e1, e2]
  simp only [smul_add, smul_sub, smul_smul, hII]
  module

end AngAlg

end Algebra

section Ladder

variable {R : Type*} [Ring R] [Algebra ℂ R]
variable {ħ : ℝ} {H : Type*} [AddCommGroup H] [Module ℂ H]

namespace AngAlg

/-- Griffiths Eq. (4.106), lowering version: `[L_z, L_−] = −ħ L_−`. -/
theorem comm_Lz_Lm (A : AngAlg (H →ₗ[ℂ] H) ħ) : ⁅A.Lz, A.Lm⁆ = (-(ħ : ℂ)) • A.Lm := by
  have e1 : A.Lz * A.Lx = A.Lx * A.Lz + (I * ħ : ℂ) • A.Ly := by
    have h' : (I * ħ : ℂ) • A.Ly = -((-(I * ħ : ℂ)) • A.Ly) := by rw [neg_smul, neg_neg]
    rw [h', ← A.hzx]; abel
  have e2 : A.Lz * A.Ly = A.Ly * A.Lz - (I * ħ : ℂ) • A.Lx := by
    rw [← A.hyz]; abel
  have hII : I * (I * (ħ : ℂ)) = -(ħ : ℂ) := by rw [← mul_assoc, I_mul_I]; ring
  simp only [Lm, Ring.lie_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
    smul_smul]
  rw [e1, e2]
  simp only [smul_add, smul_sub, smul_smul, hII]
  module

/-- `L²` commutes with `L_−` (Eq. 4.107 for the lowering operator). -/
theorem comm_Lsq_Lm (A : AngAlg R ħ) : ⁅A.Lsq, A.Lm⁆ = 0 := by
  have h1 : A.Lsq * A.Lx - A.Lx * A.Lsq = 0 := by
    have := A.comm_Lsq_Lx; rwa [Ring.lie_def] at this
  have h2 : A.Lsq * A.Ly - A.Ly * A.Lsq = 0 := by
    have := A.comm_Lsq_Ly; rwa [Ring.lie_def] at this
  rw [Lm, Ring.lie_def]
  calc A.Lsq * (A.Lx - I • A.Ly) - (A.Lx - I • A.Ly) * A.Lsq
      = (A.Lsq * A.Lx - A.Lx * A.Lsq) - I • (A.Lsq * A.Ly - A.Ly * A.Lsq) := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
    _ = 0 := by rw [h1, h2]; simp

/-- `L²` commutes with `L_+` (Eq. 4.107). -/
theorem comm_Lsq_Lp (A : AngAlg R ħ) : ⁅A.Lsq, A.Lp⁆ = 0 := by
  have h1 : A.Lsq * A.Lx - A.Lx * A.Lsq = 0 := by
    have := A.comm_Lsq_Lx; rwa [Ring.lie_def] at this
  have h2 : A.Lsq * A.Ly - A.Ly * A.Lsq = 0 := by
    have := A.comm_Lsq_Ly; rwa [Ring.lie_def] at this
  rw [Lp, Ring.lie_def]
  calc A.Lsq * (A.Lx + I • A.Ly) - (A.Lx + I • A.Ly) * A.Lsq
      = (A.Lsq * A.Lx - A.Lx * A.Lsq) + I • (A.Lsq * A.Ly - A.Ly * A.Lsq) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]; abel
    _ = 0 := by rw [h1, h2]; simp

/-- Griffiths Eq. (4.108): if `L² f = λ f` then `L² (L_+ f) = λ L_+ f`. -/
theorem Lsq_Lp_eigen (A : AngAlg (H →ₗ[ℂ] H) ħ) {f : H} {lam : ℂ} (hf : A.Lsq f = lam • f) :
    A.Lsq (A.Lp f) = lam • A.Lp f := by
  have hc : A.Lsq * A.Lp = A.Lp * A.Lsq := sub_eq_zero.mp (A.comm_Lsq_Lp)
  have := congrArg (fun T : H →ₗ[ℂ] H => T f) hc
  simp only [mul_apply_eq_comp] at this
  rw [this, hf, map_smul]

/-- Griffiths Eq. (4.108), lowering version: `L² (L_− f) = λ L_− f`. -/
theorem Lsq_Lm_eigen (A : AngAlg (H →ₗ[ℂ] H) ħ) {f : H} {lam : ℂ} (hf : A.Lsq f = lam • f) :
    A.Lsq (A.Lm f) = lam • A.Lm f := by
  have hc : A.Lsq * A.Lm = A.Lm * A.Lsq := sub_eq_zero.mp (A.comm_Lsq_Lm)
  have := congrArg (fun T : H →ₗ[ℂ] H => T f) hc
  simp only [mul_apply_eq_comp] at this
  rw [this, hf, map_smul]

/-- Griffiths Eq. (4.109): if `L_z f = μ f` then `L_z (L_+ f) = (μ + ħ) L_+ f`. -/
theorem Lz_Lp_eigen (A : AngAlg (H →ₗ[ℂ] H) ħ) {f : H} {μ : ℂ} (hf : A.Lz f = μ • f) :
    A.Lz (A.Lp f) = (μ + (ħ : ℂ)) • A.Lp f := by
  have h := A.comm_Lz_Lp
  rw [Ring.lie_def] at h
  have h2 := congrArg (fun T : H →ₗ[ℂ] H => T f) h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hf, map_smul]
    at h2
  rw [add_smul, ← h2]; abel

/-- Griffiths Eq. (4.109), lowering version: `L_z (L_− f) = (μ − ħ) L_− f`. -/
theorem Lz_Lm_eigen (A : AngAlg (H →ₗ[ℂ] H) ħ) {f : H} {μ : ℂ} (hf : A.Lz f = μ • f) :
    A.Lz (A.Lm f) = (μ - (ħ : ℂ)) • A.Lm f := by
  have h := A.comm_Lz_Lm
  rw [Ring.lie_def] at h
  have h2 := congrArg (fun T : H →ₗ[ℂ] H => T f) h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hf, map_smul]
    at h2
  have h3 : A.Lz (A.Lm f) = μ • A.Lm f + (-(ħ : ℂ)) • A.Lm f := by
    rw [← h2]; abel
  rw [h3]; module

/-- Griffiths Eq. (4.113): at the top rung (`L_+ f_t = 0`, `L_z f_t = ħℓ f_t`),
`L² f_t = ħ² ℓ(ℓ+1) f_t`. -/
theorem Lsq_top (A : AngAlg (H →ₗ[ℂ] H) ħ) {f : H} {ℓ : ℝ} (hup : A.Lp f = 0)
    (hz : A.Lz f = ((ħ : ℂ) * (ℓ : ℂ)) • f) :
    A.Lsq f = ((ħ : ℂ) ^ 2 * ((ℓ : ℂ) * ((ℓ : ℂ) + 1))) • f := by
  have hsq : A.Lsq = A.Lm * A.Lp + A.Lz * A.Lz + (ħ : ℂ) • A.Lz := by
    rw [A.Lm_mul_Lp]; abel
  rw [hsq]
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, hup, map_zero,
    hz, map_smul, smul_smul]
  module

/-- Griffiths Eqs. (4.114)–(4.116): at the bottom rung (`L_− f_b = 0`, `L_z f_b = ħℓ̄ f_b`),
`L² f_b = ħ² ℓ̄(ℓ̄ − 1) f_b`. -/
theorem Lsq_bottom (A : AngAlg (H →ₗ[ℂ] H) ħ) {g : H} {lb : ℝ} (hdown : A.Lm g = 0)
    (hz : A.Lz g = ((ħ : ℂ) * (lb : ℂ)) • g) :
    A.Lsq g = ((ħ : ℂ) ^ 2 * ((lb : ℂ) * (lb : ℂ) - (lb : ℂ))) • g := by
  have hsq : A.Lsq = A.Lp * A.Lm + A.Lz * A.Lz - (ħ : ℂ) • A.Lz := by
    rw [A.Lp_mul_Lm]; abel
  rw [hsq]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    hdown, map_zero, hz, map_smul, smul_smul]
  module

/-- The `L_z` eigenvalues along the lowering ladder (Eq. 4.109 iterated): the vector
`L_−^k f` has `L_z` eigenvalue `ħ(ℓ − k)`. -/
theorem Lz_ladder (A : AngAlg (H →ₗ[ℂ] H) ħ) {f : H} {ℓ : ℝ}
    (hz : A.Lz f = ((ħ : ℂ) * (ℓ : ℂ)) • f) (k : ℕ) :
    A.Lz ((A.Lm ^ k) f) = ((ħ : ℂ) * ((ℓ : ℂ) - (k : ℂ))) • (A.Lm ^ k) f := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, Lz_Lm_eigen A ih]
    rw [show ((ħ : ℂ) * ((ℓ : ℂ) - ((k + 1 : ℕ) : ℂ))) = (ħ : ℂ) * ((ℓ : ℂ) - (k : ℂ)) - ħ by
      push_cast; ring]

/-- `L²` is constant along the lowering ladder: `L² (L_−^k f) = ħ² ℓ(ℓ+1) L_−^k f`. -/
theorem Lsq_ladder (A : AngAlg (H →ₗ[ℂ] H) ħ) {f : H} {ℓ : ℝ} (hup : A.Lp f = 0)
    (hz : A.Lz f = ((ħ : ℂ) * (ℓ : ℂ)) • f) (k : ℕ) :
    A.Lsq ((A.Lm ^ k) f) = ((ħ : ℂ) ^ 2 * ((ℓ : ℂ) * ((ℓ : ℂ) + 1))) • (A.Lm ^ k) f := by
  induction k with
  | zero =>
    simp only [pow_zero, Module.End.one_apply]
    exact Lsq_top A hup hz
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact Lsq_Lm_eigen A ih

/-- **Quantisation of the ladder** (Griffiths Eqs. 4.110–4.119). Suppose `f ≠ 0` is a top
rung (`L_+ f = 0`, `L_z f = ħℓ f`) and the lowering ladder terminates after `N` steps at a
nonzero bottom rung `g = L_−^N f` (`L_− g = 0`). Then `2ℓ = N`, so `ℓ` is an integer or a
half-integer, `ℓ = N/2`, and the `L_z` eigenvalues `ħ(ℓ − k)`, `k = 0, …, N`, are `ħm` with
`m = −ℓ, …, ℓ`. (The ladder must terminate because `L²` is bounded below by `L_z²`; that
input is the finite-length hypothesis here.) -/
theorem ladder_quantization (A : AngAlg (H →ₗ[ℂ] H) ħ) (hħ : ħ ≠ 0) {f : H} {ℓ : ℝ}
    (hup : A.Lp f = 0) (hz : A.Lz f = ((ħ : ℂ) * (ℓ : ℂ)) • f)
    (N : ℕ) (hg : (A.Lm ^ N) f ≠ 0) (hbot : A.Lm ((A.Lm ^ N) f) = 0) :
    2 * ℓ = (N : ℝ) := by
  have hb1 := Lsq_bottom (lb := ℓ - (N : ℝ)) A hbot (by
    rw [Lz_ladder A hz N]
    congr 1
    push_cast
    ring)
  have hb2 := Lsq_ladder A hup hz N
  have hdiff : ((ħ : ℂ) ^ 2 * ((ℓ : ℂ) * ((ℓ : ℂ) + 1))
      - (ħ : ℂ) ^ 2 * (((ℓ - N : ℝ) : ℂ) * ((ℓ - N : ℝ) : ℂ) - ((ℓ - N : ℝ) : ℂ)))
      • (A.Lm ^ N) f = 0 := by
    rw [sub_smul, ← hb2, ← hb1, sub_self]
  have hcoef : (ħ : ℂ) ^ 2 * (((ℓ : ℂ) * ((ℓ : ℂ) + 1))
      - (((ℓ - N : ℝ) : ℂ) * ((ℓ - N : ℝ) : ℂ) - ((ℓ - N : ℝ) : ℂ))) = 0 := by
    rcases smul_eq_zero.mp hdiff with h | h
    · rw [mul_sub]; exact h
    · exact absurd h hg
  have hfac : (ħ : ℂ) ^ 2 * (((N : ℂ) + 1) * (2 * (ℓ : ℂ) - (N : ℂ))) = 0 := by
    push_cast at hcoef
    linear_combination hcoef
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd h (pow_ne_zero 2 hħC)
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (Nat.cast_add_one_ne_zero N)
  have h2 : (2 : ℂ) * (ℓ : ℂ) = (N : ℂ) := sub_eq_zero.mp h
  exact_mod_cast h2

/-- Griffiths Eq. (4.119): under the hypotheses of `ladder_quantization`, `ℓ = N/2` for some
natural number `N`, i.e. `ℓ` is an integer or a half-integer. -/
theorem ladder_half_integer (A : AngAlg (H →ₗ[ℂ] H) ħ) (hħ : ħ ≠ 0) {f : H} {ℓ : ℝ}
    (hup : A.Lp f = 0) (hz : A.Lz f = ((ħ : ℂ) * (ℓ : ℂ)) • f)
    (N : ℕ) (hg : (A.Lm ^ N) f ≠ 0) (hbot : A.Lm ((A.Lm ^ N) f) = 0) :
    ∃ N : ℕ, ℓ = (N : ℝ) / 2 :=
  ⟨N, by linarith [ladder_quantization A hħ hup hz N hg hbot]⟩

end AngAlg

end Ladder

section Hilbert

variable {ħ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace AngAlg

/-- Griffiths Eq. (4.100): `σ_{L_x} σ_{L_y} ≥ (ħ/2) |⟨L_z⟩|`, from the generalised
uncertainty principle (Core `Quantum.uncertainty_principle`) and `[L_x, L_y] = iħ L_z`. -/
theorem uncertainty_Lx_Ly (A : AngAlg (H →ₗ[ℂ] H) ħ) (hħ : 0 ≤ ħ)
    (hLx : Quantum.IsHermitian A.Lx) (hLy : Quantum.IsHermitian A.Ly)
    (hLz : Quantum.IsHermitian A.Lz) {ψ : H} (hψ : ‖ψ‖ = 1) :
    ħ / 2 * ‖Quantum.expect A.Lz ψ‖ ≤ Quantum.stdDev A.Lx ψ * Quantum.stdDev A.Ly ψ := by
  have hcomm : ⁅A.Lx, A.Ly⁆ = (I * ħ : ℂ) • A.Lz := by
    rw [Ring.lie_def]; exact A.hxy
  have hc : Quantum.expect ⁅A.Lx, A.Ly⁆ ψ = (I * ħ : ℂ) * Quantum.expect A.Lz ψ := by
    rw [hcomm]; unfold Quantum.expect; rw [LinearMap.smul_apply, inner_smul_right]
  have hre : (Quantum.expect ⁅A.Lx, A.Ly⁆ ψ / (2 * I)).re
      = ħ / 2 * (Quantum.expect A.Lz ψ).re := by
    rw [hc]
    have h : (I * (ħ : ℂ)) * Quantum.expect A.Lz ψ / (2 * I)
        = ((ħ / 2 : ℝ) : ℂ) * Quantum.expect A.Lz ψ := by
      field_simp
      push_cast
      ring
    rw [h, Complex.re_ofReal_mul]
  have hkey := Quantum.uncertainty_principle hLx hLy hψ
  rw [hre] at hkey
  have hE : Quantum.expect A.Lz ψ = ((Quantum.expect A.Lz ψ).re : ℂ) := by
    apply Complex.ext <;> simp [Quantum.expect_im_eq_zero hLz ψ]
  have hnorm : ‖Quantum.expect A.Lz ψ‖ = |(Quantum.expect A.Lz ψ).re| := by
    conv_lhs => rw [hE]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hvx : 0 ≤ Quantum.variance A.Lx ψ := by unfold Quantum.variance; positivity
  have hvy : 0 ≤ Quantum.variance A.Ly ψ := by unfold Quantum.variance; positivity
  have hprod : Quantum.stdDev A.Lx ψ * Quantum.stdDev A.Ly ψ
      = Real.sqrt (Quantum.variance A.Lx ψ * Quantum.variance A.Ly ψ) := by
    unfold Quantum.stdDev; rw [Real.sqrt_mul hvx]
  rw [hprod]
  apply Real.le_sqrt_of_sq_le
  have h2 : (ħ / 2 * |(Quantum.expect A.Lz ψ).re|) ^ 2
      = (ħ / 2 * (Quantum.expect A.Lz ψ).re) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
  rw [h2]
  exact hkey

/-- The lowering operator is the Hermitian conjugate of the raising operator
(Problem 4.21 hint): `⟨L_+ u | v⟩ = ⟨u | L_− v⟩`, for Hermitian `L_x, L_y`. -/
theorem adjoint_Lp (A : AngAlg (H →ₗ[ℂ] H) ħ) (hLx : Quantum.IsHermitian A.Lx)
    (hLy : Quantum.IsHermitian A.Ly) (u v : H) :
    ⟪A.Lp u, v⟫_ℂ = ⟪u, A.Lm v⟫_ℂ := by
  simp only [Lp, Lm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
  rw [← hLx u v, ← hLy u v]
  ring

/-- Hermitian conjugate, the other way: `⟨L_− u | v⟩ = ⟨u | L_+ v⟩`. -/
theorem adjoint_Lm (A : AngAlg (H →ₗ[ℂ] H) ħ) (hLx : Quantum.IsHermitian A.Lx)
    (hLy : Quantum.IsHermitian A.Ly) (u v : H) :
    ⟪A.Lm u, v⟫_ℂ = ⟪u, A.Lp v⟫_ℂ := by
  simp only [Lp, Lm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_add_right, inner_sub_left, inner_smul_left, inner_smul_right, Complex.conj_I]
  rw [← hLx u v, ← hLy u v]
  ring

/-- Problem 4.21 (norm of the raised state): for a normalised eigenvector `f` of `L²` and
`L_z`, `‖L_+ f‖² = ħ² [ℓ(ℓ+1) − m(m+1)]`. -/
theorem norm_sq_Lp (A : AngAlg (H →ₗ[ℂ] H) ħ) (hLx : Quantum.IsHermitian A.Lx)
    (hLy : Quantum.IsHermitian A.Ly) {f : H} {ℓ m : ℝ} (hf : ‖f‖ = 1)
    (hz : A.Lz f = ((ħ : ℂ) * (m : ℂ)) • f)
    (hsq : A.Lsq f = ((ħ : ℂ) ^ 2 * ((ℓ : ℂ) * ((ℓ : ℂ) + 1))) • f) :
    ‖A.Lp f‖ ^ 2 = ħ ^ 2 * (ℓ * (ℓ + 1) - m * (m + 1)) := by
  have hw : A.Lm (A.Lp f) = (((ħ : ℂ) ^ 2 * ((ℓ : ℂ) * ((ℓ : ℂ) + 1)))
      - (ħ : ℂ) ^ 2 * (m : ℂ) ^ 2 - (ħ : ℂ) ^ 2 * (m : ℂ)) • f := by
    have h := congrArg (fun T : H →ₗ[ℂ] H => T f) A.Lm_mul_Lp
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, hsq, hz, map_smul,
      smul_smul] at h
    rw [h]
    module
  have hff : ⟪f, f⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hf]; simp
  have hkey : ⟪A.Lp f, A.Lp f⟫_ℂ = ((ħ ^ 2 * (ℓ * (ℓ + 1) - m * (m + 1)) : ℝ) : ℂ) := by
    rw [adjoint_Lp A hLx hLy f (A.Lp f), hw, inner_smul_right, hff]
    push_cast
    ring
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (A.Lp f)
  rw [hkey] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact h.symm

/-- Problem 4.21 (norm of the lowered state): `‖L_− f‖² = ħ² [ℓ(ℓ+1) − m(m−1)]`. -/
theorem norm_sq_Lm (A : AngAlg (H →ₗ[ℂ] H) ħ) (hLx : Quantum.IsHermitian A.Lx)
    (hLy : Quantum.IsHermitian A.Ly) {f : H} {ℓ m : ℝ} (hf : ‖f‖ = 1)
    (hz : A.Lz f = ((ħ : ℂ) * (m : ℂ)) • f)
    (hsq : A.Lsq f = ((ħ : ℂ) ^ 2 * ((ℓ : ℂ) * ((ℓ : ℂ) + 1))) • f) :
    ‖A.Lm f‖ ^ 2 = ħ ^ 2 * (ℓ * (ℓ + 1) - m * (m - 1)) := by
  have hw : A.Lp (A.Lm f) = (((ħ : ℂ) ^ 2 * ((ℓ : ℂ) * ((ℓ : ℂ) + 1)))
      - (ħ : ℂ) ^ 2 * (m : ℂ) ^ 2 + (ħ : ℂ) ^ 2 * (m : ℂ)) • f := by
    have h := congrArg (fun T : H →ₗ[ℂ] H => T f) A.Lp_mul_Lm
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, hsq, hz, map_smul, smul_smul] at h
    rw [h]
    module
  have hff : ⟪f, f⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hf]; simp
  have hkey : ⟪A.Lm f, A.Lm f⟫_ℂ = ((ħ ^ 2 * (ℓ * (ℓ + 1) - m * (m - 1)) : ℝ) : ℂ) := by
    rw [adjoint_Lm A hLx hLy f (A.Lm f), hw, inner_smul_right, hff]
    push_cast
    ring
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (A.Lm f)
  rw [hkey] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact h.symm

/-- Problem 4.21 (the constant `A^m_ℓ`, Eq. 4.120–4.121): if `L_+ f = a g` with `g` normalised
and `ħ > 0`, then `|a| = ħ √((ℓ − m)(ℓ + m + 1))`. The phase of `a` is a convention (the book
takes it real and positive). -/
theorem norm_raising_coeff (A : AngAlg (H →ₗ[ℂ] H) ħ) (hħ : 0 < ħ)
    (hLx : Quantum.IsHermitian A.Lx) (hLy : Quantum.IsHermitian A.Ly)
    {f g : H} {a : ℂ} {ℓ m : ℝ} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (hz : A.Lz f = ((ħ : ℂ) * (m : ℂ)) • f)
    (hsq : A.Lsq f = ((ħ : ℂ) ^ 2 * ((ℓ : ℂ) * ((ℓ : ℂ) + 1))) • f)
    (hLp : A.Lp f = a • g) :
    ‖a‖ = ħ * Real.sqrt ((ℓ - m) * (ℓ + m + 1)) := by
  have h1 := norm_sq_Lp A hLx hLy hf hz hsq
  rw [hLp, norm_smul, hg, mul_one] at h1
  have hX : 0 ≤ (ℓ - m) * (ℓ + m + 1) := by
    have hn : 0 ≤ ‖a‖ ^ 2 := by positivity
    have hpos : 0 < ħ ^ 2 := by positivity
    have heq : ħ ^ 2 * (ℓ * (ℓ + 1) - m * (m + 1)) = ħ ^ 2 * ((ℓ - m) * (ℓ + m + 1)) := by ring
    rw [heq] at h1
    by_contra hneg
    push_neg at hneg
    have : ħ ^ 2 * ((ℓ - m) * (ℓ + m + 1)) < 0 := mul_neg_of_pos_of_neg hpos hneg
    linarith
  have hsqrt : ‖a‖ = Real.sqrt (‖a‖ ^ 2) := (Real.sqrt_sq (norm_nonneg a)).symm
  rw [hsqrt]
  have heq : ħ ^ 2 * (ℓ * (ℓ + 1) - m * (m + 1)) = ħ ^ 2 * ((ℓ - m) * (ℓ + m + 1)) := by ring
  rw [h1, heq, Real.sqrt_mul (by positivity), Real.sqrt_sq hħ.le]

end AngAlg

end Hilbert

section Torque

variable {R : Type*} [Ring R] [Algebra ℂ R]

namespace Canonical

variable {ħ : ℝ} (C : Canonical R ħ)

/-- If `a` commutes with `L`, then `⁅k • a + V, L⁆ = ⁅V, L⁆`. -/
theorem bracket_smul_add_of_comm (a V L : R) (k : ℝ) (h : a * L = L * a) :
    ⁅k • a + V, L⁆ = ⁅V, L⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h]
  abel

/-- Griffiths Problem 4.22(d), operator form: the kinetic term `p²` commutes with `L_z`
(Problem 4.22(c)), so `[H, L_z] = [V, L_z]` for `H = p²/(2m) + V`. -/
theorem comm_kinetic_Lz (m : ℝ) (V : R) :
    ⁅(1 / (2 * m) : ℝ) • (C.px * C.px + C.py * C.py + C.pz * C.pz) + V, C.Lz⁆
      = ⁅V, C.Lz⁆ := by
  have h := C.comm_Lz_p2
  rw [Ring.lie_def, sub_eq_zero] at h
  exact bracket_smul_add_of_comm _ V C.Lz _ h.symm

/-- Griffiths Problem 4.23(a), operator form: with `[p_x, V] = −iħ ∂_xV` and
`[p_y, V] = −iħ ∂_yV` (Vx, Vy the partial derivatives of `V`), and `V` commuting with the
positions, `[L_z, V] = −iħ(x ∂_yV − y ∂_xV)`. -/
theorem comm_Lz_V (V Vx Vy : R) (hxV : ⁅C.x, V⁆ = 0) (hyV : ⁅C.y, V⁆ = 0)
    (hpxV : ⁅C.px, V⁆ = (-(I * ħ : ℂ)) • Vx) (hpyV : ⁅C.py, V⁆ = (-(I * ħ : ℂ)) • Vy) :
    ⁅C.Lz, V⁆ = (-(I * ħ : ℂ)) • (C.x * Vy - C.y * Vx) := by
  have e : ⁅C.Lz, V⁆ = C.x * ⁅C.py, V⁆ + ⁅C.x, V⁆ * C.py
      - (C.y * ⁅C.px, V⁆ + ⁅C.y, V⁆ * C.px) := by
    simp only [Lz, Ring.lie_def]
    noncomm_ring
  rw [e, hxV, hyV, hpxV, hpyV]
  simp only [zero_mul, add_zero, zero_add, mul_smul_comm, smul_sub]

/-- Griffiths Problem 4.23(a), operator form of the torque theorem: the Ehrenfest factor
`(i/ħ)[H, L_z]` equals `N_z = −(x ∂_yV − y ∂_xV)`, the `z`-component of `r × (−∇V)`.
Hence `d⟨L_z⟩/dt = (i/ħ)⟨[H, L_z]⟩ = ⟨N_z⟩` (Core `Quantum.ehrenfest` supplies the
time-derivative identity for a bounded Hamiltonian). -/
theorem torque_operator (m : ℝ) (V Vx Vy : R) (hħ : (ħ : ℂ) ≠ 0)
    (hxV : ⁅C.x, V⁆ = 0) (hyV : ⁅C.y, V⁆ = 0)
    (hpxV : ⁅C.px, V⁆ = (-(I * ħ : ℂ)) • Vx) (hpyV : ⁅C.py, V⁆ = (-(I * ħ : ℂ)) • Vy) :
    (I / (ħ : ℂ)) • ⁅(1 / (2 * m) : ℝ) • (C.px * C.px + C.py * C.py + C.pz * C.pz) + V, C.Lz⁆
      = -(C.x * Vy - C.y * Vx) := by
  rw [comm_kinetic_Lz C m V]
  have hVL : ⁅V, C.Lz⁆ = (I * ħ : ℂ) • (C.x * Vy - C.y * Vx) := by
    have hskew : ⁅V, C.Lz⁆ = -⁅C.Lz, V⁆ := by
      simp only [Ring.lie_def]; noncomm_ring
    rw [hskew, C.comm_Lz_V V Vx Vy hxV hyV hpxV hpyV, neg_smul, neg_neg]
  rw [hVL, smul_smul]
  have hc : I / (ħ : ℂ) * (I * ħ) = -1 := by
    have h : I / (ħ : ℂ) * (I * ħ) = I * I * ((ħ : ℂ) / ħ) := by ring
    rw [h, div_self hħ, mul_one, I_mul_I]
  rw [hc, neg_one_smul]

end Canonical

/-- The radial potential `V(x, y, z) = F(r)`, `r = √(x² + y² + z²)`. -/
def radialPot (F : ℝ → ℂ) (x y z : ℝ) : ℂ := F (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))

/-- Griffiths Problem 4.23(b) and 4.22(d): for a spherically symmetric potential `V(r)`,
the torque `x ∂_yV − y ∂_xV` vanishes everywhere, so `[L_z, V] = 0` and `d⟨L_z⟩/dt = 0`. -/
theorem radial_torque_zero (F : ℝ → ℂ) (hF : Differentiable ℝ F) (x y z : ℝ) :
    x * deriv (fun s => radialPot F x s z) y - y * deriv (fun t => radialPot F t y z) x = 0 := by
  by_cases h0 : x ^ 2 + y ^ 2 + z ^ 2 = 0
  · have hx2 : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy2 : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hx : x = 0 := (pow_eq_zero_iff two_ne_zero).mp hx2
    have hy : y = 0 := (pow_eq_zero_iff two_ne_zero).mp hy2
    subst hx; subst hy; simp
  · have hA : HasDerivAt (fun s : ℝ => s ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have hB : HasDerivAt (fun s : ℝ => x ^ 2 + s ^ 2 + z ^ 2) (2 * y) y :=
      (hA.const_add (x ^ 2)).add_const (z ^ 2)
    have hA' : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hB' : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2 + z ^ 2) (2 * x) x :=
      (hA'.add_const (y ^ 2)).add_const (z ^ 2)
    have hC := hB.sqrt h0
    have hC' := hB'.sqrt h0
    have hDy : HasDerivAt (fun s => F (Real.sqrt (x ^ 2 + s ^ 2 + z ^ 2)))
        ((2 * y / (2 * Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)))
          • deriv F (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))) y :=
      (hF _).hasDerivAt.scomp y hC
    have hDx : HasDerivAt (fun t => F (Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2)))
        ((2 * x / (2 * Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)))
          • deriv F (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))) x :=
      (hF _).hasDerivAt.scomp x hC'
    unfold radialPot
    rw [hDy.deriv, hDx.deriv, Complex.real_smul, Complex.real_smul]
    push_cast
    ring

end Torque

section Spherical

/-- Cross product of two vectors in `ℝ × ℝ × ℝ` (Griffiths Eq. 4.95, `L = r × p`). -/
def cross3 (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- Griffiths Eq. (4.123)–(4.125): `r̂ = (sinθ cosφ, sinθ sinφ, cosθ)`. -/
def rHat (θ φ : ℝ) : ℝ × ℝ × ℝ := (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ)

/-- Griffiths Eq. (4.125): `θ̂ = (cosθ cosφ, cosθ sinφ, −sinθ)`. -/
def thetaHat (θ φ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ)

/-- Griffiths Eq. (4.126): `φ̂ = (−sinφ, cosφ, 0)`. -/
def phiHat (φ : ℝ) : ℝ × ℝ × ℝ := (-Real.sin φ, Real.cos φ, 0)

/-- Griffiths Eq. (4.124) (ingredient): `r̂ × θ̂ = φ̂`. -/
theorem rHat_cross_thetaHat (θ φ : ℝ) : cross3 (rHat θ φ) (thetaHat θ φ) = phiHat φ := by
  have h := Real.sin_sq_add_cos_sq θ
  simp only [cross3, rHat, thetaHat, phiHat, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-Real.sin φ) * h
  · linear_combination (Real.cos φ) * h
  · ring

/-- Griffiths Eq. (4.124) (ingredient): `r̂ × φ̂ = −θ̂`. -/
theorem rHat_cross_phiHat (θ φ : ℝ) :
    cross3 (rHat θ φ) (phiHat φ) = (-(thetaHat θ φ).1, -(thetaHat θ φ).2.1, -(thetaHat θ φ).2.2) := by
  simp only [cross3, rHat, thetaHat, phiHat, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · linear_combination (Real.sin θ) * Real.sin_sq_add_cos_sq φ

/-- The spherical point `r(sinθ cosφ, sinθ sinφ, cosθ)`. -/
def sphPt (r θ φ : ℝ) : ℝ × ℝ × ℝ :=
  (r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ)

/-- Cartesian component `L_z = x p_y − y p_x = −iħ(x ∂_y − y ∂_x)` (Eq. 4.96) acting on a
differentiable function `ψ : ℝ × ℝ × ℝ → ℂ`, evaluated at `p`. Partial derivatives are the
Fréchet derivative in the coordinate directions. -/
def LzCart (ħ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  -(I * ħ) * (p.1 * fderiv ℝ ψ p (0, 1, 0) - p.2.1 * fderiv ℝ ψ p (1, 0, 0))

/-- `L_x = y p_z − z p_y` as an operator on functions of `(x,y,z)` (Eq. 4.96). -/
def LxCart (ħ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  -(I * ħ) * (p.2.1 * fderiv ℝ ψ p (0, 0, 1) - p.2.2 * fderiv ℝ ψ p (0, 1, 0))

/-- `L_y = z p_x − x p_z` as an operator on functions of `(x,y,z)` (Eq. 4.96). -/
def LyCart (ħ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  -(I * ħ) * (p.2.2 * fderiv ℝ ψ p (1, 0, 0) - p.1 * fderiv ℝ ψ p (0, 0, 1))

/-- A real-linear functional on `ℝ × ℝ × ℝ` with values in `ℂ` decomposes along the basis. -/
theorem lin_decomp (L : ℝ × ℝ × ℝ →L[ℝ] ℂ) (v : ℝ × ℝ × ℝ) :
    L v = (v.1 : ℂ) * L (1, 0, 0) + (v.2.1 : ℂ) * L (0, 1, 0) + (v.2.2 : ℂ) * L (0, 0, 1) := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ))
      + v.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, Complex.real_smul]

/-- Chain rule along a curve `s` in `ℝ³`: `d/du ψ(s u) = Dψ(s t)·s'(t)`. -/
theorem hasDerivAt_comp_curve {ψ : ℝ × ℝ × ℝ → ℂ} {s : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ}
    {t : ℝ} (hψ : DifferentiableAt ℝ ψ (s t)) (hs : HasDerivAt s v t) :
    HasDerivAt (fun u => ψ (s u)) (fderiv ℝ ψ (s t) v) t :=
  hψ.hasFDerivAt.comp_hasDerivAt t hs

/-- The `φ`-derivative of the spherical point: `∂_φ sphPt = (−r sinθ sinφ, r sinθ cosφ, 0)`. -/
theorem hasDerivAt_sphPt_phi (r θ φ : ℝ) :
    HasDerivAt (fun u => sphPt r θ u)
      (-(r * Real.sin θ * Real.sin φ), r * Real.sin θ * Real.cos φ, (0 : ℝ)) φ := by
  have h1 : HasDerivAt (fun u => r * Real.sin θ * Real.cos u)
      (-(r * Real.sin θ * Real.sin φ)) φ := by
    simpa using (Real.hasDerivAt_cos φ).const_mul (r * Real.sin θ)
  have h2 : HasDerivAt (fun u => r * Real.sin θ * Real.sin u)
      (r * Real.sin θ * Real.cos φ) φ := (Real.hasDerivAt_sin φ).const_mul (r * Real.sin θ)
  have h3 : HasDerivAt (fun _ : ℝ => r * Real.cos θ) 0 φ := hasDerivAt_const _ _
  exact h1.prodMk (h2.prodMk h3)

/-- Griffiths Eq. (4.129): `L_z = −iħ ∂/∂φ` in spherical coordinates. -/
theorem Lz_spherical (ħ r θ φ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (hψ : DifferentiableAt ℝ ψ (sphPt r θ φ)) :
    LzCart ħ ψ (sphPt r θ φ) = (-(I * ħ)) * deriv (fun u => ψ (sphPt r θ u)) φ := by
  have hd := hasDerivAt_comp_curve hψ (hasDerivAt_sphPt_phi r θ φ)
  rw [hd.deriv]
  rw [lin_decomp (fderiv ℝ ψ (sphPt r θ φ)) _]
  simp only [LzCart, sphPt]
  push_cast
  ring

end Spherical

section SphericalLxLy

/-- The `θ`-derivative of the spherical point. -/
theorem hasDerivAt_sphPt_theta (r θ φ : ℝ) :
    HasDerivAt (fun u => sphPt r u φ)
      (r * Real.cos θ * Real.cos φ, r * Real.cos θ * Real.sin φ, -(r * Real.sin θ)) θ := by
  have h1 : HasDerivAt (fun u => r * Real.sin u * Real.cos φ)
      (r * Real.cos θ * Real.cos φ) θ :=
    ((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.cos φ)
  have h2 : HasDerivAt (fun u => r * Real.sin u * Real.sin φ)
      (r * Real.cos θ * Real.sin φ) θ :=
    ((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.sin φ)
  have h3 : HasDerivAt (fun u => r * Real.cos u) (-(r * Real.sin θ)) θ := by
    simpa using (Real.hasDerivAt_cos θ).const_mul r
  exact h1.prodMk (h2.prodMk h3)

/-- Complex-valued trigonometric facts used in the spherical computations. -/
theorem sin_cos_facts (θ φ : ℝ) (hs : Real.sin θ ≠ 0) :
    (Complex.sin φ) ^ 2 + (Complex.cos φ) ^ 2 = 1 ∧
      Complex.sin θ * (Complex.sin θ)⁻¹ = 1 := by
  refine ⟨?_, ?_⟩
  · have h := Real.sin_sq_add_cos_sq φ
    have h' : Complex.sin (φ : ℂ) ^ 2 + Complex.cos (φ : ℂ) ^ 2 = 1 := by
      rw [← Complex.ofReal_sin, ← Complex.ofReal_cos]
      exact_mod_cast h
    exact h'
  · have hC : Complex.sin (θ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sin]; exact_mod_cast hs
    exact mul_inv_cancel₀ hC

/-- Griffiths Eq. (4.127): `L_x = −iħ(−sinφ ∂_θ − cosφ cotθ ∂_φ)` in spherical coordinates
(valid for `sinθ ≠ 0`, where `cotθ = cosθ/sinθ`). -/
theorem Lx_spherical (ħ r θ φ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (hψ : DifferentiableAt ℝ ψ (sphPt r θ φ))
    (hs : Real.sin θ ≠ 0) :
    LxCart ħ ψ (sphPt r θ φ) = (-(I * ħ)) *
      (-(Real.sin φ : ℂ) * deriv (fun u => ψ (sphPt r u φ)) θ
        - (Real.cos φ : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) *
          deriv (fun u => ψ (sphPt r θ u)) φ) := by
  have hψθ : DifferentiableAt ℝ ψ ((fun u => sphPt r u φ) θ) := hψ
  have hψφ : DifferentiableAt ℝ ψ ((fun u => sphPt r θ u) φ) := hψ
  have hdθ := hasDerivAt_comp_curve (s := fun u => sphPt r u φ) hψθ
    (hasDerivAt_sphPt_theta r θ φ)
  have hdφ := hasDerivAt_comp_curve (s := fun u => sphPt r θ u) hψφ
    (hasDerivAt_sphPt_phi r θ φ)
  obtain ⟨hsc, hinv⟩ := sin_cos_facts θ φ hs
  rw [hdθ.deriv, hdφ.deriv,
    lin_decomp (fderiv ℝ ψ (sphPt r θ φ)) (r * Real.cos θ * Real.cos φ, r * Real.cos θ * Real.sin φ,
      -(r * Real.sin θ)),
    lin_decomp (fderiv ℝ ψ (sphPt r θ φ)) (-(r * Real.sin θ * Real.sin φ), r * Real.sin θ * Real.cos φ, 0)]
  simp only [LxCart]
  set D := fderiv ℝ ψ (sphPt r θ φ) with hD
  simp only [sphPt]
  push_cast
  linear_combination (-(I * ħ) * D (0, 1, 0) * r * Complex.cos θ) * hsc
    + (-(I * ħ) * (D (0, 1, 0) * r * Complex.cos θ * Complex.cos φ ^ 2
      - D (1, 0, 0) * r * Complex.cos θ * Complex.cos φ * Complex.sin φ))
      * hinv

/-- Griffiths Eq. (4.128): `L_y = −iħ(cosφ ∂_θ − sinφ cotθ ∂_φ)` in spherical coordinates
(valid for `sinθ ≠ 0`). -/
theorem Ly_spherical (ħ r θ φ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (hψ : DifferentiableAt ℝ ψ (sphPt r θ φ))
    (hs : Real.sin θ ≠ 0) :
    LyCart ħ ψ (sphPt r θ φ) = (-(I * ħ)) *
      ((Real.cos φ : ℂ) * deriv (fun u => ψ (sphPt r u φ)) θ
        - (Real.sin φ : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) *
          deriv (fun u => ψ (sphPt r θ u)) φ) := by
  have hψθ : DifferentiableAt ℝ ψ ((fun u => sphPt r u φ) θ) := hψ
  have hψφ : DifferentiableAt ℝ ψ ((fun u => sphPt r θ u) φ) := hψ
  have hdθ := hasDerivAt_comp_curve (s := fun u => sphPt r u φ) hψθ
    (hasDerivAt_sphPt_theta r θ φ)
  have hdφ := hasDerivAt_comp_curve (s := fun u => sphPt r θ u) hψφ
    (hasDerivAt_sphPt_phi r θ φ)
  obtain ⟨hsc, hinv⟩ := sin_cos_facts θ φ hs
  rw [hdθ.deriv, hdφ.deriv,
    lin_decomp (fderiv ℝ ψ (sphPt r θ φ)) (r * Real.cos θ * Real.cos φ, r * Real.cos θ * Real.sin φ,
      -(r * Real.sin θ)),
    lin_decomp (fderiv ℝ ψ (sphPt r θ φ)) (-(r * Real.sin θ * Real.sin φ), r * Real.sin θ * Real.cos φ, 0)]
  simp only [LyCart]
  set D := fderiv ℝ ψ (sphPt r θ φ) with hD
  simp only [sphPt]
  push_cast
  linear_combination (-(-(I * ħ) * D (1, 0, 0) * r * Complex.cos θ)) * hsc
    + ((-(I * ħ)) * (-(D (1, 0, 0) * r * Complex.cos θ * Complex.sin φ ^ 2)
      + D (0, 1, 0) * r * Complex.cos θ * Complex.cos φ * Complex.sin φ))
      * hinv

end SphericalLxLy

section LadderExtras

namespace AngAlg

variable {ħ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Griffiths Problem 4.21 (lowering coefficient, Eq. 4.120–4.121): if `L_− f = b g` with `f, g`
normalised and `ħ > 0`, then `|b| = ħ √((ℓ + m)(ℓ − m + 1))`, i.e. `|B^m_ℓ| = ħ√((ℓ+m)(ℓ−m+1))`. -/
theorem norm_lowering_coeff (A : AngAlg (H →ₗ[ℂ] H) ħ) (hħ : 0 < ħ)
    (hLx : Quantum.IsHermitian A.Lx) (hLy : Quantum.IsHermitian A.Ly)
    {f g : H} {b : ℂ} {ℓ m : ℝ} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (hz : A.Lz f = ((ħ : ℂ) * (m : ℂ)) • f)
    (hsq : A.Lsq f = ((ħ : ℂ) ^ 2 * ((ℓ : ℂ) * ((ℓ : ℂ) + 1))) • f)
    (hLm : A.Lm f = b • g) :
    ‖b‖ = ħ * Real.sqrt ((ℓ + m) * (ℓ - m + 1)) := by
  have h1 := norm_sq_Lm A hLx hLy hf hz hsq
  rw [hLm, norm_smul, hg, mul_one] at h1
  have heq : ħ ^ 2 * (ℓ * (ℓ + 1) - m * (m - 1)) = ħ ^ 2 * ((ℓ + m) * (ℓ - m + 1)) := by ring
  have hX : 0 ≤ (ℓ + m) * (ℓ - m + 1) := by
    have hn : 0 ≤ ‖b‖ ^ 2 := by positivity
    have hpos : 0 < ħ ^ 2 := by positivity
    rw [heq] at h1
    by_contra hneg
    push_neg at hneg
    have : ħ ^ 2 * ((ℓ + m) * (ℓ - m + 1)) < 0 := mul_neg_of_pos_of_neg hpos hneg
    linarith
  have hsqrt : ‖b‖ = Real.sqrt (‖b‖ ^ 2) := (Real.sqrt_sq (norm_nonneg b)).symm
  rw [hsqrt, h1, heq, Real.sqrt_mul (by positivity), Real.sqrt_sq hħ.le]

end AngAlg

/-- Griffiths Eq. (4.117): the bottom-rung eigenvalue `ℓ̄` satisfies `ℓ̄(ℓ̄ − 1) = ℓ(ℓ + 1)`
exactly when `ℓ̄ = ℓ + 1` or `ℓ̄ = −ℓ`; the first is absurd (it would sit above the top rung),
leaving `ℓ̄ = −ℓ`. This is the algebraic step. -/
theorem bottom_rung_cases (ℓ lb : ℝ) (h : lb * (lb - 1) = ℓ * (ℓ + 1)) :
    lb = ℓ + 1 ∨ lb = -ℓ := by
  have hf : (lb - (ℓ + 1)) * (lb + ℓ) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hf with h1 | h1
  · left; linarith
  · right; linarith

/-- Griffiths Eq. (4.117) combined with the "absurd" case: if the bottom rung lies strictly
below the top rung, `ℓ̄ = −ℓ` (so `ℓ̄ ≤ 0` when `ℓ ≥ 0`). -/
theorem bottom_rung_eq_neg (ℓ lb : ℝ) (hℓ : 0 ≤ ℓ) (hlt : lb < ℓ + 1)
    (h : lb * (lb - 1) = ℓ * (ℓ + 1)) : lb = -ℓ := by
  rcases bottom_rung_cases ℓ lb h with h1 | h1
  · exact absurd h1 (ne_of_lt hlt)
  · exact h1

/-- Griffiths Figure 4.12 discussion: for `ℓ > 0`, `√(ℓ(ℓ+1)) > ℓ`, so the length of `L`
(in units of `ħ`) always exceeds its largest `z`-component. -/
theorem sqrt_l_l1_gt_l (ℓ : ℝ) (hℓ : 0 < ℓ) : ℓ < Real.sqrt (ℓ * (ℓ + 1)) := by
  rw [Real.lt_sqrt hℓ.le]
  nlinarith

/-- Griffiths Figure 4.12 discussion: for `ℓ = 2`, `|L| = √6 ≈ 2.45` (in units of `ħ`). -/
theorem sqrt6_approx : (2.44 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < 2.45 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have hs := Real.sqrt_nonneg 6
  constructor <;> nlinarith

end LadderExtras

section SphericalLadder

/-- The Cartesian raising operator `L_+ = L_x + i L_y` applied to `ψ`, evaluated at `p`. -/
def LpCart (ħ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  LxCart ħ ψ p + I * LyCart ħ ψ p

/-- The Cartesian lowering operator `L_− = L_x − i L_y` applied to `ψ`, evaluated at `p`. -/
def LmCart (ħ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  LxCart ħ ψ p - I * LyCart ħ ψ p

/-- `e^{iφ} = cosφ + i sinφ` for real `φ`. -/
theorem exp_I_mul_real (φ : ℝ) :
    Complex.exp (I * φ) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I := by
  rw [show (I * (φ : ℂ)) = (φ : ℂ) * I from mul_comm _ _, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- `e^{−iφ} = cosφ − i sinφ` for real `φ`. -/
theorem exp_neg_I_mul_real (φ : ℝ) :
    Complex.exp (-(I * φ)) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I := by
  rw [show (-(I * (φ : ℂ))) = ((-φ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  push_cast
  ring

/-- Griffiths Eq. (4.130): `L_+ = ħ e^{iφ}(∂_θ + i cotθ ∂_φ)` in spherical coordinates, for `ψ`
evaluated on the sphere of radius `r` (`sinθ ≠ 0`). -/
theorem Lp_spherical (ħ r θ φ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (hψ : DifferentiableAt ℝ ψ (sphPt r θ φ))
    (hs : Real.sin θ ≠ 0) :
    LpCart ħ ψ (sphPt r θ φ) = (ħ : ℂ) * Complex.exp (I * φ) *
      (deriv (fun u => ψ (sphPt r u φ)) θ
        + I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv (fun u => ψ (sphPt r θ u)) φ) := by
  unfold LpCart
  rw [Lx_spherical ħ r θ φ ψ hψ hs, Ly_spherical ħ r θ φ ψ hψ hs, exp_I_mul_real]
  set Dt := deriv (fun u => ψ (sphPt r u φ)) θ
  set Dp := deriv (fun u => ψ (sphPt r θ u)) φ
  linear_combination (-(ħ : ℂ) * (Real.cos φ : ℂ) * Dt) * Complex.I_sq

/-- Griffiths Eq. (4.130): `L_− = −ħ e^{−iφ}(∂_θ − i cotθ ∂_φ)` in spherical coordinates. -/
theorem Lm_spherical (ħ r θ φ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (hψ : DifferentiableAt ℝ ψ (sphPt r θ φ))
    (hs : Real.sin θ ≠ 0) :
    LmCart ħ ψ (sphPt r θ φ) = (-(ħ : ℂ)) * Complex.exp (-(I * φ)) *
      (deriv (fun u => ψ (sphPt r u φ)) θ
        - I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv (fun u => ψ (sphPt r θ u)) φ) := by
  unfold LmCart
  rw [Lx_spherical ħ r θ φ ψ hψ hs, Ly_spherical ħ r θ φ ψ hψ hs, exp_neg_I_mul_real]
  set Dt := deriv (fun u => ψ (sphPt r u φ)) θ
  set Dp := deriv (fun u => ψ (sphPt r θ u)) φ
  linear_combination ((ħ : ℂ) * (Real.cos φ : ℂ) * Dt) * Complex.I_sq

end SphericalLadder

section TestFunctions

/-- The spherical-coordinate ladder operators acting on functions `F(θ, φ)`
(Eqs. 4.129–4.130): `L_z = −iħ ∂_φ`, `L_± = ±ħ e^{±iφ}(∂_θ ± i cotθ ∂_φ)`. -/
def tLp (ħ : ℝ) (F : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  (ħ : ℂ) * Complex.exp (I * (φ : ℂ)) *
    (deriv (fun u => F u φ) θ + I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv (fun v => F θ v) φ)

/-- Lowering operator in spherical coordinates (Eq. 4.130). -/
def tLm (ħ : ℝ) (F : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  (-(ħ : ℂ)) * Complex.exp (-(I * (φ : ℂ))) *
    (deriv (fun u => F u φ) θ - I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv (fun v => F θ v) φ)

/-- `L_z = −iħ ∂/∂φ` (Eq. 4.129) acting on functions of `(θ, φ)`. -/
def tLz (ħ : ℝ) (F : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  (-(I * ħ : ℂ)) * deriv (fun v => F θ v) φ

/-- The test-function family `F(θ, φ) = g(θ) e^{imφ}` (the azimuthal dependence of the
eigenfunctions `f^m_ℓ`). The results below are proved for this family only (a clearly labelled
special case of Problem 4.24, as suggested by the book's hint to "use a test function"). -/
def testF (g : ℝ → ℂ) (m : ℝ) (θ φ : ℝ) : ℂ :=
  g θ * Complex.exp (I * ((m * φ : ℝ) : ℂ))

/-- Derivative of `φ ↦ e^{imφ}`. -/
theorem hasDerivAt_expIm (m φ : ℝ) :
    HasDerivAt (fun v : ℝ => Complex.exp (I * ((m * v : ℝ) : ℂ)))
      (Complex.exp (I * ((m * φ : ℝ) : ℂ)) * (I * (m : ℂ))) φ := by
  have h1 : HasDerivAt (fun v : ℝ => m * v) m φ := by
    simpa using (hasDerivAt_id φ).const_mul m
  exact (((h1.ofReal_comp).const_mul I).cexp)

/-- Product of an `θ`-dependent factor with `e^{ikφ}`: `L_±` on `a(θ) e^{ikφ}`. -/
theorem tLp_sep (ħ : ℝ) (a : ℝ → ℂ) (a' : ℂ) (k : ℝ) (θ φ : ℝ) (ha : HasDerivAt a a' θ) :
    tLp ħ (fun u v => a u * Complex.exp (I * ((k * v : ℝ) : ℂ))) θ φ
      = (ħ : ℂ) * Complex.exp (I * (φ : ℂ)) * Complex.exp (I * ((k * φ : ℝ) : ℂ)) *
        (a' + I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * (a θ * (I * (k : ℂ)))) := by
  unfold tLp
  have hu : deriv (fun u => a u * Complex.exp (I * ((k * φ : ℝ) : ℂ))) θ
      = a' * Complex.exp (I * ((k * φ : ℝ) : ℂ)) := (ha.mul_const _).deriv
  have hv : deriv (fun v => a θ * Complex.exp (I * ((k * v : ℝ) : ℂ))) φ
      = a θ * (Complex.exp (I * ((k * φ : ℝ) : ℂ)) * (I * (k : ℂ))) :=
    ((hasDerivAt_expIm k φ).const_mul (a θ)).deriv
  simp only
  rw [hu, hv]
  ring

/-- `L_−` on `a(θ) e^{ikφ}`. -/
theorem tLm_sep (ħ : ℝ) (a : ℝ → ℂ) (a' : ℂ) (k : ℝ) (θ φ : ℝ) (ha : HasDerivAt a a' θ) :
    tLm ħ (fun u v => a u * Complex.exp (I * ((k * v : ℝ) : ℂ))) θ φ
      = (-(ħ : ℂ)) * Complex.exp (-(I * (φ : ℂ))) * Complex.exp (I * ((k * φ : ℝ) : ℂ)) *
        (a' - I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * (a θ * (I * (k : ℂ)))) := by
  unfold tLm
  have hu : deriv (fun u => a u * Complex.exp (I * ((k * φ : ℝ) : ℂ))) θ
      = a' * Complex.exp (I * ((k * φ : ℝ) : ℂ)) := (ha.mul_const _).deriv
  have hv : deriv (fun v => a θ * Complex.exp (I * ((k * v : ℝ) : ℂ))) φ
      = a θ * (Complex.exp (I * ((k * φ : ℝ) : ℂ)) * (I * (k : ℂ))) :=
    ((hasDerivAt_expIm k φ).const_mul (a θ)).deriv
  simp only
  rw [hu, hv]
  ring

/-- `e^{i(m−1)φ} e^{iφ} = e^{imφ}`. -/
theorem exp_shift (m φ : ℝ) :
    Complex.exp (I * ((m * φ : ℝ) : ℂ)) = Complex.exp (I * (φ : ℂ)) *
      Complex.exp (I * (((m - 1) * φ : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- `L_−` acting on `g(θ) e^{imφ}` (Eq. 4.130 applied to the test family): the result is
`−ħ (g' + m cotθ g) e^{i(m−1)φ}`. -/
theorem tLm_testF (ħ m : ℝ) (g : ℝ → ℂ) (hg : Differentiable ℝ g) (θ φ : ℝ) :
    tLm ħ (testF g m) θ φ = (-(ħ : ℂ) * (deriv g θ + (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)
        * g θ)) * Complex.exp (I * (((m - 1) * φ : ℝ) : ℂ)) := by
  have hu : deriv (fun u => testF g m u φ) θ = deriv g θ * Complex.exp (I * ((m * φ : ℝ) : ℂ)) :=
    ((hg θ).hasDerivAt.mul_const _).deriv
  have hv : deriv (fun v => testF g m θ v) φ
      = g θ * (Complex.exp (I * ((m * φ : ℝ) : ℂ)) * (I * (m : ℂ))) :=
    ((hasDerivAt_expIm m φ).const_mul (g θ)).deriv
  unfold tLm
  have hinv : Complex.exp (-(I * (φ : ℂ))) * Complex.exp (I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [hu, hv, exp_shift m φ]
  linear_combination (-(ħ : ℂ) * deriv g θ * Complex.exp (I * (((m - 1) * φ : ℝ) : ℂ))
      + (ħ : ℂ) * (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * g θ * I ^ 2
        * Complex.exp (I * (((m - 1) * φ : ℝ) : ℂ))) * hinv
    + ((ħ : ℂ) * (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * g θ
        * Complex.exp (I * (((m - 1) * φ : ℝ) : ℂ))) * Complex.I_sq

/-- Griffiths Eq. (4.131) (Problem 4.24(a)), for the test family `g(θ) e^{imφ}`:
`L_+ L_− = −ħ² (∂_θ² + cotθ ∂_θ + cot²θ ∂_φ² + i ∂_φ)` acting on `g(θ) e^{imφ}`, which after
`∂_φ → im`, `∂_φ² → −m²` reads `−ħ² e^{imφ}(g'' + cotθ g' − m² cot²θ g − m g)`. -/
theorem tLp_tLm_testF (ħ m : ℝ) (g : ℝ → ℂ) (hg : Differentiable ℝ g)
    (hg2 : Differentiable ℝ (deriv g)) (θ φ : ℝ) (hs : Real.sin θ ≠ 0) :
    tLp ħ (tLm ħ (testF g m)) θ φ = -((ħ : ℂ) ^ 2) * Complex.exp (I * ((m * φ : ℝ) : ℂ)) *
      (deriv (deriv g) θ + ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv g θ
        - (m : ℂ) ^ 2 * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) ^ 2 * g θ - (m : ℂ) * g θ) := by
  have hG : tLm ħ (testF g m) = fun u v => (-(ħ : ℂ) * (deriv g u
      + (m : ℂ) * ((Real.cos u / Real.sin u : ℝ) : ℂ) * g u)) * Complex.exp (I * (((m - 1) * v : ℝ) : ℂ)) :=
    funext fun u => funext fun v => tLm_testF ħ m g hg u v
  have hcot : HasDerivAt (fun u : ℝ => ((Real.cos u / Real.sin u : ℝ) : ℂ))
      ((((-Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ) / Real.sin θ ^ 2 : ℝ)) : ℂ) θ :=
    ((Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hs).ofReal_comp
  have hterm := (hcot.const_mul (m : ℂ)).mul (hg θ).hasDerivAt
  have ha : HasDerivAt (fun u : ℝ => -(ħ : ℂ) * (deriv g u
      + (m : ℂ) * ((Real.cos u / Real.sin u : ℝ) : ℂ) * g u))
      (-(ħ : ℂ) * (deriv (deriv g) θ + ((m : ℂ) * ((((-Real.sin θ * Real.sin θ
        - Real.cos θ * Real.cos θ) / Real.sin θ ^ 2 : ℝ)) : ℂ) * g θ
        + (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv g θ))) θ :=
    (((hg2 θ).hasDerivAt.add hterm).const_mul (-(ħ : ℂ))).congr_deriv (by ring)
  have hCr : (-Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ) / Real.sin θ ^ 2
      = -((Real.cos θ / Real.sin θ) ^ 2 + 1) := by
    field_simp
    ring
  have hCc : ((((-Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ) / Real.sin θ ^ 2 : ℝ)) : ℂ)
      = -((((Real.cos θ / Real.sin θ : ℝ)) : ℂ)) ^ 2 - 1 := by
    rw [hCr]; push_cast; ring
  rw [hG, tLp_sep ħ (fun u : ℝ => -(ħ : ℂ) * (deriv g u
      + (m : ℂ) * ((Real.cos u / Real.sin u : ℝ) : ℂ) * g u)) _ (m - 1) θ φ ha, exp_shift m φ]
  simp only [Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination (-(ħ : ℂ) ^ 2 * Complex.exp (I * (φ : ℂ))
      * Complex.exp (I * (((m - 1) * φ : ℝ) : ℂ)) * (m : ℂ) * g θ) * hCc
    + (-(ħ : ℂ) ^ 2 * Complex.exp (I * (φ : ℂ))
      * Complex.exp (I * (((m - 1) * φ : ℝ) : ℂ)) * ((m : ℂ) - 1)
      * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * (deriv g θ + (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * g θ)) * Complex.I_sq

/-- `L_z` acting on the test family: `L_z (g e^{imφ}) = ħ m (g e^{imφ})` (Eq. 4.129). -/
theorem tLz_testF (ħ m : ℝ) (g : ℝ → ℂ) (θ φ : ℝ) :
    tLz ħ (testF g m) θ φ = ((ħ : ℂ) * (m : ℂ)) * testF g m θ φ := by
  have hv : deriv (fun v => testF g m θ v) φ = g θ * (Complex.exp (I * ((m * φ : ℝ) : ℂ)) * (I * (m : ℂ))) :=
    ((hasDerivAt_expIm m φ).const_mul (g θ)).deriv
  unfold tLz
  rw [hv]
  unfold testF
  linear_combination (-(ħ : ℂ) * (m : ℂ) * g θ * Complex.exp (I * ((m * φ : ℝ) : ℂ))) * Complex.I_sq

/-- `L_z² (g e^{imφ}) = (ħm)² (g e^{imφ})`. -/
theorem tLz_tLz_testF (ħ m : ℝ) (g : ℝ → ℂ) (θ φ : ℝ) :
    tLz ħ (tLz ħ (testF g m)) θ φ = ((ħ : ℂ) * (m : ℂ)) ^ 2 * testF g m θ φ := by
  have hG : tLz ħ (testF g m) = fun a b => ((ħ : ℂ) * (m : ℂ)) * testF g m a b :=
    funext fun a => funext fun b => tLz_testF ħ m g a b
  have hv : deriv (fun v => ((ħ : ℂ) * (m : ℂ)) * testF g m θ v) φ
      = ((ħ : ℂ) * (m : ℂ)) * (g θ * (Complex.exp (I * ((m * φ : ℝ) : ℂ)) * (I * (m : ℂ)))) :=
    (((hasDerivAt_expIm m φ).const_mul (g θ)).const_mul ((ħ : ℂ) * (m : ℂ))).deriv
  show (-(I * (ħ : ℂ))) * deriv (fun v => tLz ħ (testF g m) θ v) φ = _
  simp only [hG]
  rw [hv]
  unfold testF
  linear_combination (-((ħ : ℂ) * (m : ℂ)) ^ 2 * g θ * Complex.exp (I * ((m * φ : ℝ) : ℂ))) * Complex.I_sq

/-- The spherical-coordinate form of `L² = L_+ L_− + L_z² − ħ L_z` (Eq. 4.112, upper sign). -/
def tL2 (ħ : ℝ) (F : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  tLp ħ (tLm ħ F) θ φ + tLz ħ (tLz ħ F) θ φ - (ħ : ℂ) * tLz ħ F θ φ

/-- Griffiths Eq. (4.132) (Problem 4.24(b)), for the test family `g(θ) e^{imφ}`: the total
angular momentum squared, built from Eqs. (4.129), (4.131) and (4.112), equals
`L² = −ħ² [ (1/sinθ) ∂_θ(sinθ ∂_θ) + (1/sin²θ) ∂_φ² ]` on this family. -/
theorem tL2_testF (ħ m : ℝ) (g : ℝ → ℂ) (hg : Differentiable ℝ g)
    (hg2 : Differentiable ℝ (deriv g)) (θ φ : ℝ) (hs : Real.sin θ ≠ 0) :
    tL2 ħ (testF g m) θ φ = -((ħ : ℂ) ^ 2) * Complex.exp (I * ((m * φ : ℝ) : ℂ)) *
      (((1 / Real.sin θ : ℝ) : ℂ) * deriv (fun u => (Real.sin u : ℂ) * deriv g u) θ
        - ((1 / Real.sin θ ^ 2 : ℝ) : ℂ) * (m : ℂ) ^ 2 * g θ) := by
  unfold tL2
  rw [tLp_tLm_testF ħ m g hg hg2 θ φ hs, tLz_tLz_testF, tLz_testF]
  have hd : deriv (fun u => (Real.sin u : ℂ) * deriv g u) θ
      = (Real.cos θ : ℂ) * deriv g θ + (Real.sin θ : ℂ) * deriv (deriv g) θ := by
    have h1 : HasDerivAt (fun u : ℝ => (Real.sin u : ℂ)) (Real.cos θ : ℂ) θ :=
      (Real.hasDerivAt_sin θ).ofReal_comp
    exact (h1.mul (hg2 θ).hasDerivAt).deriv
  rw [hd]
  have hsC : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hs
  have hA : ((1 / Real.sin θ : ℝ) : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, show (1 / Real.sin θ) * Real.sin θ = 1 by field_simp, Complex.ofReal_one]
  have hB : ((1 / Real.sin θ : ℝ) : ℂ) * (Real.cos θ : ℂ) = ((Real.cos θ / Real.sin θ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; ring
  have hC : ((1 / Real.sin θ ^ 2 : ℝ) : ℂ) = ((Real.cos θ / Real.sin θ : ℝ) : ℂ) ^ 2 + 1 := by
    have hr : (1 / Real.sin θ ^ 2 : ℝ) = (Real.cos θ / Real.sin θ) ^ 2 + 1 := by
      field_simp
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hr]; push_cast; ring
  unfold testF
  linear_combination ((ħ : ℂ) ^ 2 * Complex.exp (I * ((m * φ : ℝ) : ℂ)) * deriv (deriv g) θ) * hA
    + ((ħ : ℂ) ^ 2 * Complex.exp (I * ((m * φ : ℝ) : ℂ)) * deriv g θ) * hB
    + (-(ħ : ℂ) ^ 2 * Complex.exp (I * ((m * φ : ℝ) : ℂ)) * (m : ℂ) ^ 2 * g θ) * hC

end TestFunctions

section TopRung

/-- Griffiths Problem 4.25(a) (computation, not calculation-free): the top-rung function
`Y^ℓ_ℓ = N sin^ℓθ e^{iℓφ}` is annihilated by `L_+` in spherical coordinates, for `sinθ ≠ 0`. -/
theorem top_rung_raise_zero (ħ N : ℝ) (ℓ : ℕ) (θ φ : ℝ) (hs : Real.sin θ ≠ 0) :
    tLp ħ (testF (fun u => (N : ℂ) * (Real.sin u : ℂ) ^ ℓ) (ℓ : ℝ)) θ φ = 0 := by
  have hsC : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hs
  have hs1 : HasDerivAt (fun u : ℝ => (Real.sin u : ℂ)) (Real.cos θ : ℂ) θ :=
    (Real.hasDerivAt_sin θ).ofReal_comp
  have ha : HasDerivAt (fun u : ℝ => (N : ℂ) * (Real.sin u : ℂ) ^ ℓ)
      ((N : ℂ) * ((ℓ : ℂ) * (Real.sin θ : ℂ) ^ (ℓ - 1) * (Real.cos θ : ℂ))) θ :=
    (hs1.pow ℓ).const_mul (N : ℂ)
  have hid : (ℓ : ℂ) * (Real.sin θ : ℂ) ^ (ℓ - 1) * (Real.cos θ : ℂ)
      = (ℓ : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * (Real.sin θ : ℂ) ^ ℓ := by
    cases ℓ with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Complex.ofReal_div]
      field_simp
      ring
  have hfun : testF (fun u => (N : ℂ) * (Real.sin u : ℂ) ^ ℓ) (ℓ : ℝ)
      = fun u v => (N : ℂ) * (Real.sin u : ℂ) ^ ℓ * Complex.exp (I * (((ℓ : ℝ) * v : ℝ) : ℂ)) := rfl
  rw [hfun, tLp_sep ħ _ _ (ℓ : ℝ) θ φ ha]
  simp only [Complex.ofReal_natCast]
  linear_combination ((ħ : ℂ) * Complex.exp (I * (φ : ℂ)) * Complex.exp (I * (((ℓ : ℝ) * φ : ℝ) : ℂ))
      * (N : ℂ)) * hid
    + ((ħ : ℂ) * Complex.exp (I * (φ : ℂ)) * Complex.exp (I * (((ℓ : ℝ) * φ : ℝ) : ℂ))
      * (N : ℂ) * (ℓ : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * (Real.sin θ : ℂ) ^ ℓ) * Complex.I_sq

/-- The `θ`-equation from `L_+ f = 0` (Problem 4.25(b)): for `f = g(θ) e^{iℓφ}` with
`L_z f = ħℓ f` and `ħ ≠ 0`, `L_+ f = 0` at a point with `sinθ ≠ 0` forces
`∂_θ g = ℓ cotθ g` there. -/
theorem top_rung_ode_of_raise (ħ : ℝ) (hħ : ħ ≠ 0) (ℓ : ℕ) (g : ℝ → ℂ)
    (hg : Differentiable ℝ g) (θ φ : ℝ) (hs : Real.sin θ ≠ 0)
    (h : tLp ħ (testF g (ℓ : ℝ)) θ φ = 0) :
    deriv g θ = (ℓ : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * g θ := by
  have hfun : testF g (ℓ : ℝ) = fun u v => g u * Complex.exp (I * (((ℓ : ℝ) * v : ℝ) : ℂ)) := rfl
  rw [hfun, tLp_sep ħ g (deriv g θ) (ℓ : ℝ) θ φ (hg θ).hasDerivAt] at h
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hE : Complex.exp (I * (φ : ℂ)) * Complex.exp (I * (((ℓ : ℝ) * φ : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hprod : ((ħ : ℂ) * Complex.exp (I * (φ : ℂ)) * Complex.exp (I * (((ℓ : ℝ) * φ : ℝ) : ℂ)))
      ≠ 0 := by
    rw [mul_assoc]; exact mul_ne_zero hħC hE
  have hbr := (mul_eq_zero.mp h).resolve_left hprod
  linear_combination hbr - ((ℓ : ℂ) * g θ * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)) * Complex.I_sq

/-- The identity `ℓ sin^{ℓ−1}θ cosθ = ℓ cotθ sin^ℓθ` (used for the top rung). -/
theorem cot_pow_identity (ℓ : ℕ) (θ : ℝ) (hs : Real.sin θ ≠ 0) :
    (ℓ : ℂ) * (Real.sin θ : ℂ) ^ (ℓ - 1) * (Real.cos θ : ℂ)
      = (ℓ : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * (Real.sin θ : ℂ) ^ ℓ := by
  have hsC : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hs
  cases ℓ with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Complex.ofReal_div]
    field_simp
    ring

/-- Griffiths Problem 4.25(b): the `θ`-equation `∂_θ g = ℓ cotθ g` (the condition `L_+ f = 0`
with `L_z f = ħℓ f`) determines `g` up to a constant: `g(θ) = c sin^ℓθ` on `(0, π)`. -/
theorem top_rung_theta_eq (ℓ : ℕ) (g : ℝ → ℂ)
    (hg : ∀ θ ∈ Set.Ioo 0 Real.pi,
      HasDerivAt g ((ℓ : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * g θ) θ) :
    ∃ c : ℂ, ∀ θ ∈ Set.Ioo 0 Real.pi, g θ = c * (Real.sin θ : ℂ) ^ ℓ := by
  have hpos : ∀ θ ∈ Set.Ioo 0 Real.pi, (Real.sin θ : ℂ) ^ ℓ ≠ 0 := fun θ hθ =>
    pow_ne_zero _ (by exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')
  have hsp : ∀ θ : ℝ, HasDerivAt (fun u : ℝ => (Real.sin u : ℂ) ^ ℓ)
      ((ℓ : ℂ) * (Real.sin θ : ℂ) ^ (ℓ - 1) * (Real.cos θ : ℂ)) θ :=
    fun θ => ((Real.hasDerivAt_sin θ).ofReal_comp).pow ℓ
  have hdk : ∀ θ ∈ Set.Ioo 0 Real.pi, HasDerivAt (fun x => g x / (Real.sin x : ℂ) ^ ℓ) 0 θ := by
    intro θ hθ
    have hsθ : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    have h := (hg θ hθ).div (hsp θ) (hpos θ hθ)
    have hnum : (ℓ : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * g θ * (Real.sin θ : ℂ) ^ ℓ
        - g θ * ((ℓ : ℂ) * (Real.sin θ : ℂ) ^ (ℓ - 1) * (Real.cos θ : ℂ)) = 0 := by
      linear_combination (-(g θ)) * cot_pow_identity ℓ θ hsθ
    exact h.congr_deriv (by rw [hnum, zero_div])
  have hconst : ∀ x ∈ Set.Ioo 0 Real.pi, ∀ y ∈ Set.Ioo 0 Real.pi,
      g x / (Real.sin x : ℂ) ^ ℓ = g y / (Real.sin y : ℂ) ^ ℓ := fun x hx y hy =>
    IsOpen.is_const_of_deriv_eq_zero (f := fun x => g x / (Real.sin x : ℂ) ^ ℓ) isOpen_Ioo
      isPreconnected_Ioo (fun θ hθ => (hdk θ hθ).differentiableAt.differentiableWithinAt)
      (fun θ hθ => (hdk θ hθ).deriv) hx hy
  have hy0 : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨g (Real.pi / 2) / (Real.sin (Real.pi / 2) : ℂ) ^ ℓ, fun θ hθ => ?_⟩
  have h1 : g θ / (Real.sin θ : ℂ) ^ ℓ = g (Real.pi / 2) / (Real.sin (Real.pi / 2) : ℂ) ^ ℓ :=
    hconst θ hθ _ hy0
  calc g θ = g θ / (Real.sin θ : ℂ) ^ ℓ * (Real.sin θ : ℂ) ^ ℓ :=
        (div_mul_cancel₀ _ (hpos θ hθ)).symm
    _ = _ := by rw [h1]

/-- The Wallis-type product `∏_{i<ℓ} (2i+2)/(2i+3) = (2^ℓ ℓ!)² / (2ℓ+1)!`. -/
theorem wallis_prod (ℓ : ℕ) :
    ∏ i ∈ Finset.range ℓ, (2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 3)
      = ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) ^ 2 / ((2 * ℓ + 1).factorial : ℝ) := by
  induction ℓ with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : ((2 * (n + 1) + 1).factorial : ℝ) = (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 2)
        * ((2 * n + 1).factorial : ℝ) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast
      ring
    rw [h1, Nat.factorial_succ n]
    push_cast
    have hf : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- The normalisation constant of `Y^ℓ_ℓ` (Problem 4.25(c)):
`N_ℓ = (1/(2^ℓ ℓ!)) √((2ℓ+1)!/(4π))`. -/
noncomputable def Nlc (ℓ : ℕ) : ℝ :=
  (1 / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ))) * Real.sqrt (((2 * ℓ + 1).factorial : ℝ) / (4 * Real.pi))

/-- `‖N e^{iℓφ} sin^ℓθ‖ = N sin^ℓθ` for `N, sinθ ≥ 0`. -/
theorem norm_top_test (N : ℝ) (hN : 0 ≤ N) (ℓ : ℕ) (θ φ : ℝ) (hs : 0 ≤ Real.sin θ) :
    ‖(N : ℂ) * (Real.sin θ : ℂ) ^ ℓ * Complex.exp (I * ((ℓ * φ : ℝ) : ℂ))‖
      = N * Real.sin θ ^ ℓ := by
  have he : ‖Complex.exp (I * ((ℓ * φ : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, norm_mul, norm_pow, he, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hN, Real.norm_of_nonneg hs, mul_one]

/-- Griffiths Problem 4.25(c): the normalisation condition
`∫ |Y|² dΩ = ∫₀^π ∫₀^{2π} |N sin^ℓθ e^{iℓφ}|² sinθ dφ dθ = 1` holds exactly for `N = N_ℓ`
(with `N > 0`), where `N_ℓ = (1/(2^ℓ ℓ!))√((2ℓ+1)!/(4π))`. -/
theorem top_rung_normalization (ℓ : ℕ) (N : ℝ) (hN : 0 < N) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ‖(N : ℂ) * (Real.sin θ : ℂ) ^ ℓ * Complex.exp (I * ((ℓ * φ : ℝ) : ℂ))‖ ^ 2
        * Real.sin θ) = 1 ↔ N = Nlc ℓ := by
  have hinner : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ‖(N : ℂ) * (Real.sin θ : ℂ) ^ ℓ * Complex.exp (I * ((ℓ * φ : ℝ) : ℂ))‖ ^ 2
          * Real.sin θ) = 2 * Real.pi * (N ^ 2 * Real.sin θ ^ (2 * ℓ + 1)) := by
    intro θ hθ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hs0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hfun : (fun φ : ℝ => ‖(N : ℂ) * (Real.sin θ : ℂ) ^ ℓ
        * Complex.exp (I * ((ℓ * φ : ℝ) : ℂ))‖ ^ 2 * Real.sin θ)
        = fun _ => N ^ 2 * Real.sin θ ^ (2 * ℓ + 1) := by
      funext φ
      rw [norm_top_test N hN.le ℓ θ φ hs0]
      ring
    rw [hfun, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_pow_odd, wallis_prod]
  have hP : (0 : ℝ) < ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) ^ 2 / ((2 * ℓ + 1).factorial : ℝ) := by
    positivity
  have hNl : 0 < Nlc ℓ := by unfold Nlc; positivity
  have hNl2 : Nlc ℓ ^ 2 * (4 * Real.pi * (((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) ^ 2
      / ((2 * ℓ + 1).factorial : ℝ))) = 1 := by
    unfold Nlc
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hf : ((2 * ℓ + 1).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) ≠ 0 := by positivity
    field_simp
  constructor
  · intro h
    have h' : N ^ 2 * (4 * Real.pi * (((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) ^ 2
        / ((2 * ℓ + 1).factorial : ℝ))) = Nlc ℓ ^ 2 * (4 * Real.pi * (((2 : ℝ) ^ ℓ
        * (ℓ.factorial : ℝ)) ^ 2 / ((2 * ℓ + 1).factorial : ℝ))) := by
      rw [hNl2]; linear_combination h
    have hc : (4 * Real.pi * (((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) ^ 2
        / ((2 * ℓ + 1).factorial : ℝ))) ≠ 0 := by positivity
    have hsq : N ^ 2 = Nlc ℓ ^ 2 := mul_right_cancel₀ hc h'
    exact (pow_left_inj₀ hN.le hNl.le two_ne_zero).mp hsq
  · intro h
    subst h
    linear_combination hNl2

/-- Griffiths Problem 4.25(b)–(c) (combined): `Y^ℓ_ℓ = N_ℓ sin^ℓθ e^{iℓφ}` is, up to the
constant, the unique `θ`-profile solving `∂_θ g = ℓ cotθ g`; this is the statement in
`top_rung_theta_eq`, and the normalisation is `top_rung_normalization`. -/
theorem top_rung_unique_up_to_constant (ℓ : ℕ) (g : ℝ → ℂ)
    (hg : ∀ θ ∈ Set.Ioo 0 Real.pi,
      HasDerivAt g ((ℓ : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * g θ) θ) :
    ∃ c : ℂ, ∀ θ ∈ Set.Ioo 0 Real.pi, g θ = c * (Real.sin θ : ℂ) ^ ℓ :=
  top_rung_theta_eq ℓ g hg

end TopRung

section Problems26_27

/-- Griffiths Problem 4.26: applying `L_+` to `Y^1_2 = −√(15/8π) sinθ cosθ e^{iφ}` gives
`L_+ Y^1_2 = A^1_2 Y^2_2 = 2ħ Y^2_2` (Eq. 4.121, `A^1_2 = ħ√((2−1)(2+1+1)) = 2ħ`), with
`Y^2_2 = √(15/32π) sin²θ e^{2iφ}`. Stated for `sinθ ≠ 0` (the spherical form of `L_+`). -/
theorem problem_4_26_raise (ħ θ φ : ℝ) (hs : Real.sin θ ≠ 0) :
    tLp ħ (testF (fun u => -(((Real.sqrt (15 / (8 * Real.pi)) : ℝ) : ℂ) * ((Real.sin u : ℂ)
        * (Real.cos u : ℂ)))) 1) θ φ
      = (2 * (ħ : ℂ)) * testF (fun u => ((Real.sqrt (15 / (32 * Real.pi)) : ℝ) : ℂ)
          * (Real.sin u : ℂ) ^ 2) 2 θ φ := by
  have hab : Real.sqrt (15 / (8 * Real.pi)) = 2 * Real.sqrt (15 / (32 * Real.pi)) := by
    rw [show 15 / (8 * Real.pi) = 2 ^ 2 * (15 / (32 * Real.pi)) by field_simp; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hab_c : ((Real.sqrt (15 / (8 * Real.pi)) : ℝ) : ℂ)
      = 2 * ((Real.sqrt (15 / (32 * Real.pi)) : ℝ) : ℂ) := by
    rw [hab]; push_cast; ring
  have hs1 : HasDerivAt (fun u : ℝ => (Real.sin u : ℂ)) (Real.cos θ : ℂ) θ :=
    (Real.hasDerivAt_sin θ).ofReal_comp
  have hc1 : HasDerivAt (fun u : ℝ => (Real.cos u : ℂ)) (-(Real.sin θ : ℂ)) θ := by
    have h := (Real.hasDerivAt_cos θ).ofReal_comp
    simpa using h
  have ha : HasDerivAt (fun u : ℝ => -(((Real.sqrt (15 / (8 * Real.pi)) : ℝ) : ℂ)
      * ((Real.sin u : ℂ) * (Real.cos u : ℂ))))
      (-(((Real.sqrt (15 / (8 * Real.pi)) : ℝ) : ℂ)) * ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)
        + (Real.sin θ : ℂ) * (-(Real.sin θ : ℂ)))) θ :=
    ((hs1.mul hc1).const_mul _).neg.congr_deriv (by ring)
  have hfun : testF (fun u => -(((Real.sqrt (15 / (8 * Real.pi)) : ℝ) : ℂ) * ((Real.sin u : ℂ)
        * (Real.cos u : ℂ)))) 1
      = fun u v => (-(((Real.sqrt (15 / (8 * Real.pi)) : ℝ) : ℂ) * ((Real.sin u : ℂ)
        * (Real.cos u : ℂ)))) * Complex.exp (I * (((1 : ℝ) * v : ℝ) : ℂ)) := rfl
  have hsC : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hs
  have hcs : ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * (Real.sin θ : ℂ) = (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_div, div_mul_cancel₀ _ hsC]
  have hE : Complex.exp (I * ((2 * φ : ℝ) : ℂ)) = Complex.exp (I * (φ : ℂ))
      * Complex.exp (I * (((1 : ℝ) * φ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hfun, tLp_sep ħ _ _ (1 : ℝ) θ φ ha]
  unfold testF
  rw [hE]
  simp only [Complex.ofReal_one]
  linear_combination ((ħ : ℂ) * Complex.exp (I * (φ : ℂ)) * Complex.exp (I * (((1 : ℝ) * φ : ℝ) : ℂ))
      * (-(I ^ 2) * ((Real.sqrt (15 / (8 * Real.pi)) : ℝ) : ℂ) * (Real.cos θ : ℂ))) * hcs
    + (-(ħ : ℂ) * Complex.exp (I * (φ : ℂ)) * Complex.exp (I * (((1 : ℝ) * φ : ℝ) : ℂ))
      * ((Real.sqrt (15 / (8 * Real.pi)) : ℝ) : ℂ) * (Real.cos θ : ℂ) ^ 2) * Complex.I_sq
    + ((ħ : ℂ) * Complex.exp (I * (φ : ℂ)) * Complex.exp (I * (((1 : ℝ) * φ : ℝ) : ℂ))
      * (Real.sin θ : ℂ) ^ 2) * hab_c

/-- Griffiths Eq. (4.133) (top rung): the spherical functions `Y^ℓ_ℓ = N sin^ℓθ e^{iℓφ}`
(ℓ = k+1 ≥ 1) satisfy `L² Y = ħ² ℓ(ℓ+1) Y`, as required for simultaneous eigenfunctions
of `L²` and `L_z`; the `L_z` eigenvalue `ħℓ` is `tLz_testF`. Proved from Eq. (4.132) for
the test family. -/
theorem top_rung_L2 (ħ N : ℝ) (k : ℕ) (θ φ : ℝ) (hs : Real.sin θ ≠ 0) :
    tL2 ħ (testF (fun u => (N : ℂ) * (Real.sin u : ℂ) ^ (k + 1)) ((k : ℝ) + 1)) θ φ
      = (ħ : ℂ) ^ 2 * (((k : ℂ) + 1) * ((k : ℂ) + 2))
        * testF (fun u => (N : ℂ) * (Real.sin u : ℂ) ^ (k + 1)) ((k : ℝ) + 1) θ φ := by
  have hsC : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hs
  have hs1 : ∀ u : ℝ, HasDerivAt (fun x : ℝ => (Real.sin x : ℂ)) (Real.cos u : ℂ) u :=
    fun u => (Real.hasDerivAt_sin u).ofReal_comp
  have hc1 : ∀ u : ℝ, HasDerivAt (fun x : ℝ => (Real.cos x : ℂ)) (-(Real.sin u : ℂ)) u :=
    fun u => by simpa using (Real.hasDerivAt_cos u).ofReal_comp
  have hdk : ∀ u : ℝ, HasDerivAt (fun x : ℝ => (N : ℂ) * (Real.sin x : ℂ) ^ (k + 1))
      ((N : ℂ) * (((k + 1 : ℕ) : ℂ) * (Real.sin u : ℂ) ^ k * (Real.cos u : ℂ))) u :=
    fun u => (((hs1 u).pow (k + 1)).const_mul (N : ℂ)).congr_deriv
      (by rw [Nat.add_sub_cancel])
  have hdD : deriv (fun x : ℝ => (N : ℂ) * (Real.sin x : ℂ) ^ (k + 1))
      = fun u => (N : ℂ) * (((k + 1 : ℕ) : ℂ) * (Real.sin u : ℂ) ^ k * (Real.cos u : ℂ)) :=
    funext fun u => (hdk u).deriv
  have hfun2 : (fun u : ℝ => (Real.sin u : ℂ)
        * deriv (fun x : ℝ => (N : ℂ) * (Real.sin x : ℂ) ^ (k + 1)) u)
      = fun u => ((N : ℂ) * ((k + 1 : ℕ) : ℂ)) * ((Real.sin u : ℂ) ^ (k + 1) * (Real.cos u : ℂ)) := by
    funext u
    rw [(hdk u).deriv]
    ring
  have hD0 : HasDerivAt (fun u : ℝ => ((N : ℂ) * ((k + 1 : ℕ) : ℂ))
        * ((Real.sin u : ℂ) ^ (k + 1) * (Real.cos u : ℂ)))
      (((N : ℂ) * ((k + 1 : ℕ) : ℂ)) * (((k + 1 : ℕ) : ℂ) * (Real.sin θ : ℂ) ^ k
        * (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) ^ (k + 1) * (-(Real.sin θ : ℂ)))) θ :=
    ((((hs1 θ).pow (k + 1)).mul (hc1 θ)).const_mul ((N : ℂ) * ((k + 1 : ℕ) : ℂ))).congr_deriv
      (by rw [Nat.add_sub_cancel]; exact rfl)
  have hgdiff : Differentiable ℝ (fun x : ℝ => (N : ℂ) * (Real.sin x : ℂ) ^ (k + 1)) :=
    fun x => (hdk x).differentiableAt
  have hg2diff : Differentiable ℝ (deriv (fun x : ℝ => (N : ℂ) * (Real.sin x : ℂ) ^ (k + 1))) := by
    rw [hdD]
    fun_prop
  rw [tL2_testF ħ ((k : ℝ) + 1) _ hgdiff hg2diff θ φ hs, hfun2, hD0.deriv]
  have hA : ((1 / Real.sin θ : ℝ) : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, show (1 / Real.sin θ) * Real.sin θ = 1 by field_simp,
      Complex.ofReal_one]
  have hC : ((1 / Real.sin θ ^ 2 : ℝ) : ℂ) = ((1 / Real.sin θ : ℝ) : ℂ) ^ 2 := by
    rw [show (1 / Real.sin θ ^ 2 : ℝ) = (1 / Real.sin θ) ^ 2 by ring, Complex.ofReal_pow]
  have hc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq θ
    exact_mod_cast (by linarith : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1)
  unfold testF
  simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one]
  rw [hC]
  linear_combination ((ħ : ℂ) ^ 2 * Complex.exp (I * ((((k : ℝ) + 1) * φ : ℝ) : ℂ))
      * ((N : ℂ) * ((k : ℂ) + 1) ^ 2 * (Real.sin θ : ℂ) ^ k * (Real.sin θ : ℂ)
        + (N : ℂ) * ((k : ℂ) + 1) * (Real.sin θ : ℂ) ^ k * (Real.sin θ : ℂ)
        + ((k : ℂ) + 1) ^ 2 * (N : ℂ) * (Real.sin θ : ℂ) ^ k * ((1 / Real.sin θ : ℝ) : ℂ))) * hA
    + (-((ħ : ℂ) ^ 2) * Complex.exp (I * ((((k : ℝ) + 1) * φ : ℝ) : ℂ))
      * ((1 / Real.sin θ : ℝ) : ℂ) * (N : ℂ) * ((k : ℂ) + 1) ^ 2 * (Real.sin θ : ℂ) ^ k) * hc

/-- Griffiths Problem 4.27(a): moment of inertia of two point masses `m₁, m₂` joined by a
massless rod of length `a`, about their centre of mass: `I = m₁r₁² + m₂r₂² = m₁m₂a²/(m₁+m₂)`
with `r₁ = m₂a/(m₁+m₂)`, `r₂ = m₁a/(m₁+m₂)`. -/
theorem rotor_moment_of_inertia (m₁ m₂ a : ℝ) (h : m₁ + m₂ ≠ 0) :
    m₁ * (m₂ * a / (m₁ + m₂)) ^ 2 + m₂ * (m₁ * a / (m₁ + m₂)) ^ 2 = m₁ * m₂ * a ^ 2 / (m₁ + m₂) := by
  field_simp
  ring

/-- Griffiths Problem 4.27(a) (hint): the classical rotor energy is `E = L²/(2I)`, i.e.
`(1/2) I ω² = (Iω)²/(2I)` with `L = Iω`. -/
theorem rotor_classical_energy (I ω : ℝ) (hI : I ≠ 0) :
    (1 / 2) * I * ω ^ 2 = (I * ω) ^ 2 / (2 * I) := by
  field_simp

/-- Griffiths Problem 4.27(a): for the rigid rotor `H = L²/(2I)`, a state with
`L² f = ħ² n(n+1) f` has energy `E_n = ħ² n(n+1)/(2I)`. (That the allowed `n` are the
non-negative integers comes from Eq. (4.118)–(4.119) together with single-valuedness of the
wavefunction, which is not formalised here.) -/
theorem rotor_energy_eigen {H : Type*} [AddCommGroup H] [Module ℂ H] (Lsq : H →ₗ[ℂ] H)
    (ħ I : ℝ) (hI : I ≠ 0) (n : ℕ) (f : H)
    (hf : Lsq f = ((ħ : ℂ) ^ 2 * ((n : ℂ) * ((n : ℂ) + 1))) • f) :
    ((1 / (2 * (I : ℂ))) • Lsq) f = ((ħ : ℂ) ^ 2 * ((n : ℂ) * ((n : ℂ) + 1)) / (2 * (I : ℂ))) • f := by
  rw [LinearMap.smul_apply, hf, smul_smul]
  congr 1
  ring

/-- Griffiths Problem 4.27(b): the degeneracy of level `n` is `2n + 1`, the number of integers
`m = −n, …, n` (the `L_z` eigenvalues `ħm` in Eq. 4.119). -/
theorem rotor_degeneracy (n : ℕ) : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
  simp only [Int.card_Icc]
  omega

/-- Griffiths Problem 4.27(c): with the dipole selection rule `Δℓ = +1` (taken as input), the
transition `ℓ = n → n + 1` of the rigid rotor has frequency
`ν = (E_{n+1} − E_n)/(2πħ) = ħ j/(2πI)` with `j = n + 1 = 1, 2, 3, …`. -/
theorem rotor_line_frequency (ħ I : ℝ) (hħ : ħ ≠ 0) (hI : I ≠ 0) (n : ℕ) :
    (ħ ^ 2 * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) / (2 * I)
      - ħ ^ 2 * ((n : ℝ) * ((n : ℝ) + 1)) / (2 * I)) / (2 * Real.pi * ħ)
      = ħ * (((n + 1 : ℕ) : ℝ)) / (2 * Real.pi * I) := by
  push_cast
  field_simp
  ring

/-- Griffiths Eq. (4.123)–(4.126) (statement only): the gradient in spherical coordinates,
`v·∇ψ = (v·r̂) ∂_rψ + (v·θ̂)(1/r) ∂_θψ + (v·φ̂)(1/(r sinθ)) ∂_φψ` at `r(sinθ cosφ, …)`.
Not proved here: it is a cited standard result (Arfken §3.10); the spherical partial
derivatives of `ψ` are the ones used in Eqs. (4.127)–(4.129). -/
def gradSph_statement : Prop :=
  ∀ (ψ : ℝ × ℝ × ℝ → ℂ) (r θ φ : ℝ), 0 < r → Real.sin θ ≠ 0 →
    DifferentiableAt ℝ ψ (sphPt r θ φ) → ∀ v : ℝ × ℝ × ℝ,
      fderiv ℝ ψ (sphPt r θ φ) v =
        ((rHat θ φ).1 * v.1 + (rHat θ φ).2.1 * v.2.1 + (rHat θ φ).2.2 * v.2.2 : ℝ)
          * deriv (fun s => ψ (sphPt s θ φ)) r
        + ((thetaHat θ φ).1 * v.1 + (thetaHat θ φ).2.1 * v.2.1 + (thetaHat θ φ).2.2 * v.2.2 : ℝ)
          * (1 / r) * deriv (fun u => ψ (sphPt r u φ)) θ
        + ((phiHat φ).1 * v.1 + (phiHat φ).2.1 * v.2.1 + (phiHat φ).2.2 * v.2.2 : ℝ)
          * (1 / (r * Real.sin θ)) * deriv (fun u => ψ (sphPt r θ u)) φ

end Problems26_27

section TorqueVector

variable {R : Type*} [Ring R] [Algebra ℂ R] {ħ : ℝ}

namespace Canonical

variable (C : Canonical R ħ)

/-- Griffiths Problem 4.22(c)–(d): `[L_x, p²] = 0` (`p² = p_x² + p_y² + p_z²`). -/
theorem comm_Lx_p2 : ⁅C.Lx, C.px * C.px + C.py * C.py + C.pz * C.pz⁆ = 0 := by
  simp only [Lx, Ly, Lz, Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one, zero_mul, mul_zero, sub_zero, zero_sub,
    ang_swap C.hxy, ang_swap C.hxz, ang_swap C.hxpx, ang_swap C.hxpy, ang_swap C.hxpz,
    ang_swap C.hyz, ang_swap C.hypx, ang_swap C.hypy, ang_swap C.hypz, ang_swap C.hzpx,
    ang_swap C.hzpy, ang_swap C.hzpz, ang_swap C.hpxpy, ang_swap C.hpxpz, ang_swap C.hpypz,
    ang_swap1 C.hxy, ang_swap1 C.hxz, ang_swap1 C.hxpx, ang_swap1 C.hxpy, ang_swap1 C.hxpz,
    ang_swap1 C.hyz, ang_swap1 C.hypx, ang_swap1 C.hypy, ang_swap1 C.hypz, ang_swap1 C.hzpx,
    ang_swap1 C.hzpy, ang_swap1 C.hzpz, ang_swap1 C.hpxpy, ang_swap1 C.hpxpz, ang_swap1 C.hpypz]
  module

/-- Griffiths Problem 4.22(c)–(d): `[L_y, p²] = 0`. -/
theorem comm_Ly_p2 : ⁅C.Ly, C.px * C.px + C.py * C.py + C.pz * C.pz⁆ = 0 := by
  simp only [Lx, Ly, Lz, Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one, zero_mul, mul_zero, sub_zero, zero_sub,
    ang_swap C.hxy, ang_swap C.hxz, ang_swap C.hxpx, ang_swap C.hxpy, ang_swap C.hxpz,
    ang_swap C.hyz, ang_swap C.hypx, ang_swap C.hypy, ang_swap C.hypz, ang_swap C.hzpx,
    ang_swap C.hzpy, ang_swap C.hzpz, ang_swap C.hpxpy, ang_swap C.hpxpz, ang_swap C.hpypz,
    ang_swap1 C.hxy, ang_swap1 C.hxz, ang_swap1 C.hxpx, ang_swap1 C.hxpy, ang_swap1 C.hxpz,
    ang_swap1 C.hyz, ang_swap1 C.hypx, ang_swap1 C.hypy, ang_swap1 C.hypz, ang_swap1 C.hzpx,
    ang_swap1 C.hzpy, ang_swap1 C.hzpz, ang_swap1 C.hpxpy, ang_swap1 C.hpxpz, ang_swap1 C.hpypz]
  module

/-- Griffiths Problem 4.22(d), `x`-component: `[L_x, V] = −iħ(y ∂_zV − z ∂_yV)` in operator form,
with `Vy, Vz` the partial derivatives of `V` (hypotheses `[y,V] = [z,V] = 0`,
`[p_y,V] = −iħ Vy`, `[p_z,V] = −iħ Vz`). -/
theorem comm_Lx_V (V Vy Vz : R) (hyV : ⁅C.y, V⁆ = 0) (hzV : ⁅C.z, V⁆ = 0)
    (hpyV : ⁅C.py, V⁆ = (-(I * ħ : ℂ)) • Vy) (hpzV : ⁅C.pz, V⁆ = (-(I * ħ : ℂ)) • Vz) :
    ⁅C.Lx, V⁆ = (-(I * ħ : ℂ)) • (C.y * Vz - C.z * Vy) := by
  have e : ⁅C.Lx, V⁆ = C.y * ⁅C.pz, V⁆ + ⁅C.y, V⁆ * C.pz
      - (C.z * ⁅C.py, V⁆ + ⁅C.z, V⁆ * C.py) := by
    simp only [Lx, Ring.lie_def]
    noncomm_ring
  rw [e, hyV, hzV, hpyV, hpzV]
  simp only [zero_mul, add_zero, zero_add, mul_smul_comm, smul_sub]

/-- Griffiths Problem 4.22(d), `y`-component: `[L_y, V] = −iħ(z ∂_xV − x ∂_zV)`. -/
theorem comm_Ly_V (V Vx Vz : R) (hxV : ⁅C.x, V⁆ = 0) (hzV : ⁅C.z, V⁆ = 0)
    (hpxV : ⁅C.px, V⁆ = (-(I * ħ : ℂ)) • Vx) (hpzV : ⁅C.pz, V⁆ = (-(I * ħ : ℂ)) • Vz) :
    ⁅C.Ly, V⁆ = (-(I * ħ : ℂ)) • (C.z * Vx - C.x * Vz) := by
  have e : ⁅C.Ly, V⁆ = C.z * ⁅C.px, V⁆ + ⁅C.z, V⁆ * C.px
      - (C.x * ⁅C.pz, V⁆ + ⁅C.x, V⁆ * C.pz) := by
    simp only [Ly, Ring.lie_def]
    noncomm_ring
  rw [e, hxV, hzV, hpxV, hpzV]
  simp only [zero_mul, add_zero, zero_add, mul_smul_comm, smul_sub]

/-- `[L_x, H] = [V, L_x]` for `H = p²/(2m) + V` (Problem 4.22(d), using `[L_x, p²] = 0`). -/
theorem comm_kinetic_Lx (m : ℝ) (V : R) :
    ⁅(1 / (2 * m) : ℝ) • (C.px * C.px + C.py * C.py + C.pz * C.pz) + V, C.Lx⁆ = ⁅V, C.Lx⁆ := by
  have h := C.comm_Lx_p2
  rw [Ring.lie_def, sub_eq_zero] at h
  exact bracket_smul_add_of_comm _ V C.Lx _ h.symm

/-- `[L_y, H] = [V, L_y]` for `H = p²/(2m) + V` (Problem 4.22(d)). -/
theorem comm_kinetic_Ly (m : ℝ) (V : R) :
    ⁅(1 / (2 * m) : ℝ) • (C.px * C.px + C.py * C.py + C.pz * C.pz) + V, C.Ly⁆ = ⁅V, C.Ly⁆ := by
  have h := C.comm_Ly_p2
  rw [Ring.lie_def, sub_eq_zero] at h
  exact bracket_smul_add_of_comm _ V C.Ly _ h.symm

/-- Griffiths Problem 4.23(a), `x`-component (operator form):
`(i/ħ)[H, L_x] = −(y ∂_zV − z ∂_yV) = N_x`, the `x`-component of the torque `r × (−∇V)`. -/
theorem torque_operator_x (m : ℝ) (V Vy Vz : R) (hħ : (ħ : ℂ) ≠ 0)
    (hyV : ⁅C.y, V⁆ = 0) (hzV : ⁅C.z, V⁆ = 0)
    (hpyV : ⁅C.py, V⁆ = (-(I * ħ : ℂ)) • Vy) (hpzV : ⁅C.pz, V⁆ = (-(I * ħ : ℂ)) • Vz) :
    (I / (ħ : ℂ)) • ⁅(1 / (2 * m) : ℝ) • (C.px * C.px + C.py * C.py + C.pz * C.pz) + V, C.Lx⁆
      = -(C.y * Vz - C.z * Vy) := by
  rw [comm_kinetic_Lx C m V]
  have hVL : ⁅V, C.Lx⁆ = (I * ħ : ℂ) • (C.y * Vz - C.z * Vy) := by
    have hskew : ⁅V, C.Lx⁆ = -⁅C.Lx, V⁆ := by
      simp only [Ring.lie_def]; noncomm_ring
    rw [hskew, C.comm_Lx_V V Vy Vz hyV hzV hpyV hpzV, neg_smul, neg_neg]
  rw [hVL, smul_smul]
  have hc : I / (ħ : ℂ) * (I * ħ) = -1 := by
    have h : I / (ħ : ℂ) * (I * ħ) = I * I * ((ħ : ℂ) / ħ) := by ring
    rw [h, div_self hħ, mul_one, I_mul_I]
  rw [hc, neg_one_smul]

/-- Griffiths Problem 4.23(a), `y`-component (operator form):
`(i/ħ)[H, L_y] = −(z ∂_xV − x ∂_zV) = N_y`. -/
theorem torque_operator_y (m : ℝ) (V Vx Vz : R) (hħ : (ħ : ℂ) ≠ 0)
    (hxV : ⁅C.x, V⁆ = 0) (hzV : ⁅C.z, V⁆ = 0)
    (hpxV : ⁅C.px, V⁆ = (-(I * ħ : ℂ)) • Vx) (hpzV : ⁅C.pz, V⁆ = (-(I * ħ : ℂ)) • Vz) :
    (I / (ħ : ℂ)) • ⁅(1 / (2 * m) : ℝ) • (C.px * C.px + C.py * C.py + C.pz * C.pz) + V, C.Ly⁆
      = -(C.z * Vx - C.x * Vz) := by
  rw [comm_kinetic_Ly C m V]
  have hVL : ⁅V, C.Ly⁆ = (I * ħ : ℂ) • (C.z * Vx - C.x * Vz) := by
    have hskew : ⁅V, C.Ly⁆ = -⁅C.Ly, V⁆ := by
      simp only [Ring.lie_def]; noncomm_ring
    rw [hskew, C.comm_Ly_V V Vx Vz hxV hzV hpxV hpzV, neg_smul, neg_neg]
  rw [hVL, smul_smul]
  have hc : I / (ħ : ℂ) * (I * ħ) = -1 := by
    have h : I / (ħ : ℂ) * (I * ħ) = I * I * ((ħ : ℂ) / ħ) := by ring
    rw [h, div_self hħ, mul_one, I_mul_I]
  rw [hc, neg_one_smul]

end Canonical

/-- Griffiths Problem 4.23(b) (function level): for a spherically symmetric `V = F(r)`, all three
components of the torque `N = r × (−∇V)` vanish, i.e. the three expressions
`y∂_zV − z∂_yV`, `z∂_xV − x∂_zV` and `x∂_yV − y∂_xV` are zero (the last is `radial_torque_zero`). -/
theorem radial_torque_all (F : ℝ → ℂ) (hF : Differentiable ℝ F) (x y z : ℝ) :
    y * deriv (fun s => radialPot F x y s) z - z * deriv (fun t => radialPot F x t z) y = 0 ∧
      z * deriv (fun t => radialPot F t y z) x - x * deriv (fun s => radialPot F x y s) z = 0 ∧
      x * deriv (fun s => radialPot F x s z) y - y * deriv (fun t => radialPot F t y z) x = 0 := by
  refine ⟨?_, ?_, radial_torque_zero F hF x y z⟩
  · have h := radial_torque_zero F hF y z x
    have e1 : (fun s => radialPot F y s x) = fun s => radialPot F x y s :=
      funext fun s => by unfold radialPot; congr 2; ring
    have e2 : (fun t => radialPot F t z x) = fun t => radialPot F x t z :=
      funext fun t => by unfold radialPot; congr 2; ring
    rw [e1, e2] at h
    exact h
  · have h := radial_torque_zero F hF z x y
    have e1 : (fun s => radialPot F z s y) = fun s => radialPot F s y z :=
      funext fun s => by unfold radialPot; congr 2; ring
    have e2 : (fun t => radialPot F t x y) = fun t => radialPot F x y t :=
      funext fun t => by unfold radialPot; congr 2; ring
    rw [e1, e2] at h
    exact h

end TorqueVector

end Griffiths.Ch4
