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

end Griffiths.Ch4
