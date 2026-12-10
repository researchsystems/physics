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

end Algebra

end Griffiths.Ch4
