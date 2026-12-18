import Mathlib
import GriffithsQuantum.Core.Constants
import GriffithsQuantum.Core.Hilbert

/-!
# Griffiths & Schroeter §4.4.1 "Spin 1/2" (book pp. 165–172)

Formalises the text of §4.4 and §4.4.1 that carries mathematical content: the spin algebra
(Eqs. (4.134)–(4.137)), the spin-½ representation (Eqs. (4.139)–(4.148)), the eigenspinors and
measurement probabilities (Eqs. (4.149)–(4.152)) and Example 4.2, together with Problems
4.28–4.33 that appear in this unit.

Conventions.
* A spin-½ state is a column spinor `SpinVec := Fin 2 → ℂ` (Eq. (4.139)); spin operators are
  `SpinMat := Matrix (Fin 2) (Fin 2) ℂ`. The reduced Planck constant `ħ : ℝ` is an explicit
  parameter of the spin matrices.
* `spinInner u v = u† v` is the spinor inner product (conjugate-linear in the first slot, as
  Griffiths' `⟨·|·⟩`), and `spinExpect A χ = ⟨χ|A χ⟩`.
* The abstract-`s` statements of Eqs. (4.135)–(4.137) (for an arbitrary spin representation) are
  recorded as `Prop`-valued definitions (statement only). Their spin-½ instances are proved.
* Dirac-notation kets `|s m⟩` are identified with the spinors of Eqs. (4.140)–(4.141) and
  (4.149) only in the spin-½ case.
-/

noncomputable section

open Complex Matrix
open scoped ComplexConjugate InnerProductSpace

namespace Griffiths.Ch4

/-! ## Spinors, spin matrices and expectation values -/

/-- A two-component spinor (Griffiths Eq. (4.139)): a column vector in `ℂ²`. -/
abbrev SpinVec := Fin 2 → ℂ

/-- A `2 × 2` complex matrix acting on spinors. -/
abbrev SpinMat := Matrix (Fin 2) (Fin 2) ℂ

/-- Griffiths Eq. (4.139): the spinor `χ = a χ₊ + b χ₋`, written as the column `(a, b)ᵀ`. -/
def spinor (a b : ℂ) : SpinVec := ![a, b]

/-- Griffiths Eq. (4.140): spin up, `χ₊ = (1, 0)ᵀ`. -/
def chiUp : SpinVec := ![1, 0]

/-- Griffiths Eq. (4.141): spin down, `χ₋ = (0, 1)ᵀ`. -/
def chiDown : SpinVec := ![0, 1]

/-- The hermitian inner product `⟨u|v⟩ = u† v` of two spinors. -/
def spinInner (u v : SpinVec) : ℂ := ∑ i, conj (u i) * v i

/-- The expectation value `⟨χ|A χ⟩` of a spin matrix `A` in a spinor `χ`
(for a normalised `χ` this is the usual `⟨A⟩`, Griffiths Eq. (3.?) convention). -/
def spinExpect (A : SpinMat) (χ : SpinVec) : ℂ := spinInner χ (A *ᵥ χ)

/-- Standard deviation `σ_A = √(⟨A²⟩ − ⟨A⟩²)` of a spin matrix in a spinor, computed from the
real parts of the expectation values (they are real for hermitian `A`). Griffiths Problem 4.30(c). -/
def spinStdDev (A : SpinMat) (χ : SpinVec) : ℝ :=
  Real.sqrt ((spinExpect (A * A) χ).re - (spinExpect A χ).re ^ 2)

/-- Griffiths Eq. (4.143): `S² = (3/4) ħ² · 1` on the spin-½ space, as a matrix. -/
def spinSq (ħ : ℝ) : SpinMat := !![3 * (ħ : ℂ) ^ 2 / 4, 0; 0, 3 * (ħ : ℂ) ^ 2 / 4]

/-- Griffiths Eq. (4.145): `S_z = (ħ/2) σ_z`. -/
def spinZ (ħ : ℝ) : SpinMat := !![(ħ : ℂ) / 2, 0; 0, -((ħ : ℂ) / 2)]

/-- Griffiths Eq. (4.147): `S_x = (ħ/2) σ_x`. -/
def spinX (ħ : ℝ) : SpinMat := !![0, (ħ : ℂ) / 2; (ħ : ℂ) / 2, 0]

/-- Griffiths Eq. (4.147): `S_y = (ħ/2) σ_y`. -/
def spinY (ħ : ℝ) : SpinMat := !![0, -(I * (ħ : ℂ)) / 2; (I * (ħ : ℂ)) / 2, 0]

/-- Griffiths Eq. (4.146): the raising operator `S₊ = S_x + i S_y` (not hermitian). -/
def spinPlus (ħ : ℝ) : SpinMat := !![0, (ħ : ℂ); 0, 0]

/-- Griffiths Eq. (4.146): the lowering operator `S₋ = S_x − i S_y` (not hermitian). -/
def spinMinus (ħ : ℝ) : SpinMat := !![0, 0; (ħ : ℂ), 0]

/-- Griffiths Eq. (4.148): the Pauli matrix `σ_x`. -/
def sigmaX : SpinMat := !![0, 1; 1, 0]

/-- Griffiths Eq. (4.148): the Pauli matrix `σ_y`. -/
def sigmaY : SpinMat := !![0, -I; I, 0]

/-- Griffiths Eq. (4.148): the Pauli matrix `σ_z`. -/
def sigmaZ : SpinMat := !![1, 0; 0, -1]

/-- The Pauli matrices indexed by `0, 1, 2 ↔ x, y, z` (Griffiths Problem 4.29(b)). -/
def pauli : Fin 3 → SpinMat := ![sigmaX, sigmaY, sigmaZ]

/-- The Levi-Civita symbol `ε_{jkl}` (Griffiths Problem 4.29(b)): `+1` for `123, 231, 312`,
`−1` for `132, 213, 321`, and `0` otherwise (indices `0,1,2 ↔ 1,2,3`). -/
def leviCivita : Fin 3 → Fin 3 → Fin 3 → ℤ
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

/-! ## Algebra of the spin matrices -/

/-- Griffiths Eqs. (4.147)–(4.148): `S = (ħ/2) σ` componentwise (x). -/
theorem spinX_eq_pauli (ħ : ℝ) : spinX ħ = ((ħ : ℂ) / 2) • sigmaX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinX, sigmaX]

/-- Griffiths Eqs. (4.147)–(4.148): `S = (ħ/2) σ` componentwise (y). -/
theorem spinY_eq_pauli (ħ : ℝ) : spinY ħ = ((ħ : ℂ) / 2) • sigmaY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinY, sigmaY] <;> ring

/-- Griffiths Eqs. (4.145)–(4.148): `S = (ħ/2) σ` componentwise (z). -/
theorem spinZ_eq_pauli (ħ : ℝ) : spinZ ħ = ((ħ : ℂ) / 2) • sigmaZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinZ, sigmaZ]

/-- Griffiths Problem 4.29(a) and Eq. (4.134): `[S_x, S_y] = i ħ S_z`. -/
theorem spin_comm_xy (ħ : ℝ) :
    spinX ħ * spinY ħ - spinY ħ * spinX ħ = (I * (ħ : ℂ)) • spinZ ħ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinX, spinY, spinZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring_nf)

/-- Griffiths Problem 4.29(a) and Eq. (4.134): `[S_y, S_z] = i ħ S_x`. -/
theorem spin_comm_yz (ħ : ℝ) :
    spinY ħ * spinZ ħ - spinZ ħ * spinY ħ = (I * (ħ : ℂ)) • spinX ħ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinX, spinY, spinZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring_nf)

/-- Griffiths Problem 4.29(a) and Eq. (4.134): `[S_z, S_x] = i ħ S_y`. -/
theorem spin_comm_zx (ħ : ℝ) :
    spinZ ħ * spinX ħ - spinX ħ * spinZ ħ = (I * (ħ : ℂ)) • spinY ħ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinX, spinY, spinZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring_nf)

/-- Griffiths Problem 4.29(b), Eq. (4.153): the Pauli product rule
`σ_j σ_k = δ_{jk} + i Σ_l ε_{jkl} σ_l`. -/
theorem pauli_product (j k : Fin 3) :
    pauli j * pauli k =
      (if j = k then (1 : ℂ) else 0) • (1 : SpinMat) + I • ∑ l : Fin 3, (leviCivita j k l : ℂ) • pauli l := by
  fin_cases j <;> fin_cases k <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauli, sigmaX, sigmaY, sigmaZ, leviCivita, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply] <;>
    (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring_nf)

/-- Griffiths Eq. (4.143) and Problem 4.31: `S_x² + S_y² + S_z² = S²`. -/
theorem spin_sum_squares (ħ : ℝ) :
    spinX ħ * spinX ħ + spinY ħ * spinY ħ + spinZ ħ * spinZ ħ = spinSq ħ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinX, spinY, spinZ, spinSq, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring_nf)

/-- Griffiths Problem 4.31: `S_x² = (ħ²/4) · 1`. -/
theorem spinX_mul_self (ħ : ℝ) : spinX ħ * spinX ħ = ((ħ : ℂ) ^ 2 / 4) • (1 : SpinMat) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinX, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Griffiths Problem 4.31: `S_y² = (ħ²/4) · 1`. -/
theorem spinY_mul_self (ħ : ℝ) : spinY ħ * spinY ħ = ((ħ : ℂ) ^ 2 / 4) • (1 : SpinMat) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinY, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring_nf)

/-- Griffiths Problem 4.31: `S_z² = (ħ²/4) · 1`. -/
theorem spinZ_mul_self (ħ : ℝ) : spinZ ħ * spinZ ħ = ((ħ : ℂ) ^ 2 / 4) • (1 : SpinMat) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Griffiths Eq. (4.146) and the definitions of `S±` in Eq. (4.136): `S₊ = S_x + i S_y`. -/
theorem spinPlus_eq (ħ : ℝ) : spinPlus ħ = spinX ħ + I • spinY ħ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinPlus, spinX, spinY] <;>
    (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring_nf)

/-- Griffiths Eq. (4.146) and the definitions of `S±` in Eq. (4.136): `S₋ = S_x − i S_y`. -/
theorem spinMinus_eq (ħ : ℝ) : spinMinus ħ = spinX ħ - I • spinY ħ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinMinus, spinX, spinY] <;>
    (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring_nf)

/-- Griffiths Eq. (4.146) inverted: `2 i S_y = S₊ − S₋`, i.e. `S_y = (S₊ − S₋)/(2i)`. -/
theorem spinY_eq_ladder (ħ : ℝ) : (2 * I) • spinY ħ = spinPlus ħ - spinMinus ħ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinPlus, spinMinus, spinY] <;>
    (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring_nf)

/-- Griffiths Eq. (4.146) inverted: `2 S_x = S₊ + S₋`. -/
theorem spinX_eq_ladder (ħ : ℝ) : (2 : ℂ) • spinX ħ = spinPlus ħ + spinMinus ħ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinPlus, spinMinus, spinX] <;> ring

/-! ## Eigen-equations in the spin-½ basis -/

/-- Griffiths Eq. (4.142): `S² χ₊ = (3/4) ħ² χ₊`. -/
theorem spinSq_chiUp (ħ : ℝ) : spinSq ħ *ᵥ chiUp = (3 * (ħ : ℂ) ^ 2 / 4) • chiUp := by
  funext i; fin_cases i <;> simp [spinSq, chiUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Griffiths Eq. (4.142): `S² χ₋ = (3/4) ħ² χ₋`. -/
theorem spinSq_chiDown (ħ : ℝ) : spinSq ħ *ᵥ chiDown = (3 * (ħ : ℂ) ^ 2 / 4) • chiDown := by
  funext i; fin_cases i <;> simp [spinSq, chiDown, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Griffiths Eq. (4.144): `S_z χ₊ = (ħ/2) χ₊`. -/
theorem spinZ_chiUp (ħ : ℝ) : spinZ ħ *ᵥ chiUp = ((ħ : ℂ) / 2) • chiUp := by
  funext i; fin_cases i <;> simp [spinZ, chiUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Griffiths Eq. (4.144): `S_z χ₋ = −(ħ/2) χ₋`. -/
theorem spinZ_chiDown (ħ : ℝ) : spinZ ħ *ᵥ chiDown = (-((ħ : ℂ) / 2)) • chiDown := by
  funext i; fin_cases i <;> simp [spinZ, chiDown, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Griffiths Eq. (4.146): `S₊ χ₋ = ħ χ₊`. -/
theorem spinPlus_chiDown (ħ : ℝ) : spinPlus ħ *ᵥ chiDown = (ħ : ℂ) • chiUp := by
  funext i; fin_cases i <;> simp [spinPlus, chiDown, chiUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Griffiths Eq. (4.146): `S₋ χ₊ = ħ χ₋`. -/
theorem spinMinus_chiUp (ħ : ℝ) : spinMinus ħ *ᵥ chiUp = (ħ : ℂ) • chiDown := by
  funext i; fin_cases i <;> simp [spinMinus, chiUp, chiDown, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Griffiths Eq. (4.146): `S₊ χ₊ = 0`. -/
theorem spinPlus_chiUp (ħ : ℝ) : spinPlus ħ *ᵥ chiUp = 0 := by
  funext i; fin_cases i <;> simp [spinPlus, chiUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Griffiths Eq. (4.146): `S₋ χ₋ = 0`. -/
theorem spinMinus_chiDown (ħ : ℝ) : spinMinus ħ *ᵥ chiDown = 0 := by
  funext i; fin_cases i <;> simp [spinMinus, chiDown, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Griffiths Eq. (4.136) for `s = 1/2`, `m = −1/2`: the ladder coefficient
`√(s(s+1) − m(m+1))` equals `1`, so `S₊ χ₋ = ħ χ₊` (Eq. (4.146)). -/
theorem ladder_coeff_raise_half :
    Real.sqrt ((1 / 2 : ℝ) * (1 / 2 + 1) - (-1 / 2) * (-1 / 2 + 1)) = 1 := by
  norm_num

/-- Griffiths Eq. (4.136) for `s = 1/2`, `m = +1/2`: the ladder coefficient
`√(s(s+1) − m(m−1))` equals `1`, so `S₋ χ₊ = ħ χ₋` (Eq. (4.146)). -/
theorem ladder_coeff_lower_half :
    Real.sqrt ((1 / 2 : ℝ) * (1 / 2 + 1) - (1 / 2) * (1 / 2 - 1)) = 1 := by
  norm_num

/-! ## Hermiticity (text after Eq. (4.148)) -/

/-- Griffiths text after Eq. (4.148): `S_x` is hermitian. -/
theorem spinX_isHermitian (ħ : ℝ) : (spinX ħ).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinX, Matrix.conjTranspose_apply]

/-- Griffiths text after Eq. (4.148): `S_y` is hermitian. -/
theorem spinY_isHermitian (ħ : ℝ) : (spinY ħ).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinY, Matrix.conjTranspose_apply] <;> (try ring_nf) <;>
    (try simp only [Complex.I_sq]) <;> (try ring_nf)

/-- Griffiths text after Eq. (4.148): `S_z` is hermitian. -/
theorem spinZ_isHermitian (ħ : ℝ) : (spinZ ħ).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinZ, Matrix.conjTranspose_apply]

/-- Griffiths text after Eq. (4.148): `S²` is hermitian. -/
theorem spinSq_isHermitian (ħ : ℝ) : (spinSq ħ).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinSq, Matrix.conjTranspose_apply]

/-- Griffiths text after Eq. (4.148): `S₊` is not hermitian (for `ħ ≠ 0`). -/
theorem spinPlus_not_isHermitian {ħ : ℝ} (hħ : ħ ≠ 0) : ¬ (spinPlus ħ).IsHermitian := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [spinPlus, Matrix.conjTranspose_apply] at h01
  exact hħ (by exact_mod_cast h01.symm)

/-- Griffiths text after Eq. (4.148): `S₋` is not hermitian (for `ħ ≠ 0`). -/
theorem spinMinus_not_isHermitian {ħ : ℝ} (hħ : ħ ≠ 0) : ¬ (spinMinus ħ).IsHermitian := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  simp [spinMinus, Matrix.conjTranspose_apply] at h10
  exact hħ (by exact_mod_cast h10.symm)

/-! ## General spin algebra (statement only) -/

/-- Griffiths Eqs. (4.134)–(4.136), general spin (statement only: the proof is the abstract
ladder-operator argument for an arbitrary spin representation, which is not carried out here).
Let `Sx, Sy, Sz` be hermitian operators on a complex inner-product space `H` obeying the
fundamental commutation relations (4.134). If `v ≠ 0` is a simultaneous eigenvector with
`Sz v = ħ m v` and `S² v = ħ² s(s+1) v`, then `S₊ v = (Sx + i Sy) v` is again an eigenvector of
`S²` with the same eigenvalue, of `S_z` with eigenvalue `ħ(m+1)`, and
`‖S₊ v‖² = ħ² (s(s+1) − m(m+1)) ‖v‖²`, which is Eq. (4.136) with the normalisation of `|s m⟩`
fixed by `‖|s m⟩‖ = 1`. -/
def spinLadder_statement : Prop :=
  ∀ (ħ : ℝ) (s m : ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Sx Sy Sz : H →ₗ[ℂ] H) (v : H),
    Quantum.IsHermitian Sx → Quantum.IsHermitian Sy → Quantum.IsHermitian Sz →
    Sx * Sy - Sy * Sx = (I * (ħ : ℂ)) • Sz →
    Sy * Sz - Sz * Sy = (I * (ħ : ℂ)) • Sx →
    Sz * Sx - Sx * Sz = (I * (ħ : ℂ)) • Sy →
    v ≠ 0 →
    Sz v = ((ħ : ℂ) * (m : ℂ)) • v →
    (Sx * Sx + Sy * Sy + Sz * Sz) v = ((ħ : ℂ) ^ 2 * ((s * (s + 1) : ℝ) : ℂ)) • v →
    Sz ((Sx + I • Sy) v) = ((ħ : ℂ) * ((m + 1 : ℝ) : ℂ)) • (Sx + I • Sy) v ∧
    (Sx * Sx + Sy * Sy + Sz * Sz) ((Sx + I • Sy) v) =
      ((ħ : ℂ) ^ 2 * ((s * (s + 1) : ℝ) : ℂ)) • (Sx + I • Sy) v ∧
    ‖(Sx + I • Sy) v‖ ^ 2 = ħ ^ 2 * (s * (s + 1) - m * (m + 1)) * ‖v‖ ^ 2

/-- Griffiths Eq. (4.137) (statement only): for a spin representation with `ħ > 0` and `s ≥ 0`
(the labelling of Eqs. (4.135)–(4.136)), the quantum numbers are restricted as in Eq. (4.137):
`s = 0, 1/2, 1, 3/2, …` (`2s ∈ ℕ`) and `m = −s, −s+1, …, s` (`|m| ≤ s`, `m − s ∈ ℤ`).
The proof is the ladder argument (finite termination from the non-negativity of
`‖S± v‖²`) and is not carried out here. -/
def allowedSpinValues_statement : Prop :=
  ∀ (ħ : ℝ) (s m : ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Sx Sy Sz : H →ₗ[ℂ] H) (v : H),
    0 < ħ → 0 ≤ s →
    Quantum.IsHermitian Sx → Quantum.IsHermitian Sy → Quantum.IsHermitian Sz →
    Sx * Sy - Sy * Sx = (I * (ħ : ℂ)) • Sz →
    Sy * Sz - Sz * Sy = (I * (ħ : ℂ)) • Sx →
    Sz * Sx - Sx * Sz = (I * (ħ : ℂ)) • Sy →
    v ≠ 0 →
    Sz v = ((ħ : ℂ) * (m : ℂ)) • v →
    (Sx * Sx + Sy * Sy + Sz * Sz) v = ((ħ : ℂ) ^ 2 * ((s * (s + 1) : ℝ) : ℂ)) • v →
    (∃ n : ℕ, 2 * s = n) ∧ (-s ≤ m ∧ m ≤ s) ∧ (∃ k : ℤ, m = -s + k)

/-! ## Spin ½: eigenspinors, probabilities and expectation values -/

/-- Griffiths Eq. (4.150): the normalisation `χ†χ = 1` as `|a|² + |b|² = 1`, for `χ = (a, b)`. -/
theorem spinInner_self_spinor (a b : ℂ) :
    spinInner (spinor a b) (spinor a b) = ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) := by
  rw [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  simp [spinInner, spinor, Fin.sum_univ_two]

/-- Griffiths Eq. (4.150): the probability of `S_z = +ħ/2` in the state `(a, b)` is `|a|²`
(`⟨χ₊|χ⟩ = a`). -/
theorem spinInner_chiUp_spinor (a b : ℂ) : spinInner chiUp (spinor a b) = a := by
  simp [spinInner, chiUp, spinor, Fin.sum_univ_two]

/-- Griffiths Eq. (4.150): `⟨χ₋|χ⟩ = b`, so `S_z = −ħ/2` occurs with probability `|b|²`. -/
theorem spinInner_chiDown_spinor (a b : ℂ) : spinInner chiDown (spinor a b) = b := by
  simp [spinInner, chiDown, spinor, Fin.sum_univ_two]

/-- Griffiths Eq. (4.149): the eigenspinors of `S_z` are `χ₊` and `χ₋`, with eigenvalues `±ħ/2`
(restated from Eqs. (4.144)). -/
theorem spinZ_eigenspinors (ħ : ℝ) :
    spinZ ħ *ᵥ chiUp = ((ħ : ℂ) / 2) • chiUp ∧ spinZ ħ *ᵥ chiDown = (-((ħ : ℂ) / 2)) • chiDown :=
  ⟨spinZ_chiUp ħ, spinZ_chiDown ħ⟩

/-- `√2` as a complex number. -/
def s2c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

/-- `(√2)² = 2`. -/
theorem s2c_mul_self : s2c * s2c = 2 := by
  unfold s2c
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `conj √2 = √2`. -/
theorem conj_s2c : conj s2c = s2c := Complex.conj_ofReal _

/-- `√2 ≠ 0`. -/
theorem s2c_ne_zero : s2c ≠ 0 := by
  intro h
  have h2 := s2c_mul_self
  rw [h] at h2
  norm_num at h2

/-- Griffiths Eq. (4.151): the normalised `S_x` eigenspinor `χ₊^{(x)} = (1, 1)ᵀ/√2`. -/
def chiXPlus : SpinVec := spinor (1 / s2c) (1 / s2c)

/-- Griffiths Eq. (4.151): the normalised `S_x` eigenspinor `χ₋^{(x)} = (1, −1)ᵀ/√2`. -/
def chiXMinus : SpinVec := spinor (1 / s2c) (-(1 / s2c))

/-- Griffiths Eq. (4.151): `S_x χ₊^{(x)} = (ħ/2) χ₊^{(x)}`. -/
theorem spinX_chiXPlus (ħ : ℝ) : spinX ħ *ᵥ chiXPlus = ((ħ : ℂ) / 2) • chiXPlus := by
  funext i; fin_cases i <;>
    simp [spinX, chiXPlus, spinor, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Griffiths Eq. (4.151): `S_x χ₋^{(x)} = −(ħ/2) χ₋^{(x)}`. -/
theorem spinX_chiXMinus (ħ : ℝ) : spinX ħ *ᵥ chiXMinus = (-((ħ : ℂ) / 2)) • chiXMinus := by
  funext i; fin_cases i <;>
    simp [spinX, chiXMinus, spinor, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Griffiths Eq. (4.151): the `S_x` eigenspinors are normalised: `⟨χ₊^{(x)}|χ₊^{(x)}⟩ = 1`. -/
theorem chiXPlus_normalised : spinInner chiXPlus chiXPlus = 1 := by
  simp only [chiXPlus, spinInner, spinor, Fin.sum_univ_two]
  simp [map_div₀, Complex.conj_ofReal, s2c_mul_self]
  unfold s2c at *
  field_simp
  norm_num [← Complex.ofReal_mul, Real.mul_self_sqrt]

/-- Griffiths Eq. (4.151): `⟨χ₋^{(x)}|χ₋^{(x)}⟩ = 1`. -/
theorem chiXMinus_normalised : spinInner chiXMinus chiXMinus = 1 := by
  simp only [chiXMinus, spinInner, spinor, Fin.sum_univ_two]
  simp [map_div₀, Complex.conj_ofReal, s2c_mul_self]
  unfold s2c at *
  field_simp
  norm_num [← Complex.ofReal_mul, Real.mul_self_sqrt]

/-- Griffiths Eq. (4.151): the `S_x` eigenspinors are orthogonal. -/
theorem chiXPlus_chiXMinus_orthogonal : spinInner chiXPlus chiXMinus = 0 := by
  simp only [chiXPlus, chiXMinus, spinInner, spinor, Fin.sum_univ_two]
  simp [map_div₀, Complex.conj_ofReal]

/-- Griffiths Eq. (4.152): the expansion `χ = ((a+b)/√2) χ₊^{(x)} + ((a−b)/√2) χ₋^{(x)}`. -/
theorem spinor_expand_in_chiX (a b : ℂ) :
    spinor a b = ((a + b) / s2c) • chiXPlus + ((a - b) / s2c) • chiXMinus := by
  have hinv : s2c⁻¹ * s2c⁻¹ = 1 / 2 := by
    rw [← mul_inv, s2c_mul_self]; norm_num
  funext i; fin_cases i
  · simp [spinor, chiXPlus, chiXMinus, div_eq_mul_inv]
    linear_combination (-2 * a) * hinv
  · simp [spinor, chiXPlus, chiXMinus, div_eq_mul_inv]
    linear_combination (-2 * b) * hinv

/-- Griffiths Eq. (4.152) and text: the probability of `S_x = +ħ/2` in the state `(a,b)` is
`½|a+b|²`, i.e. `|⟨χ₊^{(x)}|χ⟩|² = ½|a+b|²`. -/
theorem spinInner_chiXPlus_spinor (a b : ℂ) :
    spinInner chiXPlus (spinor a b) = (a + b) / s2c := by
  simp [spinInner, chiXPlus, spinor, Fin.sum_univ_two, conj_s2c, div_eq_mul_inv] <;> ring

/-- Griffiths Eq. (4.152) and text: `⟨χ₋^{(x)}|χ⟩ = (a−b)/√2`. -/
theorem spinInner_chiXMinus_spinor (a b : ℂ) :
    spinInner chiXMinus (spinor a b) = (a - b) / s2c := by
  simp [spinInner, chiXMinus, spinor, Fin.sum_univ_two, conj_s2c, div_eq_mul_inv] <;> ring

/-- Griffiths text after Eq. (4.152): `|⟨χ₊^{(x)}|χ⟩|² = ½|a + b|²`. -/
theorem normSq_spinInner_chiXPlus (a b : ℂ) :
    Complex.normSq (spinInner chiXPlus (spinor a b)) = Complex.normSq (a + b) / 2 := by
  rw [spinInner_chiXPlus_spinor, Complex.normSq_div]
  unfold s2c
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]

/-- Griffiths text after Eq. (4.152): `|⟨χ₋^{(x)}|χ⟩|² = ½|a − b|²`. -/
theorem normSq_spinInner_chiXMinus (a b : ℂ) :
    Complex.normSq (spinInner chiXMinus (spinor a b)) = Complex.normSq (a - b) / 2 := by
  rw [spinInner_chiXMinus_spinor, Complex.normSq_div]
  unfold s2c
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]

/-- Griffiths text after Eq. (4.152): the two `S_x` probabilities sum to one for a normalised
spinor, `½|a+b|² + ½|a−b|² = |a|² + |b|² = 1` (the check requested in the text). -/
theorem spinX_probabilities_sum (a b : ℂ) :
    Complex.normSq (a + b) / 2 + Complex.normSq (a - b) / 2 = Complex.normSq a + Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-! ## Example 4.2 -/

/-- `√6` as a complex number. -/
def s6c : ℂ := ((Real.sqrt 6 : ℝ) : ℂ)

/-- `(√6)² = 6`. -/
theorem s6c_mul_self : s6c * s6c = 6 := by
  unfold s6c
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Griffiths Example 4.2: the state `χ = (1/√6) (1 + i, 2)ᵀ`. -/
def example42Chi : SpinVec := spinor ((1 + I) / s6c) (2 / s6c)

/-- Griffiths Example 4.2: `χ` is normalised. -/
theorem example42_normalised : spinInner example42Chi example42Chi = 1 := by
  unfold example42Chi
  rw [spinInner_self_spinor]
  have h6 := s6c_mul_self
  unfold s6c at *
  simp [Complex.normSq_div, Complex.normSq_apply]
  norm_num

/-- Griffiths Example 4.2: probability of `S_z = +ħ/2` is `1/3`. -/
theorem example42_prob_Sz_up : Complex.normSq (spinInner chiUp example42Chi) = 1 / 3 := by
  unfold example42Chi
  rw [spinInner_chiUp_spinor]
  unfold s6c
  rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  simp [Complex.normSq_apply]
  norm_num

/-- Griffiths Example 4.2: probability of `S_z = −ħ/2` is `2/3`. -/
theorem example42_prob_Sz_down : Complex.normSq (spinInner chiDown example42Chi) = 2 / 3 := by
  unfold example42Chi
  rw [spinInner_chiDown_spinor]
  unfold s6c
  rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Griffiths Example 4.2: probability of `S_x = +ħ/2` is `5/6`. -/
theorem example42_prob_Sx_up : Complex.normSq (spinInner chiXPlus example42Chi) = 5 / 6 := by
  unfold example42Chi
  rw [normSq_spinInner_chiXPlus]
  unfold s6c
  have : (1 + I) / ((Real.sqrt 6 : ℝ) : ℂ) + 2 / ((Real.sqrt 6 : ℝ) : ℂ)
      = (3 + I) / ((Real.sqrt 6 : ℝ) : ℂ) := by ring
  rw [this, Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  simp [Complex.normSq_apply]
  norm_num

/-- Griffiths Example 4.2: probability of `S_x = −ħ/2` is `1/6`. -/
theorem example42_prob_Sx_down : Complex.normSq (spinInner chiXMinus example42Chi) = 1 / 6 := by
  unfold example42Chi
  rw [normSq_spinInner_chiXMinus]
  unfold s6c
  have : (1 + I) / ((Real.sqrt 6 : ℝ) : ℂ) - 2 / ((Real.sqrt 6 : ℝ) : ℂ)
      = (-1 + I) / ((Real.sqrt 6 : ℝ) : ℂ) := by ring
  rw [this, Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  simp [Complex.normSq_apply]
  norm_num

/-- Griffiths Example 4.2: the expectation value `⟨S_x⟩ = ħ/3`, which the book obtains
directly as `χ† S_x χ`. -/
theorem example42_expect_Sx (ħ : ℝ) : spinExpect (spinX ħ) example42Chi = ((ħ / 3 : ℝ) : ℂ) := by
  have hinv : s6c⁻¹ * s6c⁻¹ = 1 / 6 := by
    unfold s6c
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hconj : conj s6c = s6c := by unfold s6c; exact Complex.conj_ofReal _
  unfold example42Chi spinExpect
  have hc2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  simp [spinInner, spinX, Matrix.mulVec, dotProduct, spinor, Fin.sum_univ_two, hconj, hc2,
    div_eq_mul_inv]
  linear_combination (2 * (ħ : ℂ)) * hinv

/-! ## General spin-½ expectation values (Problem 4.31) -/

/-- The expectation value of a scalar multiple of the identity: `⟨c·1⟩_χ = c ⟨χ|χ⟩`. -/
theorem spinExpect_smul_one (c : ℂ) (χ : SpinVec) :
    spinExpect (c • (1 : SpinMat)) χ = c * spinInner χ χ := by
  simp [spinExpect, spinInner, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
  ring

/-- Problem 4.31: `⟨S_x⟩ = ħ ∑ ... = (ħ/2)(a* b + b* a)` for `χ = (a, b)ᵀ`. -/
theorem spinExpect_spinX (ħ : ℝ) (a b : ℂ) :
    spinExpect (spinX ħ) (spinor a b) = (ħ : ℂ) * ((conj a * b + conj b * a) / 2) := by
  simp [spinExpect, spinInner, spinX, Matrix.mulVec, dotProduct, spinor, Fin.sum_univ_two]
  ring

/-- Problem 4.31: `⟨S_y⟩ = (−iħ/2)(a* b − b* a)` for `χ = (a, b)ᵀ`. -/
theorem spinExpect_spinY (ħ : ℝ) (a b : ℂ) :
    spinExpect (spinY ħ) (spinor a b) = (ħ : ℂ) * (-I * (conj a * b - conj b * a) / 2) := by
  simp [spinExpect, spinInner, spinY, Matrix.mulVec, dotProduct, spinor, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring_nf)

/-- Problem 4.31: `⟨S_z⟩ = (ħ/2)(a* a − b* b)` for `χ = (a, b)ᵀ`. -/
theorem spinExpect_spinZ (ħ : ℝ) (a b : ℂ) :
    spinExpect (spinZ ħ) (spinor a b) = (ħ : ℂ) * ((conj a * a - conj b * b) / 2) := by
  simp [spinExpect, spinInner, spinZ, Matrix.mulVec, dotProduct, spinor, Fin.sum_univ_two]
  ring

/-- Problem 4.31, real form: `⟨S_x⟩ = ħ Re(a* b) = ħ (Re a Re b + Im a Im b)`. -/
theorem spinExpect_spinX_re (ħ : ℝ) (a b : ℂ) :
    spinExpect (spinX ħ) (spinor a b) = ((ħ * (conj a * b).re : ℝ) : ℂ) := by
  have key : conj b * a = conj (conj a * b) := by
    rw [map_mul, Complex.conj_conj]; ring
  rw [spinExpect_spinX, key, Complex.add_conj]
  push_cast
  ring

/-- Problem 4.31, real form: `⟨S_y⟩ = ħ Im(a* b)`. -/
theorem spinExpect_spinY_im (ħ : ℝ) (a b : ℂ) :
    spinExpect (spinY ħ) (spinor a b) = ((ħ * (conj a * b).im : ℝ) : ℂ) := by
  have key : conj b * a = conj (conj a * b) := by
    rw [map_mul, Complex.conj_conj]; ring
  rw [spinExpect_spinY, key, Complex.sub_conj]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Problem 4.31, real form: `⟨S_z⟩ = (ħ/2)(|a|² − |b|²)`. -/
theorem spinExpect_spinZ_re (ħ : ℝ) (a b : ℂ) :
    spinExpect (spinZ ħ) (spinor a b) =
      ((ħ / 2 * (Complex.normSq a - Complex.normSq b) : ℝ) : ℂ) := by
  rw [spinExpect_spinZ, ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
  push_cast
  ring

/-- Problem 4.31: `⟨S_x²⟩ = ħ²/4` in a normalised spinor. -/
theorem spinExpect_spinX_sq (ħ : ℝ) (a b : ℂ) (hχ : spinInner (spinor a b) (spinor a b) = 1) :
    spinExpect (spinX ħ * spinX ħ) (spinor a b) = (ħ : ℂ) ^ 2 / 4 := by
  rw [spinX_mul_self, spinExpect_smul_one, hχ, mul_one]

/-- Problem 4.31: `⟨S_y²⟩ = ħ²/4` in a normalised spinor. -/
theorem spinExpect_spinY_sq (ħ : ℝ) (a b : ℂ) (hχ : spinInner (spinor a b) (spinor a b) = 1) :
    spinExpect (spinY ħ * spinY ħ) (spinor a b) = (ħ : ℂ) ^ 2 / 4 := by
  rw [spinY_mul_self, spinExpect_smul_one, hχ, mul_one]

/-- Problem 4.31: `⟨S_z²⟩ = ħ²/4` in a normalised spinor. -/
theorem spinExpect_spinZ_sq (ħ : ℝ) (a b : ℂ) (hχ : spinInner (spinor a b) (spinor a b) = 1) :
    spinExpect (spinZ ħ * spinZ ħ) (spinor a b) = (ħ : ℂ) ^ 2 / 4 := by
  rw [spinZ_mul_self, spinExpect_smul_one, hχ, mul_one]

end Griffiths.Ch4
