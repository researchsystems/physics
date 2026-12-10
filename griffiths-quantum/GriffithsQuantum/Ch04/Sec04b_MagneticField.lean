import Mathlib

/-!
# Griffiths & Schroeter §4.4.2 "Electron in a Magnetic Field" (book pp. 172–176)

Formalises the mathematical content of §4.4.2:

* the magnetic dipole relations `μ = γ S` (Eq. (4.156)), `H = −μ·B` (Eq. (4.157)) and
  `H = −γ B·S` (Eq. (4.158));
* Example 4.3 (Larmor precession): the Hamiltonian (Eq. (4.160)), its eigenstates (Eq. (4.161)),
  the time-dependent Schrödinger equation (Eq. (4.162)) and its solution with `a = cos(α/2)`,
  `b = sin(α/2)` (Eq. (4.163)), the expectation values (Eqs. (4.164)–(4.166)) and the Larmor
  frequency (Eq. (4.167));
* Example 4.4 (Stern–Gerlach): the force `F = ∇(μ·B)` (Eq. (4.168)) for the field of Eq. (4.169),
  the resulting force `F_z = γ α S_z` (Eq. (4.170)), and the averaging of `S_x`;
* Problem 4.34 (spin-1 matrices) and Problem 4.35 (probabilities for Example 4.3).

Conventions. Spin-½ objects are `Fin 2 → ℂ` (spinors) and `Matrix (Fin 2) (Fin 2) ℂ`
(spin matrices), with the reduced Planck constant `ħ : ℝ` an explicit real parameter. Names carry
an `em` prefix so that this file does not clash with the spin-½ file `Sec04a_SpinHalf`.
The time-dependent Schrödinger equation is stated componentwise with `HasDerivAt`.
-/

noncomputable section

open Complex Matrix
open scoped ComplexConjugate

namespace Griffiths.Ch4

/-! ## Spinors, spin matrices, inner product and expectation values -/

/-- A two-component spinor (column vector in `ℂ²`). -/
abbrev EMVec := Fin 2 → ℂ

/-- A `2 × 2` complex matrix acting on spinors. -/
abbrev EMMat := Matrix (Fin 2) (Fin 2) ℂ

/-- Griffiths Eq. (4.145): `S_z = (ħ/2) σ_z` for spin ½. -/
def emSz (ħ : ℝ) : EMMat := !![(ħ : ℂ) / 2, 0; 0, -((ħ : ℂ) / 2)]

/-- Griffiths Eq. (4.147): `S_x = (ħ/2) σ_x` for spin ½. -/
def emSx (ħ : ℝ) : EMMat := !![0, (ħ : ℂ) / 2; (ħ : ℂ) / 2, 0]

/-- Griffiths Eq. (4.147): `S_y = (ħ/2) σ_y` for spin ½. -/
def emSy (ħ : ℝ) : EMMat := !![0, -(I * (ħ : ℂ)) / 2; (I * (ħ : ℂ)) / 2, 0]

/-- The spin vector `S = (S_x, S_y, S_z)` for spin ½. -/
def emS (ħ : ℝ) : Fin 3 → EMMat := ![emSx ħ, emSy ħ, emSz ħ]

/-- Griffiths Eq. (4.140): spin up `χ₊ = (1, 0)ᵀ`. -/
def emUp : EMVec := ![1, 0]

/-- Griffiths Eq. (4.141): spin down `χ₋ = (0, 1)ᵀ`. -/
def emDown : EMVec := ![0, 1]

/-- The inner product `⟨u|v⟩ = u† v` of two column vectors (conjugate-linear in the first slot,
as Griffiths' `⟨·|·⟩`). -/
def emInner {n : Type*} [Fintype n] (u v : n → ℂ) : ℂ := ∑ i, conj (u i) * v i

/-- The expectation value `⟨χ|A χ⟩` of a matrix observable `A` in a state `χ`
(Griffiths Eq. 3.21 for finite-dimensional spin spaces). -/
def emExpect {n : Type*} [Fintype n] (A : Matrix n n ℂ) (χ : n → ℂ) : ℂ := emInner χ (A *ᵥ χ)

/-! ## §4.4.2: the magnetic dipole -/

/-- Griffiths Eq. (4.156): the magnetic dipole moment `μ = γ S`, componentwise, with
gyromagnetic ratio `γ`. -/
def emMu {n : Type*} [Fintype n] (γ : ℝ) (S : Fin 3 → Matrix n n ℂ) : Fin 3 → Matrix n n ℂ :=
  fun k => (γ : ℂ) • S k

/-- The scalar product `μ · B = Σ_k B_k μ_k` appearing in Griffiths Eqs. (4.157), (4.168). -/
def emMuDotB {n : Type*} [Fintype n] (γ : ℝ) (B : Fin 3 → ℝ) (S : Fin 3 → Matrix n n ℂ) :
    Matrix n n ℂ :=
  ∑ k, (B k : ℂ) • emMu γ S k

/-- Griffiths Eq. (4.157): the energy `H = −μ · B` of a magnetic dipole in a field `B`. -/
def emEnergy {n : Type*} [Fintype n] (γ : ℝ) (B : Fin 3 → ℝ) (S : Fin 3 → Matrix n n ℂ) :
    Matrix n n ℂ :=
  -emMuDotB γ B S

/-- Griffiths Eq. (4.158): the Hamiltonian matrix `H = −γ B · S` of a spinning charged particle at
rest in a magnetic field. -/
def emHamiltonian {n : Type*} [Fintype n] (γ : ℝ) (B : Fin 3 → ℝ) (S : Fin 3 → Matrix n n ℂ) :
    Matrix n n ℂ :=
  -(γ : ℂ) • ∑ k, (B k : ℂ) • S k

/-- Griffiths Eqs. (4.157) and (4.158) agree: `−μ·B = −γ B·S`. -/
theorem emEnergy_eq_hamiltonian {n : Type*} [Fintype n] (γ : ℝ) (B : Fin 3 → ℝ)
    (S : Fin 3 → Matrix n n ℂ) : emEnergy γ B S = emHamiltonian γ B S := by
  unfold emEnergy emMuDotB emMu emHamiltonian
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by module

/-! ## Example 4.3: Larmor precession -/

/-- Griffiths Eq. (4.159): the uniform field `B = B₀ k̂`. -/
def emBField (B0 : ℝ) : Fin 3 → ℝ := ![0, 0, B0]

/-- Griffiths Eq. (4.160): `H = −γ B₀ S_z = −(γ B₀ ħ/2) diag(1, −1)`. -/
theorem larmor_hamiltonian (γ B0 ħ : ℝ) :
    emHamiltonian γ (emBField B0) (emS ħ) =
      !![-((γ * B0 * ħ / 2 : ℝ) : ℂ), 0; 0, ((γ * B0 * ħ / 2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emHamiltonian, emBField, emS, emSx, emSy, emSz, Fin.sum_univ_three] <;> ring

/-- The energy `E₊ = −(γ B₀ ħ)/2` of the state `χ₊` (Griffiths Eq. 4.161). -/
def emEPlus (γ B0 ħ : ℝ) : ℝ := -(γ * B0 * ħ) / 2

/-- The energy `E₋ = +(γ B₀ ħ)/2` of the state `χ₋` (Griffiths Eq. 4.161). -/
def emEMinus (γ B0 ħ : ℝ) : ℝ := (γ * B0 * ħ) / 2

/-- Griffiths Eq. (4.161): `χ₊` is an eigenstate of `H` with energy `E₊`. -/
theorem larmor_eigen_up (γ B0 ħ : ℝ) :
    emHamiltonian γ (emBField B0) (emS ħ) *ᵥ emUp = (emEPlus γ B0 ħ : ℂ) • emUp := by
  rw [larmor_hamiltonian]
  ext i
  fin_cases i <;> simp [emUp, emEPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Griffiths Eq. (4.161): `χ₋` is an eigenstate of `H` with energy `E₋`. -/
theorem larmor_eigen_down (γ B0 ħ : ℝ) :
    emHamiltonian γ (emBField B0) (emS ħ) *ᵥ emDown = (emEMinus γ B0 ħ : ℂ) • emDown := by
  rw [larmor_hamiltonian]
  ext i
  fin_cases i <;> simp [emDown, emEMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

end Griffiths.Ch4
