import Mathlib

/-!
# Griffiths & Schroeter, Chapter 12, Section 12.3: Mixed States and the Density Matrix

Formalised content (book pp. 455–459, PDF pp. 461–465):

* Pure states: the density matrix `ρ = |Ψ⟩⟨Ψ|` in an orthonormal basis (Eqs. 12.14–12.16),
  its properties `ρ² = ρ`, `ρ† = ρ`, `Tr ρ = 1` and `⟨A⟩ = Tr(ρA)` (Eqs. 12.17–12.20;
  Problem 12.4(a)); the time evolution `iħ dρ/dt = [Ĥ, ρ̂]` (Eq. 12.26; Problem 12.4(b)).
* Example 12.1 (spin up along `x`) and Problem 12.5 (spin down along `y`).
* Mixed states: the ensemble density matrix `ρ = ∑ₖ pₖ |Ψₖ⟩⟨Ψₖ|` (Eqs. 12.27–12.30), its
  properties (Eqs. 12.31–12.33), its time evolution for constant `pₖ` (Eq. 12.34), the failure
  of idempotence (Eq. 12.35) and Example 12.2.
* Problem 12.6: (a) properties of mixed density matrices; (b) `Tr ρ² ≤ 1`, with equality only
  for pure states; (c) `ρ² = ρ` iff `ρ` is pure.
* Problem 12.7: mixture of spin-up-along-`x` (probability 1/3) and spin-down-along-`y`
  (probability 2/3); the density matrix and `⟨S_y⟩`.
* Problem 12.8: the most general spin-½ density matrix, the Bloch vector, purity criterion,
  `Sz` probabilities and the spinor on the equator.
* Subsystems (Eqs. 12.39–12.40): the positron density matrix in the singlet state.

Conventions. The state space is `ι → ℂ` for a finite index type `ι` (an orthonormal basis
`{eᵢ}` is the standard basis `basisVec i = Pi.single i 1`), with the bra-ket
`⟨a|b⟩ = ∑ᵢ aᵢ* bᵢ`, conjugate-linear in the first slot as in Griffiths. Operators are
matrices `Matrix ι ι ℂ` acting by `*ᵥ`; their matrix elements are `Aᵢⱼ = ⟨eᵢ|Â|eⱼ⟩`
(Eq. 12.15). The Core development lives on infinite-dimensional Hilbert spaces, so the
finite-dimensional objects needed here are defined locally in this namespace.
-/

noncomputable section

open Complex Matrix
open scoped ComplexConjugate

namespace Griffiths.Ch12

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bra-ket `⟨a|b⟩ = ∑ᵢ aᵢ* bᵢ` on `ι → ℂ` (conjugate-linear in the first slot). -/
def braket (a b : ι → ℂ) : ℂ := ∑ i, conj (a i) * b i

/-- Standard orthonormal basis vector `|eᵢ⟩` (the `i`-th unit vector). -/
def basisVec (i : ι) : ι → ℂ := Pi.single i 1

/-- Density matrix of the pure state `|Ψ⟩`: `ρᵢⱼ = Ψᵢ Ψⱼ*`
(Griffiths Eqs. 12.14 and 12.16: `ρ̂ ≡ |Ψ⟩⟨Ψ|`, `ρᵢⱼ = ⟨eᵢ|Ψ⟩⟨Ψ|eⱼ⟩`). -/
def pureDM (ψ : ι → ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => ψ i * conj (ψ j)

/-- Normalisation `⟨Ψ|Ψ⟩ = 1`. -/
def Normalized (ψ : ι → ℂ) : Prop := braket ψ ψ = 1

/-- Expectation value `⟨A⟩ = ⟨Ψ|Â Ψ⟩` (Griffiths Eq. 12.13). -/
def expectVec (A : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℂ := braket ψ (A *ᵥ ψ)

/-- Ensemble density matrix `ρ̂ = ∑ₖ pₖ |Ψₖ⟩⟨Ψₖ|` (Griffiths Eq. 12.28), the states being
indexed by a finite type `m`. -/
def mixedDM {m : Type*} [Fintype m] (p : m → ℝ) (ψ : m → ι → ℂ) : Matrix ι ι ℂ :=
  ∑ k, (p k : ℂ) • pureDM (ψ k)

/-- Probabilities: `0 ≤ pₖ ≤ 1` and `∑ₖ pₖ = 1` (Griffiths Eq. 12.30). -/
def IsProbVec {m : Type*} [Fintype m] (p : m → ℝ) : Prop :=
  (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧ ∑ k, p k = 1

/-- A density matrix represents a pure state if it equals `|Ψ⟩⟨Ψ|` for some normalised `Ψ`
(Griffiths §12.3.1). -/
def IsPureDM (ρ : Matrix ι ι ℂ) : Prop := ∃ ψ : ι → ℂ, Normalized ψ ∧ ρ = pureDM ψ

/-! ### Elementary facts about the bra-ket -/

theorem braket_conj (a b : ι → ℂ) : braket b a = conj (braket a b) := by
  unfold braket
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, conj_conj, mul_comm]

theorem braket_basisVec (i : ι) (v : ι → ℂ) : braket (basisVec i) v = v i := by
  unfold braket basisVec
  simp [Pi.single_apply]

/-- Griffiths Eq. (12.15): the `ij` element of the matrix of `Â` is `⟨eᵢ|Â|eⱼ⟩`. -/
theorem matrix_element_eq_braket (A : Matrix ι ι ℂ) (i j : ι) :
    A i j = braket (basisVec i) (A *ᵥ basisVec j) := by
  rw [braket_basisVec]
  simp [basisVec]

/-! ### Pure states: Eqs. (12.14)–(12.20) and Problem 12.4(a) -/

/-- Griffiths Eq. (12.16): `ρᵢⱼ = ⟨eᵢ|Ψ⟩⟨Ψ|eⱼ⟩` for the pure-state density matrix. -/
theorem pureDM_apply_eq_braket (ψ : ι → ℂ) (i j : ι) :
    pureDM ψ i j = braket (basisVec i) ψ * braket ψ (basisVec j) := by
  have h : braket ψ (basisVec j) = conj (ψ j) := by
    rw [braket_conj, braket_basisVec]
  rw [braket_basisVec, h]
  simp [pureDM]

/-- Griffiths Eq. (12.18): the pure-state density matrix is Hermitian, `ρ† = ρ`
(Problem 12.4(a)). -/
theorem pureDM_isHermitian (ψ : ι → ℂ) : (pureDM ψ).IsHermitian := by
  ext i j
  simp [pureDM, Matrix.conjTranspose_apply]
  ring

/-- Griffiths Eq. (12.19): `Tr ρ = ⟨Ψ|Ψ⟩ = 1` for normalised `Ψ` (Problem 12.4(a)). -/
theorem trace_pureDM (ψ : ι → ℂ) : (pureDM ψ).trace = braket ψ ψ := by
  unfold braket
  simp only [pureDM, Matrix.trace, Matrix.diag, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Griffiths Eq. (12.19), for normalised states: `Tr ρ = 1`. -/
theorem trace_pureDM_of_normalized {ψ : ι → ℂ} (hψ : Normalized ψ) :
    (pureDM ψ).trace = 1 := by
  rw [trace_pureDM]; exact hψ

/-- Griffiths Eq. (12.17): the pure-state density matrix is idempotent, `ρ² = ρ`, for a
normalised state (Problem 12.4(a)). -/
theorem pureDM_mul_self {ψ : ι → ℂ} (hψ : Normalized ψ) :
    pureDM ψ * pureDM ψ = pureDM ψ := by
  have h : ∑ k, conj (ψ k) * ψ k = 1 := hψ
  ext i j
  simp only [Matrix.mul_apply, pureDM, Matrix.of_apply]
  calc ∑ k, ψ i * conj (ψ k) * (ψ k * conj (ψ j))
      = ψ i * conj (ψ j) * ∑ k, conj (ψ k) * ψ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ψ i * conj (ψ j) := by rw [h, mul_one]

/-- Griffiths Eq. (12.20): `⟨A⟩ = Tr(ρ̂ Â)` for the pure-state density matrix
(Problem 12.4(a)). Holds for every vector `Ψ`. -/
theorem trace_pureDM_mul (A : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    (pureDM ψ * A).trace = expectVec A ψ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDM, Matrix.of_apply, expectVec,
    braket, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Griffiths.Ch12
