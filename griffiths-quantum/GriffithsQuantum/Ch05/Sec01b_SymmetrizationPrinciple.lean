import Mathlib
import GriffithsQuantum.Core.Basic
import GriffithsQuantum.Core.Hilbert
import GriffithsQuantum.Core.Postulates

/-!
# Griffiths & Schroeter §5.1 (second half): spin and the generalized symmetrization principle

Formalised content (book pp. 205–209, PDF pp. 213–217):

* §5.1.3 *Spin*: product spin–position states (Eq. 5.27), the requirement that the whole
  two-particle state be antisymmetric (Eqs. 5.28–5.29), the singlet is antisymmetric and the
  triplet symmetric under exchange.
* §5.1.4 *Generalized symmetrization principle*: the exchange operator `P̂` (Eq. 5.30) with
  `P̂² = 1` and eigenvalues `±1`; `[P̂, Ĥ] = 0` for a symmetric Hamiltonian (Eq. 5.31);
  `d⟨P̂⟩/dt = 0` (Eq. 5.32); the symmetrization axiom (Eq. 5.33) and its `n`-particle form
  (Eq. 5.34).
* Problems 5.8, 5.9, 5.10 and 5.11: the three-particle constructions (distinguishable,
  bosonic and fermionic, with the normalisation of Problem 5.8 proved from an orthonormality
  hypothesis), the spin-½ and spin-1 configurations of the infinite well (Problem 5.9: symmetry
  types, eigen-equations with energies `2E₁, 5E₁, 8E₁, 10E₁`, normalised spin-1 Clebsch–Gordan
  arrays, orthonormality of the well states), the three-fermion ground state (Problem 5.10:
  Slater determinant eigen-equation with energy `6E₁`, both spin assignments, and the
  `1/√3` form of the state) and the Laughlin wave function (Problem 5.11).

Problem 5.9(b) is formalised with the bosonic rule (Eq. 5.33, `+` sign), since spin-1 particles
are bosons. Not formalised (recorded in the coverage report): the degeneracies as eigenspace
dimensions (only the component counts `spin1_sym_count`/`spin1_anti_count` are proved), minimality
and two-fold degeneracy of the Problem 5.10(b) ground state, the spin-1 `S²` eigenvalues, and the
normalisation of the Problem 5.10(c) state. The concrete Eq. (5.32) is a statement only
(`exchange_expectation_conserved_statement`); the abstract bounded-operator form is proved.

Conventions. Spin-½ components are indexed by `Fin 2` (`0 = ↑`, `1 = ↓`); spin-1 components
by `Fin 3` (`0 ↔ m = +1`, `1 ↔ m = 0`, `2 ↔ m = −1`). A two-particle spin state is its
coefficient matrix `χ s₁ s₂` (coefficient of `|s₁⟩|s₂⟩`). Spatial positions are `Fin 3 → ℝ`
(three-dimensional, Eq. 5.31) or `ℝ` (one-dimensional, infinite well).
-/

noncomputable section

open Complex Finset
open scoped ComplexConjugate InnerProductSpace

namespace Griffiths.Ch5

/-! ### §5.1.3 Spin -/

/-- Product of a spatial wave function and a spinor, `ψ(r) χ` (Griffiths Eq. 5.27). -/
def productState {X : Type*} (ψ : X → ℂ) (χ : Fin 2 → ℂ) : X → Fin 2 → ℂ :=
  fun r s => ψ r * χ s

/-- The two-particle state `ψ(r₁, r₂) χ(1, 2)` (Griffiths Eq. 5.28), where `χ` is the
two-particle spin state stored as its coefficient matrix `χ s₁ s₂`. -/
def twoParticleState {X : Type*} (ψ : X → X → ℂ) (χ : Fin 2 → Fin 2 → ℂ) :
    X → X → Fin 2 → Fin 2 → ℂ :=
  fun r₁ r₂ s₁ s₂ => ψ r₁ r₂ * χ s₁ s₂

/-- The exchange requirement for the whole (position and spin) two-particle state
(Griffiths Eq. 5.29): `ψ(r₁,r₂) χ(1,2) = −ψ(r₂,r₁) χ(2,1)`. -/
def SatisfiesEq529 {X : Type*} (Ψ : X → X → Fin 2 → Fin 2 → ℂ) : Prop :=
  ∀ r₁ r₂ s₁ s₂, Ψ r₁ r₂ s₁ s₂ = -Ψ r₂ r₁ s₂ s₁

/-- The real number `1/√2` as a complex coefficient. -/
def invSqrt2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

/-- Spin-½ singlet `(↑↓ − ↓↑)/√2` (Griffiths Eq. 4.176), as the coefficient `χ s t` of
`|s⟩|t⟩` (`0 = ↑`, `1 = ↓`). -/
def singletSpin : Fin 2 → Fin 2 → ℂ := ![![0, invSqrt2], ![-invSqrt2, 0]]

/-- Spin-½ triplet `|1, 1⟩ = ↑↑` (Griffiths Eq. 4.175). -/
def triplet1Spin : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![0, 0]]

/-- Spin-½ triplet `|1, 0⟩ = (↑↓ + ↓↑)/√2` (Griffiths Eq. 4.175). -/
def triplet0Spin : Fin 2 → Fin 2 → ℂ := ![![0, invSqrt2], ![invSqrt2, 0]]

/-- Spin-½ triplet `|1, −1⟩ = ↓↓` (Griffiths Eq. 4.175). -/
def tripletM1Spin : Fin 2 → Fin 2 → ℂ := ![![0, 0], ![0, 1]]

/-- A two-particle spin state is symmetric under exchange of the two spins. -/
def IsSymSpin {n : ℕ} (χ : Fin n → Fin n → ℂ) : Prop := ∀ s t, χ t s = χ s t

/-- A two-particle spin state is antisymmetric under exchange of the two spins. -/
def IsAntiSpin {n : ℕ} (χ : Fin n → Fin n → ℂ) : Prop := ∀ s t, χ t s = -χ s t

/-- Griffiths §5.1.3: the singlet combination is antisymmetric under exchange
(text following Eq. 5.29, from Eq. 4.176). -/
theorem singlet_isAntiSpin : IsAntiSpin singletSpin := by
  intro s t
  fin_cases s <;> fin_cases t <;> simp [singletSpin]

/-- Griffiths §5.1.3: the three triplet states are symmetric under exchange of the spins
(text following Eq. 5.29, from Eq. 4.175). -/
theorem triplet_isSymSpin :
    IsSymSpin triplet1Spin ∧ IsSymSpin triplet0Spin ∧ IsSymSpin tripletM1Spin := by
  refine ⟨?_, ?_, ?_⟩ <;> intro s t <;> fin_cases s <;> fin_cases t <;>
    simp [triplet1Spin, triplet0Spin, tripletM1Spin]

/-- Griffiths Eq. (5.29) from parities: if the spatial part has exchange parity `ε` and the
spin part has exchange parity `ε'` with `ε ε' = −1`, the product satisfies Eq. 5.29. In
particular a symmetric spatial function with the singlet, or an antisymmetric spatial function
with a triplet, gives an antisymmetric two-particle state. -/
theorem eq529_of_parities {X : Type*} (ψ : X → X → ℂ) (χ : Matrix (Fin 2) (Fin 2) ℂ)
    (ε ε' : ℂ) (hψ : ∀ r₁ r₂, ψ r₂ r₁ = ε * ψ r₁ r₂) (hχ : ∀ s t, χ t s = ε' * χ s t)
    (hεε : ε * ε' = -1) : SatisfiesEq529 (twoParticleState ψ χ) := by
  intro r₁ r₂ s₁ s₂
  simp only [twoParticleState]
  rw [hψ r₁ r₂, hχ s₁ s₂]
  linear_combination (ψ r₁ r₂ * χ s₁ s₂) * hεε

/-- Griffiths §5.1.3 (singlet with symmetric spatial part): Eq. 5.29 holds. -/
theorem eq529_singlet {X : Type*} (ψ : X → X → ℂ) (hψ : ∀ r₁ r₂, ψ r₂ r₁ = ψ r₁ r₂) :
    SatisfiesEq529 (twoParticleState ψ singletSpin) :=
  eq529_of_parities ψ singletSpin 1 (-1) (fun r₁ r₂ => by rw [hψ r₁ r₂, one_mul]) (fun s t => by
    rw [singlet_isAntiSpin s t]; ring) (by norm_num)

/-- Griffiths §5.1.3 (triplet with antisymmetric spatial part): Eq. 5.29 holds for each
triplet state. -/
theorem eq529_triplet {X : Type*} (ψ : X → X → ℂ) (hψ : ∀ r₁ r₂, ψ r₂ r₁ = -ψ r₁ r₂)
    (χ : Fin 2 → Fin 2 → ℂ) (hχ : IsSymSpin χ) :
    SatisfiesEq529 (twoParticleState ψ χ) :=
  eq529_of_parities ψ χ (-1) 1 (fun r₁ r₂ => by rw [hψ r₁ r₂, neg_one_mul]) (fun s t => by
    rw [hχ s t]; ring) (by norm_num)

/-- Griffiths §5.1.3 (remark after Eq. 5.29): if the spin state is the triplet `|1,1⟩ = ↑↑`,
Eq. 5.29 forces the spatial part to vanish at coincident points, `ψ(r, r) = 0`. (For the singlet
no such constraint arises; `ψ(r, r)` may be nonzero.) -/
theorem eq529_triplet1_coincident {X : Type*} (ψ : X → X → ℂ)
    (h : SatisfiesEq529 (twoParticleState ψ triplet1Spin)) (r : X) : ψ r r = 0 := by
  have h00 : ψ r r * triplet1Spin 0 0 = -(ψ r r * triplet1Spin 0 0) := h r r 0 0
  have e : triplet1Spin 0 0 = 1 := by simp [triplet1Spin]
  rw [e] at h00
  have h2 : (2 : ℂ) * ψ r r = 0 := by linear_combination h00
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Griffiths §5.1.3 (Pauli remark after Eq. 5.29), general form: for any symmetric spin state
`χ` with a nonzero component (in particular each triplet state), Eq. 5.29 forces the spatial part
to vanish at coincident points, `ψ(r, r) = 0`. -/
theorem eq529_sym_coincident {X : Type*} (ψ : X → X → ℂ) (χ : Fin 2 → Fin 2 → ℂ)
    (hχ : Griffiths.Ch5.IsSymSpin χ) (hne : ∃ s t, χ s t ≠ 0)
    (h : SatisfiesEq529 (twoParticleState ψ χ)) (r : X) : ψ r r = 0 := by
  obtain ⟨s, t, hst⟩ := hne
  have h' : ψ r r * χ s t = -(ψ r r * χ t s) := h r r s t
  rw [hχ s t] at h'
  have h2 : (2 : ℂ) * (ψ r r * χ s t) = 0 := by linear_combination h'
  have h3 : ψ r r * χ s t = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact (mul_eq_zero.mp h3).resolve_right hst

/-- Griffiths §5.1.3 (Pauli remark after Eq. 5.29): for the singlet, `ψ(r, r)` need not vanish.
The constant spatial state `ψ ≡ 1` (symmetric) with the singlet spin state satisfies Eq. 5.29. -/
theorem pauli_singlet_allows_coincidence :
    ∃ ψ : ℝ → ℝ → ℂ, (∀ r, ψ r r ≠ 0) ∧ SatisfiesEq529 (twoParticleState ψ singletSpin) :=
  ⟨fun _ _ => 1, fun _ => one_ne_zero, eq529_singlet _ (fun _ _ => rfl)⟩

/-! ### §5.1.4 The generalized symmetrization principle -/

section Exchange

variable (E : Type*)

/-- The exchange operator `P̂` acting on two-particle wave functions:
`P̂ |(1,2)⟩ = |(2,1)⟩`, i.e. `(P̂ Ψ)(a, b) = Ψ(b, a)` (Griffiths Eq. 5.30). -/
def exchangeOp : (E → E → ℂ) →ₗ[ℂ] (E → E → ℂ) where
  toFun F := fun a b => F b a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {E}

/-- `P̂² = 1` (Griffiths §5.1.4, "prove it for yourself" after Eq. 5.30). -/
theorem exchangeOp_sq (F : E → E → ℂ) : exchangeOp E (exchangeOp E F) = F := rfl

/-- The eigenvalues of `P̂` are `±1` (Griffiths §5.1.4 after Eq. 5.30). -/
theorem exchangeOp_eigenvalue {F : E → E → ℂ} (hF : F ≠ 0) {q : ℂ}
    (h : exchangeOp E F = q • F) : q = 1 ∨ q = -1 := by
  have h2 : F = (q * q) • F := by
    calc F = exchangeOp E (exchangeOp E F) := (exchangeOp_sq F).symm
      _ = exchangeOp E (q • F) := by rw [h]
      _ = q • exchangeOp E F := map_smul _ _ _
      _ = (q * q) • F := by rw [h, smul_smul]
  have h3 : (q * q - 1) • F = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact mul_self_eq_one_iff.mp (sub_eq_zero.mp h4)
  · exact absurd h4 hF

/-- Two-particle position–space Hamiltonian, one Cartesian coordinate `k`: the second partial
derivative with respect to particle 1's coordinate `r₁ k` (Griffiths §5.1.4, Eq. 5.31
context). -/
def pd1 (k : Fin 3) (Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) (r₁ r₂ : Fin 3 → ℝ) : ℂ :=
  deriv (fun a => Ψ (Function.update r₁ k a) r₂) (r₁ k)

/-- Partial derivative with respect to particle 2's coordinate `r₂ k`. -/
def pd2 (k : Fin 3) (Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) (r₁ r₂ : Fin 3 → ℝ) : ℂ :=
  deriv (fun b => Ψ r₁ (Function.update r₂ k b)) (r₂ k)

/-- The two-particle Hamiltonian of two identical-mass particles (equal masses `m`, potential
`V(r₁, r₂)`): `Ĥ = −(ħ²/2m)(∇₁² + ∇₂²) + V(r₁, r₂)`, with `∇²` the sum of second partial
derivatives over the three Cartesian coordinates (Griffiths §5.1.4, used in Eq. 5.31). -/
def twoBodyHam (ħ m : ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ :=
  fun r₁ r₂ => -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) *
      (∑ k, (pd1 k (pd1 k Ψ) r₁ r₂ + pd2 k (pd2 k Ψ) r₁ r₂)) + (V r₁ r₂ : ℂ) * Ψ r₁ r₂

/-- Exchange and the derivative in particle 1 (`∂₁ P̂ = P̂ ∂₂`). -/
theorem pd1_exchange (k : Fin 3) (Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) :
    pd1 k (exchangeOp (Fin 3 → ℝ) Ψ) = exchangeOp (Fin 3 → ℝ) (pd2 k Ψ) := rfl

/-- Exchange and the derivative in particle 2 (`∂₂ P̂ = P̂ ∂₁`). -/
theorem pd2_exchange (k : Fin 3) (Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) :
    pd2 k (exchangeOp (Fin 3 → ℝ) Ψ) = exchangeOp (Fin 3 → ℝ) (pd1 k Ψ) := rfl

/-- Griffiths Eq. (5.31): if the masses are equal and `V(r₁,r₂) = V(r₂,r₁)`, the exchange
operator commutes with the two-particle Hamiltonian, `[P̂, Ĥ] = 0`. Here stated as
`P̂ (Ĥ Ψ) = Ĥ (P̂ Ψ)` for every two-particle wave function `Ψ` (no differentiability
assumption is needed: both sides are computed by the same derivative formulas). -/
theorem exchange_commutes_hamiltonian (ħ m : ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hV : ∀ r₁ r₂, V r₁ r₂ = V r₂ r₁) (Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) :
    exchangeOp (Fin 3 → ℝ) (twoBodyHam ħ m V Ψ) =
      twoBodyHam ħ m V (exchangeOp (Fin 3 → ℝ) Ψ) := by
  funext r₁ r₂
  have hA : ∀ k, pd1 k (pd1 k (exchangeOp (Fin 3 → ℝ) Ψ)) r₁ r₂ = pd2 k (pd2 k Ψ) r₂ r₁ :=
    fun k => by rw [pd1_exchange]; rfl
  have hB : ∀ k, pd2 k (pd2 k (exchangeOp (Fin 3 → ℝ) Ψ)) r₁ r₂ = pd1 k (pd1 k Ψ) r₂ r₁ :=
    fun k => by rw [pd2_exchange]; rfl
  have hS : ∑ k, (pd1 k (pd1 k (exchangeOp (Fin 3 → ℝ) Ψ)) r₁ r₂
      + pd2 k (pd2 k (exchangeOp (Fin 3 → ℝ) Ψ)) r₁ r₂)
      = ∑ k, (pd1 k (pd1 k Ψ) r₂ r₁ + pd2 k (pd2 k Ψ) r₂ r₁) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hA k, hB k]
    ring
  show twoBodyHam ħ m V Ψ r₂ r₁ = twoBodyHam ħ m V (exchangeOp (Fin 3 → ℝ) Ψ) r₁ r₂
  unfold twoBodyHam
  rw [hS, hV r₁ r₂]
  rfl

/-- Griffiths Eq. (5.32): for a Hermitian Hamiltonian `Ĥ` commuting with `Q̂` (Eq. 5.31),
the expectation value `⟨Q̂⟩` of a solution of the Schrödinger equation is time independent,
`d⟨Q̂⟩/dt = 0`. Stated in an abstract Hilbert space with bounded operators (Core Postulates,
Ehrenfest's theorem with vanishing commutator). The concrete two-particle instance with an
unbounded Hamiltonian is not formalised. -/
theorem expect_stationary_of_commute {Hs : Type*} [NormedAddCommGroup Hs]
    [InnerProductSpace ℂ Hs] {ħ : ℝ} {Ham Q : Hs →L[ℂ] Hs}
    (hH : Quantum.IsHermitian (Ham : Hs →ₗ[ℂ] Hs)) (hcomm : ⁅Ham, Q⁆ = 0)
    {ψ : ℝ → Hs} (hψ : Quantum.SolvesSchrodinger ħ Ham ψ) (t : ℝ) :
    HasDerivAt (fun s => Quantum.expect (Q : Hs →ₗ[ℂ] Hs) (ψ s)) 0 t := by
  have h := Quantum.ehrenfest hH hψ Q t
  rw [hcomm] at h
  simpa [Quantum.expect] using h

/-- Griffiths §5.1.4 (after Eq. 5.32), abstract form: if the exchange operator commutes with the
Hamiltonian (Eq. 5.31, bounded form `P Ham = Ham P`), it commutes with the time-evolution
operator `exp(−iĤt/ħ)`, so an initial eigenstate of `P̂` with eigenvalue `ε` remains an
eigenstate with the same eigenvalue at all times. This is the statement that symmetric
(`ε = 1`) and antisymmetric (`ε = −1`) states stay so. Stated for bounded operators on a
complex Banach space; the unbounded two-particle Hamiltonian is not treated concretely. -/
theorem exchange_eigenstate_preserved {Hs : Type*} [NormedAddCommGroup Hs]
    [InnerProductSpace ℂ Hs] [CompleteSpace Hs] (Ham P : Hs →L[ℂ] Hs)
    (hcomm : Commute P Ham) (ħ t : ℝ) (ε : ℂ) (ψ0 : Hs) (hψ0 : P ψ0 = ε • ψ0) :
    P (NormedSpace.exp ((-(Complex.I * (t : ℂ) / (ħ : ℂ))) • Ham) ψ0) =
      ε • NormedSpace.exp ((-(Complex.I * (t : ℂ) / (ħ : ℂ))) • Ham) ψ0 := by
  have hU := ((hcomm.smul_right (-(Complex.I * (t : ℂ) / (ħ : ℂ)))).exp_right)
  have h2 := congrArg (fun A : Hs →L[ℂ] Hs => A ψ0) hU.eq
  simp only [ContinuousLinearMap.mul_apply] at h2
  rw [hψ0, map_smul] at h2
  exact h2

/-- Griffiths Eq. (5.32), concrete two-particle form (statement only; proof needs the unbounded
two-body Hamiltonian `twoBodyHam` on `L²` and its self-adjointness, which Mathlib does not
provide here). For a family `Ψ t r₁ r₂` solving the two-particle Schrödinger equation
`iħ ∂_t Ψ = twoBodyHam ħ m V Ψ` with equal masses and symmetric `V` (Eq. 5.31), with the
exchange expectation integrable at each time, `⟨P̂⟩(t) = ∫∫ conj(Ψ t r₁ r₂) Ψ t r₂ r₁ d³r₁ d³r₂`
is independent of `t`, i.e. `d⟨P̂⟩/dt = 0`. -/
def exchange_expectation_conserved_statement (ħ m : ℝ)
    (V : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (Ψ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) : Prop :=
  (∀ r₁ r₂, V r₁ r₂ = V r₂ r₁) →
  (∀ t r₁ r₂, Complex.I * (ħ : ℂ) * deriv (fun s => Ψ s r₁ r₂) t =
      twoBodyHam ħ m V (Ψ t) r₁ r₂) →
  (∀ t, MeasureTheory.Integrable
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (starRingEnd ℂ) (Ψ t p.1 p.2) * Ψ t p.2 p.1)) →
  ∀ t₁ t₂, ∫ r₁, ∫ r₂, (starRingEnd ℂ) (Ψ t₁ r₁ r₂) * Ψ t₁ r₂ r₁ =
    ∫ r₁, ∫ r₂, (starRingEnd ℂ) (Ψ t₂ r₁ r₂) * Ψ t₂ r₂ r₁

/-- Griffiths Eq. (5.33), the symmetrization axiom for two identical particles with sign `ε`
(`ε = +1` for bosons, `ε = −1` for fermions): `Ψ(1,2) = ε Ψ(2,1)`. -/
def SymmetrizedWith (ε : ℂ) (Ψ : E → E → ℂ) : Prop := ∀ a b, Ψ a b = ε * Ψ b a

/-- Eq. (5.33) says exactly that `Ψ` is an eigenvector of `P̂` with eigenvalue `ε`. -/
theorem symmetrizedWith_iff_eigen (ε : ℂ) (Ψ : E → E → ℂ) :
    SymmetrizedWith ε Ψ ↔ exchangeOp E Ψ = ε • Ψ := by
  constructor
  · intro h
    funext a b
    simp only [exchangeOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    exact h b a
  · intro h a b
    have := congrFun (congrFun h b) a
    simp only [exchangeOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul] at this
    exact this

/-- Griffiths Eq. (5.34): for `n` identical particles the state is symmetric (sign `ε = +1`)
or antisymmetric (`ε = −1`) under interchange of any two (`i ≠ j`) of its arguments. -/
def SymmetrizedN {n : ℕ} (ε : ℂ) (Ψ : (Fin n → E) → ℂ) : Prop :=
  ∀ x : Fin n → E, ∀ i j : Fin n, i ≠ j → Ψ (x ∘ Equiv.swap i j) = ε * Ψ x

/-- For `n = 2`, Eq. (5.34) reduces to the symmetrization axiom (Eq. 5.33) — the special case
noted in the text after Eq. 5.34. -/
theorem symmetrizedN_two_iff (ε : ℂ) (Ψ : E → E → ℂ) :
    SymmetrizedN ε (fun x : Fin 2 → E => Ψ (x 0) (x 1)) ↔ SymmetrizedWith ε Ψ := by
  constructor
  · intro h a b
    have := h ![b, a] 0 1 (by decide)
    simpa using this
  · intro h x i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have e : x ∘ Equiv.swap 0 1 = ![x 1, x 0] := by
        ext k; fin_cases k <;> simp
      show Ψ ((x ∘ Equiv.swap 0 1) 0) ((x ∘ Equiv.swap 0 1) 1) = _
      rw [e]
      exact h (x 1) (x 0)
    · have e : x ∘ Equiv.swap 1 0 = ![x 1, x 0] := by
        ext k; fin_cases k <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
      show Ψ ((x ∘ Equiv.swap 1 0) 0) ((x ∘ Equiv.swap 1 0) 1) = _
      rw [e]
      exact h (x 1) (x 0)
    · exact absurd rfl hij

end Exchange

/-! ### Independent particles: kinetic eigen-equations for products (Griffiths §5.1.4, Problem 5.10) -/

/-- Partial derivative `∂ᵢ F` of an `n`-particle function with respect to the `i`-th
coordinate, the other coordinates held fixed. -/
def pdiC {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  deriv (fun y : ℝ => F (Function.update x i y)) (x i)

/-- Kinetic energy of `n` independent particles, `-(ħ²/2m) ∑ᵢ ∂ᵢ² F` (no potential; the
kinetic part of the Hamiltonian of Griffiths §5.1.4). -/
def kinN {n : ℕ} (ħ m : ℝ) (F : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  -((ħ : ℂ) ^ 2 / (2 * m)) * ∑ i, pdiC i (pdiC i F) x

theorem indep_update_prod {n : ℕ} (h : Fin n → ℝ → ℂ) (i : Fin n) (x : Fin n → ℝ) (y : ℝ) :
    ∏ k, h k (Function.update x i y k) = h i y * ∏ k ∈ univ.erase i, h k (x k) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem indep_pdi_mul_indep {n : ℕ} (i : Fin n) (a : ℝ → ℂ) (P : (Fin n → ℝ) → ℂ)
    (hP : ∀ x y, P (Function.update x i y) = P x) (x : Fin n → ℝ) :
    pdiC i (fun z => a (z i) * P z) x = deriv a (x i) * P x := by
  unfold pdiC
  simp only [Function.update_self, hP]
  exact deriv_mul_const_field (P x)

theorem indep_pdi_const_mul {n : ℕ} (i : Fin n) (c : ℂ) (G : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    pdiC i (fun z => c * G z) x = c * pdiC i G x := by
  unfold pdiC
  exact deriv_const_mul_field c

theorem indep_diff_update_prod {n : ℕ} (h : Fin n → ℝ → ℂ) (hd : ∀ k, Differentiable ℝ (h k))
    (i : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y => ∏ k, h k (Function.update x i y k)) (x i) := by
  have : (fun y => ∏ k, h k (Function.update x i y k)) =
      fun y => h i y * ∏ k ∈ univ.erase i, h k (x k) := by
    funext y; exact indep_update_prod h i x y
  rw [this]
  exact ((hd i) (x i)).mul_const _

theorem indep_pdi_sum {n : ℕ} (i : Fin n) {ι : Type*} (S : Finset ι) (A : ι → (Fin n → ℝ) → ℂ)
    (x : Fin n → ℝ) (hA : ∀ σ ∈ S, DifferentiableAt ℝ (fun y => A σ (Function.update x i y)) (x i)) :
    pdiC i (fun z => ∑ σ ∈ S, A σ z) x = ∑ σ ∈ S, pdiC i (A σ) x := by
  unfold pdiC
  have : (fun y => ∑ σ ∈ S, A σ (Function.update x i y)) =
      ∑ σ ∈ S, (fun y => A σ (Function.update x i y)) := by
    funext y; simp [Finset.sum_apply]
  rw [this, deriv_sum hA]

/-- Pointwise: derivative formula for a finite sum of products. -/
theorem indep_pdi_prod_sum {n : ℕ} {ι : Type*} (h : Fin n → ℝ → ℂ) (hd : ∀ k, Differentiable ℝ (h k))
    (i : Fin n) (S : Finset ι) (σ : ι → Equiv.Perm (Fin n)) (c : ι → ℂ) (x : Fin n → ℝ) :
    pdiC i (fun z => ∑ s ∈ S, c s * ∏ k, h (σ s k) (z k)) x =
      ∑ s ∈ S, c s * (deriv (h (σ s i)) (x i) * ∏ k ∈ univ.erase i, h (σ s k) (x k)) := by
  rw [indep_pdi_sum i S (fun s z => c s * ∏ k, h (σ s k) (z k)) x]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [indep_pdi_const_mul]
    congr 1
    unfold pdiC
    have : (fun y => ∏ k, h (σ s k) (Function.update x i y k)) =
        fun y => h (σ s i) y * ∏ k ∈ univ.erase i, h (σ s k) (x k) := by
      funext y
      rw [indep_update_prod]
    rw [this]
    exact deriv_mul_const_field _
  · intro s _
    have := indep_diff_update_prod (fun k => h (σ s k)) (fun k => hd (σ s k)) i x
    exact this.const_mul (c s)


/-- Second partial derivative of a finite sum of products. -/
theorem indep_pdi_pdi_sum {n : ℕ} {ι : Type*} (h : Fin n → ℝ → ℂ) (hd : ∀ k, Differentiable ℝ (h k))
    (hdd : ∀ k, Differentiable ℝ (deriv (h k)))
    (i : Fin n) (S : Finset ι) (σ : ι → Equiv.Perm (Fin n)) (c : ι → ℂ) (x : Fin n → ℝ) :
    pdiC i (pdiC i (fun z => ∑ s ∈ S, c s * ∏ k, h (σ s k) (z k))) x =
      ∑ s ∈ S, c s * (deriv (deriv (h (σ s i))) (x i) * ∏ k ∈ univ.erase i, h (σ s k) (x k)) := by
  have hfun : pdiC i (fun z => ∑ s ∈ S, c s * ∏ k, h (σ s k) (z k)) =
      fun z => ∑ s ∈ S, c s * (deriv (h (σ s i)) (z i) * ∏ k ∈ univ.erase i, h (σ s k) (z k)) := by
    funext z
    exact indep_pdi_prod_sum h hd i S σ c z
  rw [hfun]
  rw [indep_pdi_sum i S (fun s z => c s * (deriv (h (σ s i)) (z i) * ∏ k ∈ univ.erase i, h (σ s k) (z k))) x]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [indep_pdi_const_mul]
    congr 1
    have hP : ∀ z y, (∏ k ∈ univ.erase i, h (σ s k) (Function.update z i y k)) =
        ∏ k ∈ univ.erase i, h (σ s k) (z k) := by
      intro z y
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    exact indep_pdi_mul_indep i (deriv (h (σ s i))) (fun z => ∏ k ∈ univ.erase i, h (σ s k) (z k))
      (fun z y => hP z y) x
  · intro s _
    have hP : ∀ y, (∏ k ∈ univ.erase i, h (σ s k) (Function.update x i y k)) =
        ∏ k ∈ univ.erase i, h (σ s k) (x k) := by
      intro y
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have : (fun y => c s * (deriv (h (σ s i)) (Function.update x i y i) *
        ∏ k ∈ univ.erase i, h (σ s k) (Function.update x i y k))) =
        fun y => c s * (deriv (h (σ s i)) y * ∏ k ∈ univ.erase i, h (σ s k) (x k)) := by
      funext y
      rw [Function.update_self, hP y]
    rw [this]
    exact ((hdd (σ s i)) (x i)).mul_const _ |>.const_mul (c s)

/-- Kinetic eigen-equation for a finite sum of products of single-particle eigenfunctions:
if `h j` solves the one-particle equation with energy `e j` (no potential), then
`-(ħ²/2m) ∑ᵢ ∂ᵢ² F = (∑ⱼ e j) F` for `F = ∑_{s∈S} c s ∏ₖ h (σ s k) (xₖ)`. -/
theorem indep_kin_eigen {n : ℕ} {ι : Type*} (ħ m : ℝ) (h : Fin n → ℝ → ℂ) (e : Fin n → ℝ)
    (hT : ∀ j, Quantum.TISE ħ m (fun _ => 0) (h j) (e j))
    (hd : ∀ k, Differentiable ℝ (h k)) (hdd : ∀ k, Differentiable ℝ (deriv (h k)))
    (S : Finset ι) (σ : ι → Equiv.Perm (Fin n)) (c : ι → ℂ) (x : Fin n → ℝ) :
    kinN ħ m (fun z => ∑ s ∈ S, c s * ∏ k, h (σ s k) (z k)) x =
      ((∑ j, e j : ℝ) : ℂ) * ∑ s ∈ S, c s * ∏ k, h (σ s k) (x k) := by
  unfold kinN
  simp only [indep_pdi_pdi_sum h hd hdd _ S σ c x]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have key : ∀ i : Fin n,
      -((ħ : ℂ) ^ 2 / (2 * m)) * (c s * (deriv (deriv (h (σ s i))) (x i) *
        ∏ k ∈ univ.erase i, h (σ s k) (x k))) =
      c s * (((e (σ s i) : ℝ) : ℂ) * ∏ k, h (σ s k) (x k)) := by
    intro i
    have ht := hT (σ s i) (x i)
    unfold Quantum.hamiltonian at ht
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero] at ht
    have hprod : h (σ s i) (x i) * ∏ k ∈ univ.erase i, h (σ s k) (x k) = ∏ k, h (σ s k) (x k) :=
      Finset.mul_prod_erase univ (fun k => h (σ s k) (x k)) (mem_univ i)
    rw [← hprod]
    linear_combination (c s * ∏ k ∈ univ.erase i, h (σ s k) (x k)) * ht
  rw [Finset.sum_congr rfl (fun i _ => key i)]
  have hsplit : ∑ i : Fin n, c s * (((e (σ s i) : ℝ) : ℂ) * ∏ k, h (σ s k) (x k)) =
      (c s * ∏ k, h (σ s k) (x k)) * ∑ i : Fin n, ((e (σ s i) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hE : ∑ i : Fin n, ((e (σ s i) : ℝ) : ℂ) = ((∑ j, e j : ℝ) : ℂ) := by
    rw [Equiv.sum_comp (σ s) (fun j => ((e j : ℝ) : ℂ))]
    norm_cast
  rw [hsplit, hE]
  ring


/-- Two-particle sum of the two orbital assignments, with coefficients `c₁` (identity) and `c₂`
(exchange). -/
theorem indep_two_particle_eigen (ħ m : ℝ) (g₁ g₂ : ℝ → ℂ) (e₁ e₂ : ℝ)
    (h₁ : Quantum.TISE ħ m (fun _ => 0) g₁ e₁) (h₂ : Quantum.TISE ħ m (fun _ => 0) g₂ e₂)
    (d₁ : Differentiable ℝ g₁) (d₂ : Differentiable ℝ g₂)
    (dd₁ : Differentiable ℝ (deriv g₁)) (dd₂ : Differentiable ℝ (deriv g₂))
    (c₁ c₂ : ℂ) (x : Fin 2 → ℝ) :
    kinN ħ m (fun z => c₁ * (g₁ (z 0) * g₂ (z 1)) + c₂ * (g₂ (z 0) * g₁ (z 1))) x =
      ((e₁ + e₂ : ℝ) : ℂ) * (c₁ * (g₁ (x 0) * g₂ (x 1)) + c₂ * (g₂ (x 0) * g₁ (x 1))) := by
  let h : Fin 2 → ℝ → ℂ := ![g₁, g₂]
  let e : Fin 2 → ℝ := ![e₁, e₂]
  have hT : ∀ j, Quantum.TISE ħ m (fun _ => 0) (h j) (e j) := by
    intro j
    fin_cases j
    · exact h₁
    · exact h₂
  have hd : ∀ j, Differentiable ℝ (h j) := by
    intro j
    fin_cases j
    · exact d₁
    · exact d₂
  have hdd : ∀ j, Differentiable ℝ (deriv (h j)) := by
    intro j
    fin_cases j
    · exact dd₁
    · exact dd₂
  have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
  have hrep : ∀ z : Fin 2 → ℝ, c₁ * (g₁ (z 0) * g₂ (z 1)) + c₂ * (g₂ (z 0) * g₁ (z 1)) =
      ∑ s ∈ ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))),
        (fun s : Equiv.Perm (Fin 2) => if s = 1 then c₁ else c₂) s * ∏ k, h (s k) (z k) := by
    intro z
    rw [Finset.sum_pair hne.symm]
    simp [h, Fin.prod_univ_two]
  have hF : (fun z : Fin 2 → ℝ => c₁ * (g₁ (z 0) * g₂ (z 1)) + c₂ * (g₂ (z 0) * g₁ (z 1)))
      = fun z => ∑ s ∈ ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))),
        (fun s : Equiv.Perm (Fin 2) => if s = 1 then c₁ else c₂) s * ∏ k, h (s k) (z k) := by
    funext z
    exact hrep z
  have hx := hrep x
  have hsum : ∑ j, e j = e₁ + e₂ := by simp [e, Fin.sum_univ_two]
  have := indep_kin_eigen ħ m h e hT hd hdd
    ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2)))
    (fun s => s) (fun s : Equiv.Perm (Fin 2) => if s = 1 then c₁ else c₂) x
  rw [hF, hx]
  rw [hsum] at this
  exact this




/-! ### Problem 5.8: three-particle states (distinguishable, bosons, fermions) -/

namespace Problem5_8

open MeasureTheory

variable {X : Type*}

/-- Problem 5.8(a): three distinguishable particles in orbitals `f 0 = ψ_a`, `f 1 = ψ_b`,
`f 2 = ψ_c`: the product `ψ_a(x₁) ψ_b(x₂) ψ_c(x₃)`. -/
def distinguishable (f : Fin 3 → X → ℂ) (x : Fin 3 → X) : ℂ :=
  f 0 (x 0) * f 1 (x 1) * f 2 (x 2)

/-- The product term `∏ᵢ f_{σ(i)}(xᵢ)` for a labelling permutation `σ` of the orbitals. -/
def prodTerm (f : Fin 3 → X → ℂ) (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → X) : ℂ :=
  ∏ i, f (σ i) (x i)

/-- Problem 5.8(a) is the identity-labelled product term: `distinguishable f = prodTerm f 1`. -/
theorem distinguishable_eq_prodTerm (f : Fin 3 → X → ℂ) (x : Fin 3 → X) :
    distinguishable f x = prodTerm f 1 x := by
  simp [distinguishable, prodTerm, Fin.prod_univ_three]

/-- Problem 5.8(b): three identical bosons in three distinct orthonormal states, the
completely symmetric combination `(1/√6) Σ_σ ∏ᵢ f_{σ(i)}(xᵢ)` (analogue of Eq. 5.20). -/
def bosonState (f : Fin 3 → X → ℂ) (x : Fin 3 → X) : ℂ :=
  ((1 / Real.sqrt 6 : ℝ) : ℂ) * ∑ σ : Equiv.Perm (Fin 3), prodTerm f σ x

/-- Problem 5.8(c): three identical fermions, the completely antisymmetric combination
`(1/√6) Σ_σ sgn(σ) ∏ᵢ f_{σ(i)}(xᵢ)` (analogue of Eq. 5.21). -/
def fermionState (f : Fin 3 → X → ℂ) (x : Fin 3 → X) : ℂ :=
  ((1 / Real.sqrt 6 : ℝ) : ℂ) *
    ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) * prodTerm f σ x

/-- Problem 5.8 comment: the fermionic state is the Slater determinant
`(1/√6) det[f_b(x_a)]` (rows: particles, columns: orbitals). -/
theorem fermionState_eq_det (f : Fin 3 → X → ℂ) (x : Fin 3 → X) :
    fermionState f x = ((1 / Real.sqrt 6 : ℝ) : ℂ) *
      Matrix.det (Matrix.of fun i j => f i (x j)) := by
  unfold fermionState
  congr 1
  rw [Matrix.det_apply]
  simp [prodTerm, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]

/-- `∏ᵢ f_{σ i}((x ∘ τ) i)` reindexed: permuting the particle labels is the same as
composing the labelling permutation with `τ⁻¹`. -/
theorem prodTerm_comp (f : Fin 3 → X → ℂ) (σ τ : Equiv.Perm (Fin 3)) (x : Fin 3 → X) :
    prodTerm f σ (x ∘ τ) = prodTerm f (σ * τ⁻¹) x := by
  have h := Equiv.prod_comp τ (fun j => f ((σ * τ⁻¹) j) (x j))
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h
  simpa [prodTerm, Function.comp_def, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using h

/-- Bosonic state is invariant under permutations of the particle labels. -/
theorem bosonState_comp (f : Fin 3 → X → ℂ) (x : Fin 3 → X) (τ : Equiv.Perm (Fin 3)) :
    bosonState f (x ∘ τ) = bosonState f x := by
  unfold bosonState
  congr 1
  simp only [prodTerm_comp]
  exact Equiv.sum_comp (Equiv.mulRight τ⁻¹) (fun σ => prodTerm f σ x)

/-- Fermionic state changes by the sign of the particle permutation. -/
theorem fermionState_comp (f : Fin 3 → X → ℂ) (x : Fin 3 → X) (τ : Equiv.Perm (Fin 3)) :
    fermionState f (x ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * fermionState f x := by
  unfold fermionState
  have hA : ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) * prodTerm f σ (x ∘ τ)
      = ∑ ρ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign (ρ * τ) : ℤ) : ℂ) * prodTerm f ρ x := by
    rw [← Equiv.sum_comp (Equiv.mulRight τ⁻¹)
      (fun ρ => ((Equiv.Perm.sign (ρ * τ) : ℤ) : ℂ) * prodTerm f ρ x)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [prodTerm_comp]
    simp
  rw [hA]
  have hB : ∀ ρ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign (ρ * τ) : ℤ) : ℂ) * prodTerm f ρ x
      = ((Equiv.Perm.sign τ : ℤ) : ℂ) * (((Equiv.Perm.sign ρ : ℤ) : ℂ) * prodTerm f ρ x) := by
    intro ρ
    rw [Equiv.Perm.sign_mul]
    push_cast
    ring
  simp only [hB, ← Finset.mul_sum]
  ring

/-- Problem 5.8(b): the boson state is completely symmetric, `SymmetrizedN` with sign `+1`
(Eq. 5.34 for `n = 3`). -/
theorem bosonState_symmetrized (f : Fin 3 → X → ℂ) :
    SymmetrizedN (n := 3) (1 : ℂ) (bosonState f) := by
  intro x i j _
  rw [bosonState_comp]
  ring

/-- Problem 5.8(c): the fermion state is completely antisymmetric, `SymmetrizedN` with sign
`−1` (Eq. 5.34 for `n = 3`). -/
theorem fermionState_antisymmetrized (f : Fin 3 → X → ℂ) :
    SymmetrizedN (n := 3) (-1 : ℂ) (fermionState f) := by
  intro x i j hij
  rw [fermionState_comp, Equiv.Perm.sign_swap hij]
  push_cast
  ring

/-- Problem 5.8 hypothesis: three orthonormal orbitals on `ℝ`. Each `f a` is square integrable
(so that all the integrals below are genuine Lebesgue integrals, not vacuous `0`s), and
`∫ conj(f a y) f b y dy = δ_{ab}`. -/
def OrthonormalOrbitals (f : Fin 3 → ℝ → ℂ) : Prop :=
  (∀ a, MemLp (f a) 2 volume) ∧
    ∀ a b, ∫ y : ℝ, (starRingEnd ℂ) (f a y) * f b y = if a = b then 1 else 0

/-- Product of two `L²(ℝ)` functions (conjugated first) is integrable. -/
theorem integrable_conj_mul {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun y => (starRingEnd ℂ) (f y) * g y) volume :=
  hf.star.integrable_mul hg

/-- `∏ᵢ [τ i = σ i]` is the indicator of `τ = σ`. -/
theorem prod_ite_perm_eq (τ σ : Equiv.Perm (Fin 3)) :
    (∏ i, (if τ i = σ i then (1 : ℂ) else 0)) = if τ = σ then 1 else 0 := by
  by_cases h : τ = σ
  · subst h
    simp
  · obtain ⟨i, hi⟩ : ∃ i, τ i ≠ σ i := by
      by_contra hc
      push_neg at hc
      exact h (Equiv.ext hc)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Norm of a permutation sum of product states (Problem 5.8). For orthonormal orbitals the
cross terms vanish, so `∫ |Σ_σ c_σ ∏ᵢ f_{σ i}(xᵢ)|² = Σ_σ |c_σ|²`. The integral is over
`ℝ³` (three one-dimensional coordinates) with Lebesgue measure. -/
theorem integral_perm_sum (f : Fin 3 → ℝ → ℂ) (hf : OrthonormalOrbitals f)
    (c : Equiv.Perm (Fin 3) → ℂ) :
    ∫ x : Fin 3 → ℝ, (starRingEnd ℂ) (∑ σ, c σ * prodTerm f σ x) * (∑ σ, c σ * prodTerm f σ x)
      = ∑ σ, (starRingEnd ℂ) (c σ) * c σ := by
  obtain ⟨hmem, hinner⟩ := hf
  have hexp : ∀ x : Fin 3 → ℝ,
      (starRingEnd ℂ) (∑ σ, c σ * prodTerm f σ x) * (∑ σ, c σ * prodTerm f σ x)
        = ∑ τ, ∑ σ, ((starRingEnd ℂ) (c τ) * c σ) *
            ∏ i, ((starRingEnd ℂ) (f (τ i) (x i)) * f (σ i) (x i)) := by
    intro x
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
    unfold prodTerm
    rw [map_mul, map_prod, Finset.prod_mul_distrib]
    ring
  have hint : ∀ τ σ : Equiv.Perm (Fin 3), Integrable (fun x : Fin 3 → ℝ =>
      ((starRingEnd ℂ) (c τ) * c σ) * ∏ i, ((starRingEnd ℂ) (f (τ i) (x i)) * f (σ i) (x i))) := by
    intro τ σ
    apply Integrable.const_mul
    exact Integrable.fintype_prod (f := fun i y => (starRingEnd ℂ) (f (τ i) y) * f (σ i) y)
      (fun i => integrable_conj_mul (hmem _) (hmem _))
  have hcell : ∀ τ σ : Equiv.Perm (Fin 3), ∫ x : Fin 3 → ℝ,
      ((starRingEnd ℂ) (c τ) * c σ) * ∏ i, ((starRingEnd ℂ) (f (τ i) (x i)) * f (σ i) (x i))
        = (starRingEnd ℂ) (c τ) * c σ * (if τ = σ then 1 else 0) := by
    intro τ σ
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
      (fun i y => (starRingEnd ℂ) (f (τ i) y) * f (σ i) y)]
    simp only [hinner, prod_ite_perm_eq]
  have hsum : ∀ τ : Equiv.Perm (Fin 3), ∫ x : Fin 3 → ℝ, ∑ σ, ((starRingEnd ℂ) (c τ) * c σ) *
      ∏ i, ((starRingEnd ℂ) (f (τ i) (x i)) * f (σ i) (x i))
        = ∑ σ, ∫ x : Fin 3 → ℝ, ((starRingEnd ℂ) (c τ) * c σ) *
            ∏ i, ((starRingEnd ℂ) (f (τ i) (x i)) * f (σ i) (x i)) :=
    fun τ => MeasureTheory.integral_finsetSum _ (fun σ _ => hint τ σ)
  simp only [hexp]
  rw [MeasureTheory.integral_finsetSum _ (fun τ _ => MeasureTheory.integrable_finsetSum _ (fun σ _ => hint τ σ))]
  simp only [hsum, hcell]
  simp [mul_ite, Finset.sum_ite_eq']

/-- `(1/√6)² = 1/6`, as a complex coefficient identity. -/
theorem inv_sqrt6_sq : ((1 / Real.sqrt 6 : ℝ) : ℂ) * ((1 / Real.sqrt 6 : ℝ) : ℂ) = 1 / 6 := by
  have h6 : (1 / Real.sqrt 6) * (1 / Real.sqrt 6) = (1 / 6 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  rw [← Complex.ofReal_mul, h6]
  push_cast
  ring

/-- Sum of `1/6` over the six permutations of three objects is `1`. -/
theorem sum_perm_sixth : ∑ _σ : Equiv.Perm (Fin 3), (1 / 6 : ℂ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

/-- A complex function with `∫ conj(F) F = 1` has `∫ ‖F‖² = 1` (real). -/
theorem integral_norm_sq_eq_one_of (F : (Fin 3 → ℝ) → ℂ)
    (h : ∫ x : Fin 3 → ℝ, (starRingEnd ℂ) (F x) * F x = 1) :
    ∫ x : Fin 3 → ℝ, ‖F x‖ ^ 2 = 1 := by
  have hx : ∀ x, (((‖F x‖ ^ 2 : ℝ)) : ℂ) = (starRingEnd ℂ) (F x) * F x := fun x => by
    rw [Complex.conj_mul']
    norm_cast
  have h2 : ∫ x : Fin 3 → ℝ, (((‖F x‖ ^ 2 : ℝ)) : ℂ) = 1 := by
    simp only [hx]
    exact h
  have h3 : (((∫ x : Fin 3 → ℝ, ‖F x‖ ^ 2 : ℝ)) : ℂ) = 1 := by
    rw [integral_complex_ofReal] at h2
    exact h2
  exact_mod_cast h3

/-- Problem 5.8(a) normalization: for orthonormal orbitals the distinguishable product
`ψ_a(x₁) ψ_b(x₂) ψ_c(x₃)` has unit norm in `L²(ℝ³)`. -/
theorem distinguishable_normalized (f : Fin 3 → ℝ → ℂ) (hf : OrthonormalOrbitals f) :
    ∫ x : Fin 3 → ℝ, ‖distinguishable f x‖ ^ 2 = 1 := by
  refine integral_norm_sq_eq_one_of (distinguishable f) ?_
  have hD : ∀ x, distinguishable f x = ∑ σ : Equiv.Perm (Fin 3),
      (if σ = 1 then (1 : ℂ) else 0) * prodTerm f σ x := by
    intro x
    simp [distinguishable, prodTerm, Fin.prod_univ_three]
  simp only [hD]
  have h := integral_perm_sum f hf (fun σ => if σ = 1 then (1 : ℂ) else 0)
  try simp only at h
  rw [h]
  simp

/-- Problem 5.8(b) normalization: for orthonormal orbitals the bosonic state
`(1/√6) Σ_σ ∏ᵢ f_{σ i}(xᵢ)` has unit norm in `L²(ℝ³)`. -/
theorem bosonState_normalized (f : Fin 3 → ℝ → ℂ) (hf : OrthonormalOrbitals f) :
    ∫ x : Fin 3 → ℝ, ‖bosonState f x‖ ^ 2 = 1 := by
  refine integral_norm_sq_eq_one_of (bosonState f) ?_
  have hB : ∀ x, bosonState f x = ∑ σ : Equiv.Perm (Fin 3),
      ((1 / Real.sqrt 6 : ℝ) : ℂ) * prodTerm f σ x := by
    intro x
    unfold bosonState
    rw [Finset.mul_sum]
  simp only [hB]
  have h := integral_perm_sum f hf (fun _ => ((1 / Real.sqrt 6 : ℝ) : ℂ))
  try simp only at h
  rw [h]
  simp only [Complex.conj_ofReal]
  simp only [inv_sqrt6_sq]
  exact sum_perm_sixth

/-- The sign of a permutation as the complex coefficient `(1/√6) sgn σ`. -/
theorem sgn_coeff_norm (σ : Equiv.Perm (Fin 3)) :
    (starRingEnd ℂ) (((1 / Real.sqrt 6 : ℝ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
      (((1 / Real.sqrt 6 : ℝ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) = 1 / 6 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;>
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, map_mul, map_neg,
      map_one, Complex.conj_ofReal] <;>
    linear_combination inv_sqrt6_sq

/-- Problem 5.8(c) normalization: for orthonormal orbitals the fermionic state
`(1/√6) Σ_σ sgn(σ) ∏ᵢ f_{σ i}(xᵢ)` (the Slater determinant) has unit norm in `L²(ℝ³)`. -/
theorem fermionState_normalized (f : Fin 3 → ℝ → ℂ) (hf : OrthonormalOrbitals f) :
    ∫ x : Fin 3 → ℝ, ‖fermionState f x‖ ^ 2 = 1 := by
  refine integral_norm_sq_eq_one_of (fermionState f) ?_
  have hF : ∀ x, fermionState f x = ∑ σ : Equiv.Perm (Fin 3),
      (((1 / Real.sqrt 6 : ℝ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) * prodTerm f σ x := by
    intro x
    unfold fermionState
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  simp only [hF]
  have h := integral_perm_sum f hf
    (fun σ => ((1 / Real.sqrt 6 : ℝ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ))
  try simp only at h
  rw [h]
  simp only [sgn_coeff_norm]
  exact sum_perm_sixth

end Problem5_8

/-! ### Problem 5.9: spin states for two particles in the infinite square well -/

namespace Problem5_9

open Real

/-- Infinite square well stationary state on `[0, a]` (Griffiths Eq. 2.28), written as the
real function `√(2/a) sin(nπx/a)` for all `x` (the boundary condition `ψ(0) = ψ(a) = 0`
holds, and the equation below holds on all of `ℝ`). -/
def wellPsi (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / a) * Real.sin ((n : ℝ) * π / a * x)

/-- The same state as a complex wave function. -/
def wellPsiC (a : ℝ) (n : ℕ) : ℝ → ℂ := fun x => ((wellPsi a n x : ℝ) : ℂ)

/-- Energy scale `E₁ = π²ħ²/(2ma²)` (Griffiths Eq. 2.31 for `n = 1`); `Eₙ = n² E₁`. -/
def E1 (ħ m a : ℝ) : ℝ := π ^ 2 * ħ ^ 2 / (2 * m * a ^ 2)

/-- Example 5.1 two-particle state `ψ_{n₁n₂}(x₁, x₂) = ψ_{n₁}(x₁) ψ_{n₂}(x₂)`. -/
def psi2 (a : ℝ) (n₁ n₂ : ℕ) (x₁ x₂ : ℝ) : ℂ :=
  ((wellPsi a n₁ x₁ : ℝ) : ℂ) * ((wellPsi a n₂ x₂ : ℝ) : ℂ)

/-- Boundary conditions of the well states, `ψₙ(0) = ψₙ(a) = 0` (Griffiths Eq. 2.28, `a ≠ 0`). -/
theorem wellPsi_walls {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    wellPsi a n 0 = 0 ∧ wellPsi a n a = 0 := by
  refine ⟨by simp [wellPsi], ?_⟩
  have e : (n : ℝ) * π / a * a = (n : ℝ) * π := div_mul_cancel₀ _ ha
  unfold wellPsi
  rw [e, Real.sin_nat_mul_pi, mul_zero]

/-- Derivative of the infinite-well state `ψₙ` (Griffiths Eq. 2.28). -/
theorem hasDerivAt_wellPsi (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (wellPsi a n)
      (Real.sqrt (2 / a) * ((n : ℝ) * π / a) * Real.cos ((n : ℝ) * π / a * x)) x := by
  have h := (((hasDerivAt_id x).const_mul ((n : ℝ) * π / a)).sin).const_mul
    (Real.sqrt (2 / a))
  convert h using 1 <;> first | rfl | (funext y; simp [wellPsi, id]) | (simp only [id, mul_one]; ring)

/-- Second derivative of the infinite-well state `ψₙ`: `ψₙ'' = −(nπ/a)² ψₙ`. -/
theorem hasDerivAt_wellPsi_deriv (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => Real.sqrt (2 / a) * ((n : ℝ) * π / a) * Real.cos ((n : ℝ) * π / a * y))
      (-(Real.sqrt (2 / a) * ((n : ℝ) * π / a) ^ 2 * Real.sin ((n : ℝ) * π / a * x))) x := by
  have h := ((((hasDerivAt_id x).const_mul ((n : ℝ) * π / a)).cos).const_mul
    (Real.sqrt (2 / a) * ((n : ℝ) * π / a)))
  convert h using 1 <;> first | rfl | (simp only [id, mul_one]; ring) | (simp [id]; ring)

/-- Griffiths Eq. (2.28)/(2.31): the complex infinite-well state solves the time-independent
Schrödinger equation with `V = 0` inside the well and energy `Eₙ = n² E₁`
(`Ĥ ψₙ = Eₙ ψₙ`, with `E₁ = π²ħ²/(2ma²)`). -/
theorem wellPsiC_TISE {ħ m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) (n : ℕ) :
    Quantum.TISE ħ m (fun _ => 0) (wellPsiC a n) ((n : ℝ) ^ 2 * E1 ħ m a) := by
  intro x
  have hd : deriv (wellPsiC a n) = fun y => ((Real.sqrt (2 / a) * ((n : ℝ) * π / a)
      * Real.cos ((n : ℝ) * π / a * y) : ℝ) : ℂ) := by
    funext y
    exact (hasDerivAt_wellPsi a n y).ofReal_comp.deriv
  have hdd : deriv (deriv (wellPsiC a n)) x = ((-(Real.sqrt (2 / a) * ((n : ℝ) * π / a) ^ 2
      * Real.sin ((n : ℝ) * π / a * x)) : ℝ) : ℂ) := by
    rw [hd]
    exact (hasDerivAt_wellPsi_deriv a n x).ofReal_comp.deriv
  unfold Quantum.hamiltonian
  rw [hdd]
  simp only [wellPsiC, wellPsi, E1]
  push_cast
  field_simp
  ring

open Real in
theorem wellPsiC_diff (a : ℝ) (n : ℕ) : Differentiable ℝ (wellPsiC a n) := by
  intro y
  exact (hasDerivAt_wellPsi a n y).ofReal_comp.differentiableAt

open Real in
theorem wellPsiC_deriv_diff (a : ℝ) (n : ℕ) : Differentiable ℝ (deriv (wellPsiC a n)) := by
  have hd : deriv (wellPsiC a n) = fun y => ((Real.sqrt (2 / a) * ((n : ℝ) * π / a)
      * Real.cos ((n : ℝ) * π / a * y) : ℝ) : ℂ) := by
    funext y
    exact (hasDerivAt_wellPsi a n y).ofReal_comp.deriv
  rw [hd]
  have hr : Differentiable ℝ (fun y : ℝ => Real.sqrt (2 / a) * ((n : ℝ) * π / a)
      * Real.cos ((n : ℝ) * π / a * y)) := by fun_prop
  intro y
  exact (hr y).hasDerivAt.ofReal_comp.differentiableAt


/-- Griffiths Eq. (2.30) for the well states, `0 < a`: `∫₀ᵃ ψₙ ψₘ dx = δₙₘ` for `n, m ≥ 1`.
Proof: `ψₙψₘ = (1/a)[cos((n−m)πx/a) − cos((n+m)πx/a)]` and `∫₀ᵃ cos(cπx/a) dx = 0` for `c ∈ ℤ∖{0}`. -/
theorem cos_int_zero_well {a : ℝ} (ha : a ≠ 0) (c : ℤ) (hc : c ≠ 0) :
    ∫ x in (0:ℝ)..a, Real.cos ((c : ℝ) * π / a * x) = 0 := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hk : (c : ℝ) * π / a ≠ 0 := div_ne_zero (mul_ne_zero hc' Real.pi_ne_zero) ha
  have hF : ∀ x ∈ Set.uIcc (0:ℝ) a,
      HasDerivAt (fun y => Real.sin ((c : ℝ) * π / a * y) / ((c : ℝ) * π / a))
        (Real.cos ((c : ℝ) * π / a * x)) x := by
    intro x _
    have h := (((hasDerivAt_id' x).const_mul ((c : ℝ) * π / a)).sin).div_const ((c : ℝ) * π / a)
    refine HasDerivAt.congr_deriv h ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e : (c : ℝ) * π / a * a = (c : ℝ) * π := div_mul_cancel₀ _ ha
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero, e, Real.sin_int_mul_pi]

/-- Product of two well states as a sum of cosines: `ψₙ(x) ψₘ(x) = (1/a)[cos((n−m)πx/a) −
cos((n+m)πx/a)]` (for `a > 0`). -/
theorem wellPsi_prod (a : ℝ) (ha : 0 < a) (n m : ℕ) (x : ℝ) :
    wellPsi a n x * wellPsi a m x =
      (1 / a) * (Real.cos (((((n : ℤ) - (m : ℤ)) : ℤ) : ℝ) * π / a * x)
        - Real.cos (((((n : ℤ) + (m : ℤ)) : ℤ) : ℝ) * π / a * x)) := by
  unfold wellPsi
  have hs : Real.sqrt (2 / a) * Real.sqrt (2 / a) = 2 / a :=
    Real.mul_self_sqrt (by positivity)
  have e1 : Real.cos (((((n : ℤ) - (m : ℤ)) : ℤ) : ℝ) * π / a * x) =
      Real.cos ((n : ℝ) * π / a * x - (m : ℝ) * π / a * x) := by
    congr 1; push_cast; ring
  have e2 : Real.cos (((((n : ℤ) + (m : ℤ)) : ℤ) : ℝ) * π / a * x) =
      Real.cos ((n : ℝ) * π / a * x + (m : ℝ) * π / a * x) := by
    congr 1; push_cast; ring
  rw [e1, e2, Real.cos_sub, Real.cos_add]
  linear_combination (Real.sin ((n : ℝ) * π / a * x) * Real.sin ((m : ℝ) * π / a * x)) * hs

/-- Griffiths Eq. (2.30) for the infinite-well states (Problem 5.9 uses them): for `0 < a` and
`n, m ≥ 1`, `∫₀ᵃ ψₙ(x) ψₘ(x) dx = δₙₘ`. -/
theorem wellPsi_orthonormal {a : ℝ} (ha : 0 < a) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∫ x in (0:ℝ)..a, wellPsi a n x * wellPsi a m x = if n = m then 1 else 0 := by
  simp_rw [wellPsi_prod a ha n m]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have ha' : a ≠ 0 := ha.ne'
  by_cases h : n = m
  · subst h
    have h2 : ((n : ℤ) + (n : ℤ)) ≠ 0 := by omega
    rw [cos_int_zero_well ha' _ h2]
    have h1 : ((((n : ℤ) - (n : ℤ)) : ℤ) : ℝ) = 0 := by simp
    simp only [h1, zero_mul, zero_div, Real.cos_zero, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one, ite_true]
    field_simp
  · have hc1 : ((n : ℤ) - (m : ℤ)) ≠ 0 := by omega
    have hc2 : ((n : ℤ) + (m : ℤ)) ≠ 0 := by omega
    rw [cos_int_zero_well ha' _ hc1, cos_int_zero_well ha' _ hc2]
    simp [h]

/-- Griffiths §5.1 (Example 5.1 context): the two-particle product state is an eigenstate of
`Ĥ₁ + Ĥ₂`, with energy `Eₙ₁ + Eₙ₂` (inside the well, `V = 0`). -/
theorem psi2_energy {ħ m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) (n₁ n₂ : ℕ) (x₁ x₂ : ℝ) :
    Quantum.hamiltonian ħ m (fun _ => 0) (wellPsiC a n₁) x₁ * wellPsiC a n₂ x₂
      + wellPsiC a n₁ x₁ * Quantum.hamiltonian ħ m (fun _ => 0) (wellPsiC a n₂) x₂
    = (((n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2) * E1 ħ m a : ℝ) * psi2 a n₁ n₂ x₁ x₂ := by
  have h1 := wellPsiC_TISE (ħ := ħ) hm ha n₁ x₁
  have h2 := wellPsiC_TISE (ħ := ħ) hm ha n₂ x₂
  rw [h1, h2]
  unfold psi2 wellPsiC
  push_cast
  ring

/-- Griffiths Problem 5.9(a), level structure: the spatial energies `(n₁² + n₂²) E₁` of the
four lowest-energy spatial configurations `{1,1}, {1,2}, {2,2}, {1,3}` are `2E₁, 5E₁, 8E₁,
10E₁`. -/
theorem spatial_energies (ħ m a : ℝ) :
    (((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) * E1 ħ m a = 2 * E1 ħ m a) ∧
    (((1 : ℝ) ^ 2 + (2 : ℝ) ^ 2) * E1 ħ m a = 5 * E1 ħ m a) ∧
    (((2 : ℝ) ^ 2 + (2 : ℝ) ^ 2) * E1 ħ m a = 8 * E1 ħ m a) ∧
    (((1 : ℝ) ^ 2 + (3 : ℝ) ^ 2) * E1 ħ m a = 10 * E1 ħ m a) := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Griffiths Problem 5.9(a), the four lowest levels: the only pairs `1 ≤ n₁ ≤ n₂` with
`n₁² + n₂² ≤ 10` are `(1,1), (1,2), (2,2), (1,3)`, so these are the four lowest spatial
configurations, with energies `2E₁, 5E₁, 8E₁, 10E₁` (the next pair in order has
`n₁² + n₂² = 13`, see `next_level_bound`). -/
theorem lowest_four_configurations (n₁ n₂ : ℕ) (h1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂)
    (hE : n₁ ^ 2 + n₂ ^ 2 ≤ 10) :
    (n₁, n₂) = (1, 1) ∨ (n₁, n₂) = (1, 2) ∨ (n₁, n₂) = (2, 2) ∨ (n₁, n₂) = (1, 3) := by
  have hn2 : n₂ ≤ 3 := by nlinarith
  have hn1 : n₁ ≤ 3 := by omega
  interval_cases n₁ <;> interval_cases n₂ <;> simp_all

/-- Griffiths Problem 5.9(a), the level after `10E₁`: every pair `1 ≤ n₁ ≤ n₂` other than the
four lowest has `n₁² + n₂² ≥ 13` (`(2,3)` gives `13`; the sums `11` and `12` are not reached). -/
theorem next_level_bound (n₁ n₂ : ℕ) (h1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂)
    (hne : ¬ ((n₁, n₂) = (1, 1) ∨ (n₁, n₂) = (1, 2) ∨ (n₁, n₂) = (2, 2) ∨ (n₁, n₂) = (1, 3))) :
    13 ≤ n₁ ^ 2 + n₂ ^ 2 := by
  by_contra hlt
  push_neg at hlt
  have hn2 : n₂ ≤ 3 := by nlinarith
  have hn1 : n₁ ≤ 3 := by omega
  interval_cases n₁ <;> interval_cases n₂ <;> simp_all

/-- The spatial state `(ψ₁₂ ± ψ₂₁)/√2` of the `{1,2}` configuration; the sign `+` is
symmetric and `−` antisymmetric under exchange. -/
def sym12 (a : ℝ) (x₁ x₂ : ℝ) : ℂ := (psi2 a 1 2 x₁ x₂ + psi2 a 2 1 x₁ x₂) * invSqrt2
/-- The spatial state `(ψ₁₂ − ψ₂₁)/√2` of the `{1,2}` configuration; antisymmetric. -/
def anti12 (a : ℝ) (x₁ x₂ : ℝ) : ℂ := (psi2 a 1 2 x₁ x₂ - psi2 a 2 1 x₁ x₂) * invSqrt2

/-- The spatial state `(ψ₁₃ + ψ₃₁)/√2` of the `{1,3}` configuration; symmetric. -/
def sym13 (a : ℝ) (x₁ x₂ : ℝ) : ℂ := (psi2 a 1 3 x₁ x₂ + psi2 a 3 1 x₁ x₂) * invSqrt2

/-- The spatial state `(ψ₁₃ − ψ₃₁)/√2` of the `{1,3}` configuration; antisymmetric. -/
def anti13 (a : ℝ) (x₁ x₂ : ℝ) : ℂ := (psi2 a 1 3 x₁ x₂ - psi2 a 3 1 x₁ x₂) * invSqrt2

/-- Two-term spatial state `c₁ ψ_{n₁}(x₁)ψ_{n₂}(x₂) + c₂ ψ_{n₂}(x₁)ψ_{n₁}(x₂)` (Example 5.1
products, Eqs. 5.23–5.25 setting) is an eigenfunction of the two-particle kinetic energy
`Ĥ₁ + Ĥ₂` with eigenvalue `E = (n₁² + n₂²) E₁` (`V = 0` inside the well). -/
theorem pair_eigen {ħ m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) (n₁ n₂ : ℕ) (c₁ c₂ : ℂ)
    (E : ℝ) (hE : ((n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2) * E1 ħ m a = E) (x : Fin 2 → ℝ) :
    Griffiths.Ch5.kinN ħ m (fun z => c₁ * (wellPsiC a n₁ (z 0) * wellPsiC a n₂ (z 1))
        + c₂ * (wellPsiC a n₂ (z 0) * wellPsiC a n₁ (z 1))) x =
      (E : ℂ) * (c₁ * (wellPsiC a n₁ (x 0) * wellPsiC a n₂ (x 1))
        + c₂ * (wellPsiC a n₂ (x 0) * wellPsiC a n₁ (x 1))) := by
  have h := Griffiths.Ch5.indep_two_particle_eigen ħ m (wellPsiC a n₁) (wellPsiC a n₂)
    ((n₁ : ℝ) ^ 2 * E1 ħ m a) ((n₂ : ℝ) ^ 2 * E1 ħ m a) (wellPsiC_TISE hm ha n₁)
    (wellPsiC_TISE hm ha n₂) (wellPsiC_diff a n₁) (wellPsiC_diff a n₂)
    (wellPsiC_deriv_diff a n₁) (wellPsiC_deriv_diff a n₂) c₁ c₂ x
  rw [show (n₁ : ℝ) ^ 2 * E1 ħ m a + (n₂ : ℝ) ^ 2 * E1 ħ m a = E by rw [← hE]; ring] at h
  exact h

/-- Griffiths Problem 5.9(a), configuration `{1,2}`, symmetric spatial state: `sym12` is an
eigenfunction of `Ĥ₁ + Ĥ₂` with eigenvalue `5E₁` (`1² + 2² = 5`). -/
theorem sym12_eigen {ħ m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) (x : Fin 2 → ℝ) :
    Griffiths.Ch5.kinN ħ m (fun z => sym12 a (z 0) (z 1)) x =
      ((5 * E1 ħ m a : ℝ) : ℂ) * sym12 a (x 0) (x 1) := by
  have h := pair_eigen hm ha 1 2 invSqrt2 invSqrt2 (5 * E1 ħ m a) (by push_cast; ring) x
  have hF : ∀ y₀ y₁, sym12 a y₀ y₁ = invSqrt2 * (wellPsiC a 1 y₀ * wellPsiC a 2 y₁)
      + invSqrt2 * (wellPsiC a 2 y₀ * wellPsiC a 1 y₁) := by
    intro y₀ y₁
    unfold sym12 psi2 wellPsiC
    ring
  simp only [hF]
  exact h

/-- Griffiths Problem 5.9(a), configuration `{1,2}`, antisymmetric spatial state: `anti12` is an
eigenfunction of `Ĥ₁ + Ĥ₂` with eigenvalue `5E₁`. -/
theorem anti12_eigen {ħ m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) (x : Fin 2 → ℝ) :
    Griffiths.Ch5.kinN ħ m (fun z => anti12 a (z 0) (z 1)) x =
      ((5 * E1 ħ m a : ℝ) : ℂ) * anti12 a (x 0) (x 1) := by
  have h := pair_eigen hm ha 1 2 invSqrt2 (-invSqrt2) (5 * E1 ħ m a) (by push_cast; ring) x
  have hF : ∀ y₀ y₁, anti12 a y₀ y₁ = invSqrt2 * (wellPsiC a 1 y₀ * wellPsiC a 2 y₁)
      + (-invSqrt2) * (wellPsiC a 2 y₀ * wellPsiC a 1 y₁) := by
    intro y₀ y₁
    unfold anti12 psi2 wellPsiC
    ring
  simp only [hF]
  exact h

/-- Griffiths Problem 5.9(a), configuration `{2,2}` (energy `8E₁`): `ψ₂₂` is an eigenfunction of
`Ĥ₁ + Ĥ₂` with eigenvalue `8E₁`. -/
theorem config22_eigen {ħ m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) (x : Fin 2 → ℝ) :
    Griffiths.Ch5.kinN ħ m (fun z => psi2 a 2 2 (z 0) (z 1)) x =
      ((8 * E1 ħ m a : ℝ) : ℂ) * psi2 a 2 2 (x 0) (x 1) := by
  have h := pair_eigen hm ha 2 2 1 0 (8 * E1 ħ m a) (by push_cast; ring) x
  have hF : ∀ y₀ y₁, psi2 a 2 2 y₀ y₁ = 1 * (wellPsiC a 2 y₀ * wellPsiC a 2 y₁)
      + 0 * (wellPsiC a 2 y₀ * wellPsiC a 2 y₁) := by
    intro y₀ y₁
    unfold psi2 wellPsiC
    ring
  simp only [hF]
  exact h

/-- Griffiths Problem 5.9(a), configuration `{1,3}`, symmetric spatial state: `sym13` is an
eigenfunction of `Ĥ₁ + Ĥ₂` with eigenvalue `10E₁` (`1² + 3² = 10`). -/
theorem sym13_eigen {ħ m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) (x : Fin 2 → ℝ) :
    Griffiths.Ch5.kinN ħ m (fun z => sym13 a (z 0) (z 1)) x =
      ((10 * E1 ħ m a : ℝ) : ℂ) * sym13 a (x 0) (x 1) := by
  have h := pair_eigen hm ha 1 3 invSqrt2 invSqrt2 (10 * E1 ħ m a) (by push_cast; ring) x
  have hF : ∀ y₀ y₁, sym13 a y₀ y₁ = invSqrt2 * (wellPsiC a 1 y₀ * wellPsiC a 3 y₁)
      + invSqrt2 * (wellPsiC a 3 y₀ * wellPsiC a 1 y₁) := by
    intro y₀ y₁
    unfold sym13 psi2 wellPsiC
    ring
  simp only [hF]
  exact h

/-- Griffiths Problem 5.9(a), configuration `{1,3}`, antisymmetric spatial state: `anti13` is an
eigenfunction of `Ĥ₁ + Ĥ₂` with eigenvalue `10E₁`. -/
theorem anti13_eigen {ħ m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) (x : Fin 2 → ℝ) :
    Griffiths.Ch5.kinN ħ m (fun z => anti13 a (z 0) (z 1)) x =
      ((10 * E1 ħ m a : ℝ) : ℂ) * anti13 a (x 0) (x 1) := by
  have h := pair_eigen hm ha 1 3 invSqrt2 (-invSqrt2) (10 * E1 ħ m a) (by push_cast; ring) x
  have hF : ∀ y₀ y₁, anti13 a y₀ y₁ = invSqrt2 * (wellPsiC a 1 y₀ * wellPsiC a 3 y₁)
      + (-invSqrt2) * (wellPsiC a 3 y₀ * wellPsiC a 1 y₁) := by
    intro y₀ y₁
    unfold anti13 psi2 wellPsiC
    ring
  simp only [hF]
  exact h

/-- Griffiths Problem 5.9(a), configuration `{1,1}` (energy `2E₁`): `ψ₁₁` is an eigenfunction of
`Ĥ₁ + Ĥ₂` with eigenvalue `2E₁`. -/
theorem config11_eigen {ħ m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) (x : Fin 2 → ℝ) :
    Griffiths.Ch5.kinN ħ m (fun z => psi2 a 1 1 (z 0) (z 1)) x =
      ((2 * E1 ħ m a : ℝ) : ℂ) * psi2 a 1 1 (x 0) (x 1) := by
  have h := pair_eigen hm ha 1 1 1 0 (2 * E1 ħ m a) (by push_cast; ring) x
  have hF : ∀ y₀ y₁, psi2 a 1 1 y₀ y₁ = 1 * (wellPsiC a 1 y₀ * wellPsiC a 1 y₁)
      + 0 * (wellPsiC a 1 y₀ * wellPsiC a 1 y₁) := by
    intro y₀ y₁
    unfold psi2 wellPsiC
    ring
  simp only [hF]
  exact h

end Problem5_9

/-! ### Problem 5.9 (continued): exchange parities and spin-1 Clebsch–Gordan states -/

namespace Problem5_9

open Real

/-- Exchange relation for a product of a spatial factor with parity `ε` and a spin factor
with parity `ε'` (`ε ε' = −1`), for spins in `Fin n`. -/
theorem exchange_of_parities {X : Type*} {n : ℕ} (ψ : X → X → ℂ) (χ : Fin n → Fin n → ℂ)
    (ε ε' : ℂ) (hψ : ∀ r₁ r₂, ψ r₂ r₁ = ε * ψ r₁ r₂) (hχ : ∀ s t, χ t s = ε' * χ s t)
    (hεε : ε * ε' = -1) (r₁ r₂ : X) (s₁ s₂ : Fin n) :
    ψ r₁ r₂ * χ s₁ s₂ = -(ψ r₂ r₁ * χ s₂ s₁) := by
  rw [hψ r₁ r₂, hχ s₁ s₂]
  linear_combination (ψ r₁ r₂ * χ s₁ s₂) * hεε

/-- Symmetric spatial factor with antisymmetric spin factor gives an antisymmetric product. -/
theorem exchange_sym_anti {X : Type*} {n : ℕ} (ψ : X → X → ℂ)
    (hψ : ∀ r₁ r₂, ψ r₂ r₁ = ψ r₁ r₂) (χ : Fin n → Fin n → ℂ) (hχ : Griffiths.Ch5.IsAntiSpin χ)
    (r₁ r₂ : X) (s₁ s₂ : Fin n) :
    ψ r₁ r₂ * χ s₁ s₂ = -(ψ r₂ r₁ * χ s₂ s₁) :=
  exchange_of_parities ψ χ 1 (-1) (fun a b => by rw [hψ a b, one_mul])
    (fun s t => by rw [hχ s t]; ring) (by norm_num) r₁ r₂ s₁ s₂

/-- Antisymmetric spatial factor with symmetric spin factor gives an antisymmetric product. -/
theorem exchange_anti_sym {X : Type*} {n : ℕ} (ψ : X → X → ℂ)
    (hψ : ∀ r₁ r₂, ψ r₂ r₁ = -ψ r₁ r₂) (χ : Fin n → Fin n → ℂ) (hχ : Griffiths.Ch5.IsSymSpin χ)
    (r₁ r₂ : X) (s₁ s₂ : Fin n) :
    ψ r₁ r₂ * χ s₁ s₂ = -(ψ r₂ r₁ * χ s₂ s₁) :=
  exchange_of_parities ψ χ (-1) 1 (fun a b => by rw [hψ a b, neg_one_mul])
    (fun s t => by rw [hχ s t]; ring) (by norm_num) r₁ r₂ s₁ s₂

/-- Problem 5.9(a), ground configuration `{1,1}` (energy `2E₁`, degeneracy 1): `ψ₁₁` is
symmetric, so it pairs with the singlet to give an antisymmetric state (Eq. 5.29). -/
theorem ground_state_eq529 (a : ℝ) :
    ∀ r₁ r₂ s₁ s₂, psi2 a 1 1 r₁ r₂ * Griffiths.Ch5.singletSpin s₁ s₂ =
      -(psi2 a 1 1 r₂ r₁ * Griffiths.Ch5.singletSpin s₂ s₁) :=
  exchange_sym_anti _ (fun r₁ r₂ => by unfold psi2; ring) _ Griffiths.Ch5.singlet_isAntiSpin

/-- Problem 5.9(a), configuration `{1,2}` (energy `5E₁`): the symmetric spatial state
`(ψ₁₂ + ψ₂₁)/√2` pairs with the singlet (one state). -/
theorem sym12_singlet_eq529 (a : ℝ) :
    ∀ r₁ r₂ s₁ s₂, sym12 a r₁ r₂ * Griffiths.Ch5.singletSpin s₁ s₂ =
      -(sym12 a r₂ r₁ * Griffiths.Ch5.singletSpin s₂ s₁) :=
  exchange_sym_anti _ (fun r₁ r₂ => by unfold sym12 psi2; ring) _ Griffiths.Ch5.singlet_isAntiSpin

/-- Problem 5.9(a), configuration `{1,2}` (energy `5E₁`): the antisymmetric spatial state
`(ψ₁₂ − ψ₂₁)/√2` pairs with each of the three triplet spin states (three states). -/
theorem anti12_triplets_eq529 (a : ℝ) :
    (∀ r₁ r₂ s₁ s₂, anti12 a r₁ r₂ * Griffiths.Ch5.triplet1Spin s₁ s₂ =
      -(anti12 a r₂ r₁ * Griffiths.Ch5.triplet1Spin s₂ s₁)) ∧
    (∀ r₁ r₂ s₁ s₂, anti12 a r₁ r₂ * Griffiths.Ch5.triplet0Spin s₁ s₂ =
      -(anti12 a r₂ r₁ * Griffiths.Ch5.triplet0Spin s₂ s₁)) ∧
    (∀ r₁ r₂ s₁ s₂, anti12 a r₁ r₂ * Griffiths.Ch5.tripletM1Spin s₁ s₂ =
      -(anti12 a r₂ r₁ * Griffiths.Ch5.tripletM1Spin s₂ s₁)) := by
  obtain ⟨h1, h0, hm⟩ := Griffiths.Ch5.triplet_isSymSpin
  exact ⟨exchange_anti_sym _ (fun r₁ r₂ => by unfold anti12 psi2; ring) _ h1,
    exchange_anti_sym _ (fun r₁ r₂ => by unfold anti12 psi2; ring) _ h0,
    exchange_anti_sym _ (fun r₁ r₂ => by unfold anti12 psi2; ring) _ hm⟩

/-- Problem 5.9(a), configuration `{2,2}` (energy `8E₁`, degeneracy 1): `ψ₂₂` is symmetric and
pairs with the singlet. -/
theorem config22_singlet_eq529 (a : ℝ) :
    ∀ r₁ r₂ s₁ s₂, psi2 a 2 2 r₁ r₂ * Griffiths.Ch5.singletSpin s₁ s₂ =
      -(psi2 a 2 2 r₂ r₁ * Griffiths.Ch5.singletSpin s₂ s₁) :=
  exchange_sym_anti _ (fun r₁ r₂ => by unfold psi2; ring) _ Griffiths.Ch5.singlet_isAntiSpin

/-- Problem 5.9(a), configuration `{1,3}` (energy `10E₁`, degeneracy 4): the symmetric spatial
state `(ψ₁₃ + ψ₃₁)/√2` pairs with the singlet, and the antisymmetric `(ψ₁₃ − ψ₃₁)/√2` pairs
with the triplet `|1,0⟩` (the other two triplets are in `config13_triplets_eq529`). -/
theorem config13_eq529 (a : ℝ) :
    (∀ r₁ r₂ s₁ s₂, (psi2 a 1 3 r₁ r₂ + psi2 a 3 1 r₁ r₂) * invSqrt2 *
        Griffiths.Ch5.singletSpin s₁ s₂ =
      -((psi2 a 1 3 r₂ r₁ + psi2 a 3 1 r₂ r₁) * invSqrt2 * Griffiths.Ch5.singletSpin s₂ s₁)) ∧
    (∀ r₁ r₂ s₁ s₂, (psi2 a 1 3 r₁ r₂ - psi2 a 3 1 r₁ r₂) * invSqrt2 *
        Griffiths.Ch5.triplet0Spin s₁ s₂ =
      -((psi2 a 1 3 r₂ r₁ - psi2 a 3 1 r₂ r₁) * invSqrt2 * Griffiths.Ch5.triplet0Spin s₂ s₁)) := by
  refine ⟨exchange_sym_anti _ (fun r₁ r₂ => by unfold psi2; ring) _ Griffiths.Ch5.singlet_isAntiSpin,
    exchange_anti_sym _ (fun r₁ r₂ => by unfold psi2; ring) _ Griffiths.Ch5.triplet_isSymSpin.2.1⟩

/-- Problem 5.9(a), configuration `{1,3}` (energy `10E₁`): the antisymmetric spatial state
`(ψ₁₃ − ψ₃₁)/√2` pairs with the two triplet states `|1,1⟩` and `|1,−1⟩` (the third, `|1,0⟩`,
is in `config13_eq529`). -/
theorem config13_triplets_eq529 (a : ℝ) :
    (∀ r₁ r₂ s₁ s₂, anti13 a r₁ r₂ * Griffiths.Ch5.triplet1Spin s₁ s₂ =
      -(anti13 a r₂ r₁ * Griffiths.Ch5.triplet1Spin s₂ s₁)) ∧
    (∀ r₁ r₂ s₁ s₂, anti13 a r₁ r₂ * Griffiths.Ch5.tripletM1Spin s₁ s₂ =
      -(anti13 a r₂ r₁ * Griffiths.Ch5.tripletM1Spin s₂ s₁)) :=
  ⟨exchange_anti_sym _ (fun r₁ r₂ => by unfold anti13 psi2; ring) _
      Griffiths.Ch5.triplet_isSymSpin.1,
    exchange_anti_sym _ (fun r₁ r₂ => by unfold anti13 psi2; ring) _
      Griffiths.Ch5.triplet_isSymSpin.2.2⟩

/-! #### Spin 1 (Problem 5.9(b)) -/

/-- `1/√6` as a complex coefficient. -/
def inv6 : ℂ := ((1 / Real.sqrt 6 : ℝ) : ℂ)

/-- `1/√3` as a complex coefficient. -/
def inv3 : ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ)

/-- Spin-1 two-particle states `|j, m⟩` as coefficient matrices `χ s₁ s₂` (Clebsch–Gordan
coefficients, Griffiths §4.4.3), with index `0 ↔ m = +1`, `1 ↔ m = 0`, `2 ↔ m = −1`.
The first array is `|2, 2⟩`. -/
def cgJ2M2 : Fin 3 → Fin 3 → ℂ := ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
/-- Spin-1 Clebsch–Gordan state `|2, 1⟩` as a coefficient matrix (Griffiths §4.4.3). -/
def cgJ2M1 : Fin 3 → Fin 3 → ℂ := ![![0, invSqrt2, 0], ![invSqrt2, 0, 0], ![0, 0, 0]]
/-- Spin-1 Clebsch–Gordan state `|2, 0⟩` as a coefficient matrix (Griffiths §4.4.3). -/
def cgJ2M0 : Fin 3 → Fin 3 → ℂ := ![![0, 0, inv6], ![0, 2 * inv6, 0], ![inv6, 0, 0]]
/-- Spin-1 Clebsch–Gordan state `|2, −1⟩` as a coefficient matrix (Griffiths §4.4.3). -/
def cgJ2Mm1 : Fin 3 → Fin 3 → ℂ := ![![0, 0, 0], ![0, 0, invSqrt2], ![0, invSqrt2, 0]]
/-- Spin-1 Clebsch–Gordan state `|2, −2⟩` as a coefficient matrix (Griffiths §4.4.3). -/
def cgJ2Mm2 : Fin 3 → Fin 3 → ℂ := ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]
/-- Spin-1 Clebsch–Gordan state `|1, 1⟩` as a coefficient matrix (Griffiths §4.4.3). -/
def cgJ1M1 : Fin 3 → Fin 3 → ℂ := ![![0, invSqrt2, 0], ![-invSqrt2, 0, 0], ![0, 0, 0]]
/-- Spin-1 Clebsch–Gordan state `|1, 0⟩` as a coefficient matrix (Griffiths §4.4.3). -/
def cgJ1M0 : Fin 3 → Fin 3 → ℂ := ![![0, 0, invSqrt2], ![0, 0, 0], ![-invSqrt2, 0, 0]]
/-- Spin-1 Clebsch–Gordan state `|1, −1⟩` as a coefficient matrix (Griffiths §4.4.3). -/
def cgJ1Mm1 : Fin 3 → Fin 3 → ℂ := ![![0, 0, 0], ![0, 0, invSqrt2], ![0, -invSqrt2, 0]]
/-- Spin-1 Clebsch–Gordan state `|0, 0⟩` as a coefficient matrix (Griffiths §4.4.3). -/
def cgJ0M0 : Fin 3 → Fin 3 → ℂ := ![![0, 0, inv3], ![0, -inv3, 0], ![inv3, 0, 0]]

/-- The five `j = 2` spin-1 states are symmetric under exchange. -/
theorem cg_j2_sym : Griffiths.Ch5.IsSymSpin cgJ2M2 ∧ Griffiths.Ch5.IsSymSpin cgJ2M1 ∧
    Griffiths.Ch5.IsSymSpin cgJ2M0 ∧ Griffiths.Ch5.IsSymSpin cgJ2Mm1 ∧
    Griffiths.Ch5.IsSymSpin cgJ2Mm2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro s t <;> fin_cases s <;> fin_cases t <;>
    simp [cgJ2M2, cgJ2M1, cgJ2M0, cgJ2Mm1, cgJ2Mm2]

/-- The three `j = 1` spin-1 states are antisymmetric under exchange. -/
theorem cg_j1_anti : Griffiths.Ch5.IsAntiSpin cgJ1M1 ∧ Griffiths.Ch5.IsAntiSpin cgJ1M0 ∧
    Griffiths.Ch5.IsAntiSpin cgJ1Mm1 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro s t <;> fin_cases s <;> fin_cases t <;>
    simp [cgJ1M1, cgJ1M0, cgJ1Mm1]

/-- The `j = 0` spin-1 state is symmetric under exchange. -/
theorem cg_j0_sym : Griffiths.Ch5.IsSymSpin cgJ0M0 := by
  intro s t
  fin_cases s <;> fin_cases t <;> simp [cgJ0M0, inv3]

/-- `1/√2` squared is `1/2`. -/
theorem invSqrt2_mul_self : invSqrt2 * invSqrt2 = 1 / 2 := by
  unfold invSqrt2
  rw [← Complex.ofReal_mul]
  have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    field_simp
    nlinarith [h]
  rw [this]
  push_cast
  ring

/-- `(1/√3)² = 1/3`. -/
theorem inv3_mul_self : inv3 * inv3 = 1 / 3 := by
  unfold inv3
  rw [← Complex.ofReal_mul]
  have : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (1 / 3 : ℝ) := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    field_simp
    nlinarith [h]
  rw [this]
  push_cast
  ring

/-- `(1/√6)² = 1/6`. -/
theorem inv6_mul_self : inv6 * inv6 = 1 / 6 := by
  unfold inv6
  rw [← Complex.ofReal_mul]
  have : (1 / Real.sqrt 6) * (1 / Real.sqrt 6) = (1 / 6 : ℝ) := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
    field_simp
    nlinarith [h]
  rw [this]
  push_cast
  ring

theorem conj_invSqrt2 : (starRingEnd ℂ) invSqrt2 = invSqrt2 := by
  unfold invSqrt2
  exact Complex.conj_ofReal _

theorem conj_inv3 : (starRingEnd ℂ) inv3 = inv3 := by
  unfold inv3
  exact Complex.conj_ofReal _

theorem conj_inv6 : (starRingEnd ℂ) inv6 = inv6 := by
  unfold inv6
  exact Complex.conj_ofReal _

/-- Each spin-1 Clebsch–Gordan state `|j, m⟩` has unit norm, `∑_{s,t} |χ(s,t)|² = 1`
(the coefficient arrays are normalized, Griffiths §4.4.3). -/
theorem cgJ2M2_norm : ∑ s, ∑ t, (starRingEnd ℂ) (cgJ2M2 s t) * cgJ2M2 s t = 1 := by
  simp [Fin.sum_univ_three, cgJ2M2]

theorem cgJ2M1_norm : ∑ s, ∑ t, (starRingEnd ℂ) (cgJ2M1 s t) * cgJ2M1 s t = 1 := by
  simp [Fin.sum_univ_three, cgJ2M1, conj_invSqrt2]
  linear_combination 2 * invSqrt2_mul_self

theorem cgJ2M0_norm : ∑ s, ∑ t, (starRingEnd ℂ) (cgJ2M0 s t) * cgJ2M0 s t = 1 := by
  simp [Fin.sum_univ_three, cgJ2M0, conj_inv6, map_ofNat]
  linear_combination 6 * inv6_mul_self

theorem cgJ2Mm1_norm : ∑ s, ∑ t, (starRingEnd ℂ) (cgJ2Mm1 s t) * cgJ2Mm1 s t = 1 := by
  simp [Fin.sum_univ_three, cgJ2Mm1, conj_invSqrt2]
  linear_combination 2 * invSqrt2_mul_self

theorem cgJ2Mm2_norm : ∑ s, ∑ t, (starRingEnd ℂ) (cgJ2Mm2 s t) * cgJ2Mm2 s t = 1 := by
  simp [Fin.sum_univ_three, cgJ2Mm2]

theorem cgJ1M1_norm : ∑ s, ∑ t, (starRingEnd ℂ) (cgJ1M1 s t) * cgJ1M1 s t = 1 := by
  simp [Fin.sum_univ_three, cgJ1M1, conj_invSqrt2]
  linear_combination 2 * invSqrt2_mul_self

theorem cgJ1M0_norm : ∑ s, ∑ t, (starRingEnd ℂ) (cgJ1M0 s t) * cgJ1M0 s t = 1 := by
  simp [Fin.sum_univ_three, cgJ1M0, conj_invSqrt2]
  linear_combination 2 * invSqrt2_mul_self

theorem cgJ1Mm1_norm : ∑ s, ∑ t, (starRingEnd ℂ) (cgJ1Mm1 s t) * cgJ1Mm1 s t = 1 := by
  simp [Fin.sum_univ_three, cgJ1Mm1, conj_invSqrt2]
  linear_combination 2 * invSqrt2_mul_self

theorem cgJ0M0_norm : ∑ s, ∑ t, (starRingEnd ℂ) (cgJ0M0 s t) * cgJ0M0 s t = 1 := by
  simp [Fin.sum_univ_three, cgJ0M0, conj_inv3]
  linear_combination 3 * inv3_mul_self

/-! #### Spin-1 particles are bosons (Problem 5.9(b))

Spin-1 particles have integer spin, so the two-particle state must be *symmetric* under exchange
(Eq. 5.33, `+` sign; book Eq. 5.18), not antisymmetric (Eq. 5.29). A product of a spatial and a
spin factor is symmetric when their parities multiply to `+1`: symmetric space with symmetric spin
(`j = 2` and `j = 0`, 6 states), or antisymmetric space with antisymmetric spin (`j = 1`, 3 states). -/

/-- Bosonic exchange symmetry (Eq. 5.33, `+` sign) of a two-particle spin-1 state `Φ`. -/
def BosonSym {X : Type*} (Φ : X → X → Fin 3 → Fin 3 → ℂ) : Prop :=
  ∀ r₁ r₂ s₁ s₂, Φ r₁ r₂ s₁ s₂ = Φ r₂ r₁ s₂ s₁

/-- Exchange relation with parities `ε ε' = +1` (Eq. 5.33): the product is symmetric. -/
theorem boson_of_parities {X : Type*} {n : ℕ} (ψ : X → X → ℂ) (χ : Fin n → Fin n → ℂ)
    (ε ε' : ℂ) (hψ : ∀ r₁ r₂, ψ r₂ r₁ = ε * ψ r₁ r₂) (hχ : ∀ s t, χ t s = ε' * χ s t)
    (hεε : ε * ε' = 1) (r₁ r₂ : X) (s₁ s₂ : Fin n) :
    ψ r₁ r₂ * χ s₁ s₂ = ψ r₂ r₁ * χ s₂ s₁ := by
  rw [hψ r₁ r₂, hχ s₁ s₂]
  linear_combination (-(ψ r₁ r₂ * χ s₁ s₂)) * hεε

/-- Symmetric spatial factor times symmetric spin-1 factor is bosonically symmetric. -/
theorem bos_sym_of {X : Type*} (ψ : X → X → ℂ) (hψ : ∀ r₁ r₂, ψ r₂ r₁ = ψ r₁ r₂)
    (χ : Fin 3 → Fin 3 → ℂ) (hχ : Griffiths.Ch5.IsSymSpin χ) :
    BosonSym (fun r₁ r₂ s₁ s₂ => ψ r₁ r₂ * χ s₁ s₂) := by
  unfold BosonSym
  intro r₁ r₂ s₁ s₂
  exact boson_of_parities ψ χ 1 1 (fun a b => by rw [hψ a b, one_mul])
    (fun s t => by rw [hχ s t, one_mul]) (by norm_num) r₁ r₂ s₁ s₂

/-- Antisymmetric spatial factor times antisymmetric spin-1 factor is bosonically symmetric. -/
theorem bos_anti_of {X : Type*} (ψ : X → X → ℂ) (hψ : ∀ r₁ r₂, ψ r₂ r₁ = -ψ r₁ r₂)
    (χ : Fin 3 → Fin 3 → ℂ) (hχ : Griffiths.Ch5.IsAntiSpin χ) :
    BosonSym (fun r₁ r₂ s₁ s₂ => ψ r₁ r₂ * χ s₁ s₂) := by
  unfold BosonSym
  intro r₁ r₂ s₁ s₂
  exact boson_of_parities ψ χ (-1) (-1) (fun a b => by rw [hψ a b, neg_one_mul])
    (fun s t => by rw [hχ s t, neg_one_mul]) (by norm_num) r₁ r₂ s₁ s₂

/-- Symmetric spatial `ψ` paired with the six symmetric spin-1 states (`j = 2`: five, `j = 0`:
one): each product is bosonically symmetric (Eq. 5.33). -/
theorem bos_sym_six {X : Type*} (ψ : X → X → ℂ) (hψ : ∀ r₁ r₂, ψ r₂ r₁ = ψ r₁ r₂) :
    BosonSym (fun r₁ r₂ s₁ s₂ => ψ r₁ r₂ * cgJ2M2 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => ψ r₁ r₂ * cgJ2M1 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => ψ r₁ r₂ * cgJ2M0 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => ψ r₁ r₂ * cgJ2Mm1 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => ψ r₁ r₂ * cgJ2Mm2 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => ψ r₁ r₂ * cgJ0M0 s₁ s₂) := by
  obtain ⟨h2a, h2b, h2c, h2d, h2e⟩ := cg_j2_sym
  exact ⟨bos_sym_of ψ hψ _ h2a, bos_sym_of ψ hψ _ h2b, bos_sym_of ψ hψ _ h2c,
    bos_sym_of ψ hψ _ h2d, bos_sym_of ψ hψ _ h2e, bos_sym_of ψ hψ _ cg_j0_sym⟩

/-- Antisymmetric spatial `ψ` paired with the three antisymmetric spin-1 states `j = 1`: each
product is bosonically symmetric (Eq. 5.33). -/
theorem bos_anti_three {X : Type*} (ψ : X → X → ℂ) (hψ : ∀ r₁ r₂, ψ r₂ r₁ = -ψ r₁ r₂) :
    BosonSym (fun r₁ r₂ s₁ s₂ => ψ r₁ r₂ * cgJ1M1 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => ψ r₁ r₂ * cgJ1M0 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => ψ r₁ r₂ * cgJ1Mm1 s₁ s₂) := by
  obtain ⟨h1, h0, hm⟩ := cg_j1_anti
  exact ⟨bos_anti_of ψ hψ _ h1, bos_anti_of ψ hψ _ h0, bos_anti_of ψ hψ _ hm⟩

/-- Problem 5.9(b), `{1,1}` (energy `2E₁`, spin-1 bosons): the symmetric `ψ₁₁` pairs with the six
symmetric spin-1 states, giving 6 bosonic states. -/
theorem spin1_ground_bos (a : ℝ) :
    BosonSym (fun r₁ r₂ s₁ s₂ => psi2 a 1 1 r₁ r₂ * cgJ2M2 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => psi2 a 1 1 r₁ r₂ * cgJ2M1 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => psi2 a 1 1 r₁ r₂ * cgJ2M0 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => psi2 a 1 1 r₁ r₂ * cgJ2Mm1 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => psi2 a 1 1 r₁ r₂ * cgJ2Mm2 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => psi2 a 1 1 r₁ r₂ * cgJ0M0 s₁ s₂) :=
  bos_sym_six (psi2 a 1 1) (fun r₁ r₂ => by unfold psi2; ring)

/-- Problem 5.9(b), `{1,2}` (energy `5E₁`, spin-1 bosons): the symmetric `(ψ₁₂ + ψ₂₁)/√2`
pairs with the six symmetric spin states, and the antisymmetric `(ψ₁₂ − ψ₂₁)/√2` pairs with the
three antisymmetric `j = 1` states: 6 + 3 = 9 bosonic states. -/
theorem spin1_5E1_bos (a : ℝ) :
    (BosonSym (fun r₁ r₂ s₁ s₂ => sym12 a r₁ r₂ * cgJ2M2 s₁ s₂) ∧
     BosonSym (fun r₁ r₂ s₁ s₂ => sym12 a r₁ r₂ * cgJ2M1 s₁ s₂) ∧
     BosonSym (fun r₁ r₂ s₁ s₂ => sym12 a r₁ r₂ * cgJ2M0 s₁ s₂) ∧
     BosonSym (fun r₁ r₂ s₁ s₂ => sym12 a r₁ r₂ * cgJ2Mm1 s₁ s₂) ∧
     BosonSym (fun r₁ r₂ s₁ s₂ => sym12 a r₁ r₂ * cgJ2Mm2 s₁ s₂) ∧
     BosonSym (fun r₁ r₂ s₁ s₂ => sym12 a r₁ r₂ * cgJ0M0 s₁ s₂)) ∧
    (BosonSym (fun r₁ r₂ s₁ s₂ => anti12 a r₁ r₂ * cgJ1M1 s₁ s₂) ∧
     BosonSym (fun r₁ r₂ s₁ s₂ => anti12 a r₁ r₂ * cgJ1M0 s₁ s₂) ∧
     BosonSym (fun r₁ r₂ s₁ s₂ => anti12 a r₁ r₂ * cgJ1Mm1 s₁ s₂)) :=
  ⟨bos_sym_six (sym12 a) (fun r₁ r₂ => by unfold sym12 psi2; ring),
    bos_anti_three (anti12 a) (fun r₁ r₂ => by unfold anti12 psi2; ring)⟩

/-- Problem 5.9(b), `{2,2}` (energy `8E₁`, spin-1 bosons): the symmetric `ψ₂₂` pairs with the six
symmetric spin-1 states, giving 6 bosonic states. -/
theorem spin1_8E1_bos (a : ℝ) :
    BosonSym (fun r₁ r₂ s₁ s₂ => psi2 a 2 2 r₁ r₂ * cgJ2M2 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => psi2 a 2 2 r₁ r₂ * cgJ2M1 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => psi2 a 2 2 r₁ r₂ * cgJ2M0 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => psi2 a 2 2 r₁ r₂ * cgJ2Mm1 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => psi2 a 2 2 r₁ r₂ * cgJ2Mm2 s₁ s₂) ∧
    BosonSym (fun r₁ r₂ s₁ s₂ => psi2 a 2 2 r₁ r₂ * cgJ0M0 s₁ s₂) :=
  bos_sym_six (psi2 a 2 2) (fun r₁ r₂ => by unfold psi2; ring)

/-- Problem 5.9(b), `{1,3}` (energy `10E₁`, spin-1 bosons): the symmetric `(ψ₁₃ + ψ₃₁)/√2`
pairs with the six symmetric spin states and the antisymmetric `(ψ₁₃ − ψ₃₁)/√2` pairs with the
three antisymmetric `j = 1` states: 6 + 3 = 9 bosonic states. -/
theorem spin1_10E1_bos (a : ℝ) :
    (BosonSym (fun r₁ r₂ s₁ s₂ => sym13 a r₁ r₂ * cgJ2M2 s₁ s₂) ∧
     BosonSym (fun r₁ r₂ s₁ s₂ => sym13 a r₁ r₂ * cgJ2M1 s₁ s₂) ∧
     BosonSym (fun r₁ r₂ s₁ s₂ => sym13 a r₁ r₂ * cgJ2M0 s₁ s₂) ∧
     BosonSym (fun r₁ r₂ s₁ s₂ => sym13 a r₁ r₂ * cgJ2Mm1 s₁ s₂) ∧
     BosonSym (fun r₁ r₂ s₁ s₂ => sym13 a r₁ r₂ * cgJ2Mm2 s₁ s₂) ∧
     BosonSym (fun r₁ r₂ s₁ s₂ => sym13 a r₁ r₂ * cgJ0M0 s₁ s₂)) ∧
    (BosonSym (fun r₁ r₂ s₁ s₂ => anti13 a r₁ r₂ * cgJ1M1 s₁ s₂) ∧
     BosonSym (fun r₁ r₂ s₁ s₂ => anti13 a r₁ r₂ * cgJ1M0 s₁ s₂) ∧
     BosonSym (fun r₁ r₂ s₁ s₂ => anti13 a r₁ r₂ * cgJ1Mm1 s₁ s₂)) :=
  ⟨bos_sym_six (sym13 a) (fun r₁ r₂ => by unfold sym13 psi2; ring),
    bos_anti_three (anti13 a) (fun r₁ r₂ => by unfold anti13 psi2; ring)⟩

/-- Count of independent components of a bosonic (symmetric) two-particle spin-1 state: the
unordered pairs `{s, t}` with repetition from `Fin 3` number 6 (Problem 5.9(b) degeneracy of a
symmetric spin factor). -/
theorem spin1_sym_count : (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 ≤ p.2).card = 6 := by
  decide

/-- Count of independent components of an antisymmetric two-particle spin-1 state: the pairs
`s < t` in `Fin 3` number 3 (Problem 5.9(b) degeneracy of the `j = 1` factor). -/
theorem spin1_anti_count : (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2).card = 3 := by
  decide

end Problem5_9

/-! ### Problem 5.10: three spin-½ particles -/

namespace Problem5_10

/-- Problem 5.10(a) (the "bulldozer" argument): a three-spin-½ coefficient array
`c s₁ s₂ s₃` (`χ = Σ c |s₁ s₂ s₃⟩`) that is antisymmetric under `1 ↔ 2` and under `2 ↔ 3`
vanishes identically. Hence no completely antisymmetric three-spin-½ state exists. -/
theorem no_antisymmetric_three_spin_half (c : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (h12 : ∀ a b d, c b a d = -c a b d) (h23 : ∀ a b d, c a d b = -c a b d) :
    ∀ a b d, c a b d = 0 := by
  have e000 := h12 0 0 0
  have e111 := h12 1 1 1
  have e001 := h12 0 0 1
  have e011 := h23 0 1 1
  have e010 := h23 0 0 1
  have e100 := h12 0 1 0
  have e101 := h12 1 0 1
  have e110 := h23 1 0 1
  have z000 : c 0 0 0 = 0 := by linear_combination (1 / 2 : ℂ) * e000
  have z111 : c 1 1 1 = 0 := by linear_combination (1 / 2 : ℂ) * e111
  have z001 : c 0 0 1 = 0 := by linear_combination (1 / 2 : ℂ) * e001
  have z011 : c 0 1 1 = 0 := by linear_combination (1 / 2 : ℂ) * e011
  have z010 : c 0 1 0 = 0 := by linear_combination e010 - z001
  have z100 : c 1 0 0 = 0 := by linear_combination e100 - z010
  have z101 : c 1 0 1 = 0 := by linear_combination e101 - z011
  have z110 : c 1 1 0 = 0 := by linear_combination e110 - z101
  intro a b d
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp [z000, z001, z010, z011, z100, z101, z110, z111]

end Problem5_10

/-! ### Problem 5.10(b),(c): the three-fermion ground state and its explicit form -/

namespace Problem5_10b

open Real

/-- A single-particle spin-orbital `g(x) |σ⟩` evaluated at position `x` and spin `s`
(`|σ⟩` the spin-½ basis ket, `0 = ↑`, `1 = ↓`). -/
def spinOrb (g : ℝ → ℂ) (σ : Fin 2) (x : ℝ) (s : Fin 2) : ℂ :=
  g x * (if s = σ then 1 else 0)

/-- Slater determinant of three spin-orbitals `φ j = (g_j, σ_j)` for particles at
positions `x i` with spins `s i`: rows are particles, columns are spin-orbitals
(Problem 5.10(b) hint). -/
def slaterDet (φ : Fin 3 → (ℝ → ℂ) × Fin 2) (x : Fin 3 → ℝ) (s : Fin 3 → Fin 2) : ℂ :=
  Matrix.det (Matrix.of fun i j => spinOrb (φ j).1 (φ j).2 (x i) (s i))

/-- A Slater determinant is completely antisymmetric under exchange of two particles
(positions and spins together): `slaterDet φ (x∘τ) (s∘τ) = sgn(τ) slaterDet φ x s`. -/
theorem slaterDet_comp (φ : Fin 3 → (ℝ → ℂ) × Fin 2) (x : Fin 3 → ℝ) (s : Fin 3 → Fin 2)
    (τ : Equiv.Perm (Fin 3)) :
    slaterDet φ (x ∘ τ) (s ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * slaterDet φ x s := by
  unfold slaterDet
  have hM : (Matrix.of fun i j => spinOrb (φ j).1 (φ j).2 ((x ∘ τ) i) ((s ∘ τ) i)) =
      (Matrix.of fun i j => spinOrb (φ j).1 (φ j).2 (x i) (s i)).submatrix τ id := by
    ext i j
    rfl
  rw [hM, Matrix.det_permute]

/-- Problem 5.10(b): exchanging particles 1 and 2 of a Slater determinant changes its sign. -/
theorem slaterDet_swap01 (φ : Fin 3 → (ℝ → ℂ) × Fin 2) (x : Fin 3 → ℝ) (s : Fin 3 → Fin 2) :
    slaterDet φ (x ∘ Equiv.swap 0 1) (s ∘ Equiv.swap 0 1) = -slaterDet φ x s := by
  rw [slaterDet_comp, Equiv.Perm.sign_swap (by decide)]
  push_cast
  ring

/-- Problem 5.10(b): the three-particle ground-state orbitals: two particles in `ψ₁` with
opposite spins, and one in `ψ₂` (spin up), `φ = ((ψ₁,↑), (ψ₁,↓), (ψ₂,↑))`. -/
def groundOrbitals (ψ₁ ψ₂ : ℝ → ℂ) : Fin 3 → (ℝ → ℂ) × Fin 2 := ![(ψ₁, 0), (ψ₁, 1), (ψ₂, 0)]

theorem slaterDet_expand (φ : Fin 3 → (ℝ → ℂ) × Fin 2) (x : Fin 3 → ℝ) (s : Fin 3 → Fin 2) :
    slaterDet φ x s = ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((∏ j, (if s j = (φ (σ⁻¹ j)).2 then (1 : ℂ) else 0)) * ∏ j, (φ (σ⁻¹ j)).1 (x j)) := by
  unfold slaterDet
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  have hperm : ∏ i, (Matrix.of fun i j => spinOrb (φ j).1 (φ j).2 (x i) (s i)) (σ i) i =
      ∏ j, spinOrb (φ (σ⁻¹ j)).1 (φ (σ⁻¹ j)).2 (x j) (s j) := by
    rw [← Equiv.prod_comp σ (fun j => spinOrb (φ (σ⁻¹ j)).1 (φ (σ⁻¹ j)).2 (x j) (s j))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Matrix.of_apply]
  rw [hperm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold spinOrb
  ring

theorem slaterDet_eigen (ħ m : ℝ) (φ : Fin 3 → (ℝ → ℂ) × Fin 2) (e : Fin 3 → ℝ)
    (hT : ∀ j, Quantum.TISE ħ m (fun _ => 0) (φ j).1 (e j))
    (hd : ∀ j, Differentiable ℝ (φ j).1) (hdd : ∀ j, Differentiable ℝ (deriv (φ j).1))
    (x : Fin 3 → ℝ) (s : Fin 3 → Fin 2) :
    kinN ħ m (fun z => slaterDet φ z s) x = ((∑ j, e j : ℝ) : ℂ) * slaterDet φ x s := by
  have hfun : (fun z => slaterDet φ z s) = fun z => ∑ σ : Equiv.Perm (Fin 3),
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, (if s j = (φ (σ⁻¹ j)).2 then (1 : ℂ) else 0)) *
        ∏ k, (fun j => (φ j).1) (σ⁻¹ k) (z k) := by
    funext z
    rw [slaterDet_expand]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  rw [hfun, slaterDet_expand]
  have := indep_kin_eigen ħ m (fun j => (φ j).1) e hT hd hdd (Finset.univ : Finset (Equiv.Perm (Fin 3)))
    (fun σ => σ⁻¹) (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ j, (if s j = (φ (σ⁻¹ j)).2 then (1 : ℂ) else 0)) x
  refine Eq.trans this ?_
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring



/-- Problem 5.10(b): the Slater determinant with the unpaired electron in `ψ₂` spin *down*,
`((ψ₁,↑), (ψ₁,↓), (ψ₂,↓))`, the second ground-state configuration (degeneracy 2). -/
def groundOrbitalsDown (ψ₁ ψ₂ : ℝ → ℂ) : Fin 3 → (ℝ → ℂ) × Fin 2 :=
  ![(ψ₁, 0), (ψ₁, 1), (ψ₂, 1)]

/-- Problem 5.10(b), eigen-equation for the ground configuration: a Slater determinant whose
orbitals are `ψ₁`, `ψ₁`, `ψ₂` has spatial energies `E₁, E₁, 4E₁` and total kinetic energy
`6E₁` (for every spin assignment). -/
theorem ground_orbital_eigen {ħ m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0)
    (φ : Fin 3 → (ℝ → ℂ) × Fin 2) (h0 : (φ 0).1 = Problem5_9.wellPsiC a 1)
    (h1 : (φ 1).1 = Problem5_9.wellPsiC a 1) (h2 : (φ 2).1 = Problem5_9.wellPsiC a 2)
    (x : Fin 3 → ℝ) (s : Fin 3 → Fin 2) :
    kinN ħ m (fun z => slaterDet φ z s) x =
      ((6 * Problem5_9.E1 ħ m a : ℝ) : ℂ) * slaterDet φ x s := by
  have e1 : Quantum.TISE ħ m (fun _ => 0) (Problem5_9.wellPsiC a 1) (Problem5_9.E1 ħ m a) := by
    have := Problem5_9.wellPsiC_TISE (ħ := ħ) hm ha 1
    simpa using this
  have e2 : Quantum.TISE ħ m (fun _ => 0) (Problem5_9.wellPsiC a 2)
      (4 * Problem5_9.E1 ħ m a) := by
    have := Problem5_9.wellPsiC_TISE (ħ := ħ) hm ha 2
    have e : ((2 : ℕ) : ℝ) ^ 2 * Problem5_9.E1 ħ m a = 4 * Problem5_9.E1 ħ m a := by
      push_cast
      ring
    rw [e] at this
    exact this
  have hT : ∀ j, Quantum.TISE ħ m (fun _ => 0) (φ j).1
      (![Problem5_9.E1 ħ m a, Problem5_9.E1 ħ m a, 4 * Problem5_9.E1 ħ m a] j) := by
    intro j
    fin_cases j
    · show Quantum.TISE ħ m (fun _ => 0) (φ 0).1 (Problem5_9.E1 ħ m a)
      rw [h0]
      exact e1
    · show Quantum.TISE ħ m (fun _ => 0) (φ 1).1 (Problem5_9.E1 ħ m a)
      rw [h1]
      exact e1
    · show Quantum.TISE ħ m (fun _ => 0) (φ 2).1 (4 * Problem5_9.E1 ħ m a)
      rw [h2]
      exact e2
  have hd : ∀ j, Differentiable ℝ (φ j).1 := by
    intro j
    fin_cases j
    · show Differentiable ℝ (φ 0).1
      rw [h0]
      exact Problem5_9.wellPsiC_diff a 1
    · show Differentiable ℝ (φ 1).1
      rw [h1]
      exact Problem5_9.wellPsiC_diff a 1
    · show Differentiable ℝ (φ 2).1
      rw [h2]
      exact Problem5_9.wellPsiC_diff a 2
  have hdd : ∀ j, Differentiable ℝ (deriv (φ j).1) := by
    intro j
    fin_cases j
    · show Differentiable ℝ (deriv (φ 0).1)
      rw [h0]
      exact Problem5_9.wellPsiC_deriv_diff a 1
    · show Differentiable ℝ (deriv (φ 1).1)
      rw [h1]
      exact Problem5_9.wellPsiC_deriv_diff a 1
    · show Differentiable ℝ (deriv (φ 2).1)
      rw [h2]
      exact Problem5_9.wellPsiC_deriv_diff a 2
  have hsum : (∑ j : Fin 3, (![Problem5_9.E1 ħ m a, Problem5_9.E1 ħ m a,
      4 * Problem5_9.E1 ħ m a] : Fin 3 → ℝ) j) = 6 * Problem5_9.E1 ħ m a := by
    simp [Fin.sum_univ_three]
    ring
  have key := slaterDet_eigen ħ m φ ![Problem5_9.E1 ħ m a, Problem5_9.E1 ħ m a,
    4 * Problem5_9.E1 ħ m a] hT hd hdd x s
  rw [hsum] at key
  exact key

/-- Problem 5.10(b), ground state with the unpaired electron spin up (`groundOrbitals`):
the Slater determinant is an eigenfunction of the three-particle kinetic energy with energy
`6E₁ = 3π²ħ²/(ma²)` (`ground_energy_arithmetic`). Minimality is not formalised. -/
theorem groundState_eigen {ħ m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) (x : Fin 3 → ℝ)
    (s : Fin 3 → Fin 2) :
    kinN ħ m (fun z => slaterDet
        (groundOrbitals (Problem5_9.wellPsiC a 1) (Problem5_9.wellPsiC a 2)) z s) x =
      ((6 * Problem5_9.E1 ħ m a : ℝ) : ℂ) *
        slaterDet (groundOrbitals (Problem5_9.wellPsiC a 1) (Problem5_9.wellPsiC a 2)) x s :=
  ground_orbital_eigen hm ha _ rfl rfl rfl x s

/-- Problem 5.10(b), the second ground-state determinant (`groundOrbitalsDown`, spin assignment
`(↑, ↓, ↓)` in place of `(↑, ↓, ↑)`): the same energy `6E₁`. Together with `groundState_eigen`
these are two ground-state determinants with energy `6E₁`. Linear independence of the two
determinants (needed for the two-fold degeneracy) and minimality of `6E₁` are not formalised. -/
theorem groundStateDown_eigen {ħ m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) (x : Fin 3 → ℝ)
    (s : Fin 3 → Fin 2) :
    kinN ħ m (fun z => slaterDet
        (groundOrbitalsDown (Problem5_9.wellPsiC a 1) (Problem5_9.wellPsiC a 2)) z s) x =
      ((6 * Problem5_9.E1 ħ m a : ℝ) : ℂ) *
        slaterDet (groundOrbitalsDown (Problem5_9.wellPsiC a 1) (Problem5_9.wellPsiC a 2)) x s :=
  ground_orbital_eigen hm ha _ rfl rfl rfl x s

/-- Problem 5.10(b): the all-in-`ψ₁` configuration vanishes: a spatial state `ψ₁` can hold only
two spin states, so a determinant with three spin-orbitals built from `ψ₁` is zero. -/
theorem all_in_psi1_vanishes (ψ₁ : ℝ → ℂ) (σ : Fin 2) (x : Fin 3 → ℝ) (s : Fin 3 → Fin 2) :
    slaterDet ![(ψ₁, 0), (ψ₁, 1), (ψ₁, σ)] x s = 0 := by
  unfold slaterDet
  fin_cases σ
  · apply Matrix.det_zero_of_column_eq (i := 0) (j := 2) (by decide)
    intro k
    unfold spinOrb
    by_cases h : s k = 0 <;> simp [h]
  · apply Matrix.det_zero_of_column_eq (i := 1) (j := 2) (by decide)
    intro k
    unfold spinOrb
    by_cases h : s k = 1 <;> simp [h]

/-- Problem 5.10(b), arithmetic of the ground-state energy: `(1²+1²+2²)E₁ = 6E₁ = 3π²ħ²/(ma²)`
(with `E_n = n² E₁`, `E₁ = π²ħ²/(2ma²)`). The eigen-equation with this energy is
`groundState_eigen`; minimality among antisymmetric states is not formalised. -/
theorem ground_energy_arithmetic (ħ m a : ℝ) (hm : m ≠ 0) (ha : a ≠ 0) :
    (1 ^ 2 + 1 ^ 2 + 2 ^ 2 : ℝ) * Problem5_9.E1 ħ m a = 3 * π ^ 2 * ħ ^ 2 / (m * a ^ 2) := by
  unfold Problem5_9.E1
  field_simp
  ring

/-- Problem 5.10(c): the two-particle singlet pair wave function `Φ(i,j)` of Eq. (5.35):
`ψ₁(xᵢ) ψ₁(xⱼ) (|↑ᵢ↓ⱼ⟩ − |↓ᵢ↑ⱼ⟩)/√2` (spatial `n = 1` pair times the singlet). -/
def pairPhi (g : ℝ → ℂ) (x₁ x₂ : ℝ) (s₁ s₂ : Fin 2) : ℂ :=
  g x₁ * g x₂ * Griffiths.Ch5.singletSpin s₁ s₂

/-- `Φ(i,j)` is antisymmetric under `i ↔ j` (used in Problem 5.10(c)). -/
theorem pairPhi_comm (g : ℝ → ℂ) (x₁ x₂ : ℝ) (s₁ s₂ : Fin 2) :
    pairPhi g x₂ x₁ s₂ s₁ = -pairPhi g x₁ x₂ s₁ s₂ := by
  unfold pairPhi
  rw [Griffiths.Ch5.singlet_isAntiSpin s₁ s₂]
  ring

/-- Problem 5.10(c): the single-particle factor `φ(i) = ψ₂(xᵢ) |↑⟩ᵢ` (n = 2 spin-up state). -/
def phi1 (h : ℝ → ℂ) (x : ℝ) (s : Fin 2) : ℂ := h x * (if s = 0 then 1 else 0)

/-- Problem 5.10(c): the combination
`Φ(1,2) φ(3) − Φ(1,3) φ(2) + Φ(2,3) φ(1)` (before the factor `1/√3`). -/
def threeSum (g h : ℝ → ℂ) (x : Fin 3 → ℝ) (s : Fin 3 → Fin 2) : ℂ :=
  pairPhi g (x 0) (x 1) (s 0) (s 1) * phi1 h (x 2) (s 2)
    - pairPhi g (x 0) (x 2) (s 0) (s 2) * phi1 h (x 1) (s 1)
    + pairPhi g (x 1) (x 2) (s 1) (s 2) * phi1 h (x 0) (s 0)

/-- Problem 5.10(c): the three-particle ground state equals the Slater determinant
`D = slaterDet (ψ₁↑, ψ₁↓, ψ₂↑)` with `D = √2 · threeSum`, i.e. the properly normalized state
`D/√6` equals `(1/√3)·threeSum`, the form stated in the problem. -/
theorem slaterDet_eq_threeSum (g h : ℝ → ℂ) (x : Fin 3 → ℝ) (s : Fin 3 → Fin 2) :
    slaterDet (groundOrbitals g h) x s = ((Real.sqrt 2 : ℝ) : ℂ) * threeSum g h x s := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  unfold slaterDet threeSum
  rw [Matrix.det_fin_three]
  simp only [groundOrbitals, spinOrb, pairPhi, phi1, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  generalize s 0 = s0
  generalize s 1 = s1
  generalize s 2 = s2
  fin_cases s0 <;> fin_cases s1 <;> fin_cases s2 <;>
    simp [Griffiths.Ch5.singletSpin, Griffiths.Ch5.invSqrt2] <;> field_simp <;> ring

/-- Problem 5.10(c): the properly normalized three-particle ground state, `(1/√6) D`, equals
`(1/√3) threeSum`, the form given in the problem. -/
theorem normalized_eq_threeSum (g h : ℝ → ℂ) (x : Fin 3 → ℝ) (s : Fin 3 → Fin 2) :
    ((1 / Real.sqrt 6 : ℝ) : ℂ) * slaterDet (groundOrbitals g h) x s =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) * threeSum g h x s := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)).ne'
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [slaterDet_eq_threeSum, h6]
  push_cast
  field_simp

/-- Problem 5.10(c): `threeSum` is antisymmetric under `1 ↔ 2` (so the state is too). -/
theorem threeSum_swap01 (g h : ℝ → ℂ) (x : Fin 3 → ℝ) (s : Fin 3 → Fin 2) :
    threeSum g h (x ∘ Equiv.swap 0 1) (s ∘ Equiv.swap 0 1) = -threeSum g h x s := by
  unfold threeSum
  simp [Equiv.swap_apply_def]
  linear_combination (phi1 h (x 2) (s 2)) * pairPhi_comm g (x 0) (x 1) (s 0) (s 1)

/-- Problem 5.10(c): `threeSum` is antisymmetric under `2 ↔ 3`. -/
theorem threeSum_swap12 (g h : ℝ → ℂ) (x : Fin 3 → ℝ) (s : Fin 3 → Fin 2) :
    threeSum g h (x ∘ Equiv.swap 1 2) (s ∘ Equiv.swap 1 2) = -threeSum g h x s := by
  unfold threeSum
  simp [Equiv.swap_apply_def]
  linear_combination (phi1 h (x 0) (s 0)) * pairPhi_comm g (x 1) (x 2) (s 1) (s 2)

/-- Problem 5.10(c): `threeSum` is antisymmetric under `3 ↔ 1`. -/
theorem threeSum_swap02 (g h : ℝ → ℂ) (x : Fin 3 → ℝ) (s : Fin 3 → Fin 2) :
    threeSum g h (x ∘ Equiv.swap 0 2) (s ∘ Equiv.swap 0 2) = -threeSum g h x s := by
  unfold threeSum
  simp [Equiv.swap_apply_def]
  linear_combination (phi1 h (x 0) (s 0)) * pairPhi_comm g (x 1) (x 2) (s 1) (s 2)
    - phi1 h (x 1) (s 1) * pairPhi_comm g (x 0) (x 2) (s 0) (s 2)
    + phi1 h (x 2) (s 2) * pairPhi_comm g (x 0) (x 1) (s 0) (s 1)

end Problem5_10b

/-! ### Problem 5.11: the Laughlin wave function -/

namespace Problem5_11

open Finset

/-- The product `∏_{j<k} (z_j − z_k)` over pairs `j < k` (Problem 5.11). -/
def pairProd {N : ℕ} (z : Fin N → ℂ) : ℂ := ∏ j : Fin N, ∏ k ∈ Ioi j, (z j - z k)

/-- The Laughlin wave function (Problem 5.11): `A [∏_{j<k} (z_j − z_k)]^q exp(−½ Σ_k |z_k|²)`,
with `q` a positive odd integer. -/
def laughlin {N : ℕ} (q : ℕ) (A : ℂ) (z : Fin N → ℂ) : ℂ :=
  A * pairProd z ^ q * Complex.exp (-(1 / 2 : ℂ) * ∑ k, ((Complex.normSq (z k) : ℝ) : ℂ))

/-- Vandermonde identity: `∏_{j<k}(z_j − z_k) = (−1)^{Σ_j #{k > j}} det[z_i^j]`. -/
theorem pairProd_eq_det {N : ℕ} (z : Fin N → ℂ) :
    pairProd z = (-1 : ℂ) ^ (∑ j : Fin N, (Ioi j).card) * Matrix.det (Matrix.vandermonde z) := by
  have h : ∀ j : Fin N, ∏ k ∈ Ioi j, (z j - z k) =
      (-1 : ℂ) ^ (Ioi j).card * ∏ k ∈ Ioi j, (z k - z j) := by
    intro j
    have e : ∏ k ∈ Ioi j, (z j - z k) = ∏ k ∈ Ioi j, ((-1 : ℂ) * (z k - z j)) :=
      Finset.prod_congr rfl fun k _ => by ring
    rw [e, Finset.prod_mul_distrib, Finset.prod_const]
  unfold pairProd
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Matrix.det_vandermonde]

/-- A permutation of the arguments multiplies `∏_{j<k}(z_j − z_k)` by its sign. -/
theorem pairProd_comp_perm {N : ℕ} (z : Fin N → ℂ) (τ : Equiv.Perm (Fin N)) :
    pairProd (z ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * pairProd z := by
  rw [pairProd_eq_det, pairProd_eq_det]
  have hV : Matrix.vandermonde (z ∘ τ) = (Matrix.vandermonde z).submatrix τ id := by
    ext i j
    rfl
  rw [hV, Matrix.det_permute]
  ring

/-- Problem 5.11(a): for odd `q`, the Laughlin wave function is antisymmetric under the
exchange of any two particles (`z_i ↔ z_j`, `i ≠ j`); the Gaussian factor is symmetric. -/
theorem laughlin_antisymm {N : ℕ} {q : ℕ} (hq : Odd q) (A : ℂ) (z : Fin N → ℂ)
    (i j : Fin N) (hij : i ≠ j) :
    laughlin q A (z ∘ Equiv.swap i j) = -laughlin q A z := by
  unfold laughlin
  have hsum : ∑ k, ((Complex.normSq ((z ∘ Equiv.swap i j) k) : ℝ) : ℂ) =
      ∑ k, ((Complex.normSq (z k) : ℝ) : ℂ) :=
    Equiv.sum_comp (Equiv.swap i j) (fun k => ((Complex.normSq (z k) : ℝ) : ℂ))
  rw [hsum, pairProd_comp_perm, Equiv.Perm.sign_swap hij]
  push_cast
  rw [mul_pow, Odd.neg_one_pow hq]
  ring

/-- Problem 5.11(b): for `q = 1` the Laughlin wave function is a single Slater determinant of the
lowest-Landau-level orbitals `φ_m(w) = w^m e^{−|w|²/2}`, `m = 0, …, N−1` (the occupied
single-particle states). -/
def llOrb (m : ℕ) (w : ℂ) : ℂ :=
  w ^ m * Complex.exp (-(1 / 2 : ℂ) * ((Complex.normSq w : ℝ) : ℂ))

/-- The `N`-particle Slater determinant of the orbitals `llOrb 0, …, llOrb (N−1)`. -/
def llSlater (N : ℕ) (z : Fin N → ℂ) : ℂ :=
  Matrix.det (Matrix.of fun (i j : Fin N) => llOrb (j : ℕ) (z i))

/-- Problem 5.11(b), general `N`: `ψ_{q=1} = A (−1)^{Σ} · det[φ_j(z_i)]`, a single Slater
determinant of the lowest-Landau-level orbitals. -/
theorem laughlin_q1_eq_slater {N : ℕ} (A : ℂ) (z : Fin N → ℂ) :
    laughlin 1 A z = A * (-1 : ℂ) ^ (∑ j : Fin N, (Ioi j).card) * llSlater N z := by
  unfold laughlin llSlater
  have hexp : Complex.exp (-(1 / 2 : ℂ) * ∑ k, ((Complex.normSq (z k) : ℝ) : ℂ)) =
      ∏ k, Complex.exp (-(1 / 2 : ℂ) * ((Complex.normSq (z k) : ℝ) : ℂ)) := by
    rw [Finset.mul_sum, Complex.exp_sum]
  have hM : (Matrix.of fun (i j : Fin N) => llOrb (j : ℕ) (z i)) =
      Matrix.diagonal (fun i => Complex.exp (-(1 / 2 : ℂ) * ((Complex.normSq (z i) : ℝ) : ℂ))) *
        Matrix.vandermonde z := by
    ext i j
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
    unfold llOrb
    ring
  rw [pow_one, pairProd_eq_det, hexp, hM, Matrix.det_mul, Matrix.det_diagonal]
  ring

/-- Problem 5.11(b) for `N = 3`: the occupied single-particle states are the three lowest
Landau-level orbitals `φ₀, φ₁, φ₂` (angular momenta `m = 0, 1, 2`), and
`ψ = −A det[φ_m(z_i)]` — a single Slater determinant, so the particles are non-interacting. -/
theorem laughlin_q1_three (A : ℂ) (z : Fin 3 → ℂ) :
    laughlin 1 A z = -A * llSlater 3 z := by
  rw [laughlin_q1_eq_slater]
  have hK : (∑ j : Fin 3, (Ioi j).card) = 3 := by decide
  rw [hK]
  ring

/-- Two-particle Slater determinant of the orbitals `llOrb a`, `llOrb b` (Problem 5.11(c)). -/
def slater2 (a b : ℕ) (z : Fin 2 → ℂ) : ℂ :=
  Matrix.det !![llOrb a (z 0), llOrb b (z 0); llOrb a (z 1), llOrb b (z 1)]

/-- For two particles `∏_{j<k}(z_j − z_k) = z₁ − z₂`. -/
theorem pairProd_two (z : Fin 2 → ℂ) : pairProd z = z 0 - z 1 := by
  have h0 : Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Ioi (1 : Fin 2) = ∅ := by decide
  unfold pairProd
  rw [Fin.prod_univ_two, h0, h1]
  simp

/-- Problem 5.11(c): for `q = 3`, `N = 2`, the Laughlin wave function is a sum of two Slater
determinants: `(z₁ − z₂)³ e^{…} = D(3,0) − 3 D(2,1)`, with `D(a,b)` the Slater determinant of
the orbitals `φ_a, φ_b`. -/
theorem laughlin_q3_two (A : ℂ) (z : Fin 2 → ℂ) :
    laughlin 3 A z = A * (slater2 3 0 z - 3 * slater2 2 1 z) := by
  unfold laughlin slater2 llOrb
  rw [pairProd_two, Fin.sum_univ_two, mul_add, Complex.exp_add, Matrix.det_fin_two_of,
    Matrix.det_fin_two_of]
  ring

end Problem5_11

end Griffiths.Ch5
