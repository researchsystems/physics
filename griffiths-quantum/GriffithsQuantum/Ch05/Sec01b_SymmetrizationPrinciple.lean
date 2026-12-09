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
* Problems 5.8, 5.9, 5.10 and 5.11 (the constructions, symmetry checks, explicit
  computations and the Laughlin wave function that the book asks for).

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

/-- Spin-½ singlet `(↑↓ − ↓↑)/√2` (Griffiths Eq. 4.175), as the coefficient `χ s t` of
`|s⟩|t⟩` (`0 = ↑`, `1 = ↓`). -/
def singletSpin : Fin 2 → Fin 2 → ℂ := ![![0, invSqrt2], ![-invSqrt2, 0]]

/-- Spin-½ triplet `|1, 1⟩ = ↑↑` (Griffiths Eq. 4.176). -/
def triplet1Spin : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![0, 0]]

/-- Spin-½ triplet `|1, 0⟩ = (↑↓ + ↓↑)/√2` (Griffiths Eq. 4.176). -/
def triplet0Spin : Fin 2 → Fin 2 → ℂ := ![![0, invSqrt2], ![invSqrt2, 0]]

/-- Spin-½ triplet `|1, −1⟩ = ↓↓` (Griffiths Eq. 4.176). -/
def tripletM1Spin : Fin 2 → Fin 2 → ℂ := ![![0, 0], ![0, 1]]

/-- A two-particle spin state is symmetric under exchange of the two spins. -/
def IsSymSpin {n : ℕ} (χ : Fin n → Fin n → ℂ) : Prop := ∀ s t, χ t s = χ s t

/-- A two-particle spin state is antisymmetric under exchange of the two spins. -/
def IsAntiSpin {n : ℕ} (χ : Fin n → Fin n → ℂ) : Prop := ∀ s t, χ t s = -χ s t

/-- Griffiths §5.1.3: the singlet combination is antisymmetric under exchange
(text following Eq. 5.29, from Eq. 4.175). -/
theorem singlet_isAntiSpin : IsAntiSpin singletSpin := by
  intro s t
  fin_cases s <;> fin_cases t <;> simp [singletSpin]

/-- Griffiths §5.1.3: the three triplet states are symmetric under exchange of the spins
(text following Eq. 5.29, from Eq. 4.176). -/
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

theorem pd1_exchange (k : Fin 3) (Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) :
    pd1 k (exchangeOp (Fin 3 → ℝ) Ψ) = exchangeOp (Fin 3 → ℝ) (pd2 k Ψ) := rfl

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

/-! ### Problem 5.8: three-particle states (distinguishable, bosons, fermions) -/

namespace Problem5_8

variable {X : Type*}

/-- Problem 5.8(a): three distinguishable particles in orbitals `f 0 = ψ_a`, `f 1 = ψ_b`,
`f 2 = ψ_c`: the product `ψ_a(x₁) ψ_b(x₂) ψ_c(x₃)`. -/
def distinguishable (f : Fin 3 → X → ℂ) (x : Fin 3 → X) : ℂ :=
  f 0 (x 0) * f 1 (x 1) * f 2 (x 2)

/-- The product term `∏ᵢ f_{σ(i)}(xᵢ)` for a labelling permutation `σ` of the orbitals. -/
def prodTerm (f : Fin 3 → X → ℂ) (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → X) : ℂ :=
  ∏ i, f (σ i) (x i)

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

/-- Problem 5.8(a)-(c) normalization, statement only. For orthonormal orbitals on `ℝ`
(`∫ conj(f a y) f b y dy = δ_{ab}`), the state `fermionState f` has unit norm in `L²(ℝ³)`.
The integral identity is not proved here (requires Fubini on `Fin 3 → ℝ` for products of
orbitals; the discrete analogue is the same calculation). -/
def fermionNormalization_statement : Prop :=
  ∀ f : Fin 3 → ℝ → ℂ,
    (∀ a b : Fin 3, ∫ y : ℝ, (starRingEnd ℂ) (f a y) * f b y = if a = b then 1 else 0) →
      ∫ x : Fin 3 → ℝ, ‖fermionState f x‖ ^ 2 = 1

end Problem5_8

end Griffiths.Ch5
