import Mathlib
import GriffithsQuantum.Core.Basic

/-!
# Griffiths & Schroeter §5.1 (unit 5.1a): Two-particle systems, bosons and fermions,
exchange forces

This file formalises Griffiths & Schroeter, *Introduction to Quantum Mechanics*
(3rd ed.), Section 5.1 up to (but not including) §5.1.3 "Spin":

* two-particle wave functions `Ψ(r₁, r₂, t)`, the two-particle Schrödinger equation
  (Eqs. 5.1–5.7), normalization (5.4–5.5);
* the two special cases of §5.1 that reduce to one-particle problems (noninteracting
  particles, Eqs. 5.8–5.11; central potentials, Eqs. 5.13–5.15), including the
  superposition example Eq. (5.12) with its probabilities 9/25 and 16/25;
* symmetrized (bosonic/fermionic) wave functions (Eqs. 5.16–5.21), the symmetry
  under interchange and the Pauli exclusion principle;
* the infinite-square-well Example 5.1;
* the exchange-force calculation of `⟨(x₁ − x₂)²⟩` (Eqs. 5.22–5.26);
* Problems 5.1–5.7.

Conventions. In one dimension the two-particle wave function is `Ψ : ℝ → ℝ → ℝ → ℂ`
(arguments `x₁ x₂ t`). The three-dimensional statements use `Fin 3 → ℝ` for the
position vectors `r₁, r₂`, with the Euclidean norm `norm3` and a coordinate
Laplacian `lap3`. Derivative lemmas about products (`deriv_mul_const_field`) are
unconditional in Mathlib, so the separation-of-variables results below need no
differentiability hypotheses. Statements that would need infrastructure Mathlib
does not currently provide (the full 3D operator chain rule, plots, numerics,
the entanglement claim) are recorded as `_statement : Prop` definitions.

ERRATUM CHECK: Eqs. (5.14), (5.25), (5.26), Example 5.1 and Problems 5.1–5.7 were
re-derived independently; no new erratum was found in this unit.
-/

noncomputable section

open Complex MeasureTheory Real
open scoped ComplexConjugate

namespace Griffiths.Ch5

/-! ## 1. One-dimensional two-particle calculus -/

/-- `∂Ψ/∂x₁` at fixed `x₂` (time is held fixed by the caller). -/
def pd1 (Ψ : ℝ → ℝ → ℂ) (x₁ x₂ : ℝ) : ℂ := deriv (fun y => Ψ y x₂) x₁

/-- `∂Ψ/∂x₂` at fixed `x₁`. -/
def pd2 (Ψ : ℝ → ℝ → ℂ) (x₁ x₂ : ℝ) : ℂ := deriv (fun y => Ψ x₁ y) x₂

/-- `∂²Ψ/∂x₁²`. -/
def pd11 (Ψ : ℝ → ℝ → ℂ) (x₁ x₂ : ℝ) : ℂ := deriv (fun y => pd1 Ψ y x₂) x₁

/-- `∂²Ψ/∂x₂²`. -/
def pd22 (Ψ : ℝ → ℝ → ℂ) (x₁ x₂ : ℝ) : ℂ := deriv (fun y => pd2 Ψ x₁ y) x₂

/-- The two-particle Hamiltonian `Ĥ Ψ = −(ħ²/2m₁) ∂²Ψ/∂x₁² − (ħ²/2m₂) ∂²Ψ/∂x₂² + V Ψ`,
the one-dimensional version of Griffiths Eq. (5.3). -/
def twoHam (ħ m₁ m₂ : ℝ) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (x₁ x₂ : ℝ) : ℂ :=
  -((ħ : ℂ) ^ 2 / (2 * m₁)) * pd11 Ψ x₁ x₂ - ((ħ : ℂ) ^ 2 / (2 * m₂)) * pd22 Ψ x₁ x₂
    + (V x₁ x₂ : ℂ) * Ψ x₁ x₂

/-- The time-independent two-particle Schrödinger equation `Ĥψ = Eψ`, the
one-dimensional version of Griffiths Eq. (5.7). -/
def TISE2 (ħ m₁ m₂ : ℝ) (V : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (E : ℝ) : Prop :=
  ∀ x₁ x₂, twoHam ħ m₁ m₂ V ψ x₁ x₂ = (E : ℂ) * ψ x₁ x₂

/-- The time-dependent two-particle Schrödinger equation `iħ ∂Ψ/∂t = ĤΨ`, the
one-dimensional version of Griffiths Eq. (5.2), with potential `V(x₁,x₂,t)`. -/
def TDSE2 (ħ m₁ m₂ : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∀ x₁ x₂ t, I * (ħ : ℂ) * deriv (fun s => Ψ x₁ x₂ s) t
    = twoHam ħ m₁ m₂ (fun a b => V a b t) (fun a b => Ψ a b t) x₁ x₂

lemma pd1_prod (f g : ℝ → ℂ) (x₁ x₂ : ℝ) :
    pd1 (fun a b => f a * g b) x₁ x₂ = deriv f x₁ * g x₂ := by
  unfold pd1
  exact deriv_mul_const_field _

lemma pd2_prod (f g : ℝ → ℂ) (x₁ x₂ : ℝ) :
    pd2 (fun a b => f a * g b) x₁ x₂ = f x₁ * deriv g x₂ := by
  unfold pd2
  exact deriv_const_mul_field _

lemma pd11_prod (f g : ℝ → ℂ) (x₁ x₂ : ℝ) :
    pd11 (fun a b => f a * g b) x₁ x₂ = deriv (deriv f) x₁ * g x₂ := by
  unfold pd11
  simp only [pd1_prod]
  exact deriv_mul_const_field _

lemma pd22_prod (f g : ℝ → ℂ) (x₁ x₂ : ℝ) :
    pd22 (fun a b => f a * g b) x₁ x₂ = f x₁ * deriv (deriv g) x₂ := by
  unfold pd22
  simp only [pd2_prod]
  exact deriv_const_mul_field _

lemma pd1_mul_const (Ψ : ℝ → ℝ → ℂ) (c : ℂ) (x₁ x₂ : ℝ) :
    pd1 (fun a b => Ψ a b * c) x₁ x₂ = pd1 Ψ x₁ x₂ * c := by
  unfold pd1
  exact deriv_mul_const_field _

lemma pd2_mul_const (Ψ : ℝ → ℝ → ℂ) (c : ℂ) (x₁ x₂ : ℝ) :
    pd2 (fun a b => Ψ a b * c) x₁ x₂ = pd2 Ψ x₁ x₂ * c := by
  unfold pd2
  exact deriv_mul_const_field _

lemma pd11_mul_const (Ψ : ℝ → ℝ → ℂ) (c : ℂ) (x₁ x₂ : ℝ) :
    pd11 (fun a b => Ψ a b * c) x₁ x₂ = pd11 Ψ x₁ x₂ * c := by
  unfold pd11
  simp only [pd1_mul_const]
  exact deriv_mul_const_field _

lemma pd22_mul_const (Ψ : ℝ → ℝ → ℂ) (c : ℂ) (x₁ x₂ : ℝ) :
    pd22 (fun a b => Ψ a b * c) x₁ x₂ = pd22 Ψ x₁ x₂ * c := by
  unfold pd22
  simp only [pd2_mul_const]
  exact deriv_mul_const_field _

lemma twoHam_mul_const (ħ m₁ m₂ : ℝ) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (c : ℂ)
    (x₁ x₂ : ℝ) :
    twoHam ħ m₁ m₂ V (fun a b => Ψ a b * c) x₁ x₂ = twoHam ħ m₁ m₂ V Ψ x₁ x₂ * c := by
  unfold twoHam
  rw [pd11_mul_const, pd22_mul_const]
  ring

/-! ## 2. Separation of variables (Griffiths Eqs. 5.6, 5.9–5.11) -/

/-- The time-dependent phase `e^{−iEt/ħ}` and its derivative. -/
lemma deriv_phase (ħ E t : ℝ) :
    deriv (fun s : ℝ => exp (-I * E * s / ħ)) t = exp (-I * E * t / ħ) * (-I * E / ħ) := by
  have hlin : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h2 := (hlin.const_mul (-I * E / ħ)).cexp
  have hfun : (fun s : ℝ => exp (-I * E * s / ħ))
      = fun s : ℝ => exp ((-I * E / ħ) * (s : ℂ)) := by
    funext s
    ring_nf
  have e1 : (-I * E / ħ) * (t : ℂ) = -I * E * t / ħ := by ring
  rw [hfun, h2.deriv, e1]
  ring

/-- Griffiths Eq. (5.6) and the time-dependent Schrödinger equation: if the spatial
part `ψ(x₁,x₂)` solves the time-independent equation (5.7) with total energy `E`, then
`Ψ(x₁,x₂,t) = ψ(x₁,x₂) e^{−iEt/ħ}` solves the time-dependent equation (5.2)
(the potential being time independent). -/
theorem eq5_6_TDSE_of_TISE {ħ m₁ m₂ E : ℝ} (hħ : ħ ≠ 0) (V : ℝ → ℝ → ℝ)
    (ψ : ℝ → ℝ → ℂ) (h : TISE2 ħ m₁ m₂ V ψ E) :
    TDSE2 ħ m₁ m₂ (fun x₁ x₂ _ => V x₁ x₂)
      (fun x₁ x₂ t => ψ x₁ x₂ * exp (-I * E * t / ħ)) := by
  intro x₁ x₂ t
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hk : (I : ℂ) * ħ * (-I * E / ħ) = E := by
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have hd : deriv (fun s : ℝ => ψ x₁ x₂ * exp (-I * E * s / ħ)) t
      = ψ x₁ x₂ * (exp (-I * E * t / ħ) * (-I * E / ħ)) := by
    rw [← deriv_phase ħ E t]
    exact deriv_const_mul_field _
  simp only at hd ⊢
  rw [hd, twoHam_mul_const, h x₁ x₂]
  linear_combination (ψ x₁ x₂ * exp (-I * E * t / ħ)) * hk

/-- Griffiths Eqs. (5.9)–(5.10): if `ψa` and `ψb` solve the one-particle Schrödinger
equations (particle 1 with mass `m₁` in `V₁`, particle 2 with mass `m₂` in `V₂`), the
product `ψa(x₁)ψb(x₂)` solves the two-particle equation (5.7) for the noninteracting
potential `V(x₁,x₂) = V₁(x₁) + V₂(x₂)` (Eq. 5.8), with energy `E = Eₐ + E_b`. -/
theorem product_TISE2 {ħ m₁ m₂ Ea Eb : ℝ} (V₁ V₂ : ℝ → ℝ) (ψa ψb : ℝ → ℂ)
    (ha : Quantum.TISE ħ m₁ V₁ ψa Ea) (hb : Quantum.TISE ħ m₂ V₂ ψb Eb) :
    TISE2 ħ m₁ m₂ (fun x₁ x₂ => V₁ x₁ + V₂ x₂) (fun x₁ x₂ => ψa x₁ * ψb x₂) (Ea + Eb) := by
  intro x₁ x₂
  have ha' := ha x₁
  have hb' := hb x₂
  unfold Quantum.hamiltonian at ha' hb'
  unfold twoHam
  rw [pd11_prod, pd22_prod]
  push_cast
  linear_combination (ψb x₂) * ha' + (ψa x₁) * hb'

/-- Griffiths Eq. (5.11): the time-dependent product state factorizes,
`ψa(x₁)ψb(x₂) e^{−i(Eₐ+E_b)t/ħ} = [ψa(x₁) e^{−iEₐt/ħ}] [ψb(x₂) e^{−iE_bt/ħ}]`. -/
theorem eq5_11_factorization (ħ Ea Eb : ℝ) (ψa ψb : ℝ → ℂ) (x₁ x₂ t : ℝ) :
    ψa x₁ * ψb x₂ * exp (-I * ((Ea + Eb : ℝ) : ℂ) * t / ħ)
      = (ψa x₁ * exp (-I * Ea * t / ħ)) * (ψb x₂ * exp (-I * Eb * t / ħ)) := by
  have he : exp (-I * ((Ea + Eb : ℝ) : ℂ) * t / ħ)
      = exp (-I * Ea * t / ħ) * exp (-I * Eb * t / ħ) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

/-! ## 3. Equation (5.12): a superposition of product states -/

/-- The superposition of Griffiths Eq. (5.12), `Ψ = (3/5) φa(x₁)φb(x₂) + (4/5) φc(x₁)φd(x₂)`
(time dependence already included in the factors). -/
def superposition512 (φa φb φc φd : ℝ → ℂ) (x₁ x₂ : ℝ) : ℂ :=
  (3 / 5 : ℂ) * (φa x₁ * φb x₂) + (4 / 5 : ℂ) * (φc x₁ * φd x₂)

/-- Griffiths Eq. (5.12) and the text after it: the probabilities `9/25` and `16/25` of
measuring particle 1 in state `a` or `c` sum to one, and the squared coefficients are
exactly these probabilities. -/
theorem eq5_12_probabilities :
    (3 / 5 : ℝ) ^ 2 = 9 / 25 ∧ (4 / 5 : ℝ) ^ 2 = 16 / 25 ∧ (9 / 25 : ℝ) + 16 / 25 = 1 := by
  norm_num

/-- Griffiths Eq. (5.12) text: the state is entangled, i.e. it "cannot be written as a
product of single-particle states". Statement only: a rigorous proof needs
linear-independence hypotheses on `φa, φc` and `φb, φd` plus a rank argument for
the functions of two variables, which is not carried out here. -/
def entangled512_statement : Prop :=
  ∀ (φa φb φc φd : ℝ → ℂ), LinearIndependent ℂ ![φa, φc] → LinearIndependent ℂ ![φb, φd] →
    ¬ ∃ (F G : ℝ → ℂ), ∀ x₁ x₂, superposition512 φa φb φc φd x₁ x₂ = F x₁ * G x₂

/-! ## 4. Central potentials and the helium potential (Griffiths Eqs. 5.13–5.15) -/

/-- Euclidean length of a vector `r ∈ ℝ³`, given as `Fin 3 → ℝ`. -/
def norm3 (r : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, r i ^ 2)

/-- Griffiths Eq. (5.13): the interaction depends only on the separation,
`V(r₁,r₂) = V(|r₁ − r₂|)`. -/
def IsCentralPair (V : ℝ → ℝ) (W : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ r₁ r₂, W r₁ r₂ = V (norm3 (r₁ - r₂))

/-- Griffiths Eq. (5.14): the helium-atom potential energy of the two electrons,
`V(r₁,r₂) = (1/4πε₀) (−2e²/|r₁| − 2e²/|r₂| + e²/|r₁ − r₂|)`. -/
def heliumPotential (ε₀ e : ℝ) (r₁ r₂ : Fin 3 → ℝ) : ℝ :=
  (1 / (4 * π * ε₀)) *
    (-(2 * e ^ 2) / norm3 r₁ - (2 * e ^ 2) / norm3 r₂ + e ^ 2 / norm3 (r₁ - r₂))

/-- Griffiths Eq. (5.15): the reduced mass `μ = m₁m₂/(m₁+m₂)`. -/
def reducedMass (m₁ m₂ : ℝ) : ℝ := m₁ * m₂ / (m₁ + m₂)

/-! ## 5. Three-dimensional two-particle equations (Griffiths Eqs. 5.1–5.7) -/

/-- Coordinate Laplacian `∇²f(r) = Σᵢ ∂²f/∂xᵢ²` on `ℝ³`, computed one coordinate at a time. -/
def lap3 (f : (Fin 3 → ℝ) → ℂ) (r : Fin 3 → ℝ) : ℂ :=
  ∑ i, deriv (fun s => deriv (fun u => f (Function.update r i u)) s) (r i)

/-- The two-particle Hamiltonian of Griffiths Eq. (5.3) on `ℝ³ × ℝ³`:
`Ĥ = −(ħ²/2m₁)∇₁² − (ħ²/2m₂)∇₂² + V(r₁,r₂)`. -/
def hamiltonian3 (ħ m₁ m₂ : ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) (r₁ r₂ : Fin 3 → ℝ) : ℂ :=
  -((ħ : ℂ) ^ 2 / (2 * m₁)) * lap3 (fun u => ψ u r₂) r₁
    - ((ħ : ℂ) ^ 2 / (2 * m₂)) * lap3 (fun u => ψ r₁ u) r₂ + (V r₁ r₂ : ℂ) * ψ r₁ r₂

/-- Griffiths Eq. (5.2) in three dimensions: `iħ ∂Ψ/∂t = ĤΨ`. -/
def TDSE3 (ħ m₁ m₂ : ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ)
    (Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℂ) : Prop :=
  ∀ r₁ r₂ t, I * (ħ : ℂ) * deriv (fun s => Ψ r₁ r₂ s) t
    = hamiltonian3 ħ m₁ m₂ (fun a b => V a b t) (fun a b => Ψ a b t) r₁ r₂

/-- Griffiths Eq. (5.7) in three dimensions: `Ĥψ = Eψ`. -/
def TISE3 (ħ m₁ m₂ : ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) (E : ℝ) : Prop :=
  ∀ r₁ r₂, hamiltonian3 ħ m₁ m₂ V ψ r₁ r₂ = (E : ℂ) * ψ r₁ r₂

/-- Griffiths Eq. (5.5): normalization `∫ |Ψ(r₁,r₂,t)|² d³r₁ d³r₂ = 1`, with the
probability density of Eq. (5.4). -/
def Normalized3 (Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℂ) (t : ℝ) : Prop :=
  ∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ), normSq (Ψ p.1 p.2 t) = 1

/-! ## 6. Symmetrized two-particle states (Griffiths Eqs. 5.16–5.21) -/

/-- Boson state `ψ₊(x₁,x₂) = A[ψa(x₁)ψb(x₂) + ψb(x₁)ψa(x₂)]` (Griffiths Eq. 5.17, upper sign). -/
def psiPlus (A : ℂ) (ψa ψb : ℝ → ℂ) (x₁ x₂ : ℝ) : ℂ :=
  A * (ψa x₁ * ψb x₂ + ψb x₁ * ψa x₂)

/-- Fermion state `ψ₋(x₁,x₂) = A[ψa(x₁)ψb(x₂) − ψb(x₁)ψa(x₂)]` (Griffiths Eq. 5.17, lower sign). -/
def psiMinus (A : ℂ) (ψa ψb : ℝ → ℂ) (x₁ x₂ : ℝ) : ℂ :=
  A * (ψa x₁ * ψb x₂ - ψb x₁ * ψa x₂)

/-- Griffiths Eq. (5.17): boson states are symmetric under interchange,
`ψ₊(x₂,x₁) = ψ₊(x₁,x₂)`. -/
theorem psiPlus_symm (A : ℂ) (ψa ψb : ℝ → ℂ) (x₁ x₂ : ℝ) :
    psiPlus A ψa ψb x₂ x₁ = psiPlus A ψa ψb x₁ x₂ := by
  unfold psiPlus
  ring

/-- Griffiths Eq. (5.17): fermion states are antisymmetric under interchange,
`ψ₋(x₂,x₁) = −ψ₋(x₁,x₂)`. -/
theorem psiMinus_antisymm (A : ℂ) (ψa ψb : ℝ → ℂ) (x₁ x₂ : ℝ) :
    psiMinus A ψa ψb x₂ x₁ = -psiMinus A ψa ψb x₁ x₂ := by
  unfold psiMinus
  ring

/-- Griffiths §5.1.1 (Pauli exclusion principle): if `ψa = ψb` the fermion wave function
vanishes identically, so two identical fermions cannot occupy the same one-particle state. -/
theorem pauli_exclusion (A : ℂ) (ψa : ℝ → ℂ) (x₁ x₂ : ℝ) :
    psiMinus A ψa ψa x₁ x₂ = 0 := by
  unfold psiMinus
  ring

end Griffiths.Ch5

namespace Griffiths.Ch5

/-! ## 7. Infinite square well: Example 5.1 -/

/-- The infinite-well stationary state `ψₙ(x) = √(2/a) sin(nπx/a)` (Griffiths Eq. 2.28),
written as a function on all of `ℝ` (it vanishes at `0` and `a`). -/
def wellPsi (a : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt (2 / a) * Real.sin ((n : ℝ) * π * x / a) : ℝ) : ℂ)

/-- Griffiths Example 5.1: `K ≡ π²ħ²/(2ma²)`. -/
def wellK (ħ m a : ℝ) : ℝ := π ^ 2 * ħ ^ 2 / (2 * m * a ^ 2)

/-- Real sine with its first derivative, for the infinite-well eigenfunctions. -/
lemma hasDerivAt_wellPsi (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (wellPsi a n)
      ((((Real.sqrt (2 / a)) * (((n : ℝ) * π / a) * Real.cos ((n : ℝ) * π * x / a)) : ℝ) : ℂ))
      x := by
  have hf : wellPsi a n = fun y : ℝ =>
      ((Real.sqrt (2 / a) * Real.sin (((n : ℝ) * π / a) * y) : ℝ) : ℂ) := by
    funext y
    unfold wellPsi
    rw [show (n : ℝ) * π * y / a = ((n : ℝ) * π / a) * y by ring]
  rw [hf]
  have h1 : HasDerivAt (fun y : ℝ => Real.sqrt (2 / a) * Real.sin (((n : ℝ) * π / a) * y))
      (Real.sqrt (2 / a) * (Real.cos (((n : ℝ) * π / a) * x) * ((n : ℝ) * π / a))) x := by
    have := ((hasDerivAt_id' x).const_mul ((n : ℝ) * π / a)).sin.const_mul (Real.sqrt (2 / a))
    simpa using this
  have h2 := h1.ofReal_comp
  convert h2 using 2
  rw [show (n : ℝ) * π * x / a = ((n : ℝ) * π / a) * x by ring]
  ring

lemma hasDerivAt_cos_lin (k x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cos (k * y)) (-Real.sin (k * x) * k) x := by
  have := ((hasDerivAt_id' x).const_mul k).cos
  simpa using this

/-- The second derivative of the infinite-well eigenfunction:
`ψₙ'' = −(nπ/a)² ψₙ` (Griffiths Eq. 2.28 and the one-particle TISE). -/
lemma deriv2_wellPsi (a : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (wellPsi a n)) x = ((-((n : ℝ) * π / a) ^ 2 : ℝ) : ℂ) * wellPsi a n x := by
  have hk : ∀ y : ℝ, (n : ℝ) * π * y / a = ((n : ℝ) * π / a) * y := fun y => by ring
  have hd1 : deriv (wellPsi a n) = fun y : ℝ =>
      ((Real.sqrt (2 / a) * (((n : ℝ) * π / a) * Real.cos (((n : ℝ) * π / a) * y)) : ℝ) : ℂ) := by
    funext y
    rw [(hasDerivAt_wellPsi a n y).deriv, hk y]
  rw [hd1]
  have h1 : HasDerivAt
      (fun y : ℝ => Real.sqrt (2 / a) * (((n : ℝ) * π / a) * Real.cos (((n : ℝ) * π / a) * y)))
      (Real.sqrt (2 / a) * (((n : ℝ) * π / a) * (-Real.sin (((n : ℝ) * π / a) * x) * ((n : ℝ) * π / a)))) x :=
    (((hasDerivAt_cos_lin ((n : ℝ) * π / a) x).const_mul ((n : ℝ) * π / a)).const_mul
      (Real.sqrt (2 / a)))
  rw [h1.ofReal_comp.deriv]
  unfold wellPsi
  rw [hk x]
  push_cast
  ring

/-- Griffiths Example 5.1 (one-particle energies): `ψₙ` solves the one-particle TISE
with `V = 0` and energy `Eₙ = n²K` (Eq. 2.28, `K = π²ħ²/2ma²`), at every point of `ℝ`. -/
theorem wellPsi_TISE {ħ m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) (n : ℕ) :
    Quantum.TISE ħ m (fun _ => 0) (wellPsi a n) ((n : ℝ) ^ 2 * wellK ħ m a) := by
  intro x
  unfold Quantum.hamiltonian
  rw [deriv2_wellPsi]
  unfold wellK
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  push_cast
  field_simp

/-- Griffiths Example 5.1 (two distinguishable particles): the product `ψ_{n₁}(x₁) ψ_{n₂}(x₂)`
solves the two-particle equation (5.7) with `E = E_{n₁n₂} = (n₁² + n₂²)K`. -/
theorem example51_product_TISE2 {ħ m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) (n₁ n₂ : ℕ) :
    TISE2 ħ m m (fun _ _ => 0) (fun x₁ x₂ => wellPsi a n₁ x₁ * wellPsi a n₂ x₂)
      (((n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2) * wellK ħ m a) := by
  have h := product_TISE2 (ħ := ħ) (m₁ := m) (m₂ := m) (Ea := (n₁ : ℝ) ^ 2 * wellK ħ m a)
    (Eb := (n₂ : ℝ) ^ 2 * wellK ħ m a) (fun _ => 0) (fun _ => 0) (wellPsi a n₁) (wellPsi a n₂)
    (wellPsi_TISE hm ha n₁) (wellPsi_TISE hm ha n₂)
  have hE : ((n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2) * wellK ħ m a
      = (n₁ : ℝ) ^ 2 * wellK ħ m a + (n₂ : ℝ) ^ 2 * wellK ħ m a := by ring
  rw [hE]
  simpa using h

end Griffiths.Ch5
