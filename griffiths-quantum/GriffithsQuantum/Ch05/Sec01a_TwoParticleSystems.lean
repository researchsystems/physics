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
Laplacian `lap3`. Dimensions. The one-dimensional statements (Eqs. 5.6, 5.9–5.11, Example 5.1, the exchange
calculation of Eqs. 5.22–5.26, and Problems 5.4–5.7) are 1D. The separation results Eqs.
5.6 and 5.9–5.11 are sufficiency statements only (a product of solutions solves the
equation); the converse (dividing through) is not formalised. The three-dimensional
definitions `hamiltonian3`, `TDSE3`, `TISE3`, `Normalized3`, `lap3` and `IsCentralPair`
are definitions only, not used in any theorem. Statements that would need infrastructure
Mathlib does not currently provide (the full 3D operator chain rule, plots, numerics) are
recorded as `_statement : Prop` definitions or are not formalised; see the coverage report.

Erratum candidates in this unit: the printed Problem 5.6 refers to `ψₙ` as Eq. (2.28),
which is `ka = nπ`; `ψₙ` is Eq. (2.31).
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

/-- Arithmetic behind Griffiths Eq. (5.12) and the text after it: `(3/5)² = 9/25`,
`(4/5)² = 16/25` and `9/25 + 16/25 = 1`. This is only the arithmetic of the coefficients;
the physical claim that these are the energy-measurement probabilities of particle 1 is
not derived here. The entanglement claim is `entangled512` below. -/
theorem eq5_12_probabilities :
    (3 / 5 : ℝ) ^ 2 = 9 / 25 ∧ (4 / 5 : ℝ) ^ 2 = 16 / 25 ∧ (9 / 25 : ℝ) + 16 / 25 = 1 := by
  norm_num

/-- Griffiths Eq. (5.12) text: the state is entangled, i.e. it "cannot be written as a
product of single-particle states". For linearly independent pairs `φa, φc` and `φb, φd`,
the superposition `(3/5) φa(x₁)φb(x₂) + (4/5) φc(x₁)φd(x₂)` is not of the form `F(x₁)G(x₂)`.
Proved as `entangled512` below. -/
def entangled512_statement : Prop :=
  ∀ (φa φb φc φd : ℝ → ℂ), LinearIndependent ℂ ![φa, φc] → LinearIndependent ℂ ![φb, φd] →
    ¬ ∃ (F G : ℝ → ℂ), ∀ x₁ x₂, superposition512 φa φb φc φd x₁ x₂ = F x₁ * G x₂

/-- Griffiths Eq. (5.12) text (entanglement), proved. Suppose `(3/5)φa(x₁)φb(x₂) +
(4/5)φc(x₁)φd(x₂) = F(x₁)G(x₂)` for all `x₁, x₂`, with `φa, φc` and `φb, φd` linearly
independent. (1) `G` has a nonzero value `G y₀`, since otherwise `φa ≡ 0`. (2) Then
`F = α φa + β φc` with `α G y₀ = (3/5)φb y₀` and `β G y₀ = (4/5)φd y₀`. (3) Pointwise
independence of `φa, φc` forces `(3/5)φb = α G` and `(4/5)φd = β G`. (4) Hence
`(3/5)β φb − (4/5)α φd = 0`, so `β = 0`, which gives `φd ≡ 0`: a contradiction. -/
theorem entangled512 : entangled512_statement := by
  unfold entangled512_statement
  intro φa φb φc φd hac hbd hex
  obtain ⟨F, G, hFG⟩ := hex
  have hac' := LinearIndependent.pair_iff.mp hac
  have hbd' := LinearIndependent.pair_iff.mp hbd
  -- Step 1: `G` is not identically zero.
  have hGy : ∃ y₀, G y₀ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hφa : ∀ x₁, φa x₁ = 0 := by
      intro x₁
      have hrel : (3 / 5 * φa x₁) • φb + (4 / 5 * φc x₁) • φd = 0 := by
        funext x₂
        have h := hFG x₁ x₂
        unfold superposition512 at h
        rw [hcon x₂, mul_zero] at h
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination h
      have h3 := (hbd' _ _ hrel).1
      exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
    have hrel : (1 : ℂ) • φa + (0 : ℂ) • φc = 0 := by
      funext x
      simp [hφa x]
    have h1 := (hac' _ _ hrel).1
    norm_num at h1
  obtain ⟨y₀, hy₀⟩ := hGy
  -- Step 2: `F = α φa + β φc`.
  set α : ℂ := (3 / 5 : ℂ) * φb y₀ / G y₀ with hαdef
  set β : ℂ := (4 / 5 : ℂ) * φd y₀ / G y₀ with hβdef
  have hα : α * G y₀ = (3 / 5 : ℂ) * φb y₀ := div_mul_cancel₀ _ hy₀
  have hβ : β * G y₀ = (4 / 5 : ℂ) * φd y₀ := div_mul_cancel₀ _ hy₀
  have hF : ∀ x₁, F x₁ = α * φa x₁ + β * φc x₁ := by
    intro x₁
    have h := hFG x₁ y₀
    unfold superposition512 at h
    have key : G y₀ * (F x₁ - (α * φa x₁ + β * φc x₁)) = 0 := by
      linear_combination (-1 : ℂ) * h - φa x₁ * hα - φc x₁ * hβ
    have := (mul_eq_zero.mp key).resolve_left hy₀
    linear_combination this
  -- Step 3: pointwise independence of `φa, φc` in `x₁`.
  have hst : ∀ x₂, (3 / 5 : ℂ) * φb x₂ - α * G x₂ = 0 ∧ (4 / 5 : ℂ) * φd x₂ - β * G x₂ = 0 := by
    intro x₂
    refine hac' _ _ ?_
    funext x₁
    have h := hFG x₁ x₂
    unfold superposition512 at h
    rw [hF x₁] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination h
  -- Step 4: `β = 0`.
  have hβ0 : β = 0 := by
    have hrel : ((3 / 5 : ℂ) * β) • φb + ((-(4 / 5 : ℂ)) * α) • φd = 0 := by
      funext x₂
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination β * (hst x₂).1 - α * (hst x₂).2
    have h3 := (hbd' _ _ hrel).1
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  -- Step 5: `φd ≡ 0`, contradicting independence of `φb, φd`.
  have hd0 : φd = 0 := by
    funext x₂
    have h4 : (4 / 5 : ℂ) * φd x₂ = 0 := by
      have := (hst x₂).2
      rw [hβ0, zero_mul, sub_zero] at this
      exact this
    have := (mul_eq_zero.mp h4).resolve_left (by norm_num)
    simp [this]
  have hrel : (0 : ℂ) • φb + (1 : ℂ) • φd = 0 := by
    rw [hd0]
    funext x
    simp
  have h1 := (hbd' _ _ hrel).2
  norm_num at h1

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

/-- Griffiths Eq. (5.17) with a sign `σ`: `ψ_σ = A[ψa(x₁)ψb(x₂) + σ ψb(x₁)ψa(x₂)]`;
`σ = 1` gives bosons (`ψ₊`, Eq. 5.17 upper sign) and `σ = −1` fermions (`ψ₋`, lower sign).
Used with `σ` real so that the exchange-force results of §8 treat both cases at once. -/
def psiSign (σ : ℝ) (A : ℂ) (ψa ψb : ℝ → ℂ) (x₁ x₂ : ℝ) : ℂ :=
  A * (ψa x₁ * ψb x₂ + (σ : ℂ) * (ψb x₁ * ψa x₂))

/-- `psiSign 1` is the boson state `psiPlus` of Eq. (5.17). -/
lemma psiSign_one (A : ℂ) (ψa ψb : ℝ → ℂ) : psiSign 1 A ψa ψb = psiPlus A ψa ψb := by
  funext x₁ x₂
  unfold psiSign psiPlus
  simp

/-- `psiSign (-1)` is the fermion state `psiMinus` of Eq. (5.17). -/
lemma psiSign_neg_one (A : ℂ) (ψa ψb : ℝ → ℂ) : psiSign (-1) A ψa ψb = psiMinus A ψa ψb := by
  funext x₁ x₂
  unfold psiSign psiMinus
  push_cast
  ring

end Griffiths.Ch5

namespace Griffiths.Ch5

/-! ## 7. Infinite square well: Example 5.1 -/

/-- The infinite-well stationary state `ψₙ(x) = √(2/a) sin(nπx/a)` (Griffiths Eq. 2.31; the
energies are Eq. 2.30. Problem 5.6 prints "Eq. 2.28" here, which is the quantisation
condition `ka = nπ`, not `ψₙ`). Written as a function on all of `ℝ` (it vanishes at `0` and
`a`); this is the sine continuation, not the physical state outside `[0,a]`. -/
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
`ψₙ'' = −(nπ/a)² ψₙ` (the one-particle TISE with Griffiths Eqs. 2.30–2.31). -/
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

/-- The infinite-well wave function vanishes at the left wall `x = 0`. -/
lemma wellPsi_zero (a : ℝ) (n : ℕ) : wellPsi a n 0 = 0 := by
  unfold wellPsi
  simp

/-- The infinite-well wave function vanishes at the right wall `x = a` (`sin(nπ) = 0`). -/
lemma wellPsi_at_wall (a : ℝ) (ha : a ≠ 0) (n : ℕ) : wellPsi a n a = 0 := by
  unfold wellPsi
  rw [show (n : ℝ) * π * a / a = (n : ℝ) * π by field_simp]
  simp [Real.sin_nat_mul_pi]

/-- Griffiths Example 5.1 (one-particle energies): `ψₙ` solves the one-particle TISE
with `V = 0` and energy `Eₙ = n²K` (Eq. 2.30, `K = π²ħ²/2ma²`), at every point of `ℝ`. -/
theorem wellPsi_TISE {ħ m a : ℝ} (hm : 0 < m) (ha : 0 < a) (n : ℕ) :
    Quantum.TISE ħ m (fun _ => 0) (wellPsi a n) ((n : ℝ) ^ 2 * wellK ħ m a) := by
  intro x
  unfold Quantum.hamiltonian
  rw [deriv2_wellPsi]
  unfold wellK
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast
  field_simp

/-- Griffiths Example 5.1 (two distinguishable particles): the product `ψ_{n₁}(x₁) ψ_{n₂}(x₂)`
solves the two-particle equation (5.7) with `E = E_{n₁n₂} = (n₁² + n₂²)K`. -/
theorem example51_product_TISE2 {ħ m a : ℝ} (hm : 0 < m) (ha : 0 < a) (n₁ n₂ : ℕ) :
    TISE2 ħ m m (fun _ _ => 0) (fun x₁ x₂ => wellPsi a n₁ x₁ * wellPsi a n₂ x₂)
      (((n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2) * wellK ħ m a) := by
  have h := product_TISE2 (ħ := ħ) (m₁ := m) (m₂ := m) (Ea := (n₁ : ℝ) ^ 2 * wellK ħ m a)
    (Eb := (n₂ : ℝ) ^ 2 * wellK ħ m a) (fun _ => 0) (fun _ => 0) (wellPsi a n₁) (wellPsi a n₂)
    (wellPsi_TISE hm ha n₁) (wellPsi_TISE hm ha n₂)
  have hE : ((n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2) * wellK ħ m a
      = (n₁ : ℝ) ^ 2 * wellK ħ m a + (n₂ : ℝ) ^ 2 * wellK ħ m a := by ring
  rw [hE]
  simpa using h

/-- Griffiths Example 5.1 (ground state, distinguishable): `ψ₁₁ = ψ₁(x₁)ψ₁(x₂) = (2/a) sin(πx₁/a) sin(πx₂/a)`. -/
theorem psi11_explicit {a : ℝ} (ha : 0 < a) (x₁ x₂ : ℝ) :
    wellPsi a 1 x₁ * wellPsi a 1 x₂
      = ((2 / a * (Real.sin (π * x₁ / a) * Real.sin (π * x₂ / a)) : ℝ) : ℂ) := by
  have hs : Real.sqrt (2 / a) * Real.sqrt (2 / a) = 2 / a := Real.mul_self_sqrt (by positivity)
  have R : Real.sqrt (2 / a) * Real.sin (((1 : ℕ) : ℝ) * π * x₁ / a)
      * (Real.sqrt (2 / a) * Real.sin (((1 : ℕ) : ℝ) * π * x₂ / a))
      = 2 / a * (Real.sin (π * x₁ / a) * Real.sin (π * x₂ / a)) := by
    simp only [Nat.cast_one, one_mul]
    linear_combination (Real.sin (π * x₁ / a) * Real.sin (π * x₂ / a)) * hs
  unfold wellPsi
  rw [← Complex.ofReal_mul, R]

/-- The identity `(1/√2)(2/a) = √2/a` used to normalize the two-particle well states. -/
lemma inv_sqrt_two_mul_two_div (a : ℝ) (ha : 0 < a) : (1 / Real.sqrt 2) * (2 / a) = Real.sqrt 2 / a := by
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [div_mul_div_comm, one_mul, div_eq_div_iff (mul_pos (Real.sqrt_pos.mpr (by norm_num)) ha).ne' ha.ne']
  linear_combination (-a) * h22

/-- Griffiths Example 5.1 (fermion ground state, Eq. 5.21 with `ψa = ψ₁, ψb = ψ₂`):
`ψ₋ = (√2/a)[sin(πx₁/a) sin(2πx₂/a) − sin(2πx₁/a) sin(πx₂/a)]`. -/
theorem fermion_ground_explicit {a : ℝ} (ha : 0 < a) (x₁ x₂ : ℝ) :
    psiSign (-1) ((1 / Real.sqrt 2 : ℝ) : ℂ) (wellPsi a 1) (wellPsi a 2) x₁ x₂
      = ((Real.sqrt 2 / a * (Real.sin (π * x₁ / a) * Real.sin (2 * π * x₂ / a)
          - Real.sin (2 * π * x₁ / a) * Real.sin (π * x₂ / a)) : ℝ) : ℂ) := by
  have hs : Real.sqrt (2 / a) * Real.sqrt (2 / a) = 2 / a := Real.mul_self_sqrt (by positivity)
  have h2 := inv_sqrt_two_mul_two_div a ha
  have R : (1 / Real.sqrt 2) * (Real.sqrt (2 / a) * Real.sin (((1 : ℕ) : ℝ) * π * x₁ / a)
        * (Real.sqrt (2 / a) * Real.sin (((2 : ℕ) : ℝ) * π * x₂ / a))
      + (-1) * (Real.sqrt (2 / a) * Real.sin (((2 : ℕ) : ℝ) * π * x₁ / a)
        * (Real.sqrt (2 / a) * Real.sin (((1 : ℕ) : ℝ) * π * x₂ / a)))) =
      Real.sqrt 2 / a * (Real.sin (π * x₁ / a) * Real.sin (2 * π * x₂ / a)
          - Real.sin (2 * π * x₁ / a) * Real.sin (π * x₂ / a)) := by
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul]
    linear_combination ((Real.sin (π * x₁ / a) * Real.sin (2 * π * x₂ / a)
          - Real.sin (2 * π * x₁ / a) * Real.sin (π * x₂ / a)) / Real.sqrt 2) * hs
      + (Real.sin (π * x₁ / a) * Real.sin (2 * π * x₂ / a)
          - Real.sin (2 * π * x₁ / a) * Real.sin (π * x₂ / a)) * h2
  rw [psiSign_neg_one]
  unfold psiMinus wellPsi
  have Rc := congrArg (fun r : ℝ => (r : ℂ)) R
  push_cast at Rc ⊢
  linear_combination Rc

/-- Griffiths Example 5.1 (symmetric first excited state, Eq. 5.20 with `ψa = ψ₁, ψb = ψ₂`):
`ψ₊ = (√2/a)[sin(πx₁/a) sin(2πx₂/a) + sin(2πx₁/a) sin(πx₂/a)]`. -/
theorem boson_first_excited_explicit {a : ℝ} (ha : 0 < a) (x₁ x₂ : ℝ) :
    psiSign 1 ((1 / Real.sqrt 2 : ℝ) : ℂ) (wellPsi a 1) (wellPsi a 2) x₁ x₂
      = ((Real.sqrt 2 / a * (Real.sin (π * x₁ / a) * Real.sin (2 * π * x₂ / a)
          + Real.sin (2 * π * x₁ / a) * Real.sin (π * x₂ / a)) : ℝ) : ℂ) := by
  have hs : Real.sqrt (2 / a) * Real.sqrt (2 / a) = 2 / a := Real.mul_self_sqrt (by positivity)
  have h2 := inv_sqrt_two_mul_two_div a ha
  have R : (1 / Real.sqrt 2) * (Real.sqrt (2 / a) * Real.sin (((1 : ℕ) : ℝ) * π * x₁ / a)
        * (Real.sqrt (2 / a) * Real.sin (((2 : ℕ) : ℝ) * π * x₂ / a))
      + (1 : ℝ) * (Real.sqrt (2 / a) * Real.sin (((2 : ℕ) : ℝ) * π * x₁ / a)
        * (Real.sqrt (2 / a) * Real.sin (((1 : ℕ) : ℝ) * π * x₂ / a)))) =
      Real.sqrt 2 / a * (Real.sin (π * x₁ / a) * Real.sin (2 * π * x₂ / a)
          + Real.sin (2 * π * x₁ / a) * Real.sin (π * x₂ / a)) := by
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul]
    linear_combination ((Real.sin (π * x₁ / a) * Real.sin (2 * π * x₂ / a)
          + Real.sin (2 * π * x₁ / a) * Real.sin (π * x₂ / a)) / Real.sqrt 2) * hs
      + (Real.sin (π * x₁ / a) * Real.sin (2 * π * x₂ / a)
          + Real.sin (2 * π * x₁ / a) * Real.sin (π * x₂ / a)) * h2
  rw [psiSign_one]
  unfold psiPlus wellPsi
  have Rc := congrArg (fun r : ℝ => (r : ℂ)) R
  push_cast at Rc ⊢
  linear_combination Rc

end Griffiths.Ch5

namespace Griffiths.Ch5.Problem5_1

/-! ## Problem 5.1 (one-dimensional coordinates)

The centre of mass `R = (m₁x₁ + m₂x₂)/(m₁+m₂)` and relative coordinate `r = x₁ − x₂`.
The identities below are the algebraic core of Problem 5.1(a)–(c). -/

/-- Griffiths Problem 5.1(a): the inverse relations `x₁ = R + (μ/m₁) r`, `x₂ = R − (μ/m₂) r`. -/
theorem inverse_coordinates (m₁ m₂ x₁ x₂ : ℝ) (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0)
    (hs : m₁ + m₂ ≠ 0) :
    x₁ = (m₁ * x₁ + m₂ * x₂) / (m₁ + m₂) + (Griffiths.Ch5.reducedMass m₁ m₂ / m₁) * (x₁ - x₂) ∧
    x₂ = (m₁ * x₁ + m₂ * x₂) / (m₁ + m₂) - (Griffiths.Ch5.reducedMass m₁ m₂ / m₂) * (x₁ - x₂) := by
  unfold Griffiths.Ch5.reducedMass
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- Griffiths Problem 5.1(a): the chain-rule coefficients `μ/m₂` and `μ/m₁` appearing in
`∂/∂x₁ = (μ/m₂) ∂/∂R + ∂/∂r` and `∂/∂x₂ = (μ/m₁) ∂/∂R − ∂/∂r`, i.e. `∂R/∂x₁ = m₁/M`
and `∂R/∂x₂ = m₂/M`, `∂r/∂x₁ = 1`, `∂r/∂x₂ = −1`. -/
theorem chain_coefficients (m₁ m₂ : ℝ) (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) (hs : m₁ + m₂ ≠ 0) :
    Griffiths.Ch5.reducedMass m₁ m₂ / m₂ = m₁ / (m₁ + m₂) ∧
    Griffiths.Ch5.reducedMass m₁ m₂ / m₁ = m₂ / (m₁ + m₂) := by
  unfold Griffiths.Ch5.reducedMass
  constructor
  · field_simp
  · field_simp

/-- Griffiths Problem 5.1(b): the coefficients of the transformed kinetic operator
`−(ħ²/2m₁)∇₁² − (ħ²/2m₂)∇₂²` with `∇₁ = (μ/m₂)∇_R + ∇_r`, `∇₂ = (μ/m₁)∇_R − ∇_r`:
the coefficient of `∇_R²` is `1/(m₁+m₂)` (so `−ħ²/2(m₁+m₂)`), the cross term vanishes, and
the coefficient of `∇_r²` is `1/μ` (so `−ħ²/2μ`). -/
theorem kinetic_coefficients (m₁ m₂ : ℝ) (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) (hs : m₁ + m₂ ≠ 0) :
    (1 / m₁) * (Griffiths.Ch5.reducedMass m₁ m₂ / m₂) ^ 2
        + (1 / m₂) * (Griffiths.Ch5.reducedMass m₁ m₂ / m₁) ^ 2 = 1 / (m₁ + m₂) ∧
    (1 / m₁) * (2 * (Griffiths.Ch5.reducedMass m₁ m₂ / m₂))
        - (1 / m₂) * (2 * (Griffiths.Ch5.reducedMass m₁ m₂ / m₁)) = 0 ∧
    1 / m₁ + 1 / m₂ = 1 / Griffiths.Ch5.reducedMass m₁ m₂ := by
  unfold Griffiths.Ch5.reducedMass
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
    ring
  · field_simp
    ring

/-- Griffiths Problem 5.1(c): separation of variables `ψ(R,r) = ψ_R(R) ψ_r(r)`. `ψ_R`
solves the free one-particle equation with the total mass `M = m₁ + m₂` and energy `E_R`;
`ψ_r` solves the one-particle equation with the reduced mass `μ`, potential `V(r)` and
energy `E_r`. Then the product solves the two-body equation with `E = E_R + E_r`.
(One-dimensional version: the three-dimensional argument is identical, with the
Laplacians of Problem 5.1(b).) -/
theorem separation_51c {ħ M μ E_R E_r : ℝ} (V : ℝ → ℝ) (ψR ψr : ℝ → ℂ)
    (hR : Quantum.TISE ħ M (fun _ => 0) ψR E_R) (hr : Quantum.TISE ħ μ V ψr E_r) :
    Griffiths.Ch5.TISE2 ħ M μ (fun _ r => V r) (fun R r => ψR R * ψr r) (E_R + E_r) := by
  have h := Griffiths.Ch5.product_TISE2 (fun _ => 0) V ψR ψr hR hr
  simpa using h

/-- Griffiths Problem 5.1(a) (one-dimensional coordinates), proved. For `G(R,r)` with `G` jointly
differentiable, `F(x₁,x₂) = G((m₁x₁+m₂x₂)/M, x₁−x₂)`, `M = m₁+m₂`, satisfies
`∂F/∂x₁ = (m₁/M) ∂G/∂R + ∂G/∂r`, the one-dimensional form of `∇₁ = (μ/m₂)∇_R + ∇_r`
(since `μ/m₂ = m₁/M`). Proved via the chain rule for the curve `y ↦ (R(y), r(y))`
and linearity of `fderiv`. -/
theorem chainRule1D (m₁ m₂ : ℝ) (G : ℝ → ℝ → ℂ)
    (hG : Differentiable ℝ (fun p : ℝ × ℝ => G p.1 p.2)) (x₁ x₂ : ℝ) :
    deriv (fun y => G ((m₁ * y + m₂ * x₂) / (m₁ + m₂)) (y - x₂)) x₁
      = (m₁ / (m₁ + m₂)) * deriv (fun R => G R (x₁ - x₂)) ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂))
        + deriv (fun r => G ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂)) r) (x₁ - x₂) := by
  set F : ℝ × ℝ → ℂ := fun p => G p.1 p.2 with hFdef
  set p : ℝ × ℝ := ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂), x₁ - x₂) with hp
  have hF : HasFDerivAt F (fderiv ℝ F p) p := (hG p).hasFDerivAt
  have hR : HasDerivAt (fun y : ℝ => (m₁ * y + m₂ * x₂) / (m₁ + m₂))
      (m₁ / (m₁ + m₂)) x₁ := by
    have h := (((hasDerivAt_id' x₁).const_mul m₁).add_const (m₂ * x₂)).div_const (m₁ + m₂)
    convert h using 1
    ring
  have hr : HasDerivAt (fun y : ℝ => y - x₂) 1 x₁ := (hasDerivAt_id' x₁).sub_const x₂
  have hc : HasDerivAt (fun y : ℝ => (((m₁ * y + m₂ * x₂) / (m₁ + m₂)), y - x₂))
      ((m₁ / (m₁ + m₂)), (1 : ℝ)) x₁ := hR.prodMk hr
  have hcomp := hF.comp_hasDerivAt x₁ (by simpa [hp] using hc)
  have hpR : HasDerivAt (fun R : ℝ => (R, x₁ - x₂)) ((1 : ℝ), (0 : ℝ))
      ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂)) :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hpr : HasDerivAt (fun r : ℝ => ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂), r))
      ((0 : ℝ), (1 : ℝ)) (x₁ - x₂) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hGR := hF.comp_hasDerivAt ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂)) hpR
  have hGr := hF.comp_hasDerivAt (x₁ - x₂) hpr
  have hlin : ((m₁ / (m₁ + m₂)), (1 : ℝ))
      = (m₁ / (m₁ + m₂)) • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hd1 : deriv (fun y => G ((m₁ * y + m₂ * x₂) / (m₁ + m₂)) (y - x₂)) x₁
      = fderiv ℝ F p ((m₁ / (m₁ + m₂)), (1 : ℝ)) := hcomp.deriv
  have hd2 : deriv (fun R => G R (x₁ - x₂)) ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂))
      = fderiv ℝ F p ((1 : ℝ), (0 : ℝ)) := hGR.deriv
  have hd3 : deriv (fun r => G ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂)) r) (x₁ - x₂)
      = fderiv ℝ F p ((0 : ℝ), (1 : ℝ)) := hGr.deriv
  rw [hd1, hd2, hd3, hlin]
  simp only [map_add, map_smul, Complex.real_smul, one_smul]
  push_cast
  ring

/-- Griffiths Problem 5.1(a), the `x₂` derivative (one-dimensional), proved. With the same
`F(x₁,x₂) = G(R,r)`, `R = (m₁x₁+m₂x₂)/M`, `r = x₁−x₂`, one has `∂R/∂x₂ = m₂/M` and
`∂r/∂x₂ = −1`, so `∂F/∂x₂ = (m₂/M) ∂G/∂R − ∂G/∂r`. This is the one-dimensional form of
`∇₂ = (μ/m₁)∇_R − ∇_r` (since `μ/m₁ = m₂/M`). Only the first-order identity is formalised;
the second-order chain rule needed for the full transformed Hamiltonian is not. -/
theorem chainRule1D_x2 (m₁ m₂ : ℝ) (G : ℝ → ℝ → ℂ)
    (hG : Differentiable ℝ (fun p : ℝ × ℝ => G p.1 p.2)) (x₁ x₂ : ℝ) :
    deriv (fun y => G ((m₁ * x₁ + m₂ * y) / (m₁ + m₂)) (x₁ - y)) x₂
      = (m₂ / (m₁ + m₂)) * deriv (fun R => G R (x₁ - x₂)) ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂))
        - deriv (fun r => G ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂)) r) (x₁ - x₂) := by
  set F : ℝ × ℝ → ℂ := fun p => G p.1 p.2 with hFdef
  set p : ℝ × ℝ := ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂), x₁ - x₂) with hp
  have hF : HasFDerivAt F (fderiv ℝ F p) p := (hG p).hasFDerivAt
  have hR : HasDerivAt (fun y : ℝ => (m₁ * x₁ + m₂ * y) / (m₁ + m₂)) (m₂ / (m₁ + m₂)) x₂ := by
    have h := (((hasDerivAt_id' x₂).const_mul m₂).const_add (m₁ * x₁)).div_const (m₁ + m₂)
    convert h using 1
    ring
  have hr : HasDerivAt (fun y : ℝ => x₁ - y) (-1) x₂ := by
    simpa using (hasDerivAt_id' x₂).const_sub x₁
  have hc : HasDerivAt (fun y : ℝ => (((m₁ * x₁ + m₂ * y) / (m₁ + m₂)), x₁ - y))
      ((m₂ / (m₁ + m₂)), (-1 : ℝ)) x₂ := hR.prodMk hr
  have hcomp := hF.comp_hasDerivAt x₂ (by simpa [hp] using hc)
  have hpR : HasDerivAt (fun R : ℝ => (R, x₁ - x₂)) ((1 : ℝ), (0 : ℝ))
      ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂)) :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hpr : HasDerivAt (fun r : ℝ => ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂), r))
      ((0 : ℝ), (1 : ℝ)) (x₁ - x₂) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hGR := hF.comp_hasDerivAt ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂)) hpR
  have hGr := hF.comp_hasDerivAt (x₁ - x₂) hpr
  have hlin : ((m₂ / (m₁ + m₂)), (-1 : ℝ))
      = (m₂ / (m₁ + m₂)) • ((1 : ℝ), (0 : ℝ)) + (-1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hd1 : deriv (fun y => G ((m₁ * x₁ + m₂ * y) / (m₁ + m₂)) (x₁ - y)) x₂
      = fderiv ℝ F p ((m₂ / (m₁ + m₂)), (-1 : ℝ)) := hcomp.deriv
  have hd2 : deriv (fun R => G R (x₁ - x₂)) ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂))
      = fderiv ℝ F p ((1 : ℝ), (0 : ℝ)) := hGR.deriv
  have hd3 : deriv (fun r => G ((m₁ * x₁ + m₂ * x₂) / (m₁ + m₂)) r) (x₁ - x₂)
      = fderiv ℝ F p ((0 : ℝ), (1 : ℝ)) := hGr.deriv
  rw [hd1, hd2, hd3, hlin]
  simp only [map_add, map_smul, Complex.real_smul, one_smul]
  push_cast
  ring

end Griffiths.Ch5.Problem5_1

namespace Griffiths.Ch5.Problem5_2

/-! ## Problem 5.2: reduced-mass corrections -/

/-- Griffiths Problem 5.2(a): the percent error from using `m` for `μ` in the binding
energy (which is proportional to the mass in Eq. 4.77) is `100 (m − μ)/μ = 100 m/M`
with `M` the nuclear mass; the exact identity is `(m − μ)/μ = m/M`. -/
theorem percent_error_identity (m M : ℝ) (hm : 0 < m) (hM : 0 < M) :
    (m - Griffiths.Ch5.reducedMass m M) / Griffiths.Ch5.reducedMass m M = m / M := by
  unfold Griffiths.Ch5.reducedMass
  have hs : m + M ≠ 0 := by positivity
  field_simp
  ring

/-- Griffiths Problem 5.2(a) numerical value: with `M_p/m_e = 1836.15`, the percent error
`100 (m − μ)/μ = 100 m/M` is `100/1836.15 ≈ 0.054 %` (two significant digits). Linked to
`percent_error_identity` by the substitution `M = 1836.15 m`. -/
theorem percent_error_numeric (m : ℝ) (hm : 0 < m) :
    (0.0544 : ℝ) < 100 * ((m - Griffiths.Ch5.reducedMass m (1836.15 * m))
        / Griffiths.Ch5.reducedMass m (1836.15 * m))
      ∧ 100 * ((m - Griffiths.Ch5.reducedMass m (1836.15 * m))
        / Griffiths.Ch5.reducedMass m (1836.15 * m)) < (0.0545 : ℝ) := by
  have hM : (0 : ℝ) < 1836.15 * m := mul_pos (by norm_num) hm
  rw [percent_error_identity m (1836.15 * m) hm hM]
  have hm' : m ≠ 0 := hm.ne'
  have h : m / (1836.15 * m) = 1 / 1836.15 := by
    field_simp <;> ring
  rw [h]
  norm_num

/-- Wavelength of the spectral line `n → k` for a hydrogen-like atom with reduced mass `μ`
and Rydberg constant `R` (for mass `m`): `λ = 1/((μ/m) R (1/k² − 1/n²))`. -/
def rydWavelength (R μ m n k : ℝ) : ℝ := 1 / ((μ / m) * R * (1 / k ^ 2 - 1 / n ^ 2))

/-- Griffiths Problem 5.2(b)–(d) (closed form): the wavelength scales inversely with the
reduced mass, `λ(μ) = (m/μ) λ(m)`. This is the exact content behind the hydrogen,
deuterium, positronium and muonic-hydrogen comparisons; the numerical values of those
comparisons are proved separately in `balmer_alpha_HD_bounds`, `muonic_lyman_alpha_bounds`
and `positronium_binding_energy`. -/
theorem rydWavelength_scaling (R μ m n k : ℝ) (hm : m ≠ 0) :
    rydWavelength R μ m n k = (m / μ) * rydWavelength R m m n k := by
  unfold rydWavelength
  rw [div_self hm]
  simp only [one_mul, one_div, mul_inv, inv_div]
  ring

/-- Griffiths Problem 5.2(c): positronium has `μ = m/2` (the positron and electron have
equal masses), so its binding energy, proportional to `μ`, is half the hydrogen value. -/
theorem positronium_reduced_mass (m : ℝ) (hm : m ≠ 0) :
    Griffiths.Ch5.reducedMass m m = m / 2 := by
  unfold Griffiths.Ch5.reducedMass
  have h2 : m + m ≠ 0 := by
    intro h
    apply hm
    linarith
  field_simp
  ring

/-- Binding energy (in eV) of a hydrogen-like system with reduced mass `μ` (in units of
the electron mass `m`), `E = 13.6 eV · μ/m` (Griffiths Eq. 4.77 scaling). -/
def bindingEnergy (μ m : ℝ) : ℝ := 13.6 * μ / m

/-- Griffiths Problem 5.2(c) numerical value: positronium (`μ = m/2`) has binding energy
`6.8 eV` (exactly, in this model). -/
theorem positronium_binding_energy (m : ℝ) (hm : m ≠ 0) :
    bindingEnergy (m / 2) m = 6.8 := by
  unfold bindingEnergy
  field_simp
  norm_num

/-- Griffiths Problem 5.2(d) numerical check: muonic hydrogen Lyman-α wavelength, with the
muon-to-electron mass ratio `206.77`, proton-to-electron ratio `1836.15` and
`R = 1.097×10⁷ m⁻¹`. The reduced mass is `μ = m_μ m_p/(m_μ+m_p)` in units of `m_e`.
Result: `λ ≈ 0.654 nm`, bounded here by `0.653 nm < λ < 0.655 nm`. -/
theorem muonic_lyman_alpha_bounds :
    (6.53e-10 : ℝ) < rydWavelength 1.097e7 (Griffiths.Ch5.reducedMass 206.77 1836.15) 1 2 1
    ∧ rydWavelength 1.097e7 (Griffiths.Ch5.reducedMass 206.77 1836.15) 1 2 1 < (6.55e-10 : ℝ) := by
  unfold rydWavelength Griffiths.Ch5.reducedMass
  constructor <;> norm_num

/-- Griffiths Problem 5.2(b) numerical check: hydrogen vs. deuterium Balmer-α (`n = 3 → 2`)
wavelength separation. With `m_p/m_e = 1836.15`, `m_d/m_e = 3670.48`, `R = 1.097×10⁷ m⁻¹`,
`λ_H − λ_D` lies between `1.78 × 10⁻¹⁰` and `1.80 × 10⁻¹⁰` m (about 0.18 nm). -/
theorem balmer_alpha_HD_bounds :
    (1.78e-10 : ℝ) < rydWavelength 1.097e7 (Griffiths.Ch5.reducedMass 1 1836.15) 1 3 2
        - rydWavelength 1.097e7 (Griffiths.Ch5.reducedMass 1 3670.48) 1 3 2
    ∧ rydWavelength 1.097e7 (Griffiths.Ch5.reducedMass 1 1836.15) 1 3 2
        - rydWavelength 1.097e7 (Griffiths.Ch5.reducedMass 1 3670.48) 1 3 2 < (1.80e-10 : ℝ) := by
  unfold rydWavelength Griffiths.Ch5.reducedMass
  constructor <;> norm_num

end Griffiths.Ch5.Problem5_2

namespace Griffiths.Ch5.Problem5_3

/-! ## Problem 5.3: HCl isotope splitting -/

/-- Reduced mass of H–Cl with mass of the chlorine nucleus `mCl` (in units of the H mass). -/
def hclReducedMass (mCl : ℝ) : ℝ := Griffiths.Ch5.reducedMass 1 mCl

/-- Ratio of the reduced masses of `H³⁵Cl` and `H³⁷Cl`, using the mass numbers 35 and 37
(and 1 for H) in place of exact atomic masses: `μ₃₅/μ₃₇ = (35/36)/(37/38) = 1330/1332`. -/
theorem reduced_mass_ratio :
    hclReducedMass 35 / hclReducedMass 37 = 1330 / 1332 := by
  unfold hclReducedMass Griffiths.Ch5.reducedMass
  norm_num

/-- Harmonic-oscillator model of Problem 5.3: the frequency `ω = √(k/μ)` for force constant
`k` and reduced mass `μ`. Since `ν ∝ ω` for the same `k`, the ratio of frequencies is the
ratio of the frequencies `ω`. -/
def omegaOf (k μ : ℝ) : ℝ := Real.sqrt (k / μ)

lemma hclReducedMass_35 : hclReducedMass 35 = 35 / 36 := by
  unfold hclReducedMass Griffiths.Ch5.reducedMass
  norm_num

lemma hclReducedMass_37 : hclReducedMass 37 = 37 / 38 := by
  unfold hclReducedMass Griffiths.Ch5.reducedMass
  norm_num

/-- Griffiths Problem 5.3 (model): for the same force constant `k > 0`,
`ω₃₇/ω₃₅ = √(μ₃₅/μ₃₇) = √(1330/1332)`, with `ω = √(k/μ)` (`omegaOf`) and the reduced masses of
`hclReducedMass`. -/
theorem omega_ratio {k : ℝ} (hk : 0 < k) :
    omegaOf k (hclReducedMass 37) / omegaOf k (hclReducedMass 35) = Real.sqrt (1330 / 1332) := by
  unfold omegaOf
  rw [hclReducedMass_35, hclReducedMass_37]
  have h0 : 0 ≤ k / (37 / 38 : ℝ) := div_nonneg hk.le (by norm_num)
  rw [← Real.sqrt_div h0]
  congr 1
  have hk' : k ≠ 0 := hk.ne'
  field_simp <;> ring

/-- Griffiths Problem 5.3 (numerical core): `1 − √(1330/1332)` lies in `[7.51, 7.52) × 10⁻⁴`.
This is the fractional splitting `(ν₃₅ − ν₃₇)/ν₃₅ = 1 − ω₃₇/ω₃₅ = 1 − √(μ₃₅/μ₃₇)`
(relative to `ν(H³⁵Cl)`; relative to `ν(H³⁷Cl)` it is `7.52 × 10⁻⁴`). Mass numbers are used,
not exact atomic masses. -/
theorem splitting_bounds :
    (751 / 1000000 : ℝ) ≤ 1 - Real.sqrt (1330 / 1332) ∧
    1 - Real.sqrt (1330 / 1332) < (752 / 1000000 : ℝ) := by
  constructor
  · have h : Real.sqrt (1330 / 1332) ≤ (999249 / 1000000 : ℝ) := by
      rw [Real.sqrt_le_left]
      · norm_num
      · norm_num
    linarith
  · have h : (999248 / 1000000 : ℝ) < Real.sqrt (1330 / 1332) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith

/-- Griffiths Problem 5.3, linked to the model: `1 − ω₃₇/ω₃₅` (the fractional splitting
relative to `ν(H³⁵Cl)`) lies in `[7.51, 7.52) × 10⁻⁴`, for any force constant `k > 0`. -/
theorem splitting_from_masses {k : ℝ} (hk : 0 < k) :
    (751 / 1000000 : ℝ) ≤ 1 - omegaOf k (hclReducedMass 37) / omegaOf k (hclReducedMass 35) ∧
    1 - omegaOf k (hclReducedMass 37) / omegaOf k (hclReducedMass 35) < (752 / 1000000 : ℝ) := by
  rw [omega_ratio hk]
  exact splitting_bounds

end Griffiths.Ch5.Problem5_3

namespace Griffiths.Ch5.Problem5_4

/-! ## Problem 5.4: normalization constant of the symmetrized states

Two-particle integrals are taken over `ℝ × ℝ` with Lebesgue measure. The integrability
of the overlap integrand `x ↦ conj(ψa x) ψb x` (a standard square-integrability side
condition) is assumed explicitly. -/

/-- A real function with integral `1` is integrable (otherwise its integral would be `0`). -/
lemma integrable_of_integral_one {f : ℝ → ℝ} (h : ∫ x, f x = 1) : Integrable f := by
  by_contra hf
  rw [integral_undef hf] at h
  norm_num at h

/-- Separable two-particle integrals factorize (Fubini for product functions). -/
lemma integral_sep (f g : ℝ → ℂ) :
    ∫ z : ℝ × ℝ, f z.1 * g z.2 = (∫ x, f x) * ∫ x, g x :=
  integral_prod_mul f g

/-- Integrability of a product function `f(x₁) g(x₂)` on `ℝ × ℝ`. -/
lemma integrable_sep_prod (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun z : ℝ × ℝ => f z.1 * g z.2) :=
  hf.mul_prod hg

/-- Griffiths Problem 5.4(a), boson case: if `ψa`, `ψb` are normalized and orthogonal, then
the constant in `ψ₊ = A[ψa(x₁)ψb(x₂) + ψb(x₁)ψa(x₂)]` satisfies `|A|² = 1/2`, i.e.
`A = 1/√2` up to a phase (Eq. 5.20). -/
theorem normalization_boson (A : ℂ) (ψa ψb : ℝ → ℂ)
    (hna : ∫ x, normSq (ψa x) = 1) (hnb : ∫ x, normSq (ψb x) = 1)
    (hab : ∫ x, conj (ψa x) * ψb x = 0) (hI : Integrable (fun x => conj (ψa x) * ψb x))
    (hnorm : ∫ z : ℝ × ℝ, normSq (Griffiths.Ch5.psiPlus A ψa ψb z.1 z.2) = 1) :
    normSq A = 1 / 2 := by
  set T : ℝ → ℂ := fun x => conj (ψa x) * ψb x with hT
  set S : ℝ → ℂ := fun x => conj (ψb x) * ψa x with hS
  have hSconj : S = fun x => conj (T x) := by
    funext x
    simp only [hS, hT, map_mul, conj_conj]
    ring
  have hTint : ∫ x, T x = 0 := hab
  have hSint : ∫ x, S x = 0 := by
    rw [hSconj, integral_conj, hTint, map_zero]
  have hIS : Integrable S := by
    rw [hSconj]
    refine Integrable.mono' hI.norm
      (Complex.continuous_conj.comp_aestronglyMeasurable hI.aestronglyMeasurable)
      (ae_of_all _ fun x => by simp)
  set Fa : ℝ → ℂ := fun x => ((normSq (ψa x) : ℝ) : ℂ) with hFa
  set Fb : ℝ → ℂ := fun x => ((normSq (ψb x) : ℝ) : ℂ) with hFb
  have hFaint : ∫ x, Fa x = 1 := by
    have h : ∫ x, Fa x = ((∫ x, normSq (ψa x) : ℝ) : ℂ) := integral_ofReal
    rw [h, hna]
    simp
  have hFbint : ∫ x, Fb x = 1 := by
    have h : ∫ x, Fb x = ((∫ x, normSq (ψb x) : ℝ) : ℂ) := integral_ofReal
    rw [h, hnb]
    simp
  have hIFa : Integrable Fa := (integrable_of_integral_one hna).ofReal
  have hIFb : Integrable Fb := (integrable_of_integral_one hnb).ofReal
  have key : ∀ z : ℝ × ℝ, ((normSq (Griffiths.Ch5.psiPlus A ψa ψb z.1 z.2) : ℝ) : ℂ)
      = (normSq A : ℂ) * (Fa z.1 * Fb z.2 + Fb z.1 * Fa z.2 + T z.1 * S z.2 + S z.1 * T z.2) := by
    intro z
    rw [Complex.normSq_eq_conj_mul_self (z := Griffiths.Ch5.psiPlus A ψa ψb z.1 z.2)]
    simp only [Griffiths.Ch5.psiPlus, hFa, hFb, hT, hS, Complex.normSq_eq_conj_mul_self,
      map_mul, map_add]
    ring
  have hint : ∫ z : ℝ × ℝ, ((normSq (Griffiths.Ch5.psiPlus A ψa ψb z.1 z.2) : ℝ) : ℂ) = 1 := by
    have h : ∫ z : ℝ × ℝ, ((normSq (Griffiths.Ch5.psiPlus A ψa ψb z.1 z.2) : ℝ) : ℂ)
        = ((∫ z : ℝ × ℝ, normSq (Griffiths.Ch5.psiPlus A ψa ψb z.1 z.2) : ℝ) : ℂ) := integral_ofReal
    rw [h, hnorm]
    simp
  have hcongr : (fun z : ℝ × ℝ => ((normSq (Griffiths.Ch5.psiPlus A ψa ψb z.1 z.2) : ℝ) : ℂ))
      = fun z : ℝ × ℝ => (normSq A : ℂ) *
          (Fa z.1 * Fb z.2 + Fb z.1 * Fa z.2 + T z.1 * S z.2 + S z.1 * T z.2) :=
    funext key
  have h1 := integrable_sep_prod Fa Fb hIFa hIFb
  have h2 := integrable_sep_prod Fb Fa hIFb hIFa
  have h3 := integrable_sep_prod T S hI hIS
  have h4 := integrable_sep_prod S T hIS hI
  have hsum : ∫ z : ℝ × ℝ, (Fa z.1 * Fb z.2 + Fb z.1 * Fa z.2 + T z.1 * S z.2 + S z.1 * T z.2)
      = 1 + 1 + 0 + 0 := by
    have e1 : Integrable (fun z : ℝ × ℝ => Fa z.1 * Fb z.2 + Fb z.1 * Fa z.2) := h1.add h2
    have e2 : Integrable (fun z : ℝ × ℝ => Fa z.1 * Fb z.2 + Fb z.1 * Fa z.2 + T z.1 * S z.2) :=
      e1.add h3
    rw [integral_add e2 h4, integral_add e1 h3, integral_add h1 h2,
      integral_sep Fa Fb, integral_sep Fb Fa, integral_sep T S, integral_sep S T,
      hFaint, hFbint, hTint, hSint]
    ring
  have htot : (normSq A : ℂ) * (1 + 1 + 0 + 0) = 1 := by
    have h := hint
    rw [hcongr, integral_const_mul, hsum] at h
    exact h
  have hc : (normSq A : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (1 / 2 : ℂ) * htot
  exact_mod_cast hc

/-- Griffiths Problem 5.4(a), fermion case: the same normalization constant `|A|² = 1/2` for
`ψ₋ = A[ψa(x₁)ψb(x₂) − ψb(x₁)ψa(x₂)]` (Eq. 5.21). -/
theorem normalization_fermion (A : ℂ) (ψa ψb : ℝ → ℂ)
    (hna : ∫ x, normSq (ψa x) = 1) (hnb : ∫ x, normSq (ψb x) = 1)
    (hab : ∫ x, conj (ψa x) * ψb x = 0) (hI : Integrable (fun x => conj (ψa x) * ψb x))
    (hnorm : ∫ z : ℝ × ℝ, normSq (Griffiths.Ch5.psiMinus A ψa ψb z.1 z.2) = 1) :
    normSq A = 1 / 2 := by
  set T : ℝ → ℂ := fun x => conj (ψa x) * ψb x with hT
  set S : ℝ → ℂ := fun x => conj (ψb x) * ψa x with hS
  have hSconj : S = fun x => conj (T x) := by
    funext x
    simp only [hS, hT, map_mul, conj_conj]
    ring
  have hTint : ∫ x, T x = 0 := hab
  have hSint : ∫ x, S x = 0 := by
    rw [hSconj, integral_conj, hTint, map_zero]
  have hIS : Integrable S := by
    rw [hSconj]
    refine Integrable.mono' hI.norm
      (Complex.continuous_conj.comp_aestronglyMeasurable hI.aestronglyMeasurable)
      (ae_of_all _ fun x => by simp)
  set Fa : ℝ → ℂ := fun x => ((normSq (ψa x) : ℝ) : ℂ) with hFa
  set Fb : ℝ → ℂ := fun x => ((normSq (ψb x) : ℝ) : ℂ) with hFb
  have hFaint : ∫ x, Fa x = 1 := by
    have h : ∫ x, Fa x = ((∫ x, normSq (ψa x) : ℝ) : ℂ) := integral_ofReal
    rw [h, hna]
    simp
  have hFbint : ∫ x, Fb x = 1 := by
    have h : ∫ x, Fb x = ((∫ x, normSq (ψb x) : ℝ) : ℂ) := integral_ofReal
    rw [h, hnb]
    simp
  have hIFa : Integrable Fa := (integrable_of_integral_one hna).ofReal
  have hIFb : Integrable Fb := (integrable_of_integral_one hnb).ofReal
  have key : ∀ z : ℝ × ℝ, ((normSq (Griffiths.Ch5.psiMinus A ψa ψb z.1 z.2) : ℝ) : ℂ)
      = (normSq A : ℂ) * (Fa z.1 * Fb z.2 + Fb z.1 * Fa z.2 - T z.1 * S z.2 - S z.1 * T z.2) := by
    intro z
    rw [Complex.normSq_eq_conj_mul_self (z := Griffiths.Ch5.psiMinus A ψa ψb z.1 z.2)]
    simp only [Griffiths.Ch5.psiMinus, hFa, hFb, hT, hS, Complex.normSq_eq_conj_mul_self,
      map_mul, map_sub]
    ring
  have hint : ∫ z : ℝ × ℝ, ((normSq (Griffiths.Ch5.psiMinus A ψa ψb z.1 z.2) : ℝ) : ℂ) = 1 := by
    have h : ∫ z : ℝ × ℝ, ((normSq (Griffiths.Ch5.psiMinus A ψa ψb z.1 z.2) : ℝ) : ℂ)
        = ((∫ z : ℝ × ℝ, normSq (Griffiths.Ch5.psiMinus A ψa ψb z.1 z.2) : ℝ) : ℂ) := integral_ofReal
    rw [h, hnorm]
    simp
  have hcongr : (fun z : ℝ × ℝ => ((normSq (Griffiths.Ch5.psiMinus A ψa ψb z.1 z.2) : ℝ) : ℂ))
      = fun z : ℝ × ℝ => (normSq A : ℂ) *
          (Fa z.1 * Fb z.2 + Fb z.1 * Fa z.2 - T z.1 * S z.2 - S z.1 * T z.2) :=
    funext key
  have h1 := integrable_sep_prod Fa Fb hIFa hIFb
  have h2 := integrable_sep_prod Fb Fa hIFb hIFa
  have h3 := integrable_sep_prod T S hI hIS
  have h4 := integrable_sep_prod S T hIS hI
  have hsum : ∫ z : ℝ × ℝ, (Fa z.1 * Fb z.2 + Fb z.1 * Fa z.2 - T z.1 * S z.2 - S z.1 * T z.2)
      = 1 + 1 - 0 - 0 := by
    have e1 : Integrable (fun z : ℝ × ℝ => Fa z.1 * Fb z.2 + Fb z.1 * Fa z.2) := h1.add h2
    have e2 : Integrable (fun z : ℝ × ℝ => Fa z.1 * Fb z.2 + Fb z.1 * Fa z.2 - T z.1 * S z.2) :=
      e1.sub h3
    rw [integral_sub e2 h4, integral_sub e1 h3, integral_add h1 h2,
      integral_sep Fa Fb, integral_sep Fb Fa, integral_sep T S, integral_sep S T,
      hFaint, hFbint, hTint, hSint]
    ring
  have htot : (normSq A : ℂ) * (1 + 1 - 0 - 0) = 1 := by
    have h := hint
    rw [hcongr, integral_const_mul, hsum] at h
    exact h
  have hc : (normSq A : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (1 / 2 : ℂ) * htot
  exact_mod_cast hc

/-- Griffiths Problem 5.4(b): if `ψa = ψb` (and it is normalized), then `ψ₊ = 2A ψa(x₁)ψa(x₂)`
and normalization forces `|A|² = 1/4`, i.e. `A = 1/2` up to a phase. -/
theorem normalization_same_state (A : ℂ) (ψa : ℝ → ℂ)
    (hna : ∫ x, normSq (ψa x) = 1)
    (hnorm : ∫ z : ℝ × ℝ, normSq (Griffiths.Ch5.psiPlus A ψa ψa z.1 z.2) = 1) :
    normSq A = 1 / 4 := by
  set Fa : ℝ → ℂ := fun x => ((normSq (ψa x) : ℝ) : ℂ) with hFa
  have hFaint : ∫ x, Fa x = 1 := by
    have h : ∫ x, Fa x = ((∫ x, normSq (ψa x) : ℝ) : ℂ) := integral_ofReal
    rw [h, hna]
    simp
  have hIFa : Integrable Fa := (integrable_of_integral_one hna).ofReal
  have key : ∀ z : ℝ × ℝ, ((normSq (Griffiths.Ch5.psiPlus A ψa ψa z.1 z.2) : ℝ) : ℂ)
      = (normSq A : ℂ) * (4 * (Fa z.1 * Fa z.2)) := by
    intro z
    rw [Complex.normSq_eq_conj_mul_self (z := Griffiths.Ch5.psiPlus A ψa ψa z.1 z.2)]
    simp only [Griffiths.Ch5.psiPlus, hFa, Complex.normSq_eq_conj_mul_self, map_mul, map_add]
    ring
  have hint : ∫ z : ℝ × ℝ, ((normSq (Griffiths.Ch5.psiPlus A ψa ψa z.1 z.2) : ℝ) : ℂ) = 1 := by
    have h : ∫ z : ℝ × ℝ, ((normSq (Griffiths.Ch5.psiPlus A ψa ψa z.1 z.2) : ℝ) : ℂ)
        = ((∫ z : ℝ × ℝ, normSq (Griffiths.Ch5.psiPlus A ψa ψa z.1 z.2) : ℝ) : ℂ) := integral_ofReal
    rw [h, hnorm]
    simp
  have hcongr : (fun z : ℝ × ℝ => ((normSq (Griffiths.Ch5.psiPlus A ψa ψa z.1 z.2) : ℝ) : ℂ))
      = fun z : ℝ × ℝ => (normSq A : ℂ) * (4 * (Fa z.1 * Fa z.2)) :=
    funext key
  have htot : (normSq A : ℂ) * (4 * 1) = 1 := by
    have h := hint
    rw [hcongr, integral_const_mul, integral_const_mul, integral_sep, hFaint] at h
    linear_combination h
  have hc : (normSq A : ℂ) = ((1 / 4 : ℝ) : ℂ) := by
    push_cast
    linear_combination (1 / 4 : ℂ) * htot
  exact_mod_cast hc

/-! ## 8. Exchange forces (Griffiths Eqs. 5.22–5.26) -/

/-- Integrability transfers along pointwise equality of functions. -/
lemma integrable_congr_fun {f g : ℝ → ℂ} (hf : Integrable f) (h : ∀ x, f x = g x) :
    Integrable g := by
  have : f = g := funext h
  exact this ▸ hf

/-- Integrability of the conjugate of an integrable function. -/
lemma integrable_conj_fun {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun x => conj (f x)) :=
  Integrable.mono' hf.norm
    (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun x => by simp)

/-- The separable quadratic integral `∫∫ (x₁ − x₂)² u(x₁) v(x₂)`, factorized into one-particle
moments. This is the algebra behind Griffiths Eqs. (5.22)–(5.23). -/
lemma sep_quad (u v : ℝ → ℂ)
    (hu0 : Integrable u) (hu1 : Integrable (fun x : ℝ => (x : ℂ) * u x))
    (hu2 : Integrable (fun x : ℝ => (x : ℂ) ^ 2 * u x))
    (hv0 : Integrable v) (hv1 : Integrable (fun x : ℝ => (x : ℂ) * v x))
    (hv2 : Integrable (fun x : ℝ => (x : ℂ) ^ 2 * v x)) :
    Integrable (fun z : ℝ × ℝ => ((z.1 - z.2 : ℝ) : ℂ) ^ 2 * (u z.1 * v z.2)) ∧
    ∫ z : ℝ × ℝ, ((z.1 - z.2 : ℝ) : ℂ) ^ 2 * (u z.1 * v z.2)
      = (∫ x : ℝ, (x : ℂ) ^ 2 * u x) * (∫ x, v x)
        - 2 * ((∫ x : ℝ, (x : ℂ) * u x) * (∫ x : ℝ, (x : ℂ) * v x))
        + (∫ x, u x) * (∫ x : ℝ, (x : ℂ) ^ 2 * v x) := by
  have hpt : (fun z : ℝ × ℝ => ((z.1 - z.2 : ℝ) : ℂ) ^ 2 * (u z.1 * v z.2))
      = fun z : ℝ × ℝ => ((z.1 : ℂ) ^ 2 * u z.1) * v z.2
          - 2 * (((z.1 : ℂ) * u z.1) * ((z.2 : ℂ) * v z.2)) + u z.1 * ((z.2 : ℂ) ^ 2 * v z.2) := by
    funext z
    push_cast
    ring
  have i1 : Integrable (fun z : ℝ × ℝ => ((z.1 : ℂ) ^ 2 * u z.1) * v z.2) :=
    integrable_sep_prod (fun x => (x : ℂ) ^ 2 * u x) v hu2 hv0
  have i2 : Integrable (fun z : ℝ × ℝ => ((z.1 : ℂ) * u z.1) * ((z.2 : ℂ) * v z.2)) :=
    integrable_sep_prod (fun x => (x : ℂ) * u x) (fun x => (x : ℂ) * v x) hu1 hv1
  have i3 : Integrable (fun z : ℝ × ℝ => u z.1 * ((z.2 : ℂ) ^ 2 * v z.2)) :=
    integrable_sep_prod u (fun x => (x : ℂ) ^ 2 * v x) hu0 hv2
  have i2' : Integrable (fun z : ℝ × ℝ => 2 * (((z.1 : ℂ) * u z.1) * ((z.2 : ℂ) * v z.2))) :=
    i2.const_mul 2
  have j1 : Integrable (fun z : ℝ × ℝ => ((z.1 : ℂ) ^ 2 * u z.1) * v z.2
      - 2 * (((z.1 : ℂ) * u z.1) * ((z.2 : ℂ) * v z.2))) := i1.sub i2'
  have hint : Integrable (fun z : ℝ × ℝ => ((z.1 : ℂ) ^ 2 * u z.1) * v z.2
      - 2 * (((z.1 : ℂ) * u z.1) * ((z.2 : ℂ) * v z.2)) + u z.1 * ((z.2 : ℂ) ^ 2 * v z.2)) :=
    j1.add i3
  rw [hpt]
  refine ⟨hint, ?_⟩
  rw [integral_add j1 i3, integral_sub i1 i2', integral_const_mul 2,
    integral_sep (fun x => (x : ℂ) ^ 2 * u x) v,
    integral_sep (fun x => (x : ℂ) * u x) (fun x => (x : ℂ) * v x),
    integral_sep u (fun x => (x : ℂ) ^ 2 * v x)]

/-- Griffiths Eqs. (5.22)–(5.26) (the exchange-force expectation value). For normalized
`ψa, ψb` (Problem 5.4 normalization `|A|² = 1/2`, Eqs. 5.20–5.21) with the overlap
integrand `conj(ψa)ψb` and the first and second moments integrable (explicit side
conditions), the expectation of `(x₁ − x₂)²` in `ψ_σ` is
`⟨x²⟩_a + ⟨x²⟩_b − 2⟨x⟩_a⟨x⟩_b − 2σ |⟨x⟩_ab|²` with `⟨x⟩_ab = ∫ x ψa* ψb dx` (Eq. 5.24).
Bosons: `σ = +1`, giving Eq. (5.25) with the upper sign; fermions: `σ = −1`, lower sign.
The difference between the two cases is `−2σ|⟨x⟩_ab|²`, i.e. Eq. (5.26). -/
theorem exchange_expectation (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (A : ℂ) (ψa ψb : ℝ → ℂ)
    (hA : normSq A = 1 / 2)
    (hna : ∫ x, normSq (ψa x) = 1) (hnb : ∫ x, normSq (ψb x) = 1)
    (hab : ∫ x, conj (ψa x) * ψb x = 0) (hI : Integrable (fun x => conj (ψa x) * ψb x))
    (hX2a : Integrable (fun x : ℝ => x ^ 2 * normSq (ψa x)))
    (hX1a : Integrable (fun x : ℝ => x * normSq (ψa x)))
    (hX2b : Integrable (fun x : ℝ => x ^ 2 * normSq (ψb x)))
    (hX1b : Integrable (fun x : ℝ => x * normSq (ψb x)))
    (hX2T : Integrable (fun x : ℝ => (x : ℂ) ^ 2 * (conj (ψa x) * ψb x)))
    (hX1T : Integrable (fun x : ℝ => (x : ℂ) * (conj (ψa x) * ψb x))) :
    ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * normSq (psiSign σ A ψa ψb z.1 z.2)
      = (∫ x : ℝ, x ^ 2 * normSq (ψa x)) + (∫ x : ℝ, x ^ 2 * normSq (ψb x))
        - 2 * ((∫ x : ℝ, x * normSq (ψa x)) * (∫ x : ℝ, x * normSq (ψb x)))
        - 2 * σ * normSq (∫ x : ℝ, (x : ℂ) * (conj (ψa x) * ψb x)) := by
  set T : ℝ → ℂ := fun x => conj (ψa x) * ψb x with hT
  set S : ℝ → ℂ := fun x : ℝ => conj (ψb x) * ψa x with hS
  set xab : ℂ := ∫ x : ℝ, (x : ℂ) * T x with hxab
  have hSconj : S = fun x : ℝ => conj (T x) := by
    funext x
    simp only [hS, hT, map_mul, conj_conj]
    ring
  have hTint : ∫ x, T x = 0 := hab
  have hSint : ∫ x, S x = 0 := by
    rw [hSconj, integral_conj, hTint, map_zero]
  have hIS : Integrable S := by
    rw [hSconj]
    exact integrable_conj_fun hI
  have hX1S : ∫ x : ℝ, (x : ℂ) * S x = conj xab := by
    have h : (fun x : ℝ => (x : ℂ) * S x) = fun x : ℝ => conj ((x : ℂ) * T x) := by
      funext x
      simp only [hS, hT, map_mul, Complex.conj_ofReal, conj_conj]
      ring
    rw [h, integral_conj]
  have hIX1S : Integrable (fun x : ℝ => (x : ℂ) * S x) := by
    have h : (fun x : ℝ => (x : ℂ) * S x) = fun x : ℝ => conj ((x : ℂ) * T x) := by
      funext x
      simp only [hS, hT, map_mul, Complex.conj_ofReal, conj_conj]
      ring
    rw [h]
    exact integrable_conj_fun hX1T
  have hIX2S : Integrable (fun x : ℝ => (x : ℂ) ^ 2 * S x) := by
    have h : (fun x : ℝ => (x : ℂ) ^ 2 * S x) = fun x : ℝ => conj ((x : ℂ) ^ 2 * T x) := by
      funext x
      simp only [hS, hT, map_mul, map_pow, Complex.conj_ofReal, conj_conj]
      ring
    rw [h]
    exact integrable_conj_fun hX2T
  set Fa : ℝ → ℂ := fun x : ℝ => ((normSq (ψa x) : ℝ) : ℂ) with hFa
  set Fb : ℝ → ℂ := fun x : ℝ => ((normSq (ψb x) : ℝ) : ℂ) with hFb
  have hFaint : ∫ x, Fa x = 1 := by
    have h : ∫ x, Fa x = ((∫ x, normSq (ψa x) : ℝ) : ℂ) := integral_ofReal
    rw [h, hna]
    simp
  have hFbint : ∫ x, Fb x = 1 := by
    have h : ∫ x, Fb x = ((∫ x, normSq (ψb x) : ℝ) : ℂ) := integral_ofReal
    rw [h, hnb]
    simp
  have hIFa : Integrable Fa := (integrable_of_integral_one hna).ofReal
  have hIFb : Integrable Fb := (integrable_of_integral_one hnb).ofReal
  have hX1Fa : Integrable (fun x : ℝ => (x : ℂ) * Fa x) :=
    integrable_congr_fun hX1a.ofReal (fun x => by simp [hFa])
  have hX2Fa : Integrable (fun x : ℝ => (x : ℂ) ^ 2 * Fa x) :=
    integrable_congr_fun hX2a.ofReal (fun x => by simp [hFa])
  have hX1Fb : Integrable (fun x : ℝ => (x : ℂ) * Fb x) :=
    integrable_congr_fun hX1b.ofReal (fun x => by simp [hFb])
  have hX2Fb : Integrable (fun x : ℝ => (x : ℂ) ^ 2 * Fb x) :=
    integrable_congr_fun hX2b.ofReal (fun x => by simp [hFb])
  have hσ2 : σ ^ 2 = 1 := by
    rcases hσ with h | h <;> simp [h]
  -- pointwise identity: |ψ_σ|² = |A|²(|p|² + σ²|q|² + σ(conj p q + conj q p)), σ real
  have key : ∀ z : ℝ × ℝ, ((((z.1 - z.2) ^ 2 * normSq (psiSign σ A ψa ψb z.1 z.2)) : ℝ) : ℂ)
      = (normSq A : ℂ) * (((z.1 - z.2 : ℝ) : ℂ) ^ 2 * (Fa z.1 * Fb z.2)
          + ((z.1 - z.2 : ℝ) : ℂ) ^ 2 * (Fb z.1 * Fa z.2)
          + (σ : ℂ) * (((z.1 - z.2 : ℝ) : ℂ) ^ 2 * (T z.1 * S z.2))
          + (σ : ℂ) * (((z.1 - z.2 : ℝ) : ℂ) ^ 2 * (S z.1 * T z.2))) := by
    intro z
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self (z := psiSign σ A ψa ψb z.1 z.2)]
    have hσc : (conj (σ : ℂ)) = (σ : ℂ) := Complex.conj_ofReal σ
    have hσ2c : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
    simp only [psiSign, hFa, hFb, hT, hS, Complex.normSq_eq_conj_mul_self, map_mul, map_add,
      hσc]
    push_cast
    linear_combination ((conj A * A) * (((z.1 : ℂ) - (z.2 : ℂ)) ^ 2 *
      (conj (ψb z.1) * ψb z.1) * (conj (ψa z.2) * ψa z.2))) * hσ2c
  have hM2a : ((∫ x : ℝ, x ^ 2 * normSq (ψa x) : ℝ) : ℂ) = ∫ x : ℝ, (x : ℂ) ^ 2 * Fa x := by
    have h : ∫ x : ℝ, ((x ^ 2 * normSq (ψa x) : ℝ) : ℂ) = ((∫ x : ℝ, x ^ 2 * normSq (ψa x) : ℝ) : ℂ) :=
      integral_ofReal
    rw [← h]
    congr 1
    funext x
    simp [hFa]
  have hM2b : ((∫ x : ℝ, x ^ 2 * normSq (ψb x) : ℝ) : ℂ) = ∫ x : ℝ, (x : ℂ) ^ 2 * Fb x := by
    have h : ∫ x : ℝ, ((x ^ 2 * normSq (ψb x) : ℝ) : ℂ) = ((∫ x : ℝ, x ^ 2 * normSq (ψb x) : ℝ) : ℂ) :=
      integral_ofReal
    rw [← h]
    congr 1
    funext x
    simp [hFb]
  have hM1a : ((∫ x : ℝ, x * normSq (ψa x) : ℝ) : ℂ) = ∫ x : ℝ, (x : ℂ) * Fa x := by
    have h : ∫ x : ℝ, ((x * normSq (ψa x) : ℝ) : ℂ) = ((∫ x : ℝ, x * normSq (ψa x) : ℝ) : ℂ) :=
      integral_ofReal
    rw [← h]
    congr 1
    funext x
    simp [hFa]
  have hM1b : ((∫ x : ℝ, x * normSq (ψb x) : ℝ) : ℂ) = ∫ x : ℝ, (x : ℂ) * Fb x := by
    have h : ∫ x : ℝ, ((x * normSq (ψb x) : ℝ) : ℂ) = ((∫ x : ℝ, x * normSq (ψb x) : ℝ) : ℂ) :=
      integral_ofReal
    rw [← h]
    congr 1
    funext x
    simp [hFb]
  have q1 := sep_quad Fa Fb hIFa hX1Fa hX2Fa hIFb hX1Fb hX2Fb
  have q2 := sep_quad Fb Fa hIFb hX1Fb hX2Fb hIFa hX1Fa hX2Fa
  have q3 := sep_quad T S hI hX1T hX2T hIS hIX1S hIX2S
  have q4 := sep_quad S T hIS hIX1S hIX2S hI hX1T hX2T
  have I1 := q1.1
  have I2 := q2.1
  have I3 := q3.1
  have I4 := q4.1
  have J3 : Integrable (fun z : ℝ × ℝ => (σ : ℂ) * (((z.1 - z.2 : ℝ) : ℂ) ^ 2 * (T z.1 * S z.2))) :=
    I3.const_mul _
  have J4 : Integrable (fun z : ℝ × ℝ => (σ : ℂ) * (((z.1 - z.2 : ℝ) : ℂ) ^ 2 * (S z.1 * T z.2))) :=
    I4.const_mul _
  have J12 : Integrable (fun z : ℝ × ℝ => ((z.1 - z.2 : ℝ) : ℂ) ^ 2 * (Fa z.1 * Fb z.2)
      + ((z.1 - z.2 : ℝ) : ℂ) ^ 2 * (Fb z.1 * Fa z.2)) := I1.add I2
  have J123 : Integrable (fun z : ℝ × ℝ => ((z.1 - z.2 : ℝ) : ℂ) ^ 2 * (Fa z.1 * Fb z.2)
      + ((z.1 - z.2 : ℝ) : ℂ) ^ 2 * (Fb z.1 * Fa z.2)
      + (σ : ℂ) * (((z.1 - z.2 : ℝ) : ℂ) ^ 2 * (T z.1 * S z.2))) := J12.add J3
  have hLHS : ((∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * normSq (psiSign σ A ψa ψb z.1 z.2) : ℝ) : ℂ)
      = ∫ z : ℝ × ℝ, ((((z.1 - z.2) ^ 2 * normSq (psiSign σ A ψa ψb z.1 z.2)) : ℝ) : ℂ) :=
    integral_ofReal.symm
  apply Complex.ofReal_injective
  rw [hLHS, funext key, integral_const_mul, integral_add J123 J4, integral_add J12 J3,
    integral_add I1 I2, integral_const_mul (σ : ℂ), integral_const_mul (σ : ℂ),
    q1.2, q2.2, q3.2, q4.2, hFaint, hFbint, hTint, hSint, hX1S, ← hxab]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hM2a, hM2b, hM1a, hM1b, Complex.normSq_eq_conj_mul_self (z := xab), hA]
  push_cast
  ring

/-- Moments of a density, cast to `ℂ`: `↑(∫ xᵏ |ψ|²) = ∫ xᵏ |ψ|²` (as complex integrands). -/
lemma cast_moment (ψ : ℝ → ℂ) (k : ℕ) :
    ((∫ x : ℝ, x ^ k * normSq (ψ x) : ℝ) : ℂ) = ∫ x : ℝ, (x : ℂ) ^ k * ((normSq (ψ x) : ℝ) : ℂ) := by
  have h : ∫ x : ℝ, (((x ^ k * normSq (ψ x)) : ℝ) : ℂ)
      = ((∫ x : ℝ, x ^ k * normSq (ψ x) : ℝ) : ℂ) := integral_ofReal
  rw [← h]
  congr 1
  funext x
  push_cast
  ring

/-- First moment version of `cast_moment`. -/
lemma cast_moment1 (ψ : ℝ → ℂ) :
    ((∫ x : ℝ, x * normSq (ψ x) : ℝ) : ℂ) = ∫ x : ℝ, (x : ℂ) * ((normSq (ψ x) : ℝ) : ℂ) := by
  have h : ∫ x : ℝ, (((x * normSq (ψ x)) : ℝ) : ℂ)
      = ((∫ x : ℝ, x * normSq (ψ x) : ℝ) : ℂ) := integral_ofReal
  rw [← h]
  congr 1
  funext x
  push_cast
  ring

/-- Griffiths Eq. (5.23): for distinguishable particles in `ψa(x₁)ψb(x₂)` (Eq. 5.19),
`⟨(x₁ − x₂)²⟩_d = ⟨x²⟩_a + ⟨x²⟩_b − 2⟨x⟩_a⟨x⟩_b`. Moments are integrable by explicit
hypotheses. -/
theorem eq5_23_distinguishable (ψa ψb : ℝ → ℂ)
    (hna : ∫ x, normSq (ψa x) = 1) (hnb : ∫ x, normSq (ψb x) = 1)
    (hX2a : Integrable (fun x : ℝ => x ^ 2 * normSq (ψa x)))
    (hX1a : Integrable (fun x : ℝ => x * normSq (ψa x)))
    (hX2b : Integrable (fun x : ℝ => x ^ 2 * normSq (ψb x)))
    (hX1b : Integrable (fun x : ℝ => x * normSq (ψb x))) :
    ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * (normSq (ψa z.1) * normSq (ψb z.2))
      = (∫ x : ℝ, x ^ 2 * normSq (ψa x)) + (∫ x : ℝ, x ^ 2 * normSq (ψb x))
        - 2 * ((∫ x : ℝ, x * normSq (ψa x)) * (∫ x : ℝ, x * normSq (ψb x))) := by
  set Fa : ℝ → ℂ := fun x : ℝ => ((normSq (ψa x) : ℝ) : ℂ) with hFa
  set Fb : ℝ → ℂ := fun x : ℝ => ((normSq (ψb x) : ℝ) : ℂ) with hFb
  have hFaint : ∫ x, Fa x = 1 := by
    have h : ∫ x, Fa x = ((∫ x, normSq (ψa x) : ℝ) : ℂ) := integral_ofReal
    rw [h, hna]
    simp
  have hFbint : ∫ x, Fb x = 1 := by
    have h : ∫ x, Fb x = ((∫ x, normSq (ψb x) : ℝ) : ℂ) := integral_ofReal
    rw [h, hnb]
    simp
  have hIFa : Integrable Fa := (integrable_of_integral_one hna).ofReal
  have hIFb : Integrable Fb := (integrable_of_integral_one hnb).ofReal
  have hX1Fa : Integrable (fun x : ℝ => (x : ℂ) * Fa x) :=
    integrable_congr_fun hX1a.ofReal (fun x => by simp [hFa])
  have hX2Fa : Integrable (fun x : ℝ => (x : ℂ) ^ 2 * Fa x) :=
    integrable_congr_fun hX2a.ofReal (fun x => by simp [hFa])
  have hX1Fb : Integrable (fun x : ℝ => (x : ℂ) * Fb x) :=
    integrable_congr_fun hX1b.ofReal (fun x => by simp [hFb])
  have hX2Fb : Integrable (fun x : ℝ => (x : ℂ) ^ 2 * Fb x) :=
    integrable_congr_fun hX2b.ofReal (fun x => by simp [hFb])
  have q := sep_quad Fa Fb hIFa hX1Fa hX2Fa hIFb hX1Fb hX2Fb
  have hLHS : ((∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * (normSq (ψa z.1) * normSq (ψb z.2)) : ℝ) : ℂ)
      = ∫ z : ℝ × ℝ, ((z.1 - z.2 : ℝ) : ℂ) ^ 2 * (Fa z.1 * Fb z.2) := by
    have h : ∫ z : ℝ × ℝ, ((((z.1 - z.2) ^ 2 * (normSq (ψa z.1) * normSq (ψb z.2))) : ℝ) : ℂ)
        = ((∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * (normSq (ψa z.1) * normSq (ψb z.2)) : ℝ) : ℂ) :=
      integral_ofReal
    rw [← h]
    congr 1
    funext z
    simp [hFa, hFb]
  apply Complex.ofReal_injective
  rw [hLHS, q.2, hFaint, hFbint]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [cast_moment ψa 2, cast_moment ψb 2, cast_moment1 ψa, cast_moment1 ψb]
  simp only [hFa, hFb]
  ring

/-- Griffiths Eq. (5.26): bosons are (weakly) closer together than distinguishable particles,
and fermions farther apart: `⟨(Δx)²⟩₊ ≤ ⟨(Δx)²⟩_d ≤ ⟨(Δx)²⟩₋`. Both inequalities follow from
Eq. (5.25)–(5.26) since `|⟨x⟩_ab|² ≥ 0`. -/
theorem eq5_26_ordering (A : ℂ) (ψa ψb : ℝ → ℂ)
    (hA : normSq A = 1 / 2)
    (hna : ∫ x, normSq (ψa x) = 1) (hnb : ∫ x, normSq (ψb x) = 1)
    (hab : ∫ x, conj (ψa x) * ψb x = 0) (hI : Integrable (fun x => conj (ψa x) * ψb x))
    (hX2a : Integrable (fun x : ℝ => x ^ 2 * normSq (ψa x)))
    (hX1a : Integrable (fun x : ℝ => x * normSq (ψa x)))
    (hX2b : Integrable (fun x : ℝ => x ^ 2 * normSq (ψb x)))
    (hX1b : Integrable (fun x : ℝ => x * normSq (ψb x)))
    (hX2T : Integrable (fun x : ℝ => (x : ℂ) ^ 2 * (conj (ψa x) * ψb x)))
    (hX1T : Integrable (fun x : ℝ => (x : ℂ) * (conj (ψa x) * ψb x))) :
    (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * normSq (psiSign 1 A ψa ψb z.1 z.2))
        ≤ ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * (normSq (ψa z.1) * normSq (ψb z.2))
      ∧ (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * (normSq (ψa z.1) * normSq (ψb z.2)))
        ≤ ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * normSq (psiSign (-1) A ψa ψb z.1 z.2) := by
  have ep := exchange_expectation 1 (Or.inl rfl) A ψa ψb hA hna hnb hab hI hX2a hX1a hX2b hX1b
    hX2T hX1T
  have em := exchange_expectation (-1) (Or.inr rfl) A ψa ψb hA hna hnb hab hI hX2a hX1a hX2b hX1b
    hX2T hX1T
  have ed := eq5_23_distinguishable ψa ψb hna hnb hX2a hX1a hX2b hX1b
  have hN : 0 ≤ normSq (∫ x : ℝ, (x : ℂ) * (conj (ψa x) * ψb x)) := Complex.normSq_nonneg _
  rw [ep, em, ed]
  constructor <;> linarith

/-- Griffiths Eq. (5.26), as an identity: the boson and fermion values of `⟨(x₁−x₂)²⟩` differ
from the distinguishable value by `∓ 2|⟨x⟩_ab|²`, where `⟨x⟩_ab = ∫ x ψa* ψb dx` (Eq. 5.24). -/
theorem eq5_26_identity (A : ℂ) (ψa ψb : ℝ → ℂ)
    (hA : normSq A = 1 / 2)
    (hna : ∫ x, normSq (ψa x) = 1) (hnb : ∫ x, normSq (ψb x) = 1)
    (hab : ∫ x, conj (ψa x) * ψb x = 0) (hI : Integrable (fun x => conj (ψa x) * ψb x))
    (hX2a : Integrable (fun x : ℝ => x ^ 2 * normSq (ψa x)))
    (hX1a : Integrable (fun x : ℝ => x * normSq (ψa x)))
    (hX2b : Integrable (fun x : ℝ => x ^ 2 * normSq (ψb x)))
    (hX1b : Integrable (fun x : ℝ => x * normSq (ψb x)))
    (hX2T : Integrable (fun x : ℝ => (x : ℂ) ^ 2 * (conj (ψa x) * ψb x)))
    (hX1T : Integrable (fun x : ℝ => (x : ℂ) * (conj (ψa x) * ψb x))) :
    (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * normSq (psiSign 1 A ψa ψb z.1 z.2))
        = (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * (normSq (ψa z.1) * normSq (ψb z.2)))
          - 2 * normSq (∫ x : ℝ, (x : ℂ) * (conj (ψa x) * ψb x))
    ∧ (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * normSq (psiSign (-1) A ψa ψb z.1 z.2))
        = (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * (normSq (ψa z.1) * normSq (ψb z.2)))
          + 2 * normSq (∫ x : ℝ, (x : ℂ) * (conj (ψa x) * ψb x)) := by
  have ep := exchange_expectation 1 (Or.inl rfl) A ψa ψb hA hna hnb hab hI hX2a hX1a hX2b hX1b
    hX2T hX1T
  have em := exchange_expectation (-1) (Or.inr rfl) A ψa ψb hA hna hnb hab hI hX2a hX1a hX2b hX1b
    hX2T hX1T
  have ed := eq5_23_distinguishable ψa ψb hna hnb hX2a hX1a hX2b hX1b
  rw [ep, em, ed]
  constructor <;> ring

/-- Griffiths Problem 5.6 (closed form, moment level). For two particles in the infinite well
with `ψn` and `ψl` (`n ≠ l`), the one-particle moments are `⟨x⟩ = a/2`,
`⟨x²⟩_n = a²(1/3 − 1/(2n²π²))` and the overlap `|⟨x⟩_nl|²` is
`64a²n²l²/(π⁴(n²−l²)⁴)` when `n + l` is odd and `0` when `n + l` is even. Then
`⟨(x₁−x₂)²⟩_d = a²/6 − (a²/2π²)(1/n² + 1/l²)` (distinguishable), and the bosonic and fermionic
values are `∓ 2|⟨x⟩_nl|²` away from it (Eqs. 5.23, 5.25–5.26). The one-particle integrals
are taken as hypotheses here (they are standard infinite-well integrals not re-derived).

PARTIAL (coverage): the statement is pure algebra in the moments `X1n, X1l, X2n, X2l, xnl`,
which are free reals/complexes constrained by `h1n, h1l, h2n, h2l, hx`. Nothing here links
them to `wellPsi` or to a truncation of it to `[0,a]`, and `hnl` is unused. A derivation of
the moments from the infinite-well states is not yet formalised. The book's "Eq. 2.28" for
`ψₙ` in Problem 5.6 is an erratum candidate: `ψₙ` is Eq. (2.31) (Eq. 2.28 is `ka = nπ`). -/
theorem problem56_closed (a : ℝ) (n l : ℕ) (_hn : 0 < n) (_hl : 0 < l) (_hnl : n ≠ l)
    (X1n X1l X2n X2l : ℝ) (xnl : ℂ)
    (h1n : X1n = a / 2) (h1l : X1l = a / 2)
    (h2n : X2n = a ^ 2 * (1 / 3 - 1 / (2 * (n : ℝ) ^ 2 * π ^ 2)))
    (h2l : X2l = a ^ 2 * (1 / 3 - 1 / (2 * (l : ℝ) ^ 2 * π ^ 2)))
    (hx : normSq xnl = if (n + l) % 2 = 1 then
        64 * a ^ 2 * (n : ℝ) ^ 2 * (l : ℝ) ^ 2 / (π ^ 4 * ((n : ℝ) ^ 2 - (l : ℝ) ^ 2) ^ 4)
      else 0) :
    (X2n + X2l - 2 * X1n * X1l
        = a ^ 2 / 6 - a ^ 2 / (2 * π ^ 2) * (1 / (n : ℝ) ^ 2 + 1 / (l : ℝ) ^ 2))
    ∧ ((n + l) % 2 = 1 →
        (X2n + X2l - 2 * X1n * X1l - 2 * normSq xnl
            = X2n + X2l - 2 * X1n * X1l
              - 128 * a ^ 2 * (n : ℝ) ^ 2 * (l : ℝ) ^ 2 / (π ^ 4 * ((n : ℝ) ^ 2 - (l : ℝ) ^ 2) ^ 4))
        ∧ (X2n + X2l - 2 * X1n * X1l + 2 * normSq xnl
            = X2n + X2l - 2 * X1n * X1l
              + 128 * a ^ 2 * (n : ℝ) ^ 2 * (l : ℝ) ^ 2 / (π ^ 4 * ((n : ℝ) ^ 2 - (l : ℝ) ^ 2) ^ 4)))
    ∧ ((n + l) % 2 ≠ 1 →
        X2n + X2l - 2 * X1n * X1l - 2 * normSq xnl = X2n + X2l - 2 * X1n * X1l
        ∧ X2n + X2l - 2 * X1n * X1l + 2 * normSq xnl = X2n + X2l - 2 * X1n * X1l) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h1n, h1l, h2n, h2l]
    ring
  · intro hodd
    rw [hx]
    simp only [hodd, ↓reduceIte]
    constructor <;> ring
  · intro hodd
    rw [hx]
    simp only [hodd, ↓reduceIte]
    constructor <;> ring

/-- Griffiths Problem 5.7(b): harmonic oscillator, one particle in `ψ₀` and one in `ψ₁`.
With `⟨x⟩₀ = ⟨x⟩₁ = 0`, `⟨x²⟩₀ = ħ/2mω`, `⟨x²⟩₁ = 3ħ/2mω` and `|⟨x⟩₀₁|² = ħ/2mω`
(all from the harmonic-oscillator states), Eqs. 5.23 and 5.25 give
`⟨(x₁−x₂)²⟩ = 2ħ/mω` (distinguishable), `ħ/mω` (bosons), `3ħ/mω` (fermions).

PARTIAL (coverage): pure arithmetic in the hypothesised moments `X2₀, X2₁, X1₀, X1₁, N`;
no oscillator wave function is linked to them. Parts (a), (c) and (d) (plots and the
construction of the symmetrised wave functions for the oscillator) are not formalised here. -/
theorem problem57_HO (ħ m ω : ℝ) (_hħ : 0 < ħ) (_hm : 0 < m) (_hω : 0 < ω)
    (X1₀ X1₁ X2₀ X2₁ N : ℝ)
    (h1₀ : X1₀ = 0) (h1₁ : X1₁ = 0)
    (h2₀ : X2₀ = ħ / (2 * m * ω)) (h2₁ : X2₁ = 3 * ħ / (2 * m * ω))
    (hN : N = ħ / (2 * m * ω)) :
    (X2₀ + X2₁ - 2 * X1₀ * X1₁ = 2 * ħ / (m * ω))
    ∧ (X2₀ + X2₁ - 2 * X1₀ * X1₁ - 2 * N = ħ / (m * ω))
    ∧ (X2₀ + X2₁ - 2 * X1₀ * X1₁ + 2 * N = 3 * ħ / (m * ω)) := by
  subst h1₀ h1₁ h2₀ h2₁ hN
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

end Griffiths.Ch5.Problem5_4

namespace Griffiths.Ch5.Problem5_5

/-! ## Problem 5.5: two-particle infinite well, symmetrized eigenstates

Inside the well `V = 0`, and each one-particle state `ψₙ = wellPsi a n` satisfies
`ψₙ'' = −(nπ/a)² ψₙ` on all of `ℝ`. The symmetrized states `ψ_σ` of Eq. (5.17) are
finite sums of products; the lemmas below compute `∂²/∂x₁²` and `∂²/∂x₂²` of such sums
(the factors are smooth, so the derivatives of sums split). -/

open Griffiths.Ch5

lemma differentiable_wellPsi (a : ℝ) (n : ℕ) : Differentiable ℝ (wellPsi a n) :=
  fun x => (hasDerivAt_wellPsi a n x).differentiableAt

lemma deriv_wellPsi_eq (a : ℝ) (n : ℕ) :
    deriv (wellPsi a n) = fun y : ℝ =>
      ((Real.sqrt (2 / a) * (((n : ℝ) * π / a) * Real.cos (((n : ℝ) * π / a) * y)) : ℝ) : ℂ) := by
  funext y
  rw [(hasDerivAt_wellPsi a n y).deriv]
  have hk : (n : ℝ) * π * y / a = ((n : ℝ) * π / a) * y := by ring
  rw [hk]

lemma differentiable_deriv_wellPsi (a : ℝ) (n : ℕ) : Differentiable ℝ (deriv (wellPsi a n)) := by
  rw [deriv_wellPsi_eq]
  intro x
  exact ((((hasDerivAt_cos_lin ((n : ℝ) * π / a) x).const_mul ((n : ℝ) * π / a)).const_mul
    (Real.sqrt (2 / a))).ofReal_comp).differentiableAt

/-- Second derivative in `x₁` of a two-term sum of products (smooth factors). -/
lemma pd11_lin (f g h k : ℝ → ℂ) (c₁ c₂ : ℂ) (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hdf : Differentiable ℝ (deriv f)) (hdh : Differentiable ℝ (deriv h)) (x y : ℝ) :
    pd11 (fun a b => c₁ * (f a * g b) + c₂ * (h a * k b)) x y
      = c₁ * (deriv (deriv f) x * g y) + c₂ * (deriv (deriv h) x * k y) := by
  have hp1 : (fun z => pd1 (fun a b => c₁ * (f a * g b) + c₂ * (h a * k b)) z y)
      = fun z => c₁ * (deriv f z * g y) + c₂ * (deriv h z * k y) := by
    funext z
    unfold pd1
    exact (((hf z).hasDerivAt.mul_const (g y)).const_mul c₁ |>.add
      (((hh z).hasDerivAt.mul_const (k y)).const_mul c₂)).deriv
  unfold pd11
  rw [hp1]
  exact ((((hdf x).hasDerivAt.mul_const (g y)).const_mul c₁).add
    (((hdh x).hasDerivAt.mul_const (k y)).const_mul c₂)).deriv

/-- Second derivative in `x₂` of a two-term sum of products (smooth factors). -/
lemma pd22_lin (f g h k : ℝ → ℂ) (c₁ c₂ : ℂ) (hg : Differentiable ℝ g) (hk : Differentiable ℝ k)
    (hdg : Differentiable ℝ (deriv g)) (hdk : Differentiable ℝ (deriv k)) (x y : ℝ) :
    pd22 (fun a b => c₁ * (f a * g b) + c₂ * (h a * k b)) x y
      = c₁ * (f x * deriv (deriv g) y) + c₂ * (h x * deriv (deriv k) y) := by
  have hp2 : (fun z => pd2 (fun a b => c₁ * (f a * g b) + c₂ * (h a * k b)) x z)
      = fun z => c₁ * (f x * deriv g z) + c₂ * (h x * deriv k z) := by
    funext z
    unfold pd2
    exact ((((hg z).hasDerivAt.const_mul (f x)).const_mul c₁).add
      (((hk z).hasDerivAt.const_mul (h x)).const_mul c₂)).deriv
  unfold pd22
  rw [hp2]
  exact ((((hdg y).hasDerivAt.const_mul (f x)).const_mul c₁).add
    (((hdk y).hasDerivAt.const_mul (h x)).const_mul c₂)).deriv

/-- Griffiths Problem 5.5(a) / Example 5.1 (general form): the symmetrized state
`ψ_σ = A[ψ_{n₁}(x₁)ψ_{n₂}(x₂) + σ ψ_{n₂}(x₁)ψ_{n₁}(x₂)]` (Eq. 5.17; `σ = +1` bosons,
`σ = −1` fermions) of two particles of mass `m` in the infinite well is an eigenfunction of
the two-particle Hamiltonian `Ĥ = −(ħ²/2m)(∂₁² + ∂₂²)` with eigenvalue `(n₁² + n₂²)K`,
`K = π²ħ²/(2ma²)`. -/
theorem psiSign_TISE2 {ħ m a : ℝ} (hm : 0 < m) (ha : 0 < a) (σ : ℝ) (A : ℂ) (n₁ n₂ : ℕ) :
    TISE2 ħ m m (fun _ _ => 0) (psiSign σ A (wellPsi a n₁) (wellPsi a n₂))
      (((n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2) * wellK ħ m a) := by
  intro x y
  have hpsi : psiSign σ A (wellPsi a n₁) (wellPsi a n₂)
      = fun u v => A * (wellPsi a n₁ u * wellPsi a n₂ v)
          + (A * (σ : ℂ)) * (wellPsi a n₂ u * wellPsi a n₁ v) := by
    funext u v
    unfold psiSign
    ring
  rw [hpsi]
  unfold twoHam
  rw [pd11_lin (wellPsi a n₁) (wellPsi a n₂) (wellPsi a n₂) (wellPsi a n₁) A (A * (σ : ℂ))
      (differentiable_wellPsi a n₁) (differentiable_wellPsi a n₂)
      (differentiable_deriv_wellPsi a n₁) (differentiable_deriv_wellPsi a n₂) x y,
    pd22_lin (wellPsi a n₁) (wellPsi a n₂) (wellPsi a n₂) (wellPsi a n₁) A (A * (σ : ℂ))
      (differentiable_wellPsi a n₂) (differentiable_wellPsi a n₁)
      (differentiable_deriv_wellPsi a n₂) (differentiable_deriv_wellPsi a n₁) x y,
    deriv2_wellPsi, deriv2_wellPsi, deriv2_wellPsi, deriv2_wellPsi]
  unfold wellK
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast
  field_simp
  ring

/-- Griffiths Problem 5.5(a): the fermion ground state of Example 5.1,
`(√2/a)[sin(πx₁/a) sin(2πx₂/a) − sin(2πx₁/a) sin(πx₂/a)]`, equals
`ψ₋` with `A = 1/√2` and is an eigenfunction with energy `5K`. -/
theorem fermion_ground_TISE2 {ħ m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    TISE2 ħ m m (fun _ _ => 0)
      (psiSign (-1) ((1 / Real.sqrt 2 : ℝ) : ℂ) (wellPsi a 1) (wellPsi a 2))
      (5 * wellK ħ m a) := by
  have h := psiSign_TISE2 (ħ := ħ) hm ha (-1) ((1 / Real.sqrt 2 : ℝ) : ℂ) 1 2
  have hE : ((1 : ℕ) : ℝ) ^ 2 + ((2 : ℕ) : ℝ) ^ 2 = 5 := by norm_num
  rw [hE] at h
  exact h

/-- Griffiths Example 5.1 (bosons): the symmetric first excited state, eigenvalue `5K`. -/
theorem boson_first_excited_TISE2 {ħ m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    TISE2 ħ m m (fun _ _ => 0)
      (psiSign 1 ((1 / Real.sqrt 2 : ℝ) : ℂ) (wellPsi a 1) (wellPsi a 2)) (5 * wellK ħ m a) := by
  have h := psiSign_TISE2 (ħ := ħ) hm ha 1 ((1 / Real.sqrt 2 : ℝ) : ℂ) 1 2
  have hE : ((1 : ℕ) : ℝ) ^ 2 + ((2 : ℕ) : ℝ) ^ 2 = 5 := by norm_num
  rw [hE] at h
  exact h

/-- Griffiths Problem 5.5(b): the energy `8` (in units of `K`) is reached only by `(n₁,n₂) = (2,2)`. -/
theorem energy_eight_only (n₁ n₂ : ℕ) :
    (n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2 = 8 ↔ n₁ = 2 ∧ n₂ = 2 := by
  constructor
  · intro h
    have h' : n₁ ^ 2 + n₂ ^ 2 = 8 := by exact_mod_cast h
    have h1 : n₁ ≤ 3 := by nlinarith
    have h2 : n₂ ≤ 3 := by nlinarith
    interval_cases n₁ <;> interval_cases n₂ <;> simp_all
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Griffiths Problem 5.5(b): the energy `10` (in units of `K`) is reached only by
`(n₁,n₂) = (1,3)` and `(3,1)`. -/
theorem energy_ten_only (n₁ n₂ : ℕ) :
    (n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2 = 10 ↔ (n₁ = 1 ∧ n₂ = 3) ∨ (n₁ = 3 ∧ n₂ = 1) := by
  constructor
  · intro h
    have h' : n₁ ^ 2 + n₂ ^ 2 = 10 := by exact_mod_cast h
    have h1 : n₁ ≤ 4 := by nlinarith
    have h2 : n₂ ≤ 4 := by nlinarith
    interval_cases n₁ <;> interval_cases n₂ <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Griffiths Problem 5.5(b): for identical fermions the `(2,2)` state vanishes identically,
so the `8K` level has no fermionic state (Pauli exclusion, Eq. 5.17 with `ψa = ψb`). -/
theorem fermion_22_vanishes (A : ℂ) (a : ℝ) :
    psiSign (-1) A (wellPsi a 2) (wellPsi a 2) = fun _ _ => 0 := by
  funext u v
  unfold psiSign
  push_cast
  ring

end Griffiths.Ch5.Problem5_5
