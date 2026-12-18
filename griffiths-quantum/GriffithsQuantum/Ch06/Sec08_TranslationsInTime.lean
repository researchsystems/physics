import Mathlib
import GriffithsQuantum.Core.Basic
import GriffithsQuantum.Core.Hilbert
import GriffithsQuantum.Core.Postulates

/-!
# Griffiths & Schroeter §6.8: Translations in time

Formalises Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.), §6.8
"Translations in Time" (book pp. 262–268, PDF pp. 270–276), together with
Problems 6.26–6.30.

Conventions. Time-dependent wave functions are `Ψ : ℝ → ℝ → ℂ` (`Ψ x t`), as in
`GriffithsQuantum.Core.Basic`. Abstract state vectors live in a complex vector space
`V`, and operators are `V →ₗ[ℂ] V`. The harmonic-oscillator stationary states enter only
through their ladder action (book Eqs. 2.62, 2.67, 2.68, 2.70) as hypotheses on a family
`ψ : ℕ → V`; no completeness of the basis is needed for those statements. The time-evolution
operator enters through its action on the stationary basis (book Eqs. 6.70–6.71).

Contents (book equation numbers in the docstrings):
* Example 6.6: `[x̂, Ĥ] = (iħ/m) p̂` on smooth wave functions (`example66_commutator_x_H`), and
  the exact operator identity `Û†x̂Û = x̂ + (δ/m)p̂ + (δ²/ħ²)Ĥx̂Ĥ` (`example66_heisenberg_first_order`).
* Example 6.7, Eq. (6.73): `x̂_H(t) ψₙ` in the stationary basis (`ladder_position_basis`), via the
  generic ladder lemma `heisenberg_basis`.
* Eq. (6.74): `x̂_H(t) = x̂ cos ωt + p̂ sin ωt /(mω)` on the stationary basis
  (`heisenberg_position_formula`).
* Problem 6.26: `p̂_H(t) = p̂ cos ωt − mω x̂ sin ωt` on the stationary basis
  (`Problem6_26_heisenberg_momentum`).
* Eq. (6.76) and Problem 6.28: `Ψ(t₀+δ) = Ψ(t₀) − (i/ħ)Ĥ Ψ(t₀) δ + o(δ)` (`infinitesimal_solution`).
* Energy conservation from time-translation invariance, p. 267 (`energy_conserved`).
* Problem 6.30(a): the propagator reproduces the evolution for a finite set of orthonormal
  stationary states (`Problem6_30.propagator_evolves`).
* Statement-only (proof not attempted or not feasible in Mathlib yet): Eqs. (6.70)–(6.71)
  (`spectralPropagator_statement`), (6.72) (`heisenbergOp`, a definition), (6.75)–(6.77)
  (`timeTranslation_statement`), Problems 6.27 (`Problem6_27_statement`), 6.29
  (`Problem6_29_statement`), 6.30(b)–(e) (`Problem6_30b_statement`, `Problem6_30c_statement`,
  `Problem6_30d_statement`, `Problem6_30e_statement`), with the Hermite functions
  (`hermite`, `hoState`) and the Mehler kernel (`mehlerKernel`) as definitions.
-/

noncomputable section

open Complex
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Filter Topology Asymptotics

namespace Griffiths.Ch6

/-! ## Example 6.6: the commutator `[x̂, Ĥ]` -/

/-- Griffiths Example 6.6 (the commutator behind the infinitesimal Heisenberg position):
for `ψ` of class `C²` and `Ĥ = p̂²/2m + V(x)`,
`x̂ (Ĥψ) − Ĥ (x̂ψ) = (iħ/m) p̂ ψ`, i.e. `[x̂, Ĥ] = (iħ/m) p̂` on smooth functions. -/
theorem example66_commutator_x_H (ħ m : ℝ) (V : ℝ → ℝ) (ψ : ℝ → ℂ)
    (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    (x : ℂ) * Quantum.hamiltonian ħ m V ψ x
      - Quantum.hamiltonian ħ m V (Quantum.xOp ψ) x
      = (I * ħ / m) * Quantum.pOp ħ ψ x := by
  have hd1 : ∀ y, HasDerivAt ψ (deriv ψ y) y := fun y =>
    ((hψ.differentiable (by norm_num)) y).hasDerivAt
  have hd2 : Differentiable ℝ (deriv ψ) := (hψ.deriv' (n := 1)).differentiable (by norm_num)
  have hX : ∀ y : ℝ, HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y := fun y => by
    simpa using (hasDerivAt_id y).ofReal_comp
  have hD1 : deriv (Quantum.xOp ψ) = fun y => ψ y + (y : ℂ) * deriv ψ y := by
    funext y
    show deriv (fun z : ℝ => (z : ℂ) * ψ z) y = _
    exact (((hX y).mul (hd1 y)).deriv).trans (by ring)
  have hD2 : deriv (deriv (Quantum.xOp ψ)) x = 2 * deriv ψ x + (x : ℂ) * deriv (deriv ψ) x := by
    rw [hD1]
    have h : HasDerivAt (fun y => ψ y + (y : ℂ) * deriv ψ y)
        (deriv ψ x + (1 * deriv ψ x + (x : ℂ) * deriv (deriv ψ) x)) x :=
      (hd1 x).add ((hX x).mul (hd2 x).hasDerivAt)
    exact h.deriv.trans (by ring)
  simp only [Quantum.hamiltonian, Quantum.pOp]
  rw [hD2]
  simp only [Quantum.xOp]
  linear_combination (((ħ : ℂ) ^ 2 / m) * deriv ψ x) * I_sq

/-! ## Harmonic-oscillator ladder model: Example 6.7, Eqs. (6.73)–(6.74), Problem 6.26 -/

/-- Harmonic-oscillator energies `Eₙ = (n + ½) ħ ω` (Griffiths §2.3). -/
def hoEnergy (ħ ω : ℝ) (n : ℕ) : ℝ := ħ * ω * ((n : ℝ) + 1 / 2)

/-- The phases `e^{−iEₙt/ħ}` multiply to `e^{iωt}` between neighbouring levels (proof of Eq. 6.73). -/
lemma phase_up (ħ ω t : ℝ) (hħ : ħ ≠ 0) (n : ℕ) :
    cexp (-I * (hoEnergy ħ ω n : ℂ) * (t : ℂ) / (ħ : ℂ))
      * cexp (I * (hoEnergy ħ ω (n + 1) : ℂ) * (t : ℂ) / (ħ : ℂ))
      = cexp (I * (ω : ℂ) * (t : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  unfold hoEnergy
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  push_cast
  field_simp
  ring

/-- Neighbouring-level phases: `e^{−iEₙ₊₁t/ħ} e^{+iEₙt/ħ} = e^{−iωt}` (proof of Eq. 6.73). -/
lemma phase_down (ħ ω t : ℝ) (hħ : ħ ≠ 0) (n : ℕ) :
    cexp (-I * (hoEnergy ħ ω (n + 1) : ℂ) * (t : ℂ) / (ħ : ℂ))
      * cexp (I * (hoEnergy ħ ω n : ℂ) * (t : ℂ) / (ħ : ℂ))
      = cexp (-I * (ω : ℂ) * (t : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  unfold hoEnergy
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  push_cast
  field_simp
  ring

/-- Euler's formula in the form used below: `e^{iθ} = cos θ + i sin θ`. -/
lemma expI_mul_real (θ : ℝ) :
    cexp (I * (θ : ℂ)) = ((Real.cos θ : ℝ) : ℂ) + I * ((Real.sin θ : ℝ) : ℂ) := by
  rw [show I * (θ : ℂ) = (θ : ℂ) * I from mul_comm _ _, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- `√(mħω/2) = √(ħ/(2mω)) · mω`: the constant in `p̂ = i√(mħω/2)(a₊ − a₋)` (Griffiths Eq. 2.68)
is `mω` times the constant `√(ħ/2mω)` in `x̂ = √(ħ/2mω)(a₊ + a₋)` (Griffiths Eq. 2.67). -/
lemma sqrt_momentum_factor (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Real.sqrt (m * ħ * ω / 2) = Real.sqrt (ħ / (2 * m * ω)) * (m * ω) := by
  have h : m * ħ * ω / 2 = (ħ / (2 * m * ω)) * (m * ω) ^ 2 := by
    field_simp
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Generic Heisenberg-picture ladder lemma. If `A` acts on the stationary basis as
`A ψₙ = aₙ ψₙ₊₁ + bₙ ψₙ₋₁` with `b₀ = 0`, and `Û(t) ψₖ = e^{−iEₖt/ħ} ψₖ`,
`Û†(t) ψₖ = e^{+iEₖt/ħ} ψₖ`, then `Û† A Û ψₙ = aₙ e^{iωt} ψₙ₊₁ + bₙ e^{−iωt} ψₙ₋₁`.
This is the computation behind Example 6.7, Eq. (6.73) and Problem 6.26. -/
theorem heisenberg_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ħ ω t : ℝ) (hħ : ħ ≠ 0) (ψ : ℕ → V) (A Ut Ud : V →ₗ[ℂ] V) (a b : ℕ → ℂ)
    (hA : ∀ n : ℕ, A (ψ n) = a n • ψ (n + 1) + b n • ψ (n - 1)) (hb0 : b 0 = 0)
    (hUt : ∀ k : ℕ, Ut (ψ k) = cexp (-I * (hoEnergy ħ ω k : ℂ) * (t : ℂ) / (ħ : ℂ)) • ψ k)
    (hUd : ∀ k : ℕ, Ud (ψ k) = cexp (I * (hoEnergy ħ ω k : ℂ) * (t : ℂ) / (ħ : ℂ)) • ψ k)
    (n : ℕ) :
    Ud (A (Ut (ψ n))) = (a n * cexp (I * (ω : ℂ) * (t : ℂ))) • ψ (n + 1)
      + (b n * cexp (-I * (ω : ℂ) * (t : ℂ))) • ψ (n - 1) := by
  have hup : cexp (-I * (hoEnergy ħ ω n : ℂ) * (t : ℂ) / (ħ : ℂ))
      * (a n * cexp (I * (hoEnergy ħ ω (n + 1) : ℂ) * (t : ℂ) / (ħ : ℂ)))
      = a n * cexp (I * (ω : ℂ) * (t : ℂ)) := by
    linear_combination (a n) * phase_up ħ ω t hħ n
  have hdown : cexp (-I * (hoEnergy ħ ω n : ℂ) * (t : ℂ) / (ħ : ℂ))
      * (b n * cexp (I * (hoEnergy ħ ω (n - 1) : ℂ) * (t : ℂ) / (ħ : ℂ)))
      = b n * cexp (-I * (ω : ℂ) * (t : ℂ)) := by
    rcases n with _ | k
    · simp [hb0]
    · rw [Nat.add_sub_cancel]
      linear_combination (b (k + 1)) * phase_down ħ ω t hħ k
  have h1 : cexp (-I * (hoEnergy ħ ω n : ℂ) * (t : ℂ) / (ħ : ℂ)) * a n
      * cexp (I * (hoEnergy ħ ω (n + 1) : ℂ) * (t : ℂ) / (ħ : ℂ))
      = a n * cexp (I * (ω : ℂ) * (t : ℂ)) := by linear_combination hup
  have h2 : cexp (-I * (hoEnergy ħ ω n : ℂ) * (t : ℂ) / (ħ : ℂ)) * b n
      * cexp (I * (hoEnergy ħ ω (n - 1) : ℂ) * (t : ℂ) / (ħ : ℂ))
      = b n * cexp (-I * (ω : ℂ) * (t : ℂ)) := by linear_combination hdown
  simp only [hUt, hUd, hA, map_smul, map_add, smul_add, smul_smul]
  rw [h1, h2]

/-- Griffiths Example 6.7, Eq. (6.73). In the stationary basis `ψₙ` of the harmonic oscillator,
`x̂ ψₙ = √(ħ/2mω) (√(n+1) ψₙ₊₁ + √n ψₙ₋₁)` (hypothesis `hX`, Eqs. 2.62, 2.67, 2.70, 2.48),
and `Û(t) ψₖ = e^{−iEₖt/ħ} ψₖ`, `Û†(t) ψₖ = e^{+iEₖt/ħ} ψₖ` (hypotheses `hUt`, `hUd`),
the Heisenberg-picture position `x̂_H(t) = Û†(t) x̂ Û(t)` satisfies
`x̂_H(t) ψₙ = √(ħ/2mω) (√(n+1) e^{iωt} ψₙ₊₁ + √n e^{−iωt} ψₙ₋₁)`. -/
theorem ladder_position_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ħ m ω t : ℝ) (hħ : ħ ≠ 0) (ψ : ℕ → V) (X Ut Ud : V →ₗ[ℂ] V)
    (hX : ∀ n : ℕ, X (ψ n) = ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) •
        (((Real.sqrt ((n : ℝ) + 1)) : ℂ) • ψ (n + 1) + ((Real.sqrt (n : ℝ)) : ℂ) • ψ (n - 1)))
    (hUt : ∀ k : ℕ, Ut (ψ k) = cexp (-I * (hoEnergy ħ ω k : ℂ) * (t : ℂ) / (ħ : ℂ)) • ψ k)
    (hUd : ∀ k : ℕ, Ud (ψ k) = cexp (I * (hoEnergy ħ ω k : ℂ) * (t : ℂ) / (ħ : ℂ)) • ψ k)
    (n : ℕ) :
    Ud (X (Ut (ψ n))) =
      (((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)
        * cexp (I * (ω : ℂ) * (t : ℂ))) • ψ (n + 1)
      + (((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ)
        * cexp (-I * (ω : ℂ) * (t : ℂ))) • ψ (n - 1) :=
  heisenberg_basis ħ ω t hħ ψ X Ut Ud
    (fun n => ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ))
    (fun n => ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ))
    (fun k => by simp only [hX, smul_add, smul_smul])
    (by simp) hUt hUd n

/-- Griffiths Eq. (2.68) in the stationary basis: `p̂ = i√(mħω/2)(a₊ − a₋)`, i.e.
`p̂ ψₙ = i√(mħω/2) (√(n+1) ψₙ₊₁ − √n ψₙ₋₁)`. Stated as the hypothesis of
`momentum_ladder_basis` below. -/
theorem momentum_ladder_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ħ m ω t : ℝ) (hħ : ħ ≠ 0) (ψ : ℕ → V) (P Ut Ud : V →ₗ[ℂ] V)
    (hP : ∀ n : ℕ, P (ψ n) = (I * ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ)
        * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)) • ψ (n + 1)
        + (-I * ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ)
        * ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) • ψ (n - 1))
    (hUt : ∀ k : ℕ, Ut (ψ k) = cexp (-I * (hoEnergy ħ ω k : ℂ) * (t : ℂ) / (ħ : ℂ)) • ψ k)
    (hUd : ∀ k : ℕ, Ud (ψ k) = cexp (I * (hoEnergy ħ ω k : ℂ) * (t : ℂ) / (ħ : ℂ)) • ψ k)
    (n : ℕ) :
    Ud (P (Ut (ψ n))) =
      ((I * ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ)
        * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)) * cexp (I * (ω : ℂ) * (t : ℂ))) • ψ (n + 1)
      + ((-I * ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ)
        * ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * cexp (-I * (ω : ℂ) * (t : ℂ))) • ψ (n - 1) :=
  heisenberg_basis ħ ω t hħ ψ P Ut Ud
    (fun n => I * ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ) * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ))
    (fun n => -I * ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ))
    (fun k => by simp only [hP])
    (by simp) hUt hUd n

/-- Griffiths Eq. (6.74): `x̂_H(t) = x̂(0) cos ωt + p̂(0) sin ωt /(mω)`, checked on the
stationary basis: `Û†x̂Û ψₙ = cos(ωt) x̂ψₙ + (sin(ωt)/(mω)) p̂ψₙ`. Here `x̂ = X` and `p̂ = P`
are given on the basis by Eqs. (2.67) and (2.68). -/
theorem heisenberg_position_formula (ħ m ω t : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ψ : ℕ → V) (X P Ut Ud : V →ₗ[ℂ] V)
    (hX : ∀ n : ℕ, X (ψ n) = ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) •
        (((Real.sqrt ((n : ℝ) + 1)) : ℂ) • ψ (n + 1) + ((Real.sqrt (n : ℝ)) : ℂ) • ψ (n - 1)))
    (hP : ∀ n : ℕ, P (ψ n) = (I * ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ)
        * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)) • ψ (n + 1)
        + (-I * ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ)
        * ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) • ψ (n - 1))
    (hUt : ∀ k : ℕ, Ut (ψ k) = cexp (-I * (hoEnergy ħ ω k : ℂ) * (t : ℂ) / (ħ : ℂ)) • ψ k)
    (hUd : ∀ k : ℕ, Ud (ψ k) = cexp (I * (hoEnergy ħ ω k : ℂ) * (t : ℂ) / (ħ : ℂ)) • ψ k)
    (n : ℕ) :
    Ud (X (Ut (ψ n))) = ((Real.cos (ω * t) : ℝ) : ℂ) • X (ψ n)
      + ((Real.sin (ω * t) / (m * ω) : ℝ) : ℂ) • P (ψ n) := by
  have hħ' : ħ ≠ 0 := hħ.ne'
  have hc : ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ)
      = ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) * ((m : ℂ) * (ω : ℂ)) := by
    rw [sqrt_momentum_factor ħ m ω hħ hm hω]; push_cast; ring
  have hmω : (m : ℂ) * (ω : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hm hω).ne'
  have hk : ((Real.sin (ω * t) / (m * ω) : ℝ) : ℂ) * ((m : ℂ) * (ω : ℂ))
      = ((Real.sin (ω * t) : ℝ) : ℂ) := by
    have hω0 : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
  have hexp : cexp (I * (ω : ℂ) * (t : ℂ)) = ((Real.cos (ω * t) : ℝ) : ℂ)
      + I * ((Real.sin (ω * t) : ℝ) : ℂ) := by
    rw [show I * (ω : ℂ) * (t : ℂ) = I * ((ω * t : ℝ) : ℂ) by push_cast; ring, expI_mul_real]
  have hexp' : cexp (-I * (ω : ℂ) * (t : ℂ)) = ((Real.cos (ω * t) : ℝ) : ℂ)
      - I * ((Real.sin (ω * t) : ℝ) : ℂ) := by
    rw [show -I * (ω : ℂ) * (t : ℂ) = I * ((-(ω * t) : ℝ) : ℂ) by push_cast; ring, expI_mul_real,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [ladder_position_basis ħ m ω t hħ' ψ X Ut Ud hX hUt hUd n, hX n, hP n]
  set s : ℂ := ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) with hs
  set c : ℂ := ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ) with hcdef
  set k : ℂ := ((Real.sin (ω * t) / (m * ω) : ℝ) : ℂ) with hkdef
  set cs : ℂ := ((Real.cos (ω * t) : ℝ) : ℂ) with hcs
  set sn : ℂ := ((Real.sin (ω * t) : ℝ) : ℂ) with hsn
  have e1 : s * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * cexp (I * (ω : ℂ) * (t : ℂ))
      = cs * (s * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ))
        + k * (I * c * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)) := by
    rw [hexp, hc, ← hk]
    ring
  have e2 : s * ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * cexp (-I * (ω : ℂ) * (t : ℂ))
      = cs * (s * ((Real.sqrt (n : ℝ) : ℝ) : ℂ))
        + k * (-I * c * ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) := by
    rw [hexp', hc, ← hk]
    ring
  rw [e1, e2]
  simp only [smul_add, smul_smul]
  module


/-! ## Problem 6.26: the Heisenberg momentum in the oscillator basis -/

/-- Scalar identity behind the momentum ladder: for `κ = ±i`, with `c = s·mω`
(`c = √(mħω/2)`, `s = √(ħ/2mω)`, Eqs. 2.67–2.68), the coefficient algebra closes. -/
lemma heis_p_coeff (κ c r sn cs s m ω : ℂ) (hc : c = s * (m * ω)) (hκ : κ ^ 2 = -1) :
    κ * c * r * (cs + κ * sn) = cs * (κ * c * r) - (m * ω * sn) * (s * r) := by
  linear_combination (c * r * sn) * hκ + (-r * sn) * hc

/-- Griffiths Problem 6.26: the Heisenberg momentum for the oscillator of Example 6.7,
`p̂_H(t) = p̂ cos ωt − mω x̂ sin ωt`, checked on the stationary basis `ψₙ`
(using the ladder forms of `x̂` (Eq. 2.67) and `p̂` (Eq. 2.68)). -/
theorem Problem6_26_heisenberg_momentum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ħ m ω t : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    (ψ : ℕ → V) (X P Ut Ud : V →ₗ[ℂ] V)
    (hX : ∀ n : ℕ, X (ψ n) = ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) •
        (((Real.sqrt ((n : ℝ) + 1)) : ℂ) • ψ (n + 1) + ((Real.sqrt (n : ℝ)) : ℂ) • ψ (n - 1)))
    (hP : ∀ n : ℕ, P (ψ n) = (I * ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ)
        * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)) • ψ (n + 1)
        + (-I * ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ)
        * ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) • ψ (n - 1))
    (hUt : ∀ k : ℕ, Ut (ψ k) = cexp (-I * (hoEnergy ħ ω k : ℂ) * (t : ℂ) / (ħ : ℂ)) • ψ k)
    (hUd : ∀ k : ℕ, Ud (ψ k) = cexp (I * (hoEnergy ħ ω k : ℂ) * (t : ℂ) / (ħ : ℂ)) • ψ k)
    (n : ℕ) :
    Ud (P (Ut (ψ n))) = ((Real.cos (ω * t) : ℝ) : ℂ) • P (ψ n)
      - (((m * ω * Real.sin (ω * t)) : ℝ) : ℂ) • X (ψ n) := by
  have hħ' : ħ ≠ 0 := hħ.ne'
  have hc : ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ)
      = ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) * ((m : ℂ) * (ω : ℂ)) := by
    rw [sqrt_momentum_factor ħ m ω hħ hm hω]; push_cast; ring
  have hexpI : cexp (I * (ω : ℂ) * (t : ℂ)) = ((Real.cos (ω * t) : ℝ) : ℂ)
      + I * ((Real.sin (ω * t) : ℝ) : ℂ) := by
    rw [show I * (ω : ℂ) * (t : ℂ) = I * ((ω * t : ℝ) : ℂ) by push_cast; ring, expI_mul_real]
  have hexpMI : cexp (-I * (ω : ℂ) * (t : ℂ)) = ((Real.cos (ω * t) : ℝ) : ℂ)
      + (-I) * ((Real.sin (ω * t) : ℝ) : ℂ) := by
    rw [show -I * (ω : ℂ) * (t : ℂ) = I * ((-(ω * t) : ℝ) : ℂ) by push_cast; ring, expI_mul_real,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [momentum_ladder_basis ħ m ω t hħ' ψ P Ut Ud hP hUt hUd n, hP n, hX n, hexpI, hexpMI,
    heis_p_coeff I _ _ _ _ _ _ _ hc I_sq,
    heis_p_coeff (-I) _ _ _ _ _ _ _ hc (by linear_combination Complex.I_sq)]
  simp only [Complex.ofReal_mul, smul_add, smul_sub, smul_smul]
  module

/-! ## Equation (6.76) and Problem 6.28: the infinitesimal time step -/

/-- Griffiths Eq. (6.76) and Problem 6.28: for a solution of the Schrödinger equation
`dΨ/dt = −(i/ħ)ĤΨ` (Core `SolvesSchrodinger`), the first-order Taylor expansion
`Ψ(t₀+δ) = Ψ(t₀) − (i/ħ) Ĥ(t₀) Ψ(t₀) δ + o(δ)` holds, i.e. the remainder is `o(δ)`. -/
theorem infinitesimal_solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ħ : ℝ) (Ham : H →L[ℂ] H) (ψ : ℝ → H) (hψ : Quantum.SolvesSchrodinger ħ Ham ψ) (t0 : ℝ) :
    (fun δ : ℝ => ψ (t0 + δ) - ψ t0 - δ • (-(I / ħ) • Ham (ψ t0)))
      =o[nhds 0] (fun δ : ℝ => δ) := by
  have h := hasDerivAt_iff_isLittleO.mp (hψ t0)
  have ht : Filter.Tendsto (fun δ : ℝ => t0 + δ) (nhds 0) (nhds t0) := by
    have h1 : Filter.Tendsto (fun δ : ℝ => t0 + δ) (nhds 0) (nhds (t0 + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rwa [add_zero] at h1
  have h2 := h.comp_tendsto ht
  simpa [Function.comp_def] using h2

/-! ## Energy conservation from time-translation invariance (book p. 267) -/

/-- Griffiths §6.8.2 (p. 267): for a time-independent Hermitian Hamiltonian, the expectation
value `⟨Ĥ⟩` of the energy is constant along a solution of the Schrödinger equation.
(This is the generalized Ehrenfest theorem, Core `Quantum.ehrenfest`, with `Q = Ĥ`, using
`[Ĥ, Ĥ] = 0`.) -/
theorem energy_conserved {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ħ : ℝ} {Ham : H →L[ℂ] H} (hH : Quantum.IsHermitian (Ham : H →ₗ[ℂ] H))
    {ψ : ℝ → H} (hψ : Quantum.SolvesSchrodinger ħ Ham ψ) (t : ℝ) :
    Quantum.expect (Ham : H →ₗ[ℂ] H) (ψ t) = Quantum.expect (Ham : H →ₗ[ℂ] H) (ψ 0) := by
  have hd : ∀ s, HasDerivAt (fun u => Quantum.expect (Ham : H →ₗ[ℂ] H) (ψ u)) 0 s := by
    intro s
    have h := Quantum.ehrenfest hH hψ Ham s
    have h0 : Quantum.expect ((⁅Ham, Ham⁆ : H →L[ℂ] H) : H →ₗ[ℂ] H) (ψ s) = 0 := by
      have hl : (⁅Ham, Ham⁆ : H →L[ℂ] H) = 0 := by rw [Ring.lie_def, sub_self]
      rw [hl]
      simp [Quantum.expect]
    rw [h0, mul_zero] at h
    exact h
  exact is_const_of_deriv_eq_zero (f := fun u => Quantum.expect (Ham : H →ₗ[ℂ] H) (ψ u))
    (fun v => (hd v).differentiableAt) (fun v => (hd v).deriv) t 0

/-! ## Example 6.6: the exact operator identity behind `x̂_H(δ) ≈ x̂ + (δ/m) p̂` -/

/-- Griffiths Example 6.6. With `Û(δ) = 1 − (iδ/ħ)Ĥ` and `Û†(δ) = 1 + (iδ/ħ)Ĥ`
(Eq. 6.71 to first order, `Ĥ` Hermitian), and `[x̂, Ĥ] = (iħ/m) p̂` (Example 6.6),
the Heisenberg position is exactly
`Û†x̂Û = x̂ + (δ/m) p̂ + (δ²/ħ²) Ĥx̂Ĥ`, so `x̂_H(δ) = x̂ + (δ/m) p̂ + O(δ²)`. -/
theorem example66_heisenberg_first_order {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ħ m δ : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (X P H : Module.End ℂ V)
    (hcomm : ((I * ħ / m : ℂ)) • P = X * H - H * X) :
    (1 + ((I * δ / ħ : ℂ)) • H) * X * (1 - ((I * δ / ħ : ℂ)) • H)
      = X + ((δ / m : ℂ)) • P + ((δ ^ 2 / ħ ^ 2 : ℂ)) • (H * X * H) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hP' : ((δ / m : ℂ)) • P = ((I * δ / ħ : ℂ)) • (H * X - X * H) := by
    have hneg : H * X - X * H = -((I * ħ / m : ℂ) • P) := by rw [hcomm]; abel
    have key : (I * δ / ħ) * (I * ħ / m) = -(δ / m) := by
      calc (I * δ / ħ) * (I * ħ / m) = (I * I) * (δ / m) * (ħ / ħ) := by ring
        _ = -(δ / m) := by rw [div_self hħc, mul_one, Complex.I_mul_I]; ring
    rw [hneg, smul_neg, smul_smul, key, neg_smul, neg_neg]
  have hsq : -((I * δ / ħ) * (I * δ / ħ)) = δ ^ 2 / ħ ^ 2 := by
    have : (I * δ / ħ) * (I * δ / ħ) = (I * I) * (δ ^ 2 / ħ ^ 2) := by ring
    rw [this, Complex.I_mul_I]
    ring
  rw [hP', ← hsq]
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_add, smul_sub, neg_smul, smul_neg]
  module

/-! ## Problem 6.30(a): the propagator reproduces the evolution -/

namespace Problem6_30

/-- Propagator of Griffiths Eq. (6.79), restricted to a finite set `s` of stationary states:
`K(x,x',t) = Σₙ ψₙ*(x') e^{−iEₙt/ħ} ψₙ(x)`. -/
def propagatorFin (ψ : ℕ → ℝ → ℂ) (E : ℕ → ℝ) (ħ t : ℝ) (s : Finset ℕ) (x x' : ℝ) : ℂ :=
  ∑ n ∈ s, conj (ψ n x') * cexp (-I * (E n : ℂ) * (t : ℂ) / (ħ : ℂ)) * ψ n x

/-- Griffiths Problem 6.30(a) (finite-spectrum version): if the stationary states
`ψₙ`, `n ∈ s`, are orthonormal (`∫ ψₙ* ψₖ dx' = δₙₖ`, with the products integrable) and
`Ψ(x',0) = Σₖ cₖ ψₖ(x')`, then `∫ K(x,x',t) Ψ(x',0) dx' = Σₙ cₙ e^{−iEₙt/ħ} ψₙ(x)`,
i.e. `Ψ(x,t) = ∫ K Ψ(x',0) dx'`. (Completeness of the full spectrum, needed for a general
initial state, is not assumed: the expansion coefficients are given by hypothesis.) -/
theorem propagator_evolves (ψ : ℕ → ℝ → ℂ) (E : ℕ → ℝ) (ħ t : ℝ) (s : Finset ℕ)
    (c : ℕ → ℂ)
    (hint : ∀ n ∈ s, ∀ k ∈ s, Integrable (fun x' => conj (ψ n x') * ψ k x'))
    (horth : ∀ n ∈ s, ∀ k ∈ s, ∫ x', conj (ψ n x') * ψ k x' = if n = k then 1 else 0)
    (x : ℝ) :
    ∫ x', propagatorFin ψ E ħ t s x x' * (∑ k ∈ s, c k * ψ k x')
      = ∑ n ∈ s, c n * cexp (-I * (E n : ℂ) * (t : ℂ) / (ħ : ℂ)) * ψ n x := by
  have hfun : (fun x' => propagatorFin ψ E ħ t s x x' * (∑ k ∈ s, c k * ψ k x'))
      = fun x' => ∑ n ∈ s, ∑ k ∈ s,
          (cexp (-I * (E n : ℂ) * (t : ℂ) / (ħ : ℂ)) * ψ n x * c k) * (conj (ψ n x') * ψ k x') := by
    funext x'
    unfold propagatorFin
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have hint2 : ∀ n ∈ s, Integrable (fun x' => ∑ k ∈ s,
      (cexp (-I * (E n : ℂ) * (t : ℂ) / (ħ : ℂ)) * ψ n x * c k) * (conj (ψ n x') * ψ k x')) :=
    fun n hn => integrable_finsetSum s
      (fun k hk => (hint n hn k hk).const_mul _)
  rw [hfun, integral_finsetSum s hint2]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [integral_finsetSum s
    (fun k hk => (hint n hn k hk).const_mul _)]
  have hk : ∀ k ∈ s, ∫ x', (cexp (-I * (E n : ℂ) * (t : ℂ) / (ħ : ℂ)) * ψ n x * c k)
      * (conj (ψ n x') * ψ k x') = (cexp (-I * (E n : ℂ) * (t : ℂ) / (ħ : ℂ)) * ψ n x * c k)
        * (if n = k then 1 else 0) := by
    intro k hk
    rw [integral_const_mul, horth n hn k hk]
  rw [Finset.sum_congr rfl hk]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hn, ite_true]
  ring

end Problem6_30

/-! ## Heisenberg picture and time translation: Eqs. (6.70)–(6.78), (6.80)–(6.81) (statements) -/

/-- Griffiths Eq. (6.72): the Heisenberg-picture operator `Q̂_H(t) = Û†(t) Q̂ Û(t)`,
given the propagator `U t` and its adjoint `Uadj t` as data. (Definition.) -/
def heisenbergOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U Uadj Q : H →L[ℂ] H) : H →L[ℂ] H := Uadj * Q * U

/-- Griffiths Problem 6.27 (statement only; the exponential of an unbounded-type
operator is not developed here). For `Ĥ = p̂²/2m` with propagator `Û(t)` solving
`dÛ/dt = −(i/ħ) Ĥ Û`, `Û(0) = 1`, and `Û†(t) Û(t) = 1`, the Heisenberg position and
momentum satisfy `x̂_H(t) = x̂ + (t/m) p̂` and `p̂_H(t) = p̂`. -/
def Problem6_27_statement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ħ m : ℝ) (X P : H →L[ℂ] H) (U Uinv : ℝ → H →L[ℂ] H) : Prop :=
  (∀ t, HasDerivAt U ((-(I / ħ)) • ((1 / (2 * m)) • (P * P) * U t)) t) → U 0 = 1 →
    (∀ t, Uinv t * U t = 1 ∧ U t * Uinv t = 1) →
    ∀ t, heisenbergOp (U t) (Uinv t) X = X + (t / m) • P ∧
      heisenbergOp (U t) (Uinv t) P = P

/-- Griffiths Problem 6.29 (statement only): the Heisenberg equation of motion
`iħ dQ̂_H/dt = [Q̂_H, Ĥ]` for a time-independent `Q̂` and `Ĥ`, with `Q̂_H(t)` as in Eq. (6.72). -/
def Problem6_29_statement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ħ : ℝ) (Ham Q : H →L[ℂ] H) (U Uinv : ℝ → H →L[ℂ] H) : Prop :=
  ∀ t, (I * ħ : ℂ) • deriv (fun s => heisenbergOp (U s) (Uinv s) Q) t
    = heisenbergOp (U t) (Uinv t) Q * Ham - Ham * heisenbergOp (U t) (Uinv t) Q

/-- Griffiths Eqs. (6.70)–(6.71) (statement only): for a time-independent Hamiltonian with
complete orthonormal stationary states `ψₙ` (`Ĥψₙ = Eₙψₙ`), the propagator `Û(t) = e^{−iĤt/ħ}`
acts as `Û(t)ψₙ = e^{−iEₙt/ħ} ψₙ`. -/
def spectralPropagator_statement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ħ : ℝ) (Ham : H →L[ℂ] H) (ψ : ℕ → H) (E : ℕ → ℝ) (U : ℝ → H →L[ℂ] H) : Prop :=
  (∀ n, Ham (ψ n) = (E n : ℂ) • ψ n) → (∀ n t, U t (ψ n) = cexp (-I * (E n : ℂ) * (t : ℂ) / (ħ : ℂ)) • ψ n)

/-- Griffiths Eq. (6.76) and §6.8.2 (statement only): time-translation invariance,
`Û(t₁+δ, t₁) = Û(t₂+δ, t₂)` for all `t₁, t₂, δ`, together with the infinitesimal form
`Û(t₀+δ, t₀) = 1 − (i/ħ) Ĥ(t₀) δ + o(δ)`, forces `Ĥ(t₁) = Ĥ(t₂)`; in particular `∂Ĥ/∂t = 0`. -/
def timeTranslation_statement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ħ : ℝ) (Ham : ℝ → H →L[ℂ] H) (U : ℝ → ℝ → H →L[ℂ] H) : Prop :=
  (∀ t0, (fun δ : ℝ => U (t0 + δ) t0 - ((1 : H →L[ℂ] H) - δ • ((I / (ħ : ℂ)) • Ham t0)))
      =o[nhds 0] (fun δ : ℝ => δ)) →
    (∀ t1 t2 δ : ℝ, U (t1 + δ) t1 = U (t2 + δ) t2) → ∀ t1 t2, Ham t1 = Ham t2

/-! ## Problem 6.30(b)–(e): propagators (statements) -/

/-- Hermite polynomials: `H₀ = 1`, `H₁ = 2ξ`, `H_{n+2} = 2ξ H_{n+1} − 2(n+1) H_n`. -/
def hermite : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, ξ => 2 * ξ
  | (n + 2), ξ => 2 * ξ * hermite (n + 1) ξ - 2 * ((n : ℝ) + 1) * hermite n ξ

/-- Harmonic-oscillator stationary state `ψₙ(x) = (mω/πħ)^{1/4} (2ⁿ n!)^{−1/2} Hₙ(√(mω/ħ) x) e^{−mωx²/2ħ}`
(Griffiths Eq. 2.82 in Hermite form). -/
def hoState (ħ m ω : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((((m * ω / (Real.pi * ħ)) ^ (1 / 4 : ℝ)) / Real.sqrt ((2 : ℝ) ^ n * (n.factorial : ℝ))
    * hermite n (Real.sqrt (m * ω / ħ) * x) * Real.exp (-(m * ω * x ^ 2) / (2 * ħ)) : ℝ) : ℂ)

/-- Mehler kernel: the closed form of the harmonic-oscillator propagator
`K(x,x',t) = (mω/(2πiħ sin ωt))^{1/2} exp{ i mω/(2ħ sin ωt) [(x²+x'²) cos ωt − 2xx'] }`
(principal branch of the square root). -/
def mehlerKernel (ħ m ω t x x' : ℝ) : ℂ :=
  ((m : ℂ) * (ω : ℂ) / (2 * Real.pi * I * (ħ : ℂ) * (Real.sin (ω * t) : ℂ))) ^ (1 / 2 : ℂ)
    * cexp (I * (m : ℂ) * (ω : ℂ) / (2 * (ħ : ℂ) * (Real.sin (ω * t) : ℂ))
      * (((x : ℂ) ^ 2 + (x' : ℂ) ^ 2) * (Real.cos (ω * t) : ℂ) - 2 * (x : ℂ) * (x' : ℂ)))

/-- Griffiths Problem 6.30(b) (statement only; the Hermite generating-function identity used
in the book is not in Mathlib): the propagator of the harmonic oscillator, defined by its
spectral sum `K = Σₙ ψₙ*(x') e^{−iEₙt/ħ} ψₙ(x)` (Eq. 6.79), converges to the Mehler kernel. -/
def Problem6_30b_statement (ħ m ω : ℝ) : Prop :=
  ∀ t x x' : ℝ, HasSum
    (fun n : ℕ => conj (hoState ħ m ω n x') * cexp (-I * (hoEnergy ħ ω n : ℂ) * (t : ℂ) / (ħ : ℂ))
      * hoState ħ m ω n x)
    (mehlerKernel ħ m ω t x x')

/-- Griffiths Problem 6.30(c) (statement only): if `Ψ(x,0) = (2a/π)^{1/4} e^{−a(x−x₀)²}`
then `Ψ(x,t) = ∫ K(x,x',t) Ψ(x',0) dx'` with `K` the Mehler kernel of Problem 6.30(b). -/
def Problem6_30c_statement (ħ m ω a x₀ : ℝ) (Ψ : ℝ → ℝ → ℂ) : Prop :=
  (∀ x, Ψ x 0 = ((((2 * a) / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
      * cexp (-(a : ℂ) * ((x : ℂ) - (x₀ : ℂ)) ^ 2)) ∧
    ∀ x t, Ψ x t = ∫ x', mehlerKernel ħ m ω t x x' * Ψ x' 0

/-- Griffiths Problem 6.30(d) (statement only): the free-particle propagator obtained by the
replacement `Σₙ → ∫ dp` in Eq. (6.79), with `ψ_p(x) = e^{ipx/ħ}/√(2πħ)` and `E_p = p²/2m`,
is the Fresnel kernel `(m/(2πiħt))^{1/2} exp{ i m (x−x')²/(2ħt) }`. The improper integral is
stated as the limit of symmetric interval integrals. -/
def Problem6_30d_statement (ħ m : ℝ) : Prop :=
  ∀ t x x' : ℝ, t ≠ 0 →
    Filter.Tendsto
      (fun R : ℝ => ∫ p in (-R)..R,
        conj ((2 * Real.pi * ħ : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (I * (p : ℂ) * (x' : ℂ) / (ħ : ℂ)))
          * cexp (-I * ((p : ℂ) ^ 2 / (2 * (m : ℂ))) * (t : ℂ) / (ħ : ℂ))
          * ((2 * Real.pi * ħ : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (I * (p : ℂ) * (x : ℂ) / (ħ : ℂ))))
      Filter.atTop
      (nhds ((((m : ℂ) / (2 * Real.pi * I * (ħ : ℂ) * (t : ℂ))) ^ (1 / 2 : ℂ))
        * cexp (I * (m : ℂ) * ((x : ℂ) - (x' : ℂ)) ^ 2 / (2 * (ħ : ℂ) * (t : ℂ)))))

/-- Griffiths Problem 6.30(e) (statement only): for the free particle with
`Ψ(x,0) = (2a/π)^{1/4} e^{−ax²}`, the evolved wave function is `Ψ(x,t) = ∫ K Ψ(x',0) dx'`
with the free kernel of Problem 6.30(d). -/
def Problem6_30e_statement (ħ m a : ℝ) (Ψ : ℝ → ℝ → ℂ) (K : ℝ → ℝ → ℝ → ℂ) : Prop :=
  (∀ x, Ψ x 0 = ((((2 * a) / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cexp (-(a : ℂ) * (x : ℂ) ^ 2)) ∧
    ∀ x t, Ψ x t = ∫ x', K x x' t * Ψ x' 0

end Griffiths.Ch6
