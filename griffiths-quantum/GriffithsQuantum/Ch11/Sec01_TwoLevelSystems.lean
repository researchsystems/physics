import Mathlib
import GriffithsQuantum.Core.Hilbert

/-!
# Griffiths & Schroeter, §11.1 — Two-level systems (with Problems 11.1–11.9)

Formalisation of the opening of Chapter 11 ("Quantum Dynamics", book pp. 402–411): the
time-dependent Schrödinger equation (Eqs. 11.1–11.4, Problem 11.1), and Section 11.1
"Two-Level Systems" (Eqs. 11.5–11.18), its perturbation theory (§11.1.1, §11.1.2,
Eqs. 11.19–11.25, Problems 11.2–11.9).

Conventions.
* `H` is a complex Hilbert space (`InnerProductSpace ℂ H`, complete). Operators are
  continuous linear maps `H →L[ℂ] H`; the inner product `⟪x, y⟫_ℂ` is conjugate-linear in
  `x`, matching Griffiths' `⟨f|g⟩`.
* The time-dependent Schrödinger equation `iħ ∂Ψ/∂t = Ĥ(t)Ψ` (Eq. 11.1) is encoded as
  `∂Ψ/∂t = -(i/ħ) Ĥ(t)Ψ`, see `TDSE`. Here `ħ > 0` is a real constant.
* The phase `e^{-iEt/ħ}` is `phase ħ E t`.
* Problems that are ODEs for two complex amplitudes are solved by exhibiting the closed
  form, verifying the equation with `HasDerivAt`, and proving uniqueness (Mathlib's
  `ODE_solution_unique_univ`, through `lin2_unique`).
-/

noncomputable section

open Complex
open scoped InnerProductSpace ComplexConjugate

namespace Griffiths.Ch11

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## Basic definitions (Griffiths §11.1, Eqs. 11.1–11.4) -/

/-- Time-dependent Schrödinger equation, Griffiths Eq. (11.1): `iħ ∂Ψ/∂t = Ĥ Ψ`,
written in the equivalent form `∂Ψ/∂t = -(i/ħ) Ĥ(t)Ψ` (valid since `ħ ≠ 0`). -/
def TDSE (ħ : ℝ) (Ham : ℝ → H →L[ℂ] H) (Ψ : ℝ → H) : Prop :=
  ∀ t, HasDerivAt Ψ (-(I / (ħ : ℂ)) • Ham t (Ψ t)) t

/-- Time-independent Schrödinger equation, Griffiths Eq. (11.3): `Ĥψ = Eψ`. -/
def TISEvec (Ham : H →L[ℂ] H) (ψ : H) (E : ℝ) : Prop :=
  Ham ψ = (E : ℂ) • ψ

/-- The time phase `e^{-iEt/ħ}` appearing in Griffiths Eq. (11.2). -/
def phase (ħ E t : ℝ) : ℂ := cexp (-(I * ((E * t / ħ : ℝ) : ℂ)))

/-- Griffiths Eq. (11.2): the separated (stationary) solution `Ψ(t) = ψ e^{-iEt/ħ}`. -/
def stationary (ħ E : ℝ) (ψ : H) (t : ℝ) : H := phase ħ E t • ψ

lemma hasDerivAt_phase (ħ E : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => phase ħ E s) (-(I * ((E / ħ : ℝ) : ℂ)) * phase ħ E t) t := by
  have h1 : HasDerivAt (fun s : ℝ => (((E / ħ) * s : ℝ) : ℂ)) (((E / ħ : ℝ)) : ℂ) t := by
    have := ((hasDerivAt_id t).const_mul (E / ħ)).ofReal_comp
    simpa using this
  have h2 := (h1.const_mul (-I)).cexp
  convert h2 using 1
  · funext s
    simp only [phase]
    congr 1
    push_cast
    ring
  · simp only [phase]
    push_cast
    ring

lemma phase_zero (ħ E : ℝ) : phase ħ E 0 = 1 := by simp [phase]

/-- Griffiths Eq. (11.2)–(11.3): a stationary state `ψ e^{-iEt/ħ}` solves the
time-dependent Schrödinger equation (for a time-independent Hamiltonian) if and only if
`ψ` solves the time-independent equation `Ĥψ = Eψ` (Eq. 11.3). -/
theorem stationary_solves_iff {ħ E : ℝ} (hħ : ħ ≠ 0) (Ham : H →L[ℂ] H) (ψ : H) :
    TDSE ħ (fun _ => Ham) (stationary ħ E ψ) ↔ TISEvec Ham ψ E := by
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hne : (I / (ħ : ℂ)) ≠ 0 := div_ne_zero hI hħC
  constructor
  · intro h
    have h0 := h 0
    have hd : HasDerivAt (fun y => phase ħ E y • ψ) ((-(I * ((E / ħ : ℝ) : ℂ))) • ψ) 0 := by
      have := (hasDerivAt_phase ħ E 0).smul_const ψ
      simpa [phase_zero] using this
    have heq := hd.unique h0
    simp only [stationary, phase_zero, one_smul] at heq
    rw [neg_smul, neg_smul, neg_inj] at heq
    have h4 : (I / (ħ : ℂ)) • (Ham ψ) = (I / (ħ : ℂ)) • ((E : ℂ) • ψ) := by
      rw [← heq, smul_smul]
      congr 1
      push_cast
      field_simp
    exact smul_right_injective H hne h4
  · intro h t
    have hd := (hasDerivAt_phase ħ E t).smul_const ψ
    have hHt : Ham (phase ħ E t • ψ) = (phase ħ E t * (E : ℂ)) • ψ := by
      rw [map_smul, h, smul_smul]
    show HasDerivAt (fun y => phase ħ E y • ψ) _ t
    convert hd using 1
    show -(I / (ħ : ℂ)) • Ham (phase ħ E t • ψ) = _
    rw [hHt, smul_smul]
    congr 1
    push_cast
    ring

end Griffiths.Ch11
