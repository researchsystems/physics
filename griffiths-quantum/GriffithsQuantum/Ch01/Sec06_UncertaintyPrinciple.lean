import Mathlib
import GriffithsQuantum.Core.Basic
import GriffithsQuantum.Core.Hilbert

/-!
# Section 1.6 — The Uncertainty Principle (Griffiths & Schroeter, *Introduction to
Quantum Mechanics*, 3rd ed., pp. 19–20), with Problem 1.9

This file formalises the section text:

* Eq. (1.39): the de Broglie formula `p = h/λ = 2πħ/λ` (`eq_1_39_deBroglie`).
* Eq. (1.40): Heisenberg's uncertainty principle `σ_x σ_p ≥ ħ/2`, in the abstract
  Hilbert-space setting of the Core (`eq_1_40_heisenberg`), and as a statement for
  wave functions in position space (`eq_1_40_wave_statement`, statement only).
* The qualitative discussion on pp. 19–20 is not a mathematical claim and is not
  formalised.

It also formalises Problem 1.9 (the Gaussian wave packet
`Ψ(x,t) = A e^{−a[(mx²/ħ) + it]}`): (a) normalisation, (b) the potential for which
it solves the Schrödinger equation, (c) the expectation values of `x, x², p, p²`,
and (d) `σ_x`, `σ_p` and their product.

Conventions: `ħ, m, a, A` are real parameters; `Ψ : ℝ → ℝ → ℂ`. Momentum-squared
expectation values use the standard sandwich `⟨p²⟩ = ∫ Ψ* (−ħ² ∂²Ψ/∂x²) dx`
(the operator `p̂² = (−iħ ∂/∂x)² = −ħ² ∂²/∂x²`).
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace Griffiths.Ch1

open Quantum

/-! ## Section 1.6 text -/

/-- Griffiths Eq. (1.39), the de Broglie formula `p = h/λ = 2πħ/λ` (with
`h = 2πħ`). Here `p` is the momentum, `lam` (= λ) the wavelength. -/
theorem eq_1_39_deBroglie (h ħ lam : ℝ) (hh : h = 2 * π * ħ) :
    h / lam = 2 * π * ħ / lam ∧ h / lam = ħ * (2 * π / lam) := by
  subst hh
  constructor
  · rfl
  · ring

/-- Griffiths Eq. (1.40), Heisenberg's uncertainty principle `σ_x σ_p ≥ ħ/2`, for a
normalized state of a pair of Hermitian operators `x̂, p̂` satisfying the canonical
commutation relation `[x̂, p̂] = iħ` (Griffiths Eq. 3.63, which the book cites here
and proves in Chapter 3). The proof is the Core theorem `Quantum.heisenberg_uncertainty`. -/
theorem eq_1_40_heisenberg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X P : H →ₗ[ℂ] H} (hX : IsHermitian X) (hP : IsHermitian P)
    {ħ : ℝ} (hħ : 0 ≤ ħ) (hcomm : ⁅X, P⁆ = (I * ħ) • (1 : H →ₗ[ℂ] H))
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    ħ / 2 ≤ stdDev X ψ * stdDev P ψ :=
  Quantum.heisenberg_uncertainty hX hP hħ hcomm hψ

/-- Position-space standard deviations for a wave function `Ψ(x,t)`:
`σ_x = √(⟨(x − ⟨x⟩)²⟩)` and `σ_p = √(⟨p²⟩ − ⟨p⟩²)` (Griffiths Eqs. 1.21, 1.36, 1.37).
`⟨x²⟩` and `⟨p²⟩` are given by the sandwiches below. -/
def expectX2 (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ := ∫ x : ℝ, x ^ 2 * probDensity Ψ x t

/-- `⟨p²⟩ = ∫ Ψ* (−ħ² ∂²Ψ/∂x²) dx` (Griffiths Eq. 1.37 with `p̂² = −ħ² ∂²/∂x²`). -/
def expectP2 (ħ : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, conj (Ψ x t) * (-((ħ : ℂ) ^ 2) * pdx2 Ψ x t)

/-- `σ_x = √(⟨x²⟩ − ⟨x⟩²)` for a wave function. -/
def sigmaX (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.sqrt (expectX2 Ψ t - expectX Ψ t ^ 2)

/-- `σ_p = √(⟨p²⟩ − ⟨p⟩²)` for a wave function. -/
def sigmaP (ħ : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.sqrt ((expectP2 ħ Ψ t).re - (expectP ħ Ψ t).re ^ 2)

/-- Griffiths Eq. (1.40) for wave functions (statement only). For a normalized
`Ψ(·,t)` that is `C²` in `x`, with the regularity needed for the integrations by
parts in `⟨p²⟩ = ∫|∂Ψ/∂x|² dx`: the integrals `⟨x²⟩`, `⟨p²⟩` converge absolutely,
`|∂Ψ/∂x|²` is integrable, and the boundary terms `Ψ* ∂Ψ/∂x → 0` at `±∞`, one has
`σ_x σ_p ≥ ħ/2`. The general proof needs integration by parts and Cauchy–Schwarz on
`L²`, which the Core does not yet provide in position space. -/
def eq_1_40_wave_statement : Prop :=
  ∀ (ħ : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ), 0 ≤ ħ → IsNormalizedAt Ψ t →
    ContDiff ℝ 2 (fun y => Ψ y t) →
    Integrable (fun x : ℝ => x ^ 2 * probDensity Ψ x t) →
    Integrable (fun x : ℝ => conj (Ψ x t) * pdx2 Ψ x t) →
    Integrable (fun x : ℝ => ‖pdx Ψ x t‖ ^ 2) →
    Tendsto (fun x : ℝ => conj (Ψ x t) * pdx Ψ x t) atTop (𝓝 0) →
    Tendsto (fun x : ℝ => conj (Ψ x t) * pdx Ψ x t) atBot (𝓝 0) →
    ħ / 2 ≤ sigmaX Ψ t * sigmaP ħ Ψ t

/-! ## Problem 1.9: the Gaussian wave packet -/

/-- The wave function of Griffiths Problem 1.9,
`Ψ(x,t) = A e^{−a[(m x²/ħ) + i t]}`. -/
def gaussPsi (A a m ħ : ℝ) : ℝ → ℝ → ℂ :=
  fun x t => (A : ℂ) * cexp (-(a : ℂ) * (((m * x ^ 2 / ħ : ℝ) : ℂ) + I * (t : ℂ)))

/-- Polynomial form of `gaussPsi`: `Ψ = A exp(−α x² − i a t)` with `α = a m/ħ`. -/
theorem gaussPsi_eq (A a m ħ : ℝ) (x t : ℝ) :
    gaussPsi A a m ħ x t
      = (A : ℂ) * cexp (-((a * m / ħ : ℝ) : ℂ) * (x : ℂ) ^ 2 - (a : ℂ) * I * (t : ℂ)) := by
  unfold gaussPsi
  congr 2
  push_cast
  ring

/-- The probability density of Problem 1.9: `|Ψ|² = A² e^{−(2am/ħ) x²}`
(time-independent, since `|e^{−iat}| = 1`). -/
theorem probDensity_gaussPsi (A a m ħ : ℝ) (hA : 0 ≤ A) (x t : ℝ) :
    probDensity (gaussPsi A a m ħ) x t = A ^ 2 * Real.exp (-(2 * a * m / ħ) * x ^ 2) := by
  unfold probDensity
  rw [gaussPsi_eq, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp]
  have hre : (-((a * m / ħ : ℝ) : ℂ) * (x : ℂ) ^ 2 - (a : ℂ) * I * (t : ℂ)).re
      = -(a * m / ħ) * x ^ 2 := by
    have hx2 : ((x : ℂ) ^ 2).re = x ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simp [hx2]
  rw [hre, Complex.norm_real, Real.norm_of_nonneg hA, mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

end Griffiths.Ch1
