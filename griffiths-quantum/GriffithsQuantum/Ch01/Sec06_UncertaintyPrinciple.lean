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

/-! ### Derivatives of `gaussPsi` -/

/-- `∂/∂x` of `gaussPsi`: the derivative of `A e^{−αx² − iat}` (with `α = am/ħ`). -/
theorem hasDerivAt_gaussPsi_x (A a m ħ x t : ℝ) :
    HasDerivAt (fun y => gaussPsi A a m ħ y t)
      (-(2 * ((a * m / ħ : ℝ) : ℂ) * (x : ℂ)) * gaussPsi A a m ħ x t) x := by
  have hy : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have h2 : HasDerivAt (fun y : ℝ => -((a * m / ħ : ℝ) : ℂ) * (y : ℂ) ^ 2
      - (a : ℂ) * I * (t : ℂ)) (-((a * m / ħ : ℝ) : ℂ) * (2 * (x : ℂ))) x := by
    have := ((hy.pow 2).const_mul (-((a * m / ħ : ℝ) : ℂ))).sub_const ((a : ℂ) * I * (t : ℂ))
    convert this using 1
    norm_num
  have h3 := (h2.cexp).const_mul (A : ℂ)
  have hfun : (fun y : ℝ => gaussPsi A a m ħ y t)
      = fun y : ℝ => (A : ℂ) * cexp (-((a * m / ħ : ℝ) : ℂ) * (y : ℂ) ^ 2 - (a : ℂ) * I * (t : ℂ)) :=
    funext fun y => gaussPsi_eq A a m ħ y t
  rw [hfun, gaussPsi_eq]
  convert h3 using 1
  ring

/-- `∂Ψ/∂x = −2(am/ħ) x Ψ` for the Problem 1.9 wave function. -/
theorem pdx_gaussPsi (A a m ħ x t : ℝ) :
    pdx (gaussPsi A a m ħ) x t = -(2 * ((a * m / ħ : ℝ) : ℂ) * (x : ℂ)) * gaussPsi A a m ħ x t :=
  (hasDerivAt_gaussPsi_x A a m ħ x t).deriv

/-- `∂/∂t` of `gaussPsi`: `∂Ψ/∂t = −i a Ψ`. -/
theorem pdt_gaussPsi (A a m ħ x t : ℝ) :
    pdt (gaussPsi A a m ħ) x t = -((a : ℂ) * I) * gaussPsi A a m ħ x t := by
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => -((a * m / ħ : ℝ) : ℂ) * (x : ℂ) ^ 2
      - (a : ℂ) * I * (s : ℂ)) (-((a : ℂ) * I)) t := by
    have := ((hs.const_mul ((a : ℂ) * I)).const_sub (-((a * m / ħ : ℝ) : ℂ) * (x : ℂ) ^ 2))
    convert this using 1
    ring
  have h3 := (h2.cexp).const_mul (A : ℂ)
  have hfun : (fun s : ℝ => gaussPsi A a m ħ x s)
      = fun s : ℝ => (A : ℂ) * cexp (-((a * m / ħ : ℝ) : ℂ) * (x : ℂ) ^ 2
          - (a : ℂ) * I * (s : ℂ)) :=
    funext fun s => gaussPsi_eq A a m ħ x s
  unfold pdt
  rw [hfun, gaussPsi_eq]
  convert h3.deriv using 1
  ring

/-- `∂²Ψ/∂x² = (4α²x² − 2α) Ψ` with `α = am/ħ`. -/
theorem pdx2_gaussPsi (A a m ħ x t : ℝ) :
    pdx2 (gaussPsi A a m ħ) x t
      = (4 * ((a * m / ħ : ℝ) : ℂ) ^ 2 * (x : ℂ) ^ 2 - 2 * ((a * m / ħ : ℝ) : ℂ))
        * gaussPsi A a m ħ x t := by
  have hy : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hfun : (fun y : ℝ => pdx (gaussPsi A a m ħ) y t)
      = fun y : ℝ => (-(2 * ((a * m / ħ : ℝ) : ℂ)) * (y : ℂ)) * gaussPsi A a m ħ y t :=
    funext fun y : ℝ => by rw [pdx_gaussPsi]; ring
  unfold pdx2
  have key := ((hy.const_mul (-(2 * ((a * m / ħ : ℝ) : ℂ)))).mul
    (hasDerivAt_gaussPsi_x A a m ħ x t)).deriv
  simp only [Pi.mul_def] at key
  rw [hfun, key]
  ring

/-! ### Problem 1.9(b): the potential -/

/-- The Schrödinger equation holds for `Ψ` with the potential `V = 2ma²x²` (for any
`ħ, m ≠ 0`); the computation is `iħ ∂Ψ/∂t = ħaΨ` against the right-hand side. -/
theorem gauss_schrod_identity (A a m ħ : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (x t : ℝ) :
    I * ħ * pdt (gaussPsi A a m ħ) x t
      = -((ħ : ℂ) ^ 2 / (2 * m)) * pdx2 (gaussPsi A a m ħ) x t
        + ((2 * m * a ^ 2 * x ^ 2 : ℝ) : ℂ) * gaussPsi A a m ħ x t := by
  rw [pdt_gaussPsi, pdx2_gaussPsi]
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have e1 : (ħ : ℂ) ^ 2 / (2 * m) * (4 * ((a * m / ħ : ℝ) : ℂ) ^ 2 * (x : ℂ) ^ 2
      - 2 * ((a * m / ħ : ℝ) : ℂ)) = 2 * (m : ℂ) * (a : ℂ) ^ 2 * (x : ℂ) ^ 2 - (a : ℂ) * (ħ : ℂ) := by
    push_cast
    field_simp
    ring
  push_cast at e1 ⊢
  linear_combination (gaussPsi A a m ħ x t) * e1 - ((ħ : ℂ) * (a : ℂ) * gaussPsi A a m ħ x t) * I_mul_I

/-- Griffiths Problem 1.9(b): `Ψ` solves the Schrödinger equation with the potential
`V(x) = 2ma²x²` (for `ħ, m ≠ 0`). -/
theorem problem1_9_b_solves (A a m ħ : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) :
    SchrodingerEq ħ m (fun x _ => 2 * m * a ^ 2 * x ^ 2) (gaussPsi A a m ħ) :=
  fun x t => gauss_schrod_identity A a m ħ hħ hm x t

/-- Griffiths Problem 1.9(b), uniqueness: if `Ψ` (with `A ≠ 0`) solves the
Schrödinger equation for some potential `V(x,t)`, then `V(x,t) = 2ma²x²`. So the
potential is forced, and is time independent. -/
theorem problem1_9_b_unique (A a m ħ : ℝ) (hA : A ≠ 0) (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (V : ℝ → ℝ → ℝ) (hS : SchrodingerEq ħ m V (gaussPsi A a m ħ)) (x t : ℝ) :
    V x t = 2 * m * a ^ 2 * x ^ 2 := by
  have h1 := hS x t
  have h2 := gauss_schrod_identity A a m ħ hħ hm x t
  have hΨ : gaussPsi A a m ħ x t ≠ 0 := by
    rw [gaussPsi_eq]
    exact mul_ne_zero (by exact_mod_cast hA) (Complex.exp_ne_zero _)
  have hz : ((V x t : ℂ) - ((2 * m * a ^ 2 * x ^ 2 : ℝ) : ℂ)) * gaussPsi A a m ħ x t = 0 := by
    linear_combination h2 - h1
  have hz' := (mul_eq_zero.mp hz).resolve_right hΨ
  have : (V x t : ℂ) = ((2 * m * a ^ 2 * x ^ 2 : ℝ) : ℂ) := sub_eq_zero.mp hz'
  exact_mod_cast this

end Griffiths.Ch1
