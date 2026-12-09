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

open Complex MeasureTheory Filter Topology Set Real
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

/-- `⟨x²⟩ = ∫ x² |Ψ|² dx` for a wave function (the sandwich of `x̂²`; Griffiths §1.4). -/
def expectX2 (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ := ∫ x : ℝ, x ^ 2 * probDensity Ψ x t

/-- `⟨p²⟩ = ∫ Ψ* (−ħ² ∂²Ψ/∂x²) dx` (Griffiths §1.5, with `p̂² = −ħ² ∂²/∂x²`). -/
def expectP2 (ħ : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, conj (Ψ x t) * (-((ħ : ℂ) ^ 2) * pdx2 Ψ x t)

/-- `σ_x = √(⟨x²⟩ − ⟨x⟩²)` for a wave function (the standard deviation in `x`). -/
def sigmaX (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.sqrt (expectX2 Ψ t - expectX Ψ t ^ 2)

/-- `σ_p = √(⟨p²⟩ − ⟨p⟩²)` for a wave function (the real parts are the physical
expectation values). -/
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

/-! ### Gaussian integrals -/

/-- `x² e^{−bx²}` is integrable on `ℝ` for `b > 0`. -/
theorem integrable_sq_mul_exp {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  simpa [Real.rpow_two] using h

/-- The Gaussian second moment `∫ x² e^{−bx²} dx = √(π/b)/(2b)` for `b > 0`
(integration by parts on `ℝ`, using `d/dx (x e^{−bx²}) = e^{−bx²} − 2b x² e^{−bx²}`). -/
theorem integral_sq_mul_exp {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = √(π / b) / (2 * b) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y * Real.exp (-b * y ^ 2))
      (Real.exp (-b * x ^ 2) - (2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-b * (2 * x)) x := by
      have := (hasDerivAt_pow 2 x).const_mul (-b)
      convert this using 1
      norm_num
    have h2 := (hasDerivAt_id' x).mul h1.exp
    convert h2 using 1
    ring
  have hint : Integrable (fun x : ℝ =>
      Real.exp (-b * x ^ 2) - (2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2))) :=
    (integrable_exp_neg_mul_sq hb).sub ((integrable_sq_mul_exp hb).const_mul (2 * b))
  have hco := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hb (1 : ℝ)
  have hatTop : Tendsto (fun y : ℝ => y * Real.exp (-b * y ^ 2)) atTop (𝓝 0) := by
    have hm := hco.mono_left (show atTop ≤ cocompact ℝ by
      rw [cocompact_eq_atBot_atTop]; exact le_sup_right)
    refine Tendsto.congr' ?_ hm
    filter_upwards [eventually_ge_atTop 0] with y hy
    simp [abs_of_nonneg hy]
  have hatBot : Tendsto (fun y : ℝ => y * Real.exp (-b * y ^ 2)) atBot (𝓝 0) := by
    have hm := (hco.mono_left (show atBot ≤ cocompact ℝ by
      rw [cocompact_eq_atBot_atTop]; exact le_sup_left)).neg
    rw [neg_zero] at hm
    refine Tendsto.congr' ?_ hm
    filter_upwards [eventually_le_atBot 0] with y hy
    simp [abs_of_nonpos hy]
  have key := integral_of_hasDerivAt_of_tendsto hderiv hint hatBot hatTop
  rw [integral_sub (integrable_exp_neg_mul_sq hb) ((integrable_sq_mul_exp hb).const_mul (2 * b)),
    integral_const_mul, integral_gaussian] at key
  rw [eq_div_iff (by positivity)]
  linear_combination -key

/-! ### Problem 1.9(a): normalization -/

/-- The normalization integral of `gaussPsi`: `∫|Ψ|² dx = A² √(π/b)` with `b = 2am/ħ`. -/
theorem integral_density_gaussPsi (A a m ħ t : ℝ) (hA : 0 ≤ A) :
    ∫ x : ℝ, probDensity (gaussPsi A a m ħ) x t = A ^ 2 * √(π / (2 * a * m / ħ)) := by
  simp_rw [probDensity_gaussPsi A a m ħ hA]
  rw [integral_const_mul, integral_gaussian]

/-- Griffiths Problem 1.9(a): for positive `A, a, m, ħ`, the wave function
`Ψ = A e^{−a[(mx²/ħ)+it]}` is normalized at time `t` exactly when
`A = (2am/πħ)^{1/4}`. -/
theorem problem1_9_a (A a m ħ t : ℝ) (hA : 0 < A) (ha : 0 < a) (hm : 0 < m) (hħ : 0 < ħ) :
    IsNormalizedAt (gaussPsi A a m ħ) t ↔ A = (2 * a * m / (π * ħ)) ^ ((1 : ℝ) / 4) := by
  have hb : 0 < 2 * a * m / ħ := by positivity
  have hc : 0 < 2 * a * m / (π * ħ) := by positivity
  have hpi : π / (2 * a * m / ħ) = (2 * a * m / (π * ħ))⁻¹ := by
    have := Real.pi_pos.ne'
    field_simp
  have hq : (2 * a * m / (π * ħ)) ^ ((1 : ℝ) / 4) = √(√(2 * a * m / (π * ħ))) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hc.le]
    norm_num
  have hs : 0 < √(2 * a * m / (π * ħ)) := Real.sqrt_pos.mpr hc
  unfold IsNormalizedAt
  rw [integral_density_gaussPsi A a m ħ t hA.le, hpi, Real.sqrt_inv, hq]
  constructor
  · intro h
    have hsq : A ^ 2 = √(2 * a * m / (π * ħ)) := (mul_inv_eq_one₀ hs.ne').mp h
    calc A = √(A ^ 2) := (Real.sqrt_sq hA.le).symm
      _ = √(√(2 * a * m / (π * ħ))) := by rw [hsq]
  · intro h
    have hsq : A ^ 2 = √(2 * a * m / (π * ħ)) := by
      rw [h, Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [hsq]
    exact (mul_inv_eq_one₀ hs.ne').mpr rfl

/-! ### Problem 1.9(c): expectation values -/

/-- `gaussPsi` is even in `x`. -/
theorem gaussPsi_neg (A a m ħ x t : ℝ) : gaussPsi A a m ħ (-x) t = gaussPsi A a m ħ x t := by
  simp [gaussPsi]

/-- The density `|Ψ|² = A² e^{−bx²}` of Problem 1.9 is integrable (`b = 2am/ħ > 0`). -/
theorem integrable_density_gaussPsi (A a m ħ t : ℝ) (hA : 0 ≤ A) (hb : 0 < 2 * a * m / ħ) :
    Integrable (fun x : ℝ => probDensity (gaussPsi A a m ħ) x t) := by
  simp_rw [probDensity_gaussPsi A a m ħ hA]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

/-- `x² |Ψ|²` is integrable (`b = 2am/ħ > 0`). -/
theorem integrable_sq_density_gaussPsi (A a m ħ t : ℝ) (hA : 0 ≤ A) (hb : 0 < 2 * a * m / ħ) :
    Integrable (fun x : ℝ => x ^ 2 * probDensity (gaussPsi A a m ħ) x t) := by
  simp_rw [probDensity_gaussPsi A a m ħ hA]
  have hfun : (fun x : ℝ => x ^ 2 * (A ^ 2 * Real.exp (-(2 * a * m / ħ) * x ^ 2)))
      = fun x : ℝ => A ^ 2 * (x ^ 2 * Real.exp (-(2 * a * m / ħ) * x ^ 2)) := by
    funext x; ring
  rw [hfun]
  exact (integrable_sq_mul_exp hb).const_mul _

/-- `∫ x² |Ψ|² dx = ⟨x²⟩ = 1/(2b) = ħ/(4am)` for a normalized Problem 1.9 state. -/
theorem integral_sq_density_gaussPsi (A a m ħ t : ℝ) (hA : 0 < A) (ha : 0 < a) (hm : 0 < m)
    (hħ : 0 < ħ) (hnorm : IsNormalizedAt (gaussPsi A a m ħ) t) :
    ∫ x : ℝ, x ^ 2 * probDensity (gaussPsi A a m ħ) x t = 1 / (2 * (2 * a * m / ħ)) := by
  have hb : 0 < 2 * a * m / ħ := by positivity
  have hN : A ^ 2 * √(π / (2 * a * m / ħ)) = 1 := by
    rw [← integral_density_gaussPsi A a m ħ t hA.le]
    exact hnorm
  simp_rw [probDensity_gaussPsi A a m ħ hA.le]
  have hfun : (fun x : ℝ => x ^ 2 * (A ^ 2 * Real.exp (-(2 * a * m / ħ) * x ^ 2)))
      = fun x : ℝ => A ^ 2 * (x ^ 2 * Real.exp (-(2 * a * m / ħ) * x ^ 2)) := by
    funext x; ring
  rw [hfun, integral_const_mul, integral_sq_mul_exp hb]
  calc A ^ 2 * (√(π / (2 * a * m / ħ)) / (2 * (2 * a * m / ħ)))
      = (A ^ 2 * √(π / (2 * a * m / ħ))) / (2 * (2 * a * m / ħ)) := by ring
    _ = 1 / (2 * (2 * a * m / ħ)) := by rw [hN]

/-- Griffiths Problem 1.9(c): for a normalized Problem 1.9 state at time `t`,
`⟨x⟩ = 0`, `⟨x²⟩ = ħ/(4am)`, `⟨p⟩ = 0`, `⟨p²⟩ = ħam`. -/
theorem problem1_9_c (A a m ħ t : ℝ) (hA : 0 < A) (ha : 0 < a) (hm : 0 < m) (hħ : 0 < ħ)
    (hnorm : IsNormalizedAt (gaussPsi A a m ħ) t) :
    expectX (gaussPsi A a m ħ) t = 0 ∧
    expectX2 (gaussPsi A a m ħ) t = ħ / (4 * a * m) ∧
    expectP ħ (gaussPsi A a m ħ) t = 0 ∧
    expectP2 ħ (gaussPsi A a m ħ) t = ((ħ * a * m : ℝ) : ℂ) := by
  have hb : 0 < 2 * a * m / ħ := by positivity
  have hI0 : ∫ x : ℝ, probDensity (gaussPsi A a m ħ) x t = 1 := hnorm
  have hI2 := integral_sq_density_gaussPsi A a m ħ t hA ha hm hħ hnorm
  have hint0 := integrable_density_gaussPsi A a m ħ t hA.le hb
  have hint2 := integrable_sq_density_gaussPsi A a m ħ t hA.le hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- ⟨x⟩ = 0 by oddness of x |Ψ|²
    unfold expectX
    have hodd : ∀ x : ℝ, (fun y : ℝ => y * probDensity (gaussPsi A a m ħ) y t) (-x)
        = -(fun y : ℝ => y * probDensity (gaussPsi A a m ħ) y t) x := by
      intro x
      simp only [probDensity_gaussPsi A a m ħ hA.le, neg_sq, neg_mul]
    have h1 := integral_neg_eq_self (fun y : ℝ => y * probDensity (gaussPsi A a m ħ) y t) volume
    simp only [hodd, integral_neg] at h1
    exact self_eq_neg.mp h1.symm
  · unfold expectX2
    rw [hI2]
    field_simp
    ring
  · -- ⟨p⟩ = 0 by oddness of −iħ Ψ* ∂Ψ/∂x
    unfold expectP
    have hodd : ∀ x : ℝ, (fun y : ℝ => conj (gaussPsi A a m ħ y t) * (-I * ħ * pdx (gaussPsi A a m ħ) y t)) (-x)
        = -(fun y : ℝ => conj (gaussPsi A a m ħ y t) * (-I * ħ * pdx (gaussPsi A a m ħ) y t)) x := by
      intro x
      simp only [pdx_gaussPsi, gaussPsi_neg, Complex.ofReal_neg]
      ring
    have h1 := integral_neg_eq_self
      (fun y : ℝ => conj (gaussPsi A a m ħ y t) * (-I * ħ * pdx (gaussPsi A a m ħ) y t)) volume
    simp only [hodd, integral_neg] at h1
    exact self_eq_neg.mp h1.symm
  · -- ⟨p²⟩ = ħ a m
    unfold expectP2
    have hpt : ∀ x : ℝ, conj (gaussPsi A a m ħ x t) * (-((ħ : ℂ) ^ 2) * pdx2 (gaussPsi A a m ħ) x t)
        = (((-(ħ ^ 2) * (4 * (a * m / ħ) ^ 2)) * (x ^ 2 * probDensity (gaussPsi A a m ħ) x t)
          + (2 * ħ ^ 2 * (a * m / ħ)) * probDensity (gaussPsi A a m ħ) x t : ℝ) : ℂ) := by
      intro x
      rw [pdx2_gaussPsi]
      unfold probDensity
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    simp only [hpt]
    rw [integral_complex_ofReal, integral_add ((hint2).const_mul _) (hint0.const_mul _),
      integral_const_mul, integral_const_mul, hI0, hI2]
    congr 1
    field_simp
    ring

/-! ### Problem 1.9(d): standard deviations and the uncertainty principle -/

/-- Griffiths Problem 1.9(d): for a normalized Problem 1.9 state,
`σ_x = √(ħ/(4am))`, `σ_p = √(ħam)`, and their product is exactly `ħ/2`, which
satisfies the uncertainty principle `σ_x σ_p ≥ ħ/2` (Eq. 1.40) with equality
(a minimum-uncertainty state). -/
theorem problem1_9_d (A a m ħ t : ℝ) (hA : 0 < A) (ha : 0 < a) (hm : 0 < m) (hħ : 0 < ħ)
    (hnorm : IsNormalizedAt (gaussPsi A a m ħ) t) :
    sigmaX (gaussPsi A a m ħ) t = √(ħ / (4 * a * m)) ∧
    sigmaP ħ (gaussPsi A a m ħ) t = √(ħ * a * m) ∧
    sigmaX (gaussPsi A a m ħ) t * sigmaP ħ (gaussPsi A a m ħ) t = ħ / 2 ∧
    ħ / 2 ≤ sigmaX (gaussPsi A a m ħ) t * sigmaP ħ (gaussPsi A a m ħ) t := by
  obtain ⟨h1, h2, h3, h4⟩ := problem1_9_c A a m ħ t hA ha hm hħ hnorm
  have sX : sigmaX (gaussPsi A a m ħ) t = √(ħ / (4 * a * m)) := by
    unfold sigmaX
    rw [h2, h1]
    simp
  have sP : sigmaP ħ (gaussPsi A a m ħ) t = √(ħ * a * m) := by
    unfold sigmaP
    rw [h4, h3]
    simp
  have hprod : sigmaX (gaussPsi A a m ħ) t * sigmaP ħ (gaussPsi A a m ħ) t = ħ / 2 := by
    rw [sX, sP, ← Real.sqrt_mul (by positivity)]
    rw [show ħ / (4 * a * m) * (ħ * a * m) = (ħ / 2) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  exact ⟨sX, sP, hprod, hprod.ge⟩

end Griffiths.Ch1
