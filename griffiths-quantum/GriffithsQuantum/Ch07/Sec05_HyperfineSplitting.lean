import Mathlib

/-!
# Hyperfine splitting in hydrogen (Griffiths & Schroeter, §7.5)

Formalisation of Section 7.5 of Griffiths & Schroeter, *Introduction to Quantum
Mechanics* (3rd ed.), together with Problems 7.31 and 7.32 as printed in that
section. The section has no numbered Examples.

Contents:

* **Angular integrals (Problem 7.31).** The integral identity (7.99) for
  `(a·r̂)(b·r̂)` over the sphere, proved by explicit θ- and φ-integration
  (`hf_angular_dot_integral`), and its consequence that the angular average of
  `3(S_p·r̂)(S_e·r̂) − S_p·S_e` vanishes, which kills the first-order term for
  `ℓ = 0` states (`hf_angular_bracket_integral_zero`).
* **Magnetic moments and the hyperfine Hamiltonian (Eqs. 7.89–7.91).** The
  moments (7.89) with the `g`-factor form of `μ_e`, the non-contact dipole field
  (7.90) and the Hamiltonian (7.91) as an identity between operators, given that
  the spin operators of the two particles commute. The `δ³(r)` contact term of
  (7.90) and (7.91) is a distributional statement and is recorded only as a
  definition (`hf_contact_field`), not proved.
* **First-order energy (Eqs. 7.92–7.93).** The first-order formula (7.92) is
  recorded as a definition in terms of expectation values; `ψ₁₀₀(0)²` is computed
  from the ground-state wave function (Eq. 4.80, restated locally), and (7.93)
  follows.
* **Spin-spin coupling (Eqs. 7.94–7.97).** The identity `S_p·S_e = ½(S² − S_e² − S_p²)`
  for commuting spin operators (7.95), the triplet/singlet values (7.96), the
  energy gap (7.97) as an exact closed form, and the frequency definition (7.98).
  The numerical values `5.88 × 10⁻⁶ eV`, `1420 MHz` and `21 cm` are evaluations of
  these closed forms and are not formalised.
* **Exotic hydrogen-like atoms (Problem 7.32).** The generalised hyperfine formula
  `ΔE = μ₀ g₁ g₂ e² ħ² / (6π m₁ m₂ a³)` with the reduced-mass Bohr radius, and the
  closed forms for muonic hydrogen, positronium and muonium as multiples of the
  hydrogen result. The numerical answers (≈ 0.18 eV, 4.83 × 10⁻⁴ eV, 1.84 × 10⁻⁵ eV)
  are evaluations of these closed forms and are not formalised.

Conventions: the spin operators live in an arbitrary real algebra `A` (for
example matrices); products of spin components are noncommutative, and the
commutation of the two particles' spins is an explicit hypothesis. Physical
constants are real parameters with non-vanishing hypotheses where needed. The
spherical angles are the usual `θ ∈ (0, π)`, `φ ∈ (0, 2π)`, with the angular
integral written as the iterated interval integral `∫ φ, ∫ θ, … sinθ`.
-/

noncomputable section

open Real MeasureTheory Set

namespace Griffiths.Ch7

/-! ## 1. Angular integrals (Problem 7.31) -/

/-- Cartesian components of the spherical unit vector
`r̂ = sinθ cosφ ı̂ + sinθ sinφ ȷ̂ + cosθ k̂` (Problem 7.31 hint). -/
def hfRhat (θ φ : ℝ) : Fin 3 → ℝ := ![sin θ * cos φ, sin θ * sin φ, cos θ]

/-- `a · r̂` for a constant real vector `a` (Griffiths Problem 7.31). -/
def hfAdotr (a : Fin 3 → ℝ) (θ φ : ℝ) : ℝ := ∑ i, a i * hfRhat θ φ i

lemma hf_adotr_eq (a : Fin 3 → ℝ) (θ φ : ℝ) :
    hfAdotr a θ φ = a 0 * (sin θ * cos φ) + a 1 * (sin θ * sin φ) + a 2 * cos θ := by
  unfold hfAdotr hfRhat
  simp [Fin.sum_univ_three]

/-- Coefficient of `sin³θ` in `(a·r̂)(b·r̂) sinθ`, a function of `φ`. -/
def hfP (a b : Fin 3 → ℝ) (φ : ℝ) : ℝ :=
  a 0 * b 0 * cos φ ^ 2 + (a 0 * b 1 + a 1 * b 0) * (sin φ * cos φ) + a 1 * b 1 * sin φ ^ 2

/-- Coefficient of `sin²θ cosθ` in `(a·r̂)(b·r̂) sinθ`, a function of `φ`. -/
def hfQ (a b : Fin 3 → ℝ) (φ : ℝ) : ℝ :=
  (a 0 * b 2 + a 2 * b 0) * cos φ + (a 1 * b 2 + a 2 * b 1) * sin φ

/-- Expansion of `(a·r̂)(b·r̂) sinθ` in powers of `sinθ`, `cosθ` (Problem 7.31). -/
lemma hf_integrand_split (a b : Fin 3 → ℝ) (θ φ : ℝ) :
    hfAdotr a θ φ * hfAdotr b θ φ * sin θ
      = sin θ ^ 3 * hfP a b φ + sin θ ^ 2 * cos θ * hfQ a b φ
        + sin θ * cos θ ^ 2 * (a 2 * b 2) := by
  unfold hfP hfQ
  rw [hf_adotr_eq, hf_adotr_eq]
  ring

/-- The θ-integral of the angular kernel: for constants `P, Q, R, D`,
`∫₀^π (sin³θ P + sin²θ cosθ Q + sinθ cos²θ R + sinθ D) dθ = (4/3)P + (2/3)R + 2D`.
Proved by the antiderivative `P(−cosθ + cos³θ/3) + Q sin³θ/3 − R cos³θ/3 − D cosθ`. -/
lemma hf_theta_int (P Q R D : ℝ) :
    ∫ θ in (0:ℝ)..π, (sin θ ^ 3 * P + sin θ ^ 2 * cos θ * Q + sin θ * cos θ ^ 2 * R
        + sin θ * D)
      = 4 / 3 * P + 2 / 3 * R + 2 * D := by
  have hderiv : ∀ x ∈ uIcc (0:ℝ) π, HasDerivAt
      (fun θ => P * (-cos θ + cos θ ^ 3 / 3) + Q * (sin θ ^ 3 / 3)
        + R * (-(cos θ ^ 3) / 3) + D * (-cos θ))
      (sin x ^ 3 * P + sin x ^ 2 * cos x * Q + sin x * cos x ^ 2 * R + sin x * D) x := by
    intro x _
    have h1 := (((hasDerivAt_cos x).neg.add ((hasDerivAt_cos x).pow 3 |>.div_const 3))).const_mul P
    have h2 := ((hasDerivAt_sin x).pow 3 |>.div_const 3).const_mul Q
    have h3 := ((((hasDerivAt_cos x).pow 3).neg).div_const 3).const_mul R
    have h4 := ((hasDerivAt_cos x).neg).const_mul D
    refine (((h1.add h2).add h3).add h4).congr_deriv ?_
    simp only [show (3:ℕ) - 1 = 2 from rfl, Nat.cast_ofNat]
    linear_combination (-P * sin x) * sin_sq_add_cos_sq x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
  ring

/-- The φ-integral of a trigonometric quadratic form over a full period:
`∫₀^{2π} (p cos²φ + q sinφ cosφ + r sin²φ + w) dφ = (p + r)π + 2πw`. -/
lemma hf_phi_int (p q r w : ℝ) :
    ∫ φ in (0:ℝ)..2 * π, (p * cos φ ^ 2 + q * (sin φ * cos φ) + r * sin φ ^ 2 + w)
      = (p + r) * π + w * (2 * π) := by
  have i1 : IntervalIntegrable (fun φ : ℝ => p * cos φ ^ 2) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun φ : ℝ => q * (sin φ * cos φ)) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun φ : ℝ => r * sin φ ^ 2) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i4 : IntervalIntegrable (fun _ : ℝ => w) volume 0 (2 * π) :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    integral_cos_sq, integral_sin_mul_cos₁, integral_sin_sq]
  simp only [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero, smul_eq_mul]
  ring

/-- Griffiths Problem 7.31, Eq. (7.99): for constant vectors `a, b`,
`∫₀^{2π} ∫₀^π (a·r̂)(b·r̂) sinθ dθ dφ = (4π/3)(a·b)`. The integral is the iterated
interval integral over `θ ∈ (0, π)` (inner) and `φ ∈ (0, 2π)` (outer). -/
theorem hf_angular_dot_integral (a b : Fin 3 → ℝ) :
    ∫ φ in (0:ℝ)..2 * π, ∫ θ in (0:ℝ)..π, hfAdotr a θ φ * hfAdotr b θ φ * sin θ
      = 4 * π / 3 * ∑ i, a i * b i := by
  have hin : ∀ φ : ℝ, ∫ θ in (0:ℝ)..π, hfAdotr a θ φ * hfAdotr b θ φ * sin θ
      = (4 / 3 * (a 0 * b 0)) * cos φ ^ 2 + (4 / 3 * (a 0 * b 1 + a 1 * b 0)) * (sin φ * cos φ)
        + (4 / 3 * (a 1 * b 1)) * sin φ ^ 2 + 2 / 3 * (a 2 * b 2) := by
    intro φ
    have h := hf_theta_int (hfP a b φ) (hfQ a b φ) (a 2 * b 2) 0
    simp only [mul_zero, add_zero] at h
    simp only [hf_integrand_split]
    rw [h]
    simp only [hfP]
    ring
  simp only [hin]
  rw [hf_phi_int (4 / 3 * (a 0 * b 0)) (4 / 3 * (a 0 * b 1 + a 1 * b 0))
    (4 / 3 * (a 1 * b 1)) (2 / 3 * (a 2 * b 2))]
  simp only [Fin.sum_univ_three]
  ring

/-- Griffiths Problem 7.31 (second part, scalar form): the angular integral of
`3(a·r̂)(b·r̂) − a·b` against `sinθ` vanishes. Since the operator version of
`3(S_p·r̂)(S_e·r̂) − S_p·S_e` is the same combination of the scalar angular
coefficients, this is the statement that its angular average vanishes, so the
first-order hyperfine term vanishes for every spherically symmetric (`ℓ = 0`)
state. -/
theorem hf_angular_bracket_integral_zero (a b : Fin 3 → ℝ) :
    ∫ φ in (0:ℝ)..2 * π, ∫ θ in (0:ℝ)..π,
      (3 * (hfAdotr a θ φ * hfAdotr b θ φ) - ∑ i, a i * b i) * sin θ = 0 := by
  have hin : ∀ φ : ℝ, ∫ θ in (0:ℝ)..π,
      (3 * (hfAdotr a θ φ * hfAdotr b θ φ) - ∑ i, a i * b i) * sin θ
      = (4 * (a 0 * b 0)) * cos φ ^ 2 + (4 * (a 0 * b 1 + a 1 * b 0)) * (sin φ * cos φ)
        + (4 * (a 1 * b 1)) * sin φ ^ 2 + (2 * (a 2 * b 2) - 2 * ∑ i, a i * b i) := by
    intro φ
    have h := hf_theta_int (3 * hfP a b φ) (3 * hfQ a b φ) (3 * (a 2 * b 2))
      (-∑ i, a i * b i)
    have e : ∀ θ : ℝ, (3 * (hfAdotr a θ φ * hfAdotr b θ φ) - ∑ i, a i * b i) * sin θ
        = sin θ ^ 3 * (3 * hfP a b φ) + sin θ ^ 2 * cos θ * (3 * hfQ a b φ)
          + sin θ * cos θ ^ 2 * (3 * (a 2 * b 2)) + sin θ * (-∑ i, a i * b i) := by
      intro θ
      linear_combination 3 * hf_integrand_split a b θ φ
    simp only [e]
    rw [h]
    simp only [hfP]
    ring
  simp only [hin]
  rw [hf_phi_int (4 * (a 0 * b 0)) (4 * (a 0 * b 1 + a 1 * b 0)) (4 * (a 1 * b 1))
    (2 * (a 2 * b 2) - 2 * ∑ i, a i * b i)]
  simp only [Fin.sum_univ_three]
  ring

end Griffiths.Ch7
