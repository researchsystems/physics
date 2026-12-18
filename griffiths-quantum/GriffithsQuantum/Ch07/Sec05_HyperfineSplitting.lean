import Mathlib

/-!
# Hyperfine splitting in hydrogen (Griffiths & Schroeter, §7.5)

Formalisation of Section 7.5 of Griffiths & Schroeter, *Introduction to Quantum
Mechanics* (3rd ed.), together with Problems 7.31 and 7.32 as printed in that
section. The section has no numbered Examples.

Contents:

* **Angular integrals (Problem 7.31).** The integral identity (7.99) for
  `(a·r̂)(b·r̂)` over the sphere, proved by explicit θ- and φ-integration
  (`hf_angular_dot_integral`), and its consequence that the angular integral of
  `3(a·r̂)(b·r̂) − a·b` vanishes (`hf_angular_bracket_integral_zero`, rank-one tensor),
  so the radial–angular expectation vanishes for spherically symmetric states
  (`hf_angular_expect_zero`), which kills the first-order term for `ℓ = 0` states.
* **Magnetic moments and the hyperfine Hamiltonian (Eqs. 7.89–7.91).** The
  moments (7.89) with the `g`-factor form of `μ_e`, the non-contact dipole field
  (7.90) and the Hamiltonian (7.91) as an identity between operators, given that
  the spin operators of the two particles commute. The `δ³(r)` contact term of
  (7.90) and (7.91) is a distributional statement: only its coefficient is formalised
  (`hf_contact_coeff`), with `δ³` itself not formalised.
* **First-order energy (Eqs. 7.92–7.93).** The first-order formula (7.92) is a
  definition in terms of expectation values (the angular term is `hfAngularExpect`);
  for the ground state the angular term vanishes (`hf_angular_expect_zero`) and
  `ψ₁₀₀(0)²` is computed from the ground-state wave function (Eq. 4.80, restated locally
  since other chapter files are not imported), so (7.93) follows with no extra hypothesis.
* **Spin-spin coupling (Eqs. 7.94–7.97).** The identity `S_p·S_e = ½(S² − S_e² − S_p²)`
  for commuting spin operators (7.95, component and vector forms), the triplet/singlet
  eigenvalues (7.96) derived from an explicit spin-½ Pauli model on `ℂ² ⊗ ℂ²`, the energy
  gap (7.97) as an exact closed form, and the frequency (7.98). The numerical values
  `5.88 × 10⁻⁶ eV`, `ν ≈ 1.422 GHz` and `λ ≈ 21 cm` are proved as bounds (§5).
* **Exotic hydrogen-like atoms (Problem 7.32).** The generalised hyperfine formula
  `ΔE = μ₀ g₁ g₂ e² ħ² / (6π m₁ m₂ a³)` with the reduced-mass Bohr radius, and the
  closed forms for muonic hydrogen, positronium and muonium as multiples of the
  hydrogen result, and bounds for the numerical answers (≈ 0.18 eV, 4.83 × 10⁻⁴ eV,
  1.84 × 10⁻⁵ eV) in §5.

Conventions: the spin operators live in an arbitrary real algebra `A` (for
example matrices); products of spin components are noncommutative, and the
commutation of the two particles' spins is an explicit hypothesis. Physical
constants are real parameters with non-vanishing hypotheses where needed. The
spherical angles are the usual `θ ∈ (0, π)`, `φ ∈ (0, 2π)`, with the angular
integral written as the iterated interval integral `∫ φ, ∫ θ, … sinθ`.
-/

noncomputable section

open Real MeasureTheory Set
open scoped Kronecker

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
`3(a·r̂)(b·r̂) − a·b` against `sinθ` vanishes, for the rank-one tensor `a_i b_j` (a sum of
such tensors gives the general case by linearity). The spatial-state consequence is
`hf_angular_expect_zero`. -/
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

/-! ## 2. Magnetic moments and the hyperfine Hamiltonian (Eqs. 7.89–7.91) -/

section Spin

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Griffiths Eqs. (7.89), (7.62): proton magnetic moment `μ_p = (g_p e / 2m_p) S_p`. -/
def hfProtonMoment (gp e mp : ℝ) (Sp : A) : A := (gp * e / (2 * mp)) • Sp

/-- Griffiths Eq. (7.89): electron magnetic moment `μ_e = −(e/m_e) S_e`. -/
def hfElectronMoment (e me : ℝ) (Se : A) : A := (-(e / me)) • Se

/-- Griffiths Eq. (7.89) with the electron g-factor `g_e = 2` (Eq. 7.62):
`μ_e = (g_e (−e) / 2m_e) S_e`. -/
theorem hf_electronMoment_eq_gyro (e me : ℝ) (Se : A) :
    hfElectronMoment e me Se = ((2 * (-e)) / (2 * me)) • Se := by
  unfold hfElectronMoment
  congr 1
  ring

/-- Cartesian dot product `u·v = Σ_i u_i v_i` of two vector operators. -/
def hfDot (u v : Fin 3 → A) : A := ∑ i, u i * v i

/-- `u · n̂ = Σ_i n_i u_i` for a real unit vector `n̂`. -/
def hfDotN (n : Fin 3 → ℝ) (u : Fin 3 → A) : A := ∑ i, n i • u i

/-- Griffiths Eq. (7.90), non-contact part: component `i` of the dipole field
`B = (μ0/4πr³)[3(μ·r̂)r̂ − μ]` at distance `r > 0` in the direction of the real unit
vector `n̂`. The contact term `(2μ0/3) μ δ³(r)` of (7.90) is `hf_contact_field`. -/
def hfDipoleFieldNC (μ0 r : ℝ) (n : Fin 3 → ℝ) (μ : Fin 3 → A) (i : Fin 3) : A :=
  (μ0 / (4 * π * r ^ 3)) • ((3:ℝ) • (n i • hfDotN n μ) - μ i)

/-- Griffiths Eq. (7.90), contact part `(2μ0/3) μ δ³(r)`. The δ-function is a distribution and
is not formalised; this definition records only its coefficient `2μ0/3`
(statement only). -/
def hf_contact_field (μ0 : ℝ) (μ : A) : A := (2 * μ0 / 3) • μ

/-- Griffiths Eq. (7.91), non-contact part of `H'_hf = −μ_e·B` (Eq. 7.59), with `μ_p` from (7.89):
`H'_nc = μ0 g_p e²/(8π m_p m_e r³) · [3(S_p·r̂)(S_e·r̂) − S_p·S_e]`.
The spin operators of the two particles commute (`hcomm`), as they act on different
factors of the Hilbert space. The δ-term of (7.91) is `hf_contact_field`-type and is not
re-derived here. -/
theorem hf_hamiltonian_nc_eq (μ0 gp e mp me r : ℝ) (n : Fin 3 → ℝ) (Sp Se : Fin 3 → A)
    (hcomm : ∀ i j, Sp i * Se j = Se j * Sp i) :
    -(∑ i, hfElectronMoment e me (Se i)
        * hfDipoleFieldNC μ0 r n (fun j => hfProtonMoment gp e mp (Sp j)) i)
      = (μ0 * gp * e ^ 2 / (8 * π * mp * me * r ^ 3))
          • ((3:ℝ) • (hfDotN n Sp * hfDotN n Se) - hfDot Sp Se) := by
  simp only [Fin.sum_univ_three, hfElectronMoment, hfProtonMoment, hfDipoleFieldNC, hfDotN,
    hfDot, smul_sub, smul_add, mul_sub, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_neg, neg_mul, neg_smul]
  simp only [← hcomm]
  module

/-! ## 3. First-order energy and spin-spin coupling (Eqs. 7.92–7.98) -/

/-- Griffiths Eq. (7.92): the first-order hyperfine energy
`E¹_hf = (μ0 g_p e²/8π m_p m_e) ⟨(3(S_p·r̂)(S_e·r̂) − S_p·S_e)/r³⟩
 + (μ0 g_p e²/3 m_p m_e) ⟨S_p·S_e⟩ |ψ(0)|²`, with the expectation values passed in as real
numbers `angular`, `spin`, `psi0sq`. (Definition; the expectation values are parameters.) -/
def hfFirstOrder (μ0 gp e mp me angular spin psi0sq : ℝ) : ℝ :=
  μ0 * gp * e ^ 2 / (8 * π * mp * me) * angular
    + μ0 * gp * e ^ 2 / (3 * mp * me) * spin * psi0sq

/-- The ground-state wave function `ψ₁₀₀(r) = (πa³)^{−1/2} e^{−r/a}` (Griffiths Eq. 4.80),
restated here so that this section does not import Chapter 4. -/
def hfPsi100 (a r : ℝ) : ℝ := (Real.sqrt (π * a ^ 3))⁻¹ * exp (-r / a)

/-- Griffiths Eq. (4.80) at the origin, as used after (7.92): `|ψ₁₀₀(0)|² = 1/(πa³)`. -/
theorem hf_psi100_sq_zero {a : ℝ} (ha : 0 < a) : hfPsi100 a 0 ^ 2 = 1 / (π * a ^ 3) := by
  have hpos : 0 < π * a ^ 3 := by positivity
  have h1 : Real.sqrt (π * a ^ 3) ^ 2 = π * a ^ 3 := Real.sq_sqrt hpos.le
  simp only [hfPsi100, neg_zero, zero_div, Real.exp_zero, mul_one, inv_pow, h1, one_div]

/-- The radial–angular expectation of the tensor term in (7.92) for a state with radial
probability density `P r = |ψ(r)|²` and spin-expectation vectors `a, b` (rank-one tensor
`a_i b_j`, see `hf_angular_bracket_integral_zero`):
`∫₀^∞ P(r) (r²/r³) ∫₀^{2π} ∫₀^π (3(a·r̂)(b·r̂) − a·b) sinθ dθ dφ dr`.
The angular integrals are the innermost ones (as in Problem 7.31); the radial integral
is over `(0, ∞)` (Lebesgue set integral). -/
def hfAngularExpect (P : ℝ → ℝ) (a b : Fin 3 → ℝ) : ℝ :=
  ∫ r in Ioi (0:ℝ), ∫ φ in (0:ℝ)..2 * π, ∫ θ in (0:ℝ)..π,
    P r * (r ^ 2 / r ^ 3) * ((3 * (hfAdotr a θ φ * hfAdotr b θ φ) - ∑ i, a i * b i) * sin θ)

/-- Problem 7.31 applied to a spherically symmetric state: the radial–angular expectation of
`(3(a·r̂)(b·r̂) − a·b)/r³` vanishes, because for each `r` the angular integral is zero
(`hf_angular_bracket_integral_zero`) and the radial integrand is then identically zero. No
integrability assumption on `P` is needed. -/
theorem hf_angular_expect_zero (P : ℝ → ℝ) (a b : Fin 3 → ℝ) : hfAngularExpect P a b = 0 := by
  unfold hfAngularExpect
  have h : ∀ r : ℝ, ∫ φ in (0:ℝ)..2 * π, ∫ θ in (0:ℝ)..π,
      P r * (r ^ 2 / r ^ 3) * ((3 * (hfAdotr a θ φ * hfAdotr b θ φ) - ∑ i, a i * b i) * sin θ)
      = 0 := by
    intro r
    simp only [intervalIntegral.integral_const_mul, hf_angular_bracket_integral_zero, mul_zero]
  simp only [h, integral_zero]

/-- Griffiths Eq. (7.93): for the ground state (`ψ = ψ₁₀₀`, a spherically symmetric state whose
angular expectation vanishes by Problem 7.31, `hf_angular_expect_zero`) and `|ψ(0)|² = 1/(πa³)`,
`E¹_hf = μ0 g_p e²/(3π m_p m_e a³) ⟨S_p·S_e⟩`. The first term of (7.92) is discharged by
`hf_angular_expect_zero`; no angular hypothesis is assumed. -/
theorem hf_eq_7_93 (μ0 gp e mp me a : ℝ) (spin : ℝ) (aV bV : Fin 3 → ℝ) (ha : 0 < a) :
    hfFirstOrder μ0 gp e mp me (hfAngularExpect (fun r => hfPsi100 a r ^ 2) aV bV) spin
        (hfPsi100 a 0 ^ 2)
      = μ0 * gp * e ^ 2 / (3 * π * mp * me * a ^ 3) * spin := by
  unfold hfFirstOrder
  rw [hf_angular_expect_zero, hf_psi100_sq_zero ha]
  ring

/-- Griffiths Eq. (7.94): the total spin `S ≡ S_e + S_p`. -/
def hfTotalSpin (Sp Se : A) : A := Se + Sp

/-- Griffiths Eq. (7.95), operator form: for spin operators that commute,
`S_p·S_e = ½(S² − S_e² − S_p²)` with `S = S_e + S_p` (`S² = S·S`). -/
theorem hf_spin_dot_eq (Sp Se : A) (hc : Sp * Se = Se * Sp) :
    Sp * Se = (1 / 2 : ℝ) • (hfTotalSpin Sp Se * hfTotalSpin Sp Se - Se * Se - Sp * Sp) := by
  unfold hfTotalSpin
  have h : (Se + Sp) * (Se + Sp) = Se * Se + Se * Sp + Sp * Se + Sp * Sp := by noncomm_ring
  rw [h, hc]
  module

/-- Griffiths Eq. (7.95), vector form: for spin vector operators `S_p = (S_p,i)` and `S_e = (S_e,i)`
whose components of different particles commute (`hcomm`), the dot products satisfy
`S_p·S_e = ½(S·S − S_e·S_e − S_p·S_p)` with total spin `S_i = S_e,i + S_p,i` (Eq. 7.94). -/
theorem hf_spin_dot_vec_eq (Sp Se : Fin 3 → A) (hcomm : ∀ i j, Sp i * Se j = Se j * Sp i) :
    hfDot Sp Se = (1 / 2 : ℝ) • (hfDot (fun i => Se i + Sp i) (fun i => Se i + Sp i)
      - hfDot Se Se - hfDot Sp Sp) := by
  simp only [hfDot, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact hf_spin_dot_eq (Sp i) (Se i) (hcomm i i)

/-- Griffiths Eq. (7.91), contact part: the `δ³(r)` term of `−μ_e·B` (Eq. 7.90 contact field
`(2μ0/3)μ_p`, with `μ_p` from (7.89)) equals `μ0 g_p e²/(3 m_p m_e) · S_p·S_e` times `δ³(r)`.
Here only the coefficient is formalised (the `δ³` factor is not), as a scalar operator identity
on commuting spin components. -/
theorem hf_contact_coeff (μ0 gp e mp me : ℝ) (Sp Se : Fin 3 → A)
    (hcomm : ∀ i j, Sp i * Se j = Se j * Sp i) :
    -(∑ i, hfElectronMoment e me (Se i) * hf_contact_field μ0 (hfProtonMoment gp e mp (Sp i)))
      = (μ0 * gp * e ^ 2 / (3 * mp * me)) • hfDot Sp Se := by
  have h : ∀ i, hfElectronMoment e me (Se i) * hf_contact_field μ0 (hfProtonMoment gp e mp (Sp i))
      = (-(μ0 * gp * e ^ 2 / (3 * mp * me))) • (Se i * Sp i) := by
    intro i
    unfold hfElectronMoment hf_contact_field hfProtonMoment
    rw [show (-(μ0 * gp * e ^ 2 / (3 * mp * me))) = (-(e / me)) * ((2 * μ0 / 3) * (gp * e / (2 * mp)))
      by ring]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring
  simp only [h, Fin.sum_univ_three, hfDot]
  simp only [← hcomm]
  module

/-- Griffiths Eq. (7.95) for definite total spin: with `S² = S2` and `S_e² = S_p² = (3/4)ħ²`
(spin ½), `⟨S_p·S_e⟩ = ½(S2 − (3/2)ħ²)`. -/
def hfSpinDot (ħ S2 : ℝ) : ℝ := (1 / 2) * (S2 - 3 / 4 * ħ ^ 2 - 3 / 4 * ħ ^ 2)

/-- Griffiths Eq. (7.96), triplet (`S = 1`, `S² = 2ħ²`): `S_p·S_e = +ħ²/4`. -/
theorem hf_spinDot_triplet (ħ : ℝ) : hfSpinDot ħ (2 * ħ ^ 2) = 1 / 4 * ħ ^ 2 := by
  unfold hfSpinDot
  ring

/-- Griffiths Eq. (7.96), singlet (`S = 0`, `S² = 0`): `S_p·S_e = −3ħ²/4`. -/
theorem hf_spinDot_singlet (ħ : ℝ) : hfSpinDot ħ 0 = -3 / 4 * ħ ^ 2 := by
  unfold hfSpinDot
  ring

/-- The constant `4 g_p ħ⁴/(3 m_p m_e² c² a⁴)` of Griffiths Eqs. (7.96)–(7.97). -/
def hfConst (gp ħ mp me c a : ℝ) : ℝ := 4 * gp * ħ ^ 4 / (3 * mp * me ^ 2 * c ^ 2 * a ^ 4)

/-- The unit identity behind (7.96): with `a = 4πε0ħ²/(m_e e²)` and `c²μ0ε0 = 1`,
`μ0 e² ħ²/(πa³) = 4ħ⁴/(c² m_e a⁴)`. -/
theorem hf_mu0_e_sq {μ0 ε0 c ħ e me a : ℝ} (hc : c ^ 2 * (μ0 * ε0) = 1)
    (ha : a = 4 * π * ε0 * ħ ^ 2 / (me * e ^ 2))
    (hπ : π ≠ 0) (ha0 : a ≠ 0) (hc0 : c ≠ 0) (hme : me ≠ 0) (he : e ≠ 0) :
    μ0 * e ^ 2 * ħ ^ 2 / (π * a ^ 3) = 4 * ħ ^ 4 / (c ^ 2 * me * a ^ 4) := by
  have he2 : e ^ 2 * me * a = 4 * π * ε0 * ħ ^ 2 := by
    rw [ha]
    field_simp
  have hb : π * a ^ 3 ≠ 0 := mul_ne_zero hπ (pow_ne_zero 3 ha0)
  have hd : c ^ 2 * me * a ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc0) hme) (pow_ne_zero 4 ha0)
  rw [div_eq_div_iff hb hd]
  linear_combination (μ0 * ħ ^ 2 * c ^ 2 * a ^ 3) * he2 + (4 * π * ħ ^ 4 * a ^ 3) * hc

/-- Griffiths Eqs. (7.93), (7.96): for a state with `⟨S_p·S_e⟩ = X ħ²`, the first-order
energy `μ0 g_p e²/(3π m_p m_e a³) · X ħ²` equals `hfConst · X`. -/
theorem hf_energy_eq_const {μ0 ε0 c ħ e me mp gp a X : ℝ} (hc : c ^ 2 * (μ0 * ε0) = 1)
    (ha : a = 4 * π * ε0 * ħ ^ 2 / (me * e ^ 2))
    (hπ : π ≠ 0) (ha0 : a ≠ 0) (hc0 : c ≠ 0) (hme : me ≠ 0) (he : e ≠ 0) :
    μ0 * gp * e ^ 2 / (3 * π * mp * me * a ^ 3) * (X * ħ ^ 2) = hfConst gp ħ mp me c a * X := by
  have key := hf_mu0_e_sq hc ha hπ ha0 hc0 hme he
  unfold hfConst
  calc μ0 * gp * e ^ 2 / (3 * π * mp * me * a ^ 3) * (X * ħ ^ 2)
      = gp / (3 * mp * me) * (μ0 * e ^ 2 * ħ ^ 2 / (π * a ^ 3)) * X := by ring
    _ = gp / (3 * mp * me) * (4 * ħ ^ 4 / (c ^ 2 * me * a ^ 4)) * X := by rw [key]
    _ = 4 * gp * ħ ^ 4 / (3 * mp * me ^ 2 * c ^ 2 * a ^ 4) * X := by ring

/-- Griffiths Eq. (7.96), triplet: `E¹_hf = 4g_pħ⁴/(3m_pm_e²c²a⁴) · (+1/4)`. -/
theorem hf_energy_triplet {μ0 ε0 c ħ e me mp gp a : ℝ} (hc : c ^ 2 * (μ0 * ε0) = 1)
    (ha : a = 4 * π * ε0 * ħ ^ 2 / (me * e ^ 2))
    (hπ : π ≠ 0) (ha0 : a ≠ 0) (hc0 : c ≠ 0) (hme : me ≠ 0) (he : e ≠ 0) :
    μ0 * gp * e ^ 2 / (3 * π * mp * me * a ^ 3) * hfSpinDot ħ (2 * ħ ^ 2)
      = hfConst gp ħ mp me c a * (1 / 4) := by
  rw [hf_spinDot_triplet]
  exact hf_energy_eq_const hc ha hπ ha0 hc0 hme he

/-- Griffiths Eq. (7.96), singlet: `E¹_hf = 4g_pħ⁴/(3m_pm_e²c²a⁴) · (−3/4)`. -/
theorem hf_energy_singlet {μ0 ε0 c ħ e me mp gp a : ℝ} (hc : c ^ 2 * (μ0 * ε0) = 1)
    (ha : a = 4 * π * ε0 * ħ ^ 2 / (me * e ^ 2))
    (hπ : π ≠ 0) (ha0 : a ≠ 0) (hc0 : c ≠ 0) (hme : me ≠ 0) (he : e ≠ 0) :
    μ0 * gp * e ^ 2 / (3 * π * mp * me * a ^ 3) * hfSpinDot ħ 0
      = hfConst gp ħ mp me c a * (-3 / 4) := by
  rw [hf_spinDot_singlet]
  exact hf_energy_eq_const hc ha hπ ha0 hc0 hme he

/-- Griffiths Eq. (7.97): the hyperfine splitting of the ground state,
`ΔE = E_triplet − E_singlet = 4g_pħ⁴/(3m_pm_e²c²a⁴)`. -/
theorem hf_splitting_eq {μ0 ε0 c ħ e me mp gp a : ℝ} (hc : c ^ 2 * (μ0 * ε0) = 1)
    (ha : a = 4 * π * ε0 * ħ ^ 2 / (me * e ^ 2))
    (hπ : π ≠ 0) (ha0 : a ≠ 0) (hc0 : c ≠ 0) (hme : me ≠ 0) (he : e ≠ 0) :
    μ0 * gp * e ^ 2 / (3 * π * mp * me * a ^ 3) * hfSpinDot ħ (2 * ħ ^ 2)
      - μ0 * gp * e ^ 2 / (3 * π * mp * me * a ^ 3) * hfSpinDot ħ 0
      = hfConst gp ħ mp me c a := by
  rw [hf_energy_triplet hc ha hπ ha0 hc0 hme he, hf_energy_singlet hc ha hπ ha0 hc0 hme he]
  ring

/-- Griffiths Eq. (7.98): the photon frequency `ν = ΔE/h` of the triplet → singlet transition. -/
def hfFrequency (ΔE h : ℝ) : ℝ := ΔE / h

end Spin

/-! ### Explicit spin-½ model for Eq. (7.96)

Both particles have spin ½, `S = (ħ/2) σ`, acting on `ℂ² ⊗ ℂ²`, realised as functions on
`Fin 2 × Fin 2`. The proton operators are `σ_i ⊗ 1` and the electron operators `1 ⊗ σ_i`,
which commute between the two factors. The eigenvalues of `S_p·S_e` on the triplet and
singlet vectors are then computed, not assumed. -/

/-- The Pauli matrices `σ_x, σ_y, σ_z` (in the `σ` normalisation, so `S = (ħ/2)σ`). -/
def pauliM : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The product vector `u ⊗ v` on `ℂ² ⊗ ℂ²`, as a function on `Fin 2 × Fin 2`. -/
def pvec (u v : Fin 2 → ℂ) : Fin 2 × Fin 2 → ℂ := fun p => u p.1 * v p.2

/-- Spin-½ basis vectors `↑ = (1,0)` and `↓ = (0,1)`. -/
def spinUp : Fin 2 → ℂ := ![1, 0]

/-- Spin-½ basis vector `↓`. -/
def spinDn : Fin 2 → ℂ := ![0, 1]

/-- Proton spin operator component `S_p,i = (ħ/2) σ_i ⊗ 1` on the two-spin space. -/
def hfSpinP (ħ : ℝ) (i : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((ħ : ℂ) / 2) • (pauliM i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Electron spin operator component `S_e,i = (ħ/2) 1 ⊗ σ_i` on the two-spin space. -/
def hfSpinE (ħ : ℝ) (i : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((ħ : ℂ) / 2) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliM i)

/-- The two particles' spin components commute (they act on different tensor factors). -/
theorem hfSpin_commute (ħ : ℝ) (i j : Fin 3) : hfSpinP ħ i * hfSpinE ħ j = hfSpinE ħ j * hfSpinP ħ i := by
  unfold hfSpinP hfSpinE
  simp only [smul_mul_smul_comm, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- `S_p·S_e = (ħ²/4) Σ_i σ_i ⊗ σ_i` as an operator on `ℂ² ⊗ ℂ²`. -/
theorem hf_spinDot_pauli_eq (ħ : ℝ) :
    hfDot (hfSpinP ħ) (hfSpinE ħ) = ((ħ : ℂ) ^ 2 / 4) • ∑ i, (pauliM i ⊗ₖ pauliM i) := by
  unfold hfDot
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold hfSpinP hfSpinE
  simp only [smul_mul_smul_comm, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  ring

/-- The triplet state `↑↑`. -/
def tripletUU : Fin 2 × Fin 2 → ℂ := pvec spinUp spinUp

/-- The triplet state `(↑↓ + ↓↑)` (unnormalised, the factor `1/√2` is irrelevant for eigenvectors). -/
def tripletUD : Fin 2 × Fin 2 → ℂ := fun p => spinUp p.1 * spinDn p.2 + spinDn p.1 * spinUp p.2

/-- The triplet state `↓↓`. -/
def tripletDD : Fin 2 × Fin 2 → ℂ := pvec spinDn spinDn

/-- The singlet state `(↑↓ − ↓↑)` (unnormalised). -/
def singletV : Fin 2 × Fin 2 → ℂ := fun p => spinUp p.1 * spinDn p.2 - spinDn p.1 * spinUp p.2

/-- Eq. (7.96), triplet `↑↑`: `S_p·S_e ↑↑ = (ħ²/4) ↑↑`, derived from the Pauli matrices. -/
theorem hf_spinDot_eigen_UU (ħ : ℝ) :
    Matrix.mulVec (hfDot (hfSpinP ħ) (hfSpinE ħ)) tripletUU = ((ħ : ℂ) ^ 2 / 4) • tripletUU := by
  rw [hf_spinDot_pauli_eq]
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      tripletUU, pvec, spinUp, spinDn, pauliM, Matrix.kronecker_apply, Matrix.sum_apply,
      Matrix.smul_apply] <;> ring

/-- Eq. (7.96), triplet mixed state: `S_p·S_e (↑↓+↓↑) = (ħ²/4)(↑↓+↓↑)`. -/
theorem hf_spinDot_eigen_UD (ħ : ℝ) :
    Matrix.mulVec (hfDot (hfSpinP ħ) (hfSpinE ħ)) tripletUD = ((ħ : ℂ) ^ 2 / 4) • tripletUD := by
  rw [hf_spinDot_pauli_eq]
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      tripletUD, spinUp, spinDn, pauliM, Matrix.kronecker_apply, Matrix.sum_apply,
      Matrix.smul_apply] <;> ring

/-- Eq. (7.96), triplet `↓↓`: `S_p·S_e ↓↓ = (ħ²/4) ↓↓`. -/
theorem hf_spinDot_eigen_DD (ħ : ℝ) :
    Matrix.mulVec (hfDot (hfSpinP ħ) (hfSpinE ħ)) tripletDD = ((ħ : ℂ) ^ 2 / 4) • tripletDD := by
  rw [hf_spinDot_pauli_eq]
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      tripletDD, pvec, spinUp, spinDn, pauliM, Matrix.kronecker_apply, Matrix.sum_apply,
      Matrix.smul_apply] <;> ring

/-- Eq. (7.96), singlet: `S_p·S_e (↑↓−↓↑) = (−3ħ²/4)(↑↓−↓↑)`. -/
theorem hf_spinDot_eigen_singlet (ħ : ℝ) :
    Matrix.mulVec (hfDot (hfSpinP ħ) (hfSpinE ħ)) singletV = (-3 * (ħ : ℂ) ^ 2 / 4) • singletV := by
  rw [hf_spinDot_pauli_eq]
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      singletV, spinUp, spinDn, pauliM, Matrix.kronecker_apply, Matrix.sum_apply,
      Matrix.smul_apply] <;> ring

/-- Consistency of Eq. (7.96) with the real-number formula `hfSpinDot`: the triplet value
`hfSpinDot ħ (2ħ²) = ħ²/4` and the singlet value `hfSpinDot ħ 0 = −3ħ²/4` are the eigenvalues
computed in `hf_spinDot_eigen_UU` and `hf_spinDot_eigen_singlet`. -/
theorem hf_spinDot_matches_eigen (ħ : ℝ) :
    ((hfSpinDot ħ (2 * ħ ^ 2) : ℝ) : ℂ) = (ħ : ℂ) ^ 2 / 4
      ∧ ((hfSpinDot ħ 0 : ℝ) : ℂ) = -3 * (ħ : ℂ) ^ 2 / 4 := by
  constructor
  · unfold hfSpinDot; push_cast; ring
  · unfold hfSpinDot; push_cast; ring

/-! ## 4. Hyperfine splitting of exotic hydrogen-like atoms (Problem 7.32) -/

/-- Reduced-mass Bohr radius `a = 4πε0ħ²/(μ e²)` (Problem 7.32 hint: use the reduced mass). -/
def hfRedBohr (ε0 ħ μ e : ℝ) : ℝ := 4 * π * ε0 * ħ ^ 2 / (μ * e ^ 2)

/-- The hyperfine energy of the ground state of two spin-½ particles with gyromagnetic factors
`g₁, g₂`, masses `m₁, m₂` and Bohr radius `a`, from the contact term of (7.90)–(7.91):
`ΔE = (2μ0/3)(g₁e/2m₁)(g₂e/2m₂) ħ²/(πa³) = μ0 g₁ g₂ e² ħ²/(6π m₁ m₂ a³)`.
(Hydrogen: `g₁ = g_p`, `g₂ = 2`, `m₁ = m_p`, `m₂ = m_e` gives Eq. 7.97.) -/
def hfsGeneral (μ0 ħ e g1 g2 m1 m2 a : ℝ) : ℝ :=
  μ0 * g1 * g2 * e ^ 2 * ħ ^ 2 / (6 * π * m1 * m2 * a ^ 3)

/-- The two forms of `hfsGeneral` agree. -/
theorem hfsGeneral_contact_form (μ0 ħ e g1 g2 m1 m2 a : ℝ) :
    hfsGeneral μ0 ħ e g1 g2 m1 m2 a
      = (2 * μ0 / 3) * (g1 * e / (2 * m1)) * (g2 * e / (2 * m2)) * ħ ^ 2
          * (1 / (π * a ^ 3)) := by
  unfold hfsGeneral
  ring

/-- Hydrogen check: `hfsGeneral` with `g₁ = g_p`, `g₂ = 2`, `m₁ = m_p`, `m₂ = m_e` and
`a = a_H` equals the closed form `hfConst` of Eq. (7.97). -/
theorem hfsGeneral_hydrogen {μ0 ε0 c ħ e me mp gp a : ℝ} (hc : c ^ 2 * (μ0 * ε0) = 1)
    (ha : a = 4 * π * ε0 * ħ ^ 2 / (me * e ^ 2))
    (hπ : π ≠ 0) (ha0 : a ≠ 0) (hc0 : c ≠ 0) (hme : me ≠ 0) (he : e ≠ 0) :
    hfsGeneral μ0 ħ e gp 2 mp me a = hfConst gp ħ mp me c a := by
  have key := hf_mu0_e_sq hc ha hπ ha0 hc0 hme he
  unfold hfsGeneral hfConst
  calc μ0 * gp * 2 * e ^ 2 * ħ ^ 2 / (6 * π * mp * me * a ^ 3)
      = gp / (3 * mp * me) * (μ0 * e ^ 2 * ħ ^ 2 / (π * a ^ 3)) := by ring
    _ = gp / (3 * mp * me) * (4 * ħ ^ 4 / (c ^ 2 * me * a ^ 4)) := by rw [key]
    _ = 4 * gp * ħ ^ 4 / (3 * mp * me ^ 2 * c ^ 2 * a ^ 4) := by ring

/-- Griffiths Problem 7.32(a), muonic hydrogen: `m_μ = 207 m_e`, `g = 2`, reduced mass
`μ = m_p m_μ/(m_p + m_μ)`. Closed form `ΔE_μH = ΔE_H · (μ/m_e)³ / 207`, where
`ΔE_H = hfsGeneral μ0 ħ e g_p 2 m_p m_e a_H`. (Numerically ≈ 0.18 eV, see `muonic_numeric`.) -/
theorem muonic_hfs_closed_form (μ0 ε0 ħ e gp me mp : ℝ) (hme : me ≠ 0) (hmp : mp ≠ 0)
    (hs : mp + 207 * me ≠ 0) (he : e ≠ 0) (hπ : π ≠ 0) :
    hfsGeneral μ0 ħ e gp 2 mp (207 * me)
        (hfRedBohr ε0 ħ (mp * (207 * me) / (mp + 207 * me)) e)
      = hfsGeneral μ0 ħ e gp 2 mp me (hfRedBohr ε0 ħ me e)
          * (((mp * (207 * me) / (mp + 207 * me)) / me) ^ 3 / 207) := by
  unfold hfsGeneral hfRedBohr
  field_simp

/-- Griffiths Problem 7.32(b), positronium: `m₁ = m₂ = m_e`, `g₁ = g₂ = 2`, reduced mass `m_e/2`,
so `a_Ps = 2a_H`. Closed form `ΔE_Ps = (m_p/(4 g_p m_e)) ΔE_H`. (The book's numerical value
4.82 × 10⁻⁴ eV is this closed form evaluated with `ΔE_H ≈ 5.88 × 10⁻⁶ eV`; the bounds are in
`positronium_numeric`.) -/
theorem positronium_hfs_closed_form (μ0 ε0 ħ e gp me mp : ℝ) (hme : me ≠ 0) (hmp : mp ≠ 0)
    (hgp : gp ≠ 0) (he : e ≠ 0) (hπ : π ≠ 0) :
    hfsGeneral μ0 ħ e 2 2 me me (hfRedBohr ε0 ħ (me * me / (me + me)) e)
      = mp / (4 * gp * me) * hfsGeneral μ0 ħ e gp 2 mp me (hfRedBohr ε0 ħ me e) := by
  unfold hfsGeneral hfRedBohr
  field_simp
  ring

/-- Griffiths Problem 7.32(c), muonium: the anti-muon (`m = 207 m_e`, `g = 2`) replaces the proton,
and the other particle is the electron; reduced mass `207 m_e²/(208 m_e)`. Closed form
`ΔE_Mu = ΔE_H · (2 m_p/m_e)/(207 g_p) · (207/208)³` (numerically ≈ 1.84 × 10⁻⁵ eV, see `muonium_numeric`). -/
theorem muonium_hfs_closed_form (μ0 ε0 ħ e gp me mp : ℝ) (hme : me ≠ 0) (hmp : mp ≠ 0)
    (hgp : gp ≠ 0) (he : e ≠ 0) (hπ : π ≠ 0) :
    hfsGeneral μ0 ħ e 2 2 (207 * me) me (hfRedBohr ε0 ħ (207 * me * me / (207 * me + me)) e)
      = hfsGeneral μ0 ħ e gp 2 mp me (hfRedBohr ε0 ħ me e)
          * (2 * (mp / me) / (207 * gp)) * (207 / 208) ^ 3 := by
  unfold hfsGeneral hfRedBohr
  field_simp
  ring

/-! ## 5. Numerical evaluation (Eqs. 7.97–7.98, the 21 cm line, Problem 7.32)

The constants are SI CODATA-type values; `g_p = 5.59` as in the book. The bounds are proved
from the closed forms above and the Mathlib bounds `3.1415 < π < 3.1416`. -/

section Numerics

/-- ħ in J·s. -/
def hfNumHbar : ℝ := 1.054571817e-34
/-- Electron mass in kg. -/
def hfNumMe : ℝ := 9.1093837e-31
/-- Proton mass in kg. -/
def hfNumMp : ℝ := 1.67262192e-27
/-- Speed of light in m/s. -/
def hfNumC : ℝ := 299792458
/-- Elementary charge in C (also the number of joules per eV). -/
def hfNumE : ℝ := 1.602176634e-19
/-- Vacuum permittivity in F/m. -/
def hfNumEps0 : ℝ := 8.8541878128e-12
/-- Proton g-factor as used in the book, `g_p = 5.59`. -/
def hfNumGp : ℝ := 5.59
/-- `μ0 = 1/(c² ε0)` in SI units. -/
def hfNumMu0 : ℝ := 1 / (hfNumC ^ 2 * hfNumEps0)
/-- Hydrogen Bohr radius `a = 4πε0ħ²/(m_e e²)` from the numerical constants. -/
def hfNumA : ℝ := 4 * π * hfNumEps0 * hfNumHbar ^ 2 / (hfNumMe * hfNumE ^ 2)
/-- The splitting (7.97) evaluated with the numerical constants, in joules. -/
def hfNumDeltaE : ℝ := hfConst hfNumGp hfNumHbar hfNumMp hfNumMe hfNumC hfNumA
/-- `ΔE = hfNumK / π⁴` with the π-free factor `hfNumK`. -/
def hfNumK : ℝ := 4 * hfNumGp * hfNumHbar ^ 4 /
  (3 * hfNumMp * hfNumMe ^ 2 * hfNumC ^ 2 * (4 * hfNumEps0 * hfNumHbar ^ 2 / (hfNumMe * hfNumE ^ 2)) ^ 4)

lemma hfNumDeltaE_eq : hfNumDeltaE = hfNumK / π ^ 4 := by
  unfold hfNumDeltaE hfConst hfNumA hfNumK
  have h : 4 * π * hfNumEps0 * hfNumHbar ^ 2 / (hfNumMe * hfNumE ^ 2)
      = π * (4 * hfNumEps0 * hfNumHbar ^ 2 / (hfNumMe * hfNumE ^ 2)) := by ring
  rw [h, mul_pow]
  field_simp

/-- Eq. (7.97), numerical: `ΔE/eV ≈ 5.88 × 10⁻⁶` (book value `5.88 × 10⁻⁶ eV`). -/
lemma hfNumDeltaE_ratio : 5.88e-6 * hfNumE < hfNumDeltaE ∧ hfNumDeltaE < 5.883e-6 * hfNumE := by
  rw [hfNumDeltaE_eq]
  have h1 : (3.1415:ℝ) ^ 4 < π ^ 4 := pow_lt_pow_left₀ Real.pi_gt_d4 (by norm_num) (by norm_num)
  have h2 : π ^ 4 < (3.1416:ℝ) ^ 4 := pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by norm_num)
  unfold hfNumK hfNumE hfNumMp hfNumMe hfNumC hfNumEps0 hfNumGp hfNumHbar
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [h2]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [h1]

/-- Eq. (7.98), numerical: the frequency `ν = ΔE/h` with `h = 2πħ`, `1.422 GHz < ν < 1.423 GHz`
(the book rounds to 1420 MHz). -/
lemma hfNumFreq_bounds :
    1.422e9 < hfFrequency hfNumDeltaE (2 * π * hfNumHbar)
      ∧ hfFrequency hfNumDeltaE (2 * π * hfNumHbar) < 1.423e9 := by
  unfold hfFrequency
  rw [hfNumDeltaE_eq, div_div]
  have h1 : (3.1415:ℝ) ^ 5 < π ^ 5 := pow_lt_pow_left₀ Real.pi_gt_d4 (by norm_num) (by norm_num)
  have h2 : π ^ 5 < (3.1416:ℝ) ^ 5 := pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by norm_num)
  unfold hfNumK hfNumMp hfNumMe hfNumC hfNumE hfNumEps0 hfNumGp hfNumHbar
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [h2]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [h1]

/-- The 21 cm wavelength `λ = c/ν`: `0.2106 m < λ < 0.2109 m` (the book: `21 cm`). -/
lemma hfNumWavelength_bounds :
    0.2106 < hfNumC / hfFrequency hfNumDeltaE (2 * π * hfNumHbar)
      ∧ hfNumC / hfFrequency hfNumDeltaE (2 * π * hfNumHbar) < 0.2109 := by
  obtain ⟨hl, hu⟩ := hfNumFreq_bounds
  unfold hfNumC
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

lemma hfNumMu0_eq : hfNumC ^ 2 * (hfNumMu0 * hfNumEps0) = 1 := by
  unfold hfNumMu0
  have hc0 : hfNumC ≠ 0 := by unfold hfNumC; norm_num
  have hε : hfNumEps0 ≠ 0 := by unfold hfNumEps0; norm_num
  field_simp

/-- The general hydrogen identity (Problem 7.32 applied to hydrogen) at the numerical constants:
`hfsGeneral μ0 ħ e g_p 2 m_p m_e a_H = ΔE` of (7.97). -/
lemma hfsGeneral_H_numeric :
    hfsGeneral hfNumMu0 hfNumHbar hfNumE hfNumGp 2 hfNumMp hfNumMe
        (hfRedBohr hfNumEps0 hfNumHbar hfNumMe hfNumE) = hfNumDeltaE := by
  have hc0 : hfNumC ≠ 0 := by unfold hfNumC; norm_num
  have hme : hfNumMe ≠ 0 := by unfold hfNumMe; norm_num
  have he : hfNumE ≠ 0 := by unfold hfNumE; norm_num
  have ha0 : hfNumA ≠ 0 := by
    unfold hfNumA hfNumEps0 hfNumHbar hfNumMe hfNumE
    positivity
  exact hfsGeneral_hydrogen hfNumMu0_eq rfl Real.pi_ne_zero ha0 hc0 hme he

/-- Problem 7.32(b), positronium, numerical: `4.82 × 10⁻⁴ eV < ΔE_Ps < 4.84 × 10⁻⁴ eV`. -/
lemma positronium_numeric :
    4.82e-4 * hfNumE < hfsGeneral hfNumMu0 hfNumHbar hfNumE 2 2 hfNumMe hfNumMe
        (hfRedBohr hfNumEps0 hfNumHbar (hfNumMe * hfNumMe / (hfNumMe + hfNumMe)) hfNumE)
      ∧ hfsGeneral hfNumMu0 hfNumHbar hfNumE 2 2 hfNumMe hfNumMe
        (hfRedBohr hfNumEps0 hfNumHbar (hfNumMe * hfNumMe / (hfNumMe + hfNumMe)) hfNumE)
        < 4.84e-4 * hfNumE := by
  have hme : hfNumMe ≠ 0 := by unfold hfNumMe; norm_num
  have hmp : hfNumMp ≠ 0 := by unfold hfNumMp; norm_num
  have hgp : hfNumGp ≠ 0 := by unfold hfNumGp; norm_num
  have he : hfNumE ≠ 0 := by unfold hfNumE; norm_num
  rw [positronium_hfs_closed_form hfNumMu0 hfNumEps0 hfNumHbar hfNumE hfNumGp hfNumMe hfNumMp
    hme hmp hgp he Real.pi_ne_zero, hfsGeneral_H_numeric]
  obtain ⟨hl, hu⟩ := hfNumDeltaE_ratio
  have hG : (82.0:ℝ) < hfNumMp / (4 * hfNumGp * hfNumMe) ∧ hfNumMp / (4 * hfNumGp * hfNumMe) < 82.2 := by
    unfold hfNumMp hfNumGp hfNumMe
    constructor <;> norm_num
  have hpos : 0 < hfNumDeltaE := by
    have : (0:ℝ) < hfNumE := by unfold hfNumE; norm_num
    linarith [hl]
  constructor
  · nlinarith [hG.1, hl, hpos]
  · nlinarith [hG.2, hu, hpos]

/-- Problem 7.32(a), muonic hydrogen, numerical: `0.1825 eV < ΔE_μH < 0.1833 eV`
(book: `≈ 0.18 eV`). -/
lemma muonic_numeric :
    0.1825 * hfNumE < hfsGeneral hfNumMu0 hfNumHbar hfNumE hfNumGp 2 hfNumMp (207 * hfNumMe)
        (hfRedBohr hfNumEps0 hfNumHbar (hfNumMp * (207 * hfNumMe) / (hfNumMp + 207 * hfNumMe)) hfNumE)
      ∧ hfsGeneral hfNumMu0 hfNumHbar hfNumE hfNumGp 2 hfNumMp (207 * hfNumMe)
        (hfRedBohr hfNumEps0 hfNumHbar (hfNumMp * (207 * hfNumMe) / (hfNumMp + 207 * hfNumMe)) hfNumE)
        < 0.1833 * hfNumE := by
  have hme : hfNumMe ≠ 0 := by unfold hfNumMe; norm_num
  have hmp : hfNumMp ≠ 0 := by unfold hfNumMp; norm_num
  have hs : hfNumMp + 207 * hfNumMe ≠ 0 := by unfold hfNumMp hfNumMe; norm_num
  have he : hfNumE ≠ 0 := by unfold hfNumE; norm_num
  rw [muonic_hfs_closed_form hfNumMu0 hfNumEps0 hfNumHbar hfNumE hfNumGp hfNumMe hfNumMp
    hme hmp hs he Real.pi_ne_zero, hfsGeneral_H_numeric]
  obtain ⟨hl, hu⟩ := hfNumDeltaE_ratio
  have hF : (31050:ℝ) < ((hfNumMp * (207 * hfNumMe) / (hfNumMp + 207 * hfNumMe)) / hfNumMe) ^ 3 / 207
      ∧ ((hfNumMp * (207 * hfNumMe) / (hfNumMp + 207 * hfNumMe)) / hfNumMe) ^ 3 / 207 < 31150 := by
    unfold hfNumMp hfNumMe
    constructor <;> norm_num
  have hpos : 0 < hfNumE := by unfold hfNumE; norm_num
  constructor
  · nlinarith [hF.1, hl, hpos]
  · nlinarith [hF.2, hu, hpos]

/-- Problem 7.32(c), muonium, numerical: `1.839 × 10⁻⁵ eV < ΔE_Mu < 1.841 × 10⁻⁵ eV`
(book: `1.84 × 10⁻⁵ eV`). -/
lemma muonium_numeric :
    1.839e-5 * hfNumE < hfsGeneral hfNumMu0 hfNumHbar hfNumE 2 2 (207 * hfNumMe) hfNumMe
        (hfRedBohr hfNumEps0 hfNumHbar (207 * hfNumMe * hfNumMe / (207 * hfNumMe + hfNumMe)) hfNumE)
      ∧ hfsGeneral hfNumMu0 hfNumHbar hfNumE 2 2 (207 * hfNumMe) hfNumMe
        (hfRedBohr hfNumEps0 hfNumHbar (207 * hfNumMe * hfNumMe / (207 * hfNumMe + hfNumMe)) hfNumE)
        < 1.841e-5 * hfNumE := by
  have hme : hfNumMe ≠ 0 := by unfold hfNumMe; norm_num
  have hmp : hfNumMp ≠ 0 := by unfold hfNumMp; norm_num
  have hgp : hfNumGp ≠ 0 := by unfold hfNumGp; norm_num
  have he : hfNumE ≠ 0 := by unfold hfNumE; norm_num
  rw [muonium_hfs_closed_form hfNumMu0 hfNumEps0 hfNumHbar hfNumE hfNumGp hfNumMe hfNumMp
    hme hmp hgp he Real.pi_ne_zero, hfsGeneral_H_numeric]
  obtain ⟨hl, hu⟩ := hfNumDeltaE_ratio
  have hM : (3.128:ℝ) < 2 * (hfNumMp / hfNumMe) / (207 * hfNumGp) * (207 / 208) ^ 3
      ∧ 2 * (hfNumMp / hfNumMe) / (207 * hfNumGp) * (207 / 208) ^ 3 < 3.129 := by
    unfold hfNumMp hfNumMe hfNumGp
    constructor <;> norm_num
  have hpos : 0 < hfNumE := by unfold hfNumE; norm_num
  constructor
  · nlinarith [hM.1, hl, hpos]
  · nlinarith [hM.2, hu, hpos]

end Numerics

end Griffiths.Ch7
