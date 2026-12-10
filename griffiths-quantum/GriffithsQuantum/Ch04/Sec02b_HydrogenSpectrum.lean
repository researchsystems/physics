import Mathlib
import GriffithsQuantum.Core.Constants

/-!
# Griffiths & Schroeter §4.2.2 "The Spectrum of Hydrogen" (book pp. 155–156)

Formalises Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.),
§4.2.2 together with Problems 4.19 and 4.20 (which appear on book pp. 156).

Contents:
* the photon energy as a difference of Bohr levels (Eq. 4.91), the Planck relation
  (Eq. 4.92), the Rydberg formula (Eq. 4.93) and the Rydberg constant (Eq. 4.94),
  with `R = −E₁/(hc)` proved from the Bohr energy `E₁ = −m(e²/4πε₀)²/(2ħ²)`;
* Problem 4.19: Bohr energies, binding energy, Bohr radius and Rydberg constant of a
  hydrogenic atom (`e² → Z e²`), and the Lyman-series wavelengths for `Z = 2, 3`;
* Problem 4.20: the earth–sun analogue: potential energy, "Bohr radius" `a_g`, the
  gravitational Bohr formula, the quantum number `n` of the earth, and the energy and
  wavelength of the transition `n → n − 1`.

Conventions: physical constants are real parameters with the positivity hypotheses
needed; the numerical constants quoted in the book are checked against the values in
`Quantum.Constants` and the exact numerical results of the problems are proved as
interval bounds.

Note on Eq. (4.94): the formalisation uses `R = m_e/(4π c ħ³) (e²/4πε₀)²`, the form
that reproduces the printed value `1.097 × 10⁷ m⁻¹` (with `h³` in place of `ħ³` the
value would be too small by a factor `(2π)³`).
-/

noncomputable section

open Real

namespace Griffiths.Ch4

/-! ## §4.2.2 The spectrum of hydrogen -/

/-- Griffiths Eq. (4.91) and §4.2.2: the ground-state energy `−13.6 eV` of hydrogen. -/
def groundStateEnergy : ℝ := -13.6 * Quantum.Constants.eV

/-- The Bohr energy of the level `n` of hydrogen, `E_n = −13.6 eV / n²` (Griffiths Eq. 4.91
and Figure 4.10). -/
def hydrogenLevel (n : ℕ) : ℝ := groundStateEnergy / (n : ℝ) ^ 2

/-- Griffiths Eq. (4.91): the photon energy `E_γ = E_i − E_f = −13.6 eV (1/n_i² − 1/n_f²)`. -/
theorem photonEnergy_eq_4_91 (ni nf : ℕ) :
    hydrogenLevel ni - hydrogenLevel nf
      = -13.6 * Quantum.Constants.eV * (1 / (ni : ℝ) ^ 2 - 1 / (nf : ℝ) ^ 2) := by
  unfold hydrogenLevel groundStateEnergy
  ring

/-- The Planck constant `h = 2πħ`. -/
def planckConstant (ħ : ℝ) : ℝ := 2 * Real.pi * ħ

/-- Griffiths Eq. (4.92), the Planck formula `E_γ = hν`, solved for the frequency:
`ν = E_γ / h`. -/
theorem frequency_of_planck (ħ Eγ ν : ℝ) (hħ : ħ ≠ 0) (h : Eγ = planckConstant ħ * ν) :
    ν = Eγ / planckConstant ħ := by
  have hh : planckConstant ħ ≠ 0 := by
    unfold planckConstant
    exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hħ
  rw [h, mul_div_cancel_left₀ _ hh]

/-- The Bohr energy of the ground state of a hydrogen atom in terms of the fundamental
constants, `E₁ = −m_e (e²/4πε₀)² / (2ħ²)` (the value of Griffiths Eq. 4.70 for `n = 1`). -/
def bohrEnergy1 (me e ε0 ħ : ℝ) : ℝ := -(me * (e ^ 2 / (4 * Real.pi * ε0)) ^ 2) / (2 * ħ ^ 2)

/-- Griffiths Eq. (4.94): the Rydberg constant `R ≡ (m_e / 4π c ħ³) (e²/4πε₀)²`.
The printed value is `1.097 × 10⁷ m⁻¹` (checked in `rydberg_numerical_value`). -/
def rydbergConstant (me e ε0 ħ c : ℝ) : ℝ :=
  me / (4 * Real.pi * c * ħ ^ 3) * (e ^ 2 / (4 * Real.pi * ε0)) ^ 2

/-- The Rydberg constant equals `−E₁/(hc)`, i.e. the Rydberg formula (Eq. 4.93) and the
definition (Eq. 4.94) are consistent with the Bohr energy. -/
theorem rydbergConstant_eq_neg_E1_div (me e ε0 ħ c : ℝ) (hħ : ħ ≠ 0) (hc : c ≠ 0) :
    rydbergConstant me e ε0 ħ c = -bohrEnergy1 me e ε0 ħ / (planckConstant ħ * c) := by
  unfold rydbergConstant bohrEnergy1 planckConstant
  field_simp
  ring

/-- Griffiths Eq. (4.93), the Rydberg formula, derived from Eqs. (4.91), (4.92) and
`λ = c/ν`: `1/λ = R (1/n_f² − 1/n_i²)` with `R` the Rydberg constant (Eq. 4.94). -/
theorem rydberg_formula (me e ε0 ħ c lam ν Eγ : ℝ) (ni nf : ℕ)
    (hħ : ħ ≠ 0) (hc : c ≠ 0) (hlam : lam = c / ν) (hP : Eγ = planckConstant ħ * ν)
    (hE : Eγ = bohrEnergy1 me e ε0 ħ * (1 / (ni : ℝ) ^ 2 - 1 / (nf : ℝ) ^ 2)) :
    1 / lam = rydbergConstant me e ε0 ħ c * (1 / (nf : ℝ) ^ 2 - 1 / (ni : ℝ) ^ 2) := by
  have hh : planckConstant ħ ≠ 0 := by
    unfold planckConstant
    exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hħ
  rw [rydbergConstant_eq_neg_E1_div me e ε0 ħ c hħ hc, hlam, one_div_div]
  rw [frequency_of_planck ħ Eγ ν hħ hP, hE]
  field_simp
  ring

/-- The numerical value of the Rydberg constant, Griffiths Eq. (4.94): with the
constants `m_e = 9.109 × 10⁻³¹ kg`, `e = 1.602 × 10⁻¹⁹ C`, `ε₀ = 8.854 × 10⁻¹² C²/J m`,
`ħ = 1.054573 × 10⁻³⁴ J s`, `c = 2.998 × 10⁸ m/s`, we have `1.096 × 10⁷ < R < 1.098 × 10⁷`
m⁻¹, consistent with the printed `1.097 × 10⁷ m⁻¹` (the computed value is `1.09686 × 10⁷`). -/
theorem rydberg_numerical_value :
    1.096e7 < rydbergConstant Quantum.Constants.electronMass Quantum.Constants.elementaryCharge
        Quantum.Constants.epsilon0 Quantum.Constants.hbar Quantum.Constants.c ∧
    rydbergConstant Quantum.Constants.electronMass Quantum.Constants.elementaryCharge
        Quantum.Constants.epsilon0 Quantum.Constants.hbar Quantum.Constants.c < 1.098e7 := by
  have hform : ∀ me e ε0 ħ c : ℝ, rydbergConstant me e ε0 ħ c
      = me * (e ^ 2) ^ 2 / (64 * c * ħ ^ 3 * ε0 ^ 2) / Real.pi ^ 3 := by
    intro me e ε0 ħ c
    unfold rydbergConstant
    ring
  rw [hform]
  have hp1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hp2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hp3lo : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 := by gcongr
  have hp3hi : Real.pi ^ 3 < (3.1416 : ℝ) ^ 3 := by gcongr
  unfold Quantum.Constants.electronMass Quantum.Constants.elementaryCharge
    Quantum.Constants.epsilon0 Quantum.Constants.hbar Quantum.Constants.c
  constructor
  · rw [lt_div_iff₀ (pow_pos Real.pi_pos 3)]
    norm_num
    linarith
  · rw [div_lt_iff₀ (pow_pos Real.pi_pos 3)]
    norm_num
    linarith

/-! ## Problem 4.19: the hydrogenic atom (`Z` protons) -/

namespace Problem4_19

/-- Griffiths Problem 4.19 (hint: `e² → Z e²` in the potential Eq. 4.52): the Bohr energy of
level `n` of a hydrogenic atom with nuclear charge `Z e`,
`E_n(Z) = −m_e (Z e²/4πε₀)² / (2ħ² n²)`. -/
def energy (me e ε0 ħ Z : ℝ) (n : ℕ) : ℝ :=
  -(me * (Z * e ^ 2 / (4 * Real.pi * ε0)) ^ 2) / (2 * ħ ^ 2 * (n : ℝ) ^ 2)

/-- Problem 4.19, Bohr energies: `E_n(Z) = Z² E_n(1)`, the hydrogen value times `Z²`. -/
theorem energy_eq_sq_mul (me e ε0 ħ Z : ℝ) (n : ℕ) :
    energy me e ε0 ħ Z n = Z ^ 2 * energy me e ε0 ħ 1 n := by
  unfold energy
  ring

/-- Problem 4.19, binding energy: `E₁(Z) = −E_1(Z)·(−1)` is `Z²` times the hydrogen binding
energy `−E₁(1) = 13.6 eV`; i.e. the binding energy is `Z² · 13.6 eV`. -/
theorem binding_energy_eq (me e ε0 ħ Z : ℝ) :
    -energy me e ε0 ħ Z 1 = Z ^ 2 * (-energy me e ε0 ħ 1 1) := by
  rw [energy_eq_sq_mul]
  ring

/-- Problem 4.19, Bohr radius of a hydrogenic atom, `a(Z) = 4πε₀ħ²/(m_e Z e²)`. -/
def bohrRadius (me e ε0 ħ Z : ℝ) : ℝ := 4 * Real.pi * ε0 * ħ ^ 2 / (me * Z * e ^ 2)

/-- Problem 4.19: `a(Z) = a(1)/Z`, the hydrogen Bohr radius divided by `Z`. -/
theorem bohrRadius_eq_div (me e ε0 ħ Z : ℝ) (hZ : Z ≠ 0) :
    bohrRadius me e ε0 ħ Z = bohrRadius me e ε0 ħ 1 / Z := by
  unfold bohrRadius
  field_simp

/-- Numerical value of the hydrogen Bohr radius `a = 0.529 × 10⁻¹⁰ m`, from the constants of
`Quantum.Constants` (checked by bounds). -/
theorem bohrRadius_numerical_value :
    5.29e-11 < bohrRadius Quantum.Constants.electronMass Quantum.Constants.elementaryCharge
        Quantum.Constants.epsilon0 Quantum.Constants.hbar 1 ∧
    bohrRadius Quantum.Constants.electronMass Quantum.Constants.elementaryCharge
        Quantum.Constants.epsilon0 Quantum.Constants.hbar 1 < 5.30e-11 := by
  unfold bohrRadius Quantum.Constants.electronMass Quantum.Constants.elementaryCharge
    Quantum.Constants.epsilon0 Quantum.Constants.hbar
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> norm_num [] <;> nlinarith [Real.pi_pos]

/-- Problem 4.19, Rydberg constant of a hydrogenic atom:
`R(Z) = m_e/(4πcħ³) (Z e²/4πε₀)²`. -/
def rydbergZ (me e ε0 ħ c Z : ℝ) : ℝ :=
  me / (4 * Real.pi * c * ħ ^ 3) * (Z * e ^ 2 / (4 * Real.pi * ε0)) ^ 2

/-- Problem 4.19: `R(Z) = Z² R(1)`. -/
theorem rydbergZ_eq_sq_mul (me e ε0 ħ c Z : ℝ) :
    rydbergZ me e ε0 ħ c Z = Z ^ 2 * rydbergConstant me e ε0 ħ c := by
  unfold rydbergZ rydbergConstant
  ring

/-- Problem 4.19 (Lyman series): the wavelength of the photon for the transition `n → 1`
in a hydrogenic atom with Rydberg constant `RZ`, from the Rydberg formula (Eq. 4.93)
with `n_f = 1`: `λ = 1 / (RZ (1 − 1/n²))`. -/
def lymanWavelength (RZ : ℝ) (n : ℕ) : ℝ := 1 / (RZ * (1 - 1 / (n : ℝ) ^ 2))

/-- Problem 4.19: for `Z = 2` and `Z = 3` (with `R(Z) = Z² · 1.097 × 10⁷ m⁻¹`), every Lyman
line `n ≥ 2` has wavelength between `10 nm` and `31 nm`, i.e. in the far ultraviolet. -/
theorem lyman_Z_2_3 (Z : ℝ) (hZ : Z = 2 ∨ Z = 3) (n : ℕ) (hn : 2 ≤ n) :
    1e-8 < lymanWavelength (Z ^ 2 * 1.097e7) n ∧
    lymanWavelength (Z ^ 2 * 1.097e7) n < 3.1e-8 := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 : 0 < 1 / (n : ℝ) ^ 2 := by positivity
  have hx4 : 1 / (n : ℝ) ^ 2 ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hK : 4 * 1.097e7 ≤ Z ^ 2 * 1.097e7 := by
    rcases hZ with rfl | rfl <;> norm_num
  have hK2 : Z ^ 2 * 1.097e7 ≤ 9 * 1.097e7 := by
    rcases hZ with rfl | rfl <;> norm_num
  set K := Z ^ 2 * 1.097e7 with hKdef
  have hpos : 0 < K * (1 - 1 / (n : ℝ) ^ 2) := by nlinarith
  unfold lymanWavelength
  constructor
  · -- lower bound: 1/K < λ, and 1/K > 1e-8 since K < 1e8
    have h1 : 1 / K < 1 / (K * (1 - 1 / (n : ℝ) ^ 2)) := by
      apply one_div_lt_one_div_of_lt hpos
      nlinarith
    have h2 : (1e-8 : ℝ) < 1 / K := by
      rw [lt_div_iff₀ (by nlinarith)]
      nlinarith
    linarith
  · -- upper bound: λ ≤ 4/(3K) < 3.1e-8 since K ≥ 4.388e7
    have h1 : 1 / (K * (1 - 1 / (n : ℝ) ^ 2)) ≤ 1 / (K * (3 / 4)) := by
      apply one_div_le_one_div_of_le (by nlinarith)
      nlinarith
    have h2 : 1 / (K * (3 / 4)) < (3.1e-8 : ℝ) := by
      rw [div_lt_iff₀ (by nlinarith)]
      nlinarith
    linarith

end Problem4_19

/-! ## Problem 4.20: the earth–sun system as a gravitational analogue of hydrogen -/

namespace Problem4_20

/-- Problem 4.20(a): the gravitational potential energy of the earth (mass `m_E`) in the field
of the sun (mass `M`), `V(r) = −G M m_E / r`. It replaces the Coulomb potential
`−(e²/4πε₀)/r` (Eq. 4.52) with `e²/4πε₀ ↦ G M m_E`. -/
def gravPotential (G M mE r : ℝ) : ℝ := -(G * M * mE) / r

/-- Problem 4.20(a): the attractive force `−dV/dr = −G M m_E / r²` (the magnitude is
`G M m_E / r²`, which is the force of Newton's law of gravitation). -/
theorem gravPotential_hasDerivAt (G M mE r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (gravPotential G M mE) (G * M * mE / r ^ 2) r := by
  have h := (hasDerivAt_inv hr).const_mul (-(G * M * mE))
  have hfun : gravPotential G M mE = fun y => -(G * M * mE) * y⁻¹ := by
    funext y
    unfold gravPotential
    ring
  rw [hfun]
  convert h using 1
  field_simp

/-- Problem 4.20(b): the "Bohr radius" of the earth–sun system, obtained from
`a = 4πε₀ħ²/(m e²)` by `e²/4πε₀ ↦ G M m_E` and `m ↦ m_E`:
`a_g = ħ²/(G M m_E²)`. -/
def gravBohrRadius (ħ G M mE : ℝ) : ℝ := ħ ^ 2 / (G * M * mE ^ 2)

/-- Problem 4.20(b): numerical value `a_g ≈ 2.35 × 10⁻¹³⁸ m` with `ħ = 1.054573 × 10⁻³⁴`,
`G = 6.674 × 10⁻¹¹ N m²/kg²`, `M = 1.989 × 10³⁰ kg`, `m_E = 5.972 × 10²⁴ kg`. -/
theorem gravBohrRadius_numerical_value :
    2.348e-138 < gravBohrRadius Quantum.Constants.hbar 6.674e-11 1.989e30 5.972e24 ∧
    gravBohrRadius Quantum.Constants.hbar 6.674e-11 1.989e30 5.972e24 < 2.350e-138 := by
  unfold gravBohrRadius Quantum.Constants.hbar
  constructor <;> norm_num

/-- Problem 4.20(c): the gravitational Bohr formula, from `E_n = −m (e²/4πε₀)²/(2ħ²n²)`
with the substitutions above:
`E_n = −m_E (G M m_E)² / (2 ħ² n²)`. -/
def gravEnergy (ħ G M mE : ℝ) (n : ℕ) : ℝ :=
  -(mE * (G * M * mE) ^ 2) / (2 * ħ ^ 2 * (n : ℝ) ^ 2)

/-- Problem 4.20(c): the energy of a planet in a circular orbit of radius `r`,
`E = −G M m_E/(2r)`, derived from `m_E v²/r = G M m_E/r²` and `E = ½ m_E v² − G M m_E/r`. -/
theorem circular_orbit_energy (G M mE r v : ℝ) (hr : r ≠ 0) (hv : mE * v ^ 2 / r = G * M * mE / r ^ 2) :
    (1 / 2) * mE * v ^ 2 - G * M * mE / r = -(G * M * mE) / (2 * r) := by
  have hv2 : mE * v ^ 2 = G * M * mE / r := by
    field_simp at hv
    field_simp
    linarith [hv]
  have : (1 / 2) * mE * v ^ 2 = (1 / 2) * (G * M * mE / r) := by rw [← hv2]; ring
  rw [this]
  field_simp
  ring

/-- Problem 4.20(c): equating `E_n` to the circular-orbit energy `−G M m_E/(2 r_o)` gives
`n² = r_o/a_g`, i.e. `n = √(r_o/a_g)`. -/
theorem quantum_number_of_orbit (ħ G M mE r : ℝ) (n : ℝ) (hħ : ħ ≠ 0) (hGMm : G * M * mE ≠ 0)
    (hn : 0 < n) (hr : 0 < r)
    (h : -(mE * (G * M * mE) ^ 2) / (2 * ħ ^ 2 * n ^ 2) = -(G * M * mE) / (2 * r)) :
    n = Real.sqrt (r / gravBohrRadius ħ G M mE) := by
  have hn0 : n ^ 2 ≠ 0 := by positivity
  have h1 : mE * (G * M * mE) ^ 2 * (2 * r) = G * M * mE * (2 * ħ ^ 2 * n ^ 2) := by
    field_simp at h
    linear_combination (-2 : ℝ) * h
  have h2 : G * M * mE * (ħ ^ 2 * n ^ 2) = G * M * mE * (G * M * mE ^ 2 * r) := by
    linear_combination (-1 / 2 : ℝ) * h1
  have h3 : ħ ^ 2 * n ^ 2 = G * M * mE ^ 2 * r := mul_left_cancel₀ hGMm h2
  have hn2 : n ^ 2 = r / gravBohrRadius ħ G M mE := by
    unfold gravBohrRadius
    have hħ2 : ħ ^ 2 ≠ 0 := pow_ne_zero 2 hħ
    rw [div_div_eq_mul_div, eq_div_iff hħ2]
    linear_combination h3
  rw [← hn2, Real.sqrt_sq hn.le]

/-- Problem 4.20(c): the estimate of the quantum number of the earth, with the orbital radius
`r_o = 1.496 × 10¹¹ m` (one astronomical unit): `n = √(r_o/a_g)` lies between
`2.52 × 10⁷⁴` and `2.53 × 10⁷⁴`. -/
theorem earth_quantum_number :
    2.52e74 < Real.sqrt (1.496e11 / gravBohrRadius Quantum.Constants.hbar 6.674e-11 1.989e30 5.972e24) ∧
    Real.sqrt (1.496e11 / gravBohrRadius Quantum.Constants.hbar 6.674e-11 1.989e30 5.972e24)
      < 2.53e74 := by
  obtain ⟨ha1, ha2⟩ := gravBohrRadius_numerical_value
  have hapos : 0 < gravBohrRadius Quantum.Constants.hbar 6.674e-11 1.989e30 5.972e24 := by
    linarith
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hapos]
    norm_num
    linarith
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hapos]
    norm_num
    linarith

/-- Problem 4.20(d): the energy released in the transition `n → n − 1`,
`E_n − E_{n−1}` with `E_n = −m_E (G M m_E)²/(2ħ²n²)` (Problem 4.20(c)). -/
def releasedEnergy (ħ G M mE n : ℝ) : ℝ :=
  (-(mE * (G * M * mE) ^ 2) / (2 * ħ ^ 2 * n ^ 2))
    - (-(mE * (G * M * mE) ^ 2) / (2 * ħ ^ 2 * (n - 1) ^ 2))

/-- Problem 4.20(d), exact form: with `K = m_E (G M m_E)²/(2ħ²)`,
`E_n − E_{n−1} = K (2n − 1)/(n² (n − 1)²)`. -/
theorem releasedEnergy_eq (ħ G M mE n : ℝ) (hħ : ħ ≠ 0) (hn : n ≠ 0) (hn1 : n - 1 ≠ 0) :
    releasedEnergy ħ G M mE n
      = (mE * (G * M * mE) ^ 2 / (2 * ħ ^ 2)) * (2 * n - 1) / (n ^ 2 * (n - 1) ^ 2) := by
  unfold releasedEnergy
  field_simp
  ring

/-- Problem 4.20(d), large-`n` form: for `K > 0` and `n ≥ 2`,
`2K/n³ ≤ K(2n−1)/(n²(n−1)²) ≤ (2K/n³)(1 + 6/n)`. In particular the released energy is
`≈ 2K/n³ = G² M² m_E³/(ħ² n³)` for large `n`, with relative error at most `6/n`. -/
theorem releasedEnergy_bounds (K n : ℝ) (hK : 0 < K) (hn : 2 ≤ n) :
    2 * K / n ^ 3 ≤ K * (2 * n - 1) / (n ^ 2 * (n - 1) ^ 2) ∧
    K * (2 * n - 1) / (n ^ 2 * (n - 1) ^ 2) ≤ 2 * K / n ^ 3 * ((n + 6) / n) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hn3 : 0 < n ^ 3 := pow_pos hn0 3
  have key : K * (2 * n - 1) / (n ^ 2 * (n - 1) ^ 2)
      = 2 * K / n ^ 3 * (n * (2 * n - 1) / (2 * (n - 1) ^ 2)) := by
    field_simp
  have hpos : 0 ≤ 2 * K / n ^ 3 := by positivity
  rw [key]
  constructor
  · apply le_mul_of_one_le_right hpos
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · apply mul_le_mul_of_nonneg_left _ hpos
    rw [div_le_div_iff₀ (by positivity) hn0]
    nlinarith

/-- Problem 4.20(d): the wavelength of the emitted photon (graviton), `λ = hc/ΔE` with
`h = 2πħ` and `ΔE = E_n − E_{n−1}`. -/
def photonWavelength (ħ G M mE c n : ℝ) : ℝ :=
  Real.pi * 2 * ħ * c / releasedEnergy ħ G M mE n

/-- Problem 4.20(d) for large `n`: with `K = m_E (G M m_E)²/(2ħ²)`, the wavelength satisfies
`hc n³/(2K) · n/(n+6) ≤ λ ≤ hc n³/(2K)`, where `hc n³/(2K) = 2πħc ħ² n³/(G² M² m_E³)`
is the approximate value for large `n`. -/
theorem photonWavelength_bounds (ħ G M mE c n : ℝ) (hħ : 0 < ħ) (hc : 0 < c)
    (hG : 0 < G) (hM : 0 < M) (hm : 0 < mE) (hn : 2 ≤ n) :
    Real.pi * 2 * ħ * c * n ^ 3 / (2 * (mE * (G * M * mE) ^ 2 / (2 * ħ ^ 2))) * (n / (n + 6))
        ≤ photonWavelength ħ G M mE c n ∧
    photonWavelength ħ G M mE c n
        ≤ Real.pi * 2 * ħ * c * n ^ 3 / (2 * (mE * (G * M * mE) ^ 2 / (2 * ħ ^ 2))) := by
  set K := mE * (G * M * mE) ^ 2 / (2 * ħ ^ 2) with hKdef
  have hn0 : 0 < n := by linarith
  have hn1 : n - 1 ≠ 0 := by intro h; linarith
  have hKpos : 0 < K := by
    rw [hKdef]
    have h1 : 0 < G * M * mE := mul_pos (mul_pos hG hM) hm
    have h2 : 0 < ħ ^ 2 := pow_pos hħ 2
    positivity
  have hE : releasedEnergy ħ G M mE n = K * (2 * n - 1) / (n ^ 2 * (n - 1) ^ 2) :=
    releasedEnergy_eq ħ G M mE n hħ.ne' hn0.ne' hn1
  obtain ⟨hlo, hhi⟩ := releasedEnergy_bounds K n hKpos hn
  have hc0 : 0 ≤ Real.pi * 2 * ħ * c :=
    mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le two_pos.le) hħ.le) hc.le
  have hpos2 : 0 < 2 * K / n ^ 3 := div_pos (by linarith) (pow_pos hn0 3)
  have hΔpos : 0 < releasedEnergy ħ G M mE n := by
    rw [hE]; exact lt_of_lt_of_le hpos2 hlo
  unfold photonWavelength
  rw [← hE] at hlo hhi
  constructor
  · calc Real.pi * 2 * ħ * c * n ^ 3 / (2 * K) * (n / (n + 6))
        = Real.pi * 2 * ħ * c / (2 * K / n ^ 3 * ((n + 6) / n)) := by
          field_simp
      _ ≤ Real.pi * 2 * ħ * c / releasedEnergy ħ G M mE n :=
          div_le_div_of_nonneg_left hc0 hΔpos hhi
  · calc Real.pi * 2 * ħ * c / releasedEnergy ħ G M mE n
        ≤ Real.pi * 2 * ħ * c / (2 * K / n ^ 3) :=
          div_le_div_of_nonneg_left hc0 hpos2 hlo
      _ = Real.pi * 2 * ħ * c * n ^ 3 / (2 * K) := by
          field_simp

/-- The constant `K = m_E (G M m_E)²/(2ħ²)` for the earth–sun system with the numerical values
`G = 6.674 × 10⁻¹¹`, `M = 1.989 × 10³⁰ kg`, `m_E = 5.972 × 10²⁴ kg`. -/
def earthK : ℝ := 5.972e24 * (6.674e-11 * 1.989e30 * 5.972e24) ^ 2 / (2 * Quantum.Constants.hbar ^ 2)

/-- Numerical bounds on `earthK`: `2K ≈ 3.3748 × 10¹⁸²`. -/
theorem earthK_bounds : 1.687e182 < earthK ∧ earthK < 1.688e182 := by
  unfold earthK Quantum.Constants.hbar
  constructor <;> norm_num

/-- Problem 4.20(d), numerical values: for `n` between `2.52 × 10⁷⁴` and `2.53 × 10⁷⁴` (the
earth's quantum number, Problem 4.20(c)), the energy released in `n → n−1` is between
`1.9 × 10⁻⁴¹ J` and `2.2 × 10⁻⁴¹ J`, and the photon (graviton) wavelength is between
`9.3 × 10¹⁵ m` and `9.6 × 10¹⁵ m`, i.e. about one light year (`c · 1 yr ≈ 9.46 × 10¹⁵ m`). -/
theorem earth_transition_numeric (n : ℝ) (hn1 : 2.52e74 < n) (hn2 : n < 2.53e74) :
    1.9e-41 < releasedEnergy Quantum.Constants.hbar 6.674e-11 1.989e30 5.972e24 n ∧
    releasedEnergy Quantum.Constants.hbar 6.674e-11 1.989e30 5.972e24 n < 2.2e-41 ∧
    9.3e15 < photonWavelength Quantum.Constants.hbar 6.674e-11 1.989e30 5.972e24
      Quantum.Constants.c n ∧
    photonWavelength Quantum.Constants.hbar 6.674e-11 1.989e30 5.972e24 Quantum.Constants.c n
      < 9.6e15 := by
  have hn1' : (2.52e74 : ℝ) < n := hn1
  have hn0 : (2 : ℝ) ≤ n := by
    have : (2 : ℝ) ≤ 2.52e74 := by norm_num
    linarith
  have hnpos : 0 < n := by linarith
  have hn3lo : (2.52e74 : ℝ) ^ 3 < n ^ 3 := by gcongr
  have hn3hi : n ^ 3 < (2.53e74 : ℝ) ^ 3 := by gcongr
  have hn3lo' : (1.6003e223 : ℝ) < n ^ 3 := by norm_num at hn3lo ⊢; linarith
  have hn3hi' : n ^ 3 < (1.6195e223 : ℝ) := by norm_num at hn3hi ⊢; linarith
  have hn3pos : 0 < n ^ 3 := pow_pos hnpos 3
  have hKb := earthK_bounds
  have hKpos : 0 < earthK := by linarith [hKb.1]
  have hħ : Quantum.Constants.hbar ≠ 0 := by unfold Quantum.Constants.hbar; norm_num
  have hħpos : 0 < Quantum.Constants.hbar := by unfold Quantum.Constants.hbar; norm_num
  have hdelta : releasedEnergy Quantum.Constants.hbar 6.674e-11 1.989e30 5.972e24 n
      = earthK * (2 * n - 1) / (n ^ 2 * (n - 1) ^ 2) :=
    releasedEnergy_eq _ _ _ _ _ hħ (by linarith) (by intro h; linarith)
  obtain ⟨hlo, hhi⟩ := releasedEnergy_bounds earthK n hKpos hn0
  rw [← hdelta] at hlo hhi
  -- energy bounds
  have hA_lo : 1.9e-41 < 2 * earthK / n ^ 3 := by
    rw [lt_div_iff₀ hn3pos]; nlinarith
  have hA_hi : 2 * earthK / n ^ 3 < 2.12e-41 := by
    rw [div_lt_iff₀ hn3pos]; nlinarith
  have hq : (n + 6) / n ≤ 1.01 := by
    rw [div_le_iff₀ hnpos]; nlinarith
  have hA0 : 0 ≤ 2 * earthK / n ^ 3 := by positivity
  have hE_lo : 1.9e-41 < releasedEnergy Quantum.Constants.hbar 6.674e-11 1.989e30 5.972e24 n :=
    lt_of_lt_of_le hA_lo hlo
  have hE_hi : releasedEnergy Quantum.Constants.hbar 6.674e-11 1.989e30 5.972e24 n < 2.2e-41 := by
    rw [hdelta]
    nlinarith [mul_le_mul_of_nonneg_left hq hA0]
  -- wavelength bounds
  obtain ⟨wlo, whi⟩ := photonWavelength_bounds Quantum.Constants.hbar 6.674e-11 1.989e30 5.972e24
    Quantum.Constants.c n hħpos (by unfold Quantum.Constants.c; norm_num)
    (by norm_num) (by norm_num) (by norm_num) hn0
  have hcn_lo : (1.9863e-25 : ℝ) < Real.pi * 2 * Quantum.Constants.hbar * Quantum.Constants.c := by
    have := Real.pi_gt_d4
    unfold Quantum.Constants.hbar Quantum.Constants.c
    norm_num
    nlinarith
  have hcn_hi : Real.pi * 2 * Quantum.Constants.hbar * Quantum.Constants.c < (1.9866e-25 : ℝ) := by
    have := Real.pi_lt_d4
    unfold Quantum.Constants.hbar Quantum.Constants.c
    norm_num
    nlinarith
  have hX := mul_lt_mul'' hcn_hi hn3hi' (by linarith) (by linarith)
  have hX_lo := mul_lt_mul'' hcn_lo hn3lo' (by norm_num) (by linarith)
  have hL_hi : Real.pi * 2 * Quantum.Constants.hbar * Quantum.Constants.c * n ^ 3
      / (2 * earthK) < 9.6e15 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hL_lo : 9.4e15 < Real.pi * 2 * Quantum.Constants.hbar * Quantum.Constants.c * n ^ 3
      / (2 * earthK) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hq2 : 0.99 < n / (n + 6) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have wlo' : Real.pi * 2 * Quantum.Constants.hbar * Quantum.Constants.c * n ^ 3
      / (2 * earthK) * (n / (n + 6))
      ≤ photonWavelength Quantum.Constants.hbar 6.674e-11 1.989e30 5.972e24
          Quantum.Constants.c n := wlo
  have hprod : 9.4e15 * 0.99 < Real.pi * 2 * Quantum.Constants.hbar * Quantum.Constants.c * n ^ 3
      / (2 * earthK) * (n / (n + 6)) :=
    mul_lt_mul'' hL_lo hq2 (by norm_num) (by norm_num)
  refine ⟨hE_lo, hE_hi, ?_, lt_of_le_of_lt whi hL_hi⟩
  linarith

end Problem4_20

end Griffiths.Ch4

end
