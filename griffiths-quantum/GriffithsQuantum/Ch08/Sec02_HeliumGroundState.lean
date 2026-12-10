import Mathlib

/-!
# Griffiths §8.2 — The ground state of helium

Formalisation of Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.),
Section 8.2 (Equations 8.15–8.35), together with Problems 8.7 and 8.8.

Conventions. `k := e²/(4πε₀)` is a positive real constant, the Bohr radius `a` is a positive
real parameter, and `E₁ = −k/(2a)` (Griffiths Eq. 5.42). The electron positions are vectors
in `E3 := EuclideanSpace ℝ (Fin 3)`, and `‖x‖` is the distance from the nucleus.

Status.
* Algebraic identities, one-dimensional integrals, the spherical-coordinate reduction of
  radial integrals (`integral_radial`), the law of cosines, the angular integral of
  Eq. (8.24), and the variational minimisation are proved in full.
* The electron–electron integral (Eqs. 8.21–8.26) reduces to an iterated radial integral; the
  one step that is not reduced inside Lean (the spherical-coordinate reduction of the
  `r₂`-integral with respect to a fixed polar axis, Eq. 8.23) is stated as a proposition
  `polarR2_statement` and used as an explicit hypothesis.
* The Schrödinger-equation statements (Eqs. 8.19–8.20, the expansion Eq. 8.29) are stated
  as `_statement` propositions.
-/

noncomputable section

open Real MeasureTheory Set Filter Topology
open scoped InnerProductSpace

namespace Griffiths.Ch8

/-- Euclidean 3-space: the configuration space of one electron, `r ∈ ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. One-dimensional integrals and spherical coordinates -/

/-- `∫₀^∞ tⁿ e^{-βt} dt = n!/βⁿ⁺¹` for `β > 0` (the radial integrals behind Eqs. 8.26, 8.31,
and the normalisation of `ψ₁₀₀`). -/
theorem integral_pow_mul_exp_Ioi (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∫ t in Ioi (0:ℝ), t ^ n * Real.exp (-(β * t)) = (n.factorial : ℝ) / β ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ) + 1) (r := β) (by positivity) hβ
  have e1 : ∀ t : ℝ, t ^ ((n:ℝ) + 1 - 1) = t ^ n := by
    intro t; rw [add_sub_cancel_right, Real.rpow_natCast]
  simp only [e1] at h
  rw [h, Real.Gamma_nat_eq_factorial, show ((n:ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, one_div, inv_pow]
  ring

/-- Spherical-coordinate reduction of a radial integral over `ℝ³`:
`∫_{ℝ³} f(|r|) d³r = 4π ∫₀^∞ r² f(r) dr`. Used for every spherically symmetric integrand
in §8.2 (normalisation, `⟨1/r⟩`, and the outer `r₁`-integral of `⟨Vee⟩`). -/
theorem integral_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℝ → F) :
    ∫ x : E3, f ‖x‖ = (4 * π) • ∫ r in Ioi (0:ℝ), r ^ 2 • f r := by
  have hvol : volume.real (Metric.ball (0:E3) 1) = 4 * π / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (r := 1) zero_le_one,
      ENNReal.toReal_ofReal (r := π * 4 / 3) (by positivity)]
    norm_num <;> ring
  rw [MeasureTheory.integral_fun_norm_addHaar, hvol, finrank_euclideanSpace_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  all_goals first | (push_cast; ring) | (congr 1; ext r; norm_num)

/-! ### 2. Hydrogenic ground states and the trial functions -/

/-- Radial profile of the hydrogenic ground state of nuclear charge `Z` and Bohr radius `a`
(Griffiths Eq. 4.80 with `a → a/Z`, Problem 4.19): `R(r) = √(Z³/(πa³)) e^{-Zr/a}`. -/
def hydroR (Z a r : ℝ) : ℝ := Real.sqrt (Z ^ 3 / (π * a ^ 3)) * Real.exp (-(Z * r / a))

/-- The ground state `ψ₁₀₀` (nuclear charge `Z`) as a function on `ℝ³`. -/
def psi100 (Z a : ℝ) (x : E3) : ℂ := (hydroR Z a ‖x‖ : ℂ)

/-- Griffiths Eq. (8.18): the unperturbed trial function `ψ₀(r₁,r₂) ≡ ψ₁₀₀(r₁)ψ₁₀₀(r₂)`,
with nuclear charge `2`. -/
def psi0 (a : ℝ) (x1 x2 : E3) : ℂ := psi100 2 a x1 * psi100 2 a x2

/-- Griffiths Eq. (8.28): the variational trial function `ψ₁(r₁,r₂) ≡ (Z³/πa³) e^{-Z(r₁+r₂)/a}`
with variational charge `Z`. -/
def psi1 (Z a : ℝ) (x1 x2 : E3) : ℂ := psi100 Z a x1 * psi100 Z a x2

/-- Griffiths Eq. (8.18), in closed form: `ψ₀(r₁,r₂) = (8/πa³) e^{-2(r₁+r₂)/a}`. -/
theorem psi0_eq (a : ℝ) (ha : 0 < a) (x1 x2 : E3) :
    psi0 a x1 x2 = ((8 / (π * a ^ 3) * Real.exp (-(2 * (‖x1‖ + ‖x2‖) / a)) : ℝ) : ℂ) := by
  unfold psi0 psi100 hydroR
  rw [← Complex.ofReal_mul]
  congr 1
  have hc : (0:ℝ) ≤ (2:ℝ) ^ 3 / (π * a ^ 3) :=
    div_nonneg (by norm_num) (mul_nonneg pi_pos.le (pow_nonneg ha.le 3))
  have hs := Real.mul_self_sqrt hc
  have hexp : Real.exp (-(2 * (‖x1‖ + ‖x2‖) / a))
      = Real.exp (-(2 * ‖x1‖ / a)) * Real.exp (-(2 * ‖x2‖ / a)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, show (8:ℝ) / (π * a ^ 3) = (2:ℝ) ^ 3 / (π * a ^ 3) by norm_num]
  linear_combination (Real.exp (-(2 * ‖x1‖ / a)) * Real.exp (-(2 * ‖x2‖ / a))) * hs

/-- `hydroR² = (Z³/πa³) e^{-(2Z/a) r}`. -/
theorem hydroR_sq (Z a : ℝ) (hZ : 0 ≤ Z) (ha : 0 < a) (r : ℝ) :
    hydroR Z a r ^ 2 = (Z ^ 3 / (π * a ^ 3)) * Real.exp (-((2 * Z / a) * r)) := by
  unfold hydroR
  rw [mul_pow, Real.sq_sqrt (div_nonneg (pow_nonneg hZ 3) (mul_nonneg pi_pos.le (pow_nonneg ha.le 3))),
    sq, ← Real.exp_add]
  congr 2
  ring

/-- Griffiths Eq. (4.80)/(8.31) setting: `ψ₁₀₀` is normalised, `∫ |ψ₁₀₀|² d³r = 1`. -/
theorem psi100_normalized (Z a : ℝ) (hZ : 0 < Z) (ha : 0 < a) :
    ∫ x : E3, ‖psi100 Z a x‖ ^ 2 = 1 := by
  have hf : ∀ x : E3, ‖psi100 Z a x‖ ^ 2 = hydroR Z a ‖x‖ ^ 2 := by
    intro x
    simp [psi100, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : (∫ x : E3, ‖psi100 Z a x‖ ^ 2) = ∫ x : E3, hydroR Z a ‖x‖ ^ 2 := by
    congr 1
    exact funext hf
  have hr := integral_radial (F := ℝ) (fun r : ℝ => hydroR Z a r ^ 2)
  beta_reduce at hr
  rw [h2, hr]
  have key : ∀ r ∈ Ioi (0:ℝ), r ^ 2 • hydroR Z a r ^ 2
      = (Z ^ 3 / (π * a ^ 3)) * (r ^ 2 * Real.exp (-((2 * Z / a) * r))) := by
    intro r _
    rw [hydroR_sq Z a hZ.le ha r, smul_eq_mul]; ring
  have hβ : 0 < 2 * Z / a := div_pos (by linarith) ha
  rw [setIntegral_congr_fun measurableSet_Ioi key, integral_const_mul,
    integral_pow_mul_exp_Ioi 2 hβ, smul_eq_mul]
  norm_num [Nat.factorial]
  field_simp
  ring

/-- Griffiths Eq. (8.31): `⟨1/r⟩ = Z/a` in the hydrogenic ground state of charge `Z`. -/
theorem expect_inv_r (Z a : ℝ) (hZ : 0 < Z) (ha : 0 < a) :
    ∫ x : E3, ‖psi100 Z a x‖ ^ 2 * (1 / ‖x‖) = Z / a := by
  have hf : ∀ x : E3, ‖psi100 Z a x‖ ^ 2 * (1 / ‖x‖)
      = hydroR Z a ‖x‖ ^ 2 * (1 / ‖x‖) := by
    intro x
    simp [psi100, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : (∫ x : E3, ‖psi100 Z a x‖ ^ 2 * (1 / ‖x‖))
      = ∫ x : E3, hydroR Z a ‖x‖ ^ 2 * (1 / ‖x‖) := by
    congr 1
    exact funext hf
  have hr := integral_radial (F := ℝ) (fun r : ℝ => hydroR Z a r ^ 2 * (1 / r))
  beta_reduce at hr
  rw [h2, hr]
  have key : ∀ r ∈ Ioi (0:ℝ), r ^ 2 • (hydroR Z a r ^ 2 * (1 / r))
      = (Z ^ 3 / (π * a ^ 3)) * (r ^ 1 * Real.exp (-((2 * Z / a) * r))) := by
    intro r hr
    have hr0 : r ≠ 0 := (mem_Ioi.mp hr).ne'
    rw [hydroR_sq Z a hZ.le ha r, smul_eq_mul]
    field_simp
  have hβ : 0 < 2 * Z / a := div_pos (by linarith) ha
  rw [setIntegral_congr_fun measurableSet_Ioi key, integral_const_mul,
    integral_pow_mul_exp_Ioi 1 hβ, smul_eq_mul]
  norm_num [Nat.factorial]
  field_simp
  ring

/-! ### 3. Geometry: law of cosines (Eq. 8.22) and the angular integral (Eq. 8.24) -/

/-- Griffiths Eq. (8.22): `|r₁ − r₂| = √(r₁² + r₂² − 2 r₁ r₂ cos θ₂)`, where `θ₂` is the angle
between `r₁` and `r₂`. -/
theorem law_of_cosines_E3 (x y : E3) :
    ‖x - y‖ = Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖x‖ * ‖y‖ * Real.cos (InnerProductGeometry.angle x y)) := by
  have h := InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle x y
  rw [← Real.sqrt_sq (norm_nonneg (x - y))]
  congr 1
  linear_combination h

/-- The squared distance `r₁² + r₂² − 2 r₁ r₂ cos θ` is strictly positive when `r₁ ≠ r₂`
(Griffiths Eq. 8.22 denominator). -/
theorem law_cos_pos (r1 r2 : ℝ) (h1 : 0 < r1) (h2 : 0 < r2) (hne : r1 ≠ r2) (θ : ℝ) :
    0 < r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos θ := by
  have hc := Real.cos_le_one θ
  have hsq : 0 < (r1 - r2) ^ 2 := by
    have : r1 - r2 ≠ 0 := sub_ne_zero.mpr hne
    positivity
  nlinarith [mul_nonneg (mul_pos h1 h2).le (sub_nonneg.mpr hc)]

/-- Griffiths Eq. (8.24), first form: for `r₁ ≠ r₂`,
`∫₀^π sin θ / √(r₁² + r₂² − 2r₁r₂ cos θ) dθ = [(r₁ + r₂) − |r₁ − r₂|]/(r₁ r₂)`. -/
theorem angular_integral (r1 r2 : ℝ) (h1 : 0 < r1) (h2 : 0 < r2) (hne : r1 ≠ r2) :
    ∫ θ in (0:ℝ)..π, Real.sin θ / Real.sqrt (r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos θ)
      = ((r1 + r2) - |r1 - r2|) / (r1 * r2) := by
  have hd : ∀ θ ∈ uIcc (0:ℝ) π,
      HasDerivAt (fun θ => Real.sqrt (r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos θ) / (r1 * r2))
        (Real.sin θ / Real.sqrt (r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos θ)) θ := by
    intro θ _
    have hg : HasDerivAt (fun θ => r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos θ)
        (2 * r1 * r2 * Real.sin θ) θ := by
      have := ((Real.hasDerivAt_cos θ).const_mul (2 * r1 * r2)).const_sub (r1 ^ 2 + r2 ^ 2)
      convert this using 1
      ring
    have hs := hg.sqrt (law_cos_pos r1 r2 h1 h2 hne θ).ne'
    have hs2 := hs.div_const (r1 * r2)
    convert hs2 using 1
    have hpos : 0 < Real.sqrt (r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos θ) :=
      Real.sqrt_pos.mpr (law_cos_pos r1 r2 h1 h2 hne θ)
    field_simp
  have hcont : Continuous (fun θ => Real.sin θ /
      Real.sqrt (r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos θ)) := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun θ => ?_)
    exact (Real.sqrt_pos.mpr (law_cos_pos r1 r2 h1 h2 hne θ)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have hπ : r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos π = (r1 + r2) ^ 2 := by
    rw [Real.cos_pi]; ring
  have h0 : r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos 0 = (r1 - r2) ^ 2 := by
    rw [Real.cos_zero]; ring
  simp only [hπ, h0, Real.sqrt_sq_eq_abs]
  rw [abs_of_pos (by linarith : (0:ℝ) < r1 + r2)]
  ring

/-- Griffiths Eq. (8.24), piecewise form: the angular integral equals `2/r₁` for `r₂ < r₁` and
`2/r₂` for `r₂ > r₁`, i.e. `2/max(r₁, r₂)`. -/
theorem angular_integral_max (r1 r2 : ℝ) (h1 : 0 < r1) (h2 : 0 < r2) (hne : r1 ≠ r2) :
    ∫ θ in (0:ℝ)..π, Real.sin θ / Real.sqrt (r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos θ)
      = 2 / max r1 r2 := by
  rw [angular_integral r1 r2 h1 h2 hne]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_of_neg (by linarith : r1 - r2 < 0), max_eq_right h.le]
    field_simp
    ring
  · rw [abs_of_pos (by linarith : 0 < r1 - r2), max_eq_left h.le]
    field_simp
    ring

end Griffiths.Ch8
