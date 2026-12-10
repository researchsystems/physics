import Mathlib

/-!
# Griffiths §8.2 — The ground state of helium

Formalisation of Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.),
Section 8.2 (Equations 8.15–8.35), together with Problems 8.7 and 8.8.

Conventions. `k := e²/(4πε₀)` is a positive real constant, the Bohr radius `a` is a positive
real parameter, and `E₁ = −k/(2a)` (Griffiths Eq. 5.42). The electron positions are vectors
in `E3 := EuclideanSpace ℝ (Fin 3)`, and `‖x‖` is the distance from the nucleus.

Status (book items in `Griffiths Sec. 8.2`, with Problems 8.7 and 8.8).
* Proved in full: the trial function and its normalisation (Eqs. 8.18, 8.28), `⟨1/r⟩ = Z/a`
  (Eq. 8.31), the law of cosines (Eq. 8.22), the angular integral (Eq. 8.24), the closed form of
  the `r₂`-integral (Eq. 8.25), `⟨Vee⟩ = 5Zk/(8a)` (Eqs. 8.26, 8.32; `⟨Vee⟩ = −(5/2)E₁` for
  `Z = 2`), the energy algebra (Eqs. 8.27, 8.33–8.35), and Problems 8.7 and 8.8 (ionisation energy,
  and the variational charges and bounds for H⁻ and Li⁺; the general minimisation for any `N`).
* Conditional: `Vee_expectation` / `eq_8_26` / `eq_8_32_E1` depend on `polarR2_statement` (the
  spherical-coordinate reduction of the `r₂`-integral, Eq. 8.23), which is stated but not proved
  because Mathlib has no spherical-coordinate change of variables on `EuclideanSpace ℝ (Fin 3)`.
  `eq_8_30` takes the hydrogenic expectation `Tz`, `W = ⟨1/r₁+1/r₂⟩` and `⟨Vee⟩` as inputs.
* Statement only: the hydrogen and helium Schrödinger equations, Eqs. 8.19–8.20
  (`hydrogen_TISE_statement`, `eq_8_19_statement`, `eq_8_20_statement`), and the experimental
  value Eq. 8.16 (recorded as a constant, `Egs_experimental_eV`).
* Discursive or numerical items skipped: the comments in Problem 8.8 about the H⁻ bound state
  (they refer to Problem 8.25), footnotes 7–13, and the remark in footnote 9 on perturbation
  theory.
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


/-! ### 4. Radial integrals for the electron–electron term (Eqs. 8.23–8.26, 8.32) -/

/-- `tⁿ e^{-βt}` is integrable on `(0,∞)` for `β > 0`. -/
theorem integrableOn_pow_mul_exp (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(β * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n:ℝ)) (b := β)
    (by have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith) one_pos hβ
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

/-- Splitting `(0,∞) = (0,r₁] ∪ (r₁,∞)`. -/
theorem setIntegral_Ioi_split_gen {g : ℝ → ℝ} {r1 : ℝ} (hr1 : 0 < r1)
    (h1 : IntegrableOn g (Ioc 0 r1)) (h2 : IntegrableOn g (Ioi r1)) :
    ∫ t in Ioi (0:ℝ), g t = (∫ t in Ioc (0:ℝ) r1, g t) + ∫ t in Ioi r1, g t := by
  rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2,
    Ioc_union_Ioi_eq_Ioi hr1.le]

/-- `∫₀^{r₁} r² e^{-cr} dr = 2/c³ − e^{-cr₁}(r₁²/c + 2r₁/c² + 2/c³)`. -/
theorem ftc_pow2 (c r1 : ℝ) (hc : 0 < c) (hr1 : 0 < r1) :
    ∫ r in Ioc (0:ℝ) r1, r ^ 2 * Real.exp (-(c * r))
      = 2 / c ^ 3 - Real.exp (-(c * r1)) * (r1 ^ 2 / c + 2 * r1 / c ^ 2 + 2 / c ^ 3) := by
  have hc0 : c ≠ 0 := hc.ne'
  rw [← intervalIntegral.integral_of_le hr1.le]
  have hd : ∀ x ∈ uIcc (0:ℝ) r1, HasDerivAt
      (fun r => -(Real.exp (-(c * r)) * (r * r / c + 2 * r / c ^ 2 + 2 / c ^ 3)))
      (x ^ 2 * Real.exp (-(c * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun r => -(c * r)) (-c) x := by
      simpa [neg_mul] using (hasDerivAt_id' x).const_mul (-c)
    have h2 : HasDerivAt (fun r => Real.exp (-(c * r))) (Real.exp (-(c * x)) * (-c)) x :=
      h1.exp
    have h3 : HasDerivAt (fun r => r * r / c + 2 * r / c ^ 2 + 2 / c ^ 3)
        ((1 * x + x * 1) / c + 2 * 1 / c ^ 2) x :=
      ((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const c).add
        (((hasDerivAt_id' x).const_mul 2).div_const (c ^ 2))).add_const (2 / c ^ 3)
    have h4 : HasDerivAt (fun r => -(Real.exp (-(c * r)) * (r * r / c + 2 * r / c ^ 2 + 2 / c ^ 3)))
        (-(Real.exp (-(c * x)) * (-c) * (x * x / c + 2 * x / c ^ 2 + 2 / c ^ 3)
          + Real.exp (-(c * x)) * ((1 * x + x * 1) / c + 2 * 1 / c ^ 2))) x :=
      (h2.mul h3).neg
    exact h4.congr_deriv (by field_simp; ring)
  have hint : IntervalIntegrable (fun r : ℝ => r ^ 2 * Real.exp (-(c * r))) volume 0 r1 :=
    (by fun_prop : Continuous fun r : ℝ => r ^ 2 * Real.exp (-(c * r))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp <;> ring

/-- `∫₀^{r₁} r e^{-cr} dr = 1/c² − e^{-cr₁}(r₁/c + 1/c²)`. -/
theorem ftc_pow1 (c r1 : ℝ) (hc : 0 < c) (hr1 : 0 < r1) :
    ∫ r in Ioc (0:ℝ) r1, r * Real.exp (-(c * r))
      = 1 / c ^ 2 - Real.exp (-(c * r1)) * (r1 / c + 1 / c ^ 2) := by
  have hc0 : c ≠ 0 := hc.ne'
  rw [← intervalIntegral.integral_of_le hr1.le]
  have hd : ∀ x ∈ uIcc (0:ℝ) r1, HasDerivAt
      (fun r => -(Real.exp (-(c * r)) * (r / c + 1 / c ^ 2)))
      (x * Real.exp (-(c * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun r => -(c * r)) (-c) x := by
      simpa [neg_mul] using (hasDerivAt_id' x).const_mul (-c)
    have h2 : HasDerivAt (fun r => Real.exp (-(c * r))) (Real.exp (-(c * x)) * (-c)) x :=
      h1.exp
    have h3 : HasDerivAt (fun r => r / c + 1 / c ^ 2) (1 / c) x :=
      ((hasDerivAt_id' x).div_const c).add_const (1 / c ^ 2)
    have h4 : HasDerivAt (fun r => -(Real.exp (-(c * r)) * (r / c + 1 / c ^ 2)))
        (-(Real.exp (-(c * x)) * (-c) * (x / c + 1 / c ^ 2)
          + Real.exp (-(c * x)) * (1 / c))) x :=
      (h2.mul h3).neg
    exact h4.congr_deriv (by field_simp; ring)
  have hint : IntervalIntegrable (fun r : ℝ => r * Real.exp (-(c * r))) volume 0 r1 :=
    (by fun_prop : Continuous fun r : ℝ => r * Real.exp (-(c * r))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp <;> ring

/-- Tail integral `∫_{r₁}^∞ r e^{-cr} dr = e^{-cr₁}(r₁/c + 1/c²)`. -/
theorem tail_exp_mul (c r1 : ℝ) (hc : 0 < c) (hr1 : 0 < r1) :
    ∫ t in Ioi r1, t * Real.exp (-(c * t)) = Real.exp (-(c * r1)) * (r1 / c + 1 / c ^ 2) := by
  have hf : IntegrableOn (fun t : ℝ => t * Real.exp (-(c * t))) (Ioi 0) := by
    simpa using integrableOn_pow_mul_exp 1 hc
  have hsplit := setIntegral_Ioi_split_gen hr1 (hf.mono_set Ioc_subset_Ioi_self)
    (hf.mono_set (Ioi_subset_Ioi hr1.le))
  have h0 : ∫ t in Ioi (0:ℝ), t * Real.exp (-(c * t)) = 1 / c ^ 2 := by
    simpa using integral_pow_mul_exp_Ioi 1 hc
  have hloc := ftc_pow1 c r1 hc hr1
  have key : ∫ t in Ioi r1, t * Real.exp (-(c * t))
      = (∫ t in Ioi (0:ℝ), t * Real.exp (-(c * t)))
        - ∫ t in Ioc (0:ℝ) r1, t * Real.exp (-(c * t)) := by
    rw [hsplit]; ring
  rw [key, h0, hloc]
  ring

/-- Griffiths Eq. (8.23)–(8.24), reduced to 1D: the `r₂`-integral of the angular kernel,
`radialAngular c r₁ = ∫₀^∞ r₂² e^{-cr₂} (∫₀^π sinθ dθ/√(r₁²+r₂²−2r₁r₂cosθ)) dr₂`.
This is the integral that multiplies `2π` in the spherical-coordinate reduction (Eq. 8.23). -/
def radialAngular (c r1 : ℝ) : ℝ :=
  ∫ r2 in Ioi (0:ℝ), r2 ^ 2 * Real.exp (-(c * r2)) *
    ∫ θ in (0:ℝ)..π, Real.sin θ / Real.sqrt (r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos θ)

/-- Griffiths Eq. (8.25) in closed form: for `r₁ > 0`,
`radialAngular c r₁ = (4/(c³ r₁)) (1 − (1 + c r₁/2) e^{-c r₁})`.
With `c = 4/a` this is `2π · radialAngular` = Eq. (8.25) of the book. -/
theorem radialAngular_closed (c r1 : ℝ) (hc : 0 < c) (hr1 : 0 < r1) :
    radialAngular c r1 = 4 / (c ^ 3 * r1) * (1 - (1 + c * r1 / 2) * Real.exp (-(c * r1))) := by
  unfold radialAngular
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ r1 := by
    rw [ae_iff]; simp
  have step1 : ∫ r2 in Ioi (0:ℝ), r2 ^ 2 * Real.exp (-(c * r2)) *
      (∫ θ in (0:ℝ)..π, Real.sin θ / Real.sqrt (r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos θ))
      = ∫ r2 in Ioi (0:ℝ), r2 ^ 2 * Real.exp (-(c * r2)) * (2 / max r1 r2) := by
    apply setIntegral_congr_ae measurableSet_Ioi
    filter_upwards [hae] with x hx hx0
    rw [angular_integral_max r1 x hr1 (mem_Ioi.mp hx0) (Ne.symm hx)]
  rw [step1]
  have hA : IntegrableOn (fun r2 : ℝ => r2 ^ 2 * Real.exp (-(c * r2)) * (2 / max r1 r2))
      (Ioc 0 r1) := by
    refine IntegrableOn.congr_fun
      (((integrableOn_pow_mul_exp 2 hc).mono_set Ioc_subset_Ioi_self).const_mul (2 / r1))
      (fun x hx => ?_) measurableSet_Ioc
    simp only [max_eq_left hx.2]
    ring
  have hB0 : IntegrableOn (fun t : ℝ => t * Real.exp (-(c * t))) (Ioi 0) := by
    simpa using integrableOn_pow_mul_exp 1 hc
  have hB : IntegrableOn (fun r2 : ℝ => r2 ^ 2 * Real.exp (-(c * r2)) * (2 / max r1 r2))
      (Ioi r1) := by
    refine IntegrableOn.congr_fun
      ((hB0.mono_set (Ioi_subset_Ioi hr1.le)).const_mul 2)
      (fun x hx => ?_) measurableSet_Ioi
    have hx' : r1 < x := mem_Ioi.mp hx
    have hx0 : x ≠ 0 := (show (0:ℝ) < x by linarith).ne'
    simp only [max_eq_right hx'.le]
    field_simp
  have e1 : ∫ r2 in Ioc (0:ℝ) r1, r2 ^ 2 * Real.exp (-(c * r2)) * (2 / max r1 r2)
      = (2 / r1) * ∫ r2 in Ioc (0:ℝ) r1, r2 ^ 2 * Real.exp (-(c * r2)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only [max_eq_left hx.2]
    ring
  have e2 : ∫ r2 in Ioi r1, r2 ^ 2 * Real.exp (-(c * r2)) * (2 / max r1 r2)
      = 2 * ∫ r2 in Ioi r1, r2 * Real.exp (-(c * r2)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : r1 < x := mem_Ioi.mp hx
    have hx0 : x ≠ 0 := (show (0:ℝ) < x by linarith).ne'
    simp only [max_eq_right hx'.le]
    field_simp
  rw [setIntegral_Ioi_split_gen hr1 hA hB, e1, e2, ftc_pow2 c r1 hc hr1, tail_exp_mul c r1 hc hr1]
  field_simp
  ring

/-- Griffiths Eq. (8.25), with the factor `2π` from the azimuthal integral and `c = 4/a`:
`2π ∫₀^∞ r₂² e^{-4r₂/a} (∫ sinθ/|r₁−r₂|) dr₂ = (πa³/(8r₁)) (1 − (1 + 2r₁/a) e^{-4r₁/a})`. -/
theorem eq_8_25 (a r1 : ℝ) (ha : 0 < a) (hr1 : 0 < r1) :
    2 * π * radialAngular (4 / a) r1
      = π * a ^ 3 / (8 * r1) * (1 - (1 + 2 * r1 / a) * Real.exp (-(4 * r1 / a))) := by
  have hc : (0:ℝ) < 4 / a := div_pos (by norm_num) ha
  rw [radialAngular_closed (4 / a) r1 hc hr1,
    show -(4 / a * r1) = -(4 * r1 / a) by ring]
  field_simp
  ring

/-! ### 5. Potentials and the electron–electron expectation value (Eqs. 8.15–8.17, 8.21, 8.26, 8.32) -/

/-- Griffiths Eq. (8.17): the electron–electron repulsion `Vee = (e²/4πε₀)/|r₁ − r₂|`,
with `k := e²/(4πε₀)`. -/
def coulombVee (k : ℝ) (x1 x2 : E3) : ℝ := k / ‖x1 - x2‖

/-- Griffiths Eq. (8.15), potential part: `V = −k(2/r₁ + 2/r₂) + Vee` (nuclear charge 2). The
kinetic part is `−(ħ²/2m)(∇₁² + ∇₂²)`, with `ħ²/m = a k` for Bohr radius `a`. -/
def heliumPotential (k : ℝ) (x1 x2 : E3) : ℝ := -k * (2 / ‖x1‖ + 2 / ‖x2‖) + k / ‖x1 - x2‖

/-- The helium energy scale `E₁ = −k/(2a)` (Griffiths Eq. 5.42, `k = e²/4πε₀`). -/
def E1 (k a : ℝ) : ℝ := -k / (2 * a)

/-- Griffiths Eq. (8.16): the measured ground-state energy of helium (eV). A measured
constant, not a mathematical claim; it is recorded for reference only. -/
def Egs_experimental_eV : ℝ := -78.975

/-- Griffiths Eq. (8.29) (potential part): the rewriting
`V = −kZ(1/r₁ + 1/r₂) + k(Z−2)(1/r₁ + 1/r₂) + Vee`, valid for every `Z`. -/
theorem heliumPotential_eq_8_29 (k Z : ℝ) (x1 x2 : E3) :
    heliumPotential k x1 x2
      = (-k * (Z / ‖x1‖ + Z / ‖x2‖) + k * ((Z - 2) / ‖x1‖ + (Z - 2) / ‖x2‖))
        + coulombVee k x1 x2 := by
  unfold heliumPotential coulombVee
  ring

/-- Expectation value `⟨Vee⟩` in the trial state `ψ₁` of charge `Z` (Griffiths Eqs. 8.21, 8.28). -/
def expectVee (Z a k : ℝ) : ℝ :=
  ∫ x1 : E3, ∫ x2 : E3, ‖psi1 Z a x1 x2‖ ^ 2 * coulombVee k x1 x2

/-- `|ψ₁|²` for the product trial function. -/
theorem norm_psi100_sq (Z a : ℝ) (x : E3) : ‖psi100 Z a x‖ ^ 2 = hydroR Z a ‖x‖ ^ 2 := by
  simp [psi100, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem norm_psi1_sq (Z a : ℝ) (hZ : 0 ≤ Z) (ha : 0 < a) (x1 x2 : E3) :
    ‖psi1 Z a x1 x2‖ ^ 2 = (Z ^ 3 / (π * a ^ 3)) ^ 2 *
      (Real.exp (-((2 * Z / a) * ‖x1‖)) * Real.exp (-((2 * Z / a) * ‖x2‖))) := by
  unfold psi1
  rw [norm_mul, mul_pow, norm_psi100_sq, norm_psi100_sq, hydroR_sq Z a hZ ha,
    hydroR_sq Z a hZ ha]
  ring

/-- Griffiths Eq. (8.28) normalisation: `∫∫ |ψ₁|² d³r₁ d³r₂ = 1` for the product trial function
`ψ₁ = ψ₁₀₀(r₁) ψ₁₀₀(r₂)` with charge `Z > 0` (Fubini on the product, then `∫|ψ₁₀₀|² = 1`). -/
theorem psi1_normalized (Z a : ℝ) (hZ : 0 < Z) (ha : 0 < a) :
    ∫ x1 : E3, ∫ x2 : E3, ‖psi1 Z a x1 x2‖ ^ 2 = 1 := by
  have h : ∀ x1 x2 : E3, ‖psi1 Z a x1 x2‖ ^ 2 = ‖psi100 Z a x1‖ ^ 2 * ‖psi100 Z a x2‖ ^ 2 := by
    intro x1 x2
    unfold psi1
    rw [norm_mul, mul_pow]
  simp_rw [h, integral_const_mul, psi100_normalized Z a hZ ha, mul_one]
  exact psi100_normalized Z a hZ ha

/-- `|ψ₀|² = (8/πa³)² e^{-4(r₁+r₂)/a}` (Griffiths Eq. 8.18 squared). -/
theorem norm_psi0_sq (a : ℝ) (ha : 0 < a) (x1 x2 : E3) :
    ‖psi0 a x1 x2‖ ^ 2 = (8 / (π * a ^ 3)) ^ 2 * Real.exp (-(4 * (‖x1‖ + ‖x2‖) / a)) := by
  have hsq : ∀ u : ℝ, Real.exp u ^ 2 = Real.exp (2 * u) := fun u => by
    rw [← Real.exp_nat_mul]; norm_num
  rw [psi0_eq a ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hsq]
  congr 1
  congr 1
  ring

/-- Griffiths Eq. (8.21): `⟨Vee⟩ = ∫∫ |ψ₀|² Vee` with `|ψ₀|²` given by Eq. (8.18), i.e.
`⟨Vee⟩ = (e²/4πε₀)(8/πa³)² ∫∫ e^{-4(r₁+r₂)/a}/|r₁−r₂| d³r₁ d³r₂`. -/
theorem eq_8_21 (a k : ℝ) (ha : 0 < a) :
    (∫ x1 : E3, ∫ x2 : E3, ‖psi0 a x1 x2‖ ^ 2 * coulombVee k x1 x2)
      = ∫ x1 : E3, ∫ x2 : E3,
          k * (8 / (π * a ^ 3)) ^ 2 * (Real.exp (-(4 * (‖x1‖ + ‖x2‖) / a)) / ‖x1 - x2‖) := by
  congr 1
  funext x1
  congr 1
  funext x2
  rw [norm_psi0_sq a ha, coulombVee]
  ring

/-- The weighted radial integral that closes Eq. (8.26) and Eq. (8.32):
`∫₀^∞ r e^{-cr}(1 − (1 + cr/2) e^{-cr}) dr = 5/(8c²)`. -/
theorem radial_weight_integral (c : ℝ) (hc : 0 < c) :
    ∫ r in Ioi (0:ℝ), r * Real.exp (-(c * r)) * (1 - (1 + c * r / 2) * Real.exp (-(c * r)))
      = 5 / (8 * c ^ 2) := by
  have h2c : (0:ℝ) < 2 * c := by linarith
  have hc0 : c ≠ 0 := hc.ne'
  have hpt : ∀ r : ℝ, r * Real.exp (-(c * r)) * (1 - (1 + c * r / 2) * Real.exp (-(c * r)))
      = r * Real.exp (-(c * r))
        - (r * Real.exp (-((2 * c) * r)) + c / 2 * (r ^ 2 * Real.exp (-((2 * c) * r)))) := by
    intro r
    have he : Real.exp (-((2 * c) * r)) = Real.exp (-(c * r)) * Real.exp (-(c * r)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r _ => hpt r)]
  have i1 : IntegrableOn (fun r : ℝ => r * Real.exp (-(c * r))) (Ioi 0) := by
    simpa using integrableOn_pow_mul_exp 1 hc
  have i2 : IntegrableOn (fun r : ℝ => r * Real.exp (-((2 * c) * r))) (Ioi 0) := by
    simpa using integrableOn_pow_mul_exp 1 h2c
  have i3 : IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-((2 * c) * r))) (Ioi 0) :=
    integrableOn_pow_mul_exp 2 h2c
  have v1 : ∫ r in Ioi (0:ℝ), r * Real.exp (-(c * r)) = 1 / c ^ 2 := by
    simpa using integral_pow_mul_exp_Ioi 1 hc
  have v2 : ∫ r in Ioi (0:ℝ), r * Real.exp (-((2 * c) * r)) = 1 / (2 * c) ^ 2 := by
    simpa using integral_pow_mul_exp_Ioi 1 h2c
  have v3 : ∫ r in Ioi (0:ℝ), r ^ 2 * Real.exp (-((2 * c) * r)) = 2 / (2 * c) ^ 3 := by
    simpa using integral_pow_mul_exp_Ioi 2 h2c
  have i4 : IntegrableOn (fun r : ℝ => r * Real.exp (-((2 * c) * r))
      + c / 2 * (r ^ 2 * Real.exp (-((2 * c) * r)))) (Ioi 0) := i2.add (i3.const_mul (c / 2))
  rw [integral_sub i1 i4, integral_add i2 (i3.const_mul (c / 2)), integral_const_mul, v1, v2, v3]
  field_simp
  ring

/-- Griffiths Eq. (8.23) (statement only; not proved in Lean). Spherical coordinates for the
`r₂`-integral with polar axis along `r₁`: the integrand `e^{-c|r₂|}/|r₁ − r₂|` depends on `r₂`
only through `|r₂|` and the angle to `r₁`, so `∫_{ℝ³} e^{-c|r₂|}/|r₁−r₂| d³r₂ =
2π ∫₀^∞ r₂² e^{-cr₂} (∫₀^π sinθ dθ/|r₁−r₂|) dr₂`. Mathlib has no spherical-coordinate
change of variables on `EuclideanSpace ℝ (Fin 3)`, so this is kept as a hypothesis. -/
def polarR2_statement (c : ℝ) : Prop :=
  ∀ x1 : E3, ∫ x2 : E3, Real.exp (-(c * ‖x2‖)) / ‖x1 - x2‖ = 2 * π * radialAngular c ‖x1‖

/-- The outer radial integrand of Eq. (8.26)/(8.32): `N² k e^{-c r₁} · 2π · radialAngular c r₁`,
with `N = Z³/(πa³)` and `c = 2Z/a`. -/
def outerF (Z a k r : ℝ) : ℝ :=
  (Z ^ 3 / (π * a ^ 3)) ^ 2 * k * Real.exp (-((2 * Z / a) * r))
    * (2 * π * radialAngular (2 * Z / a) r)

/-- Griffiths Eq. (8.32) (general charge `Z`, with `⟨Vee⟩ = 5Z k/(8a)` for the trial function
`ψ₁`; `Z = 2` gives Eq. 8.26). Proved from the closed form of the `r₂`-integral (Eq. 8.25),
conditional on the spherical-coordinate reduction `polarR2_statement (2Z/a)` (Eq. 8.23). -/
theorem Vee_expectation (Z a k : ℝ) (hZ : 0 < Z) (ha : 0 < a)
    (hpolar : polarR2_statement (2 * Z / a)) :
    expectVee Z a k = 5 * Z * k / (8 * a) := by
  have hc : (0:ℝ) < 2 * Z / a := div_pos (by linarith) ha
  have hZ0 : Z ≠ 0 := hZ.ne'
  have ha0 : a ≠ 0 := ha.ne'
  have hpi : π ≠ 0 := pi_pos.ne'
  unfold expectVee
  have hinner : ∀ x1 : E3, ∫ x2 : E3, ‖psi1 Z a x1 x2‖ ^ 2 * coulombVee k x1 x2
      = outerF Z a k ‖x1‖ := by
    intro x1
    have hfun : (fun x2 : E3 => ‖psi1 Z a x1 x2‖ ^ 2 * coulombVee k x1 x2)
        = fun x2 : E3 => ((Z ^ 3 / (π * a ^ 3)) ^ 2 * k * Real.exp (-((2 * Z / a) * ‖x1‖)))
            * (Real.exp (-((2 * Z / a) * ‖x2‖)) / ‖x1 - x2‖) := by
      funext x2
      rw [norm_psi1_sq Z a hZ.le ha, coulombVee]
      ring
    rw [hfun, integral_const_mul, hpolar x1]
    unfold outerF
    ring
  rw [show (∫ x1 : E3, ∫ x2 : E3, ‖psi1 Z a x1 x2‖ ^ 2 * coulombVee k x1 x2)
      = ∫ x1 : E3, outerF Z a k ‖x1‖ from by
        congr 1
        funext x1
        exact hinner x1]
  rw [integral_radial (outerF Z a k), smul_eq_mul]
  have hpt : ∀ r ∈ Ioi (0:ℝ), r ^ 2 • outerF Z a k r
      = (4 * π * 0 + (Z ^ 3 / (π * a ^ 3)) ^ 2 * k * 2 * π * 4 / (2 * Z / a) ^ 3)
        * (r * Real.exp (-((2 * Z / a) * r))
          * (1 - (1 + (2 * Z / a) * r / 2) * Real.exp (-((2 * Z / a) * r)))) := by
    intro r hr
    have hr0 : r ≠ 0 := (mem_Ioi.mp hr).ne'
    rw [smul_eq_mul]
    unfold outerF
    rw [radialAngular_closed (2 * Z / a) r hc (mem_Ioi.mp hr)]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    radial_weight_integral (2 * Z / a) hc]
  field_simp
  ring

/-- Griffiths Eq. (8.26): for the unperturbed trial function `ψ₀` (`Z = 2`),
`⟨Vee⟩ = 5k/(4a)` (`= −(5/2)E₁`), conditional on `polarR2_statement (4/a)` (Eq. 8.23). -/
theorem eq_8_26 (a k : ℝ) (ha : 0 < a) (hpolar : polarR2_statement (4 / a)) :
    (∫ x1 : E3, ∫ x2 : E3, ‖psi0 a x1 x2‖ ^ 2 * coulombVee k x1 x2) = 5 * k / (4 * a) := by
  have hp : polarR2_statement (2 * 2 / a) := by
    rw [show (2:ℝ) * 2 / a = 4 / a by norm_num]
    exact hpolar
  show expectVee 2 a k = 5 * k / (4 * a)
  rw [Vee_expectation 2 a k (by norm_num) ha hp]
  ring

/-! ### 6. Variational algebra (Eqs. 8.27–8.35) -/

/-- Griffiths Eq. (8.27): `⟨H⟩ = 8E₁ + ⟨Vee⟩ = 8E₁ − (5/2)E₁ = (11/2)E₁`, where `⟨Vee⟩ = −(5/2)E₁`
is Eq. (8.26). -/
theorem eq_8_27 (k a : ℝ) (ha : 0 < a) :
    8 * E1 k a + (-(5 / 2) * E1 k a) = 11 / 2 * E1 k a := by
  ring

/-- Griffiths Eq. (8.27), numerical: with `E₁ = −13.6 eV`, `⟨H⟩ = −74.8 eV` (the book rounds to −75 eV). -/
theorem eq_8_27_numeric : (8 * (-13.6 : ℝ)) + (-(5 / 2) * (-13.6 : ℝ)) = -74.8 := by
  norm_num

/-- Griffiths Eq. (8.33) for a general nuclear charge `N` (the trial function of Eq. 8.28 with
`Z` as variational parameter): `⟨H⟩(Z) = 2Z²E₁ + 2(Z−N)k⟨1/r⟩ + ⟨Vee⟩` with `⟨1/r⟩ = Z/a` (Eq.
8.31) and `⟨Vee⟩ = 5Zk/(8a)` (Eq. 8.32) simplifies to `(−2Z² + (4N − 5/4)Z) E₁`. -/
theorem expH_general (N Z k a : ℝ) (ha : 0 < a) :
    2 * Z ^ 2 * E1 k a + 2 * (Z - N) * (k * (Z / a)) + 5 * Z * k / (8 * a)
      = (-2 * Z ^ 2 + (4 * N - 5 / 4) * Z) * E1 k a := by
  unfold E1
  field_simp
  ring

/-- Griffiths Eq. (8.33): for helium (`N = 2`), `⟨H⟩ = (−2Z² + (27/4)Z)E₁`. -/
theorem eq_8_33 (Z k a : ℝ) (ha : 0 < a) :
    2 * Z ^ 2 * E1 k a + 2 * (Z - 2) * (k * (Z / a)) + 5 * Z * k / (8 * a)
      = (-2 * Z ^ 2 + 27 / 4 * Z) * E1 k a := by
  rw [expH_general 2 Z k a ha]
  norm_num

/-- Variational minimisation of the quadratic `⟨H⟩(Z) = (−2Z² + (4N − 5/4)Z)E₁` over `Z`
(Griffiths Eqs. 8.34–8.35), for `E₁ < 0`. The minimiser is `Z₀ = N − 5/16` and the minimum value is
`2 Z₀² E₁`; the minimum is attained exactly at `Z₀`. -/
theorem variational_min (N E1v : ℝ) (hE : E1v < 0) (Z : ℝ) :
    2 * (N - 5 / 16) ^ 2 * E1v ≤ (-2 * Z ^ 2 + (4 * N - 5 / 4) * Z) * E1v ∧
      ((-2 * Z ^ 2 + (4 * N - 5 / 4) * Z) * E1v = 2 * (N - 5 / 16) ^ 2 * E1v ↔
        Z = N - 5 / 16) := by
  have key : (-2 * Z ^ 2 + (4 * N - 5 / 4) * Z) * E1v
      = 2 * (N - 5 / 16) ^ 2 * E1v + (-2 * E1v) * (Z - (N - 5 / 16)) ^ 2 := by ring
  have hnn : 0 ≤ (-2 * E1v) * (Z - (N - 5 / 16)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  refine ⟨by linarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : (-2 * E1v) * (Z - (N - 5 / 16)) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · linarith
    · have := pow_eq_zero_iff (two_ne_zero) |>.mp h1
      linarith
  · rw [key, h]
    ring

/-- Griffiths Eq. (8.34)–(8.35): for helium, the optimal charge is `Z = 27/16 = 1.69` and
`⟨H⟩ = (1/2)(3/2)⁶ E₁ = (729/128) E₁`, which is `−77.5 eV` for `E₁ = −13.6 eV`. -/
theorem eq_8_34_8_35 (k a : ℝ) :
    (27 / 16 : ℝ) = 2 - 5 / 16
    ∧ 2 * (2 - 5 / 16 : ℝ) ^ 2 * E1 k a = 1 / 2 * (3 / 2) ^ 6 * E1 k a
    ∧ (-2 * ((27 / 16 : ℝ)) ^ 2 + 27 / 4 * (27 / 16)) * E1 k a = 1 / 2 * (3 / 2) ^ 6 * E1 k a
    ∧ (1 / 2 * (3 / 2 : ℝ) ^ 6 * (-13.6 : ℝ)) = -77.45625 := by
  refine ⟨by norm_num, by ring, by ring, by norm_num⟩

/-! ### 7. Statement-only items (Schrödinger equation inputs, Eqs. 8.19–8.20) -/

/-- Laplacian on `ℝ³` (sum of second partial derivatives along an orthonormal basis). -/
def lap3 (f : E3 → ℂ) (x : E3) : ℂ :=
  ∑ i : Fin 3, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

/-- Griffiths Eq. (4.80)/(8.19) input (statement only): the hydrogenic ground state of charge `Z`
satisfies `(−(ak/2)∇² − Zk/r) ψ₁₀₀ = Z² E₁ ψ₁₀₀` for `x ≠ 0` (uses `ħ²/m = ak`). -/
def hydrogen_TISE_statement (Z a k : ℝ) : Prop :=
  ∀ x : E3, x ≠ 0 →
    -(a * k / 2) * lap3 (psi100 Z a) x - (Z * k / ‖x‖ : ℝ) * psi100 Z a x
      = (Z ^ 2 * E1 k a : ℝ) * psi100 Z a x

/-- Griffiths Eq. (8.19) (statement only): `H ψ₀ = (8E₁ + Vee) ψ₀` at points with `r₁, r₂ ≠ 0`,
`r₁ ≠ r₂`, where `H = −(ħ²/2m)(∇₁² + ∇₂²) + V` (Eq. 8.15). -/
def eq_8_19_statement (a k : ℝ) : Prop :=
  ∀ x1 x2 : E3, x1 ≠ 0 → x2 ≠ 0 → x1 ≠ x2 →
    -(a * k / 2) * (lap3 (fun y => psi0 a y x2) x1 + lap3 (fun y => psi0 a x1 y) x2)
      + (heliumPotential k x1 x2 : ℂ) * psi0 a x1 x2
      = ((8 * E1 k a + coulombVee k x1 x2 : ℝ) : ℂ) * psi0 a x1 x2

/-! ### 8. Ionisation energy and the H⁻, Li⁺ ions (Problems 8.7 and 8.8) -/

/-- Griffiths Eq. (8.26) in terms of `E₁`: `⟨Vee⟩ = −(5/2) E₁ = 34 eV` (conditional on Eq. 8.23,
see `eq_8_26`). -/
theorem eq_8_26_E1 (a k : ℝ) (ha : 0 < a) (hpolar : polarR2_statement (4 / a)) :
    (∫ x1 : E3, ∫ x2 : E3, ‖psi0 a x1 x2‖ ^ 2 * coulombVee k x1 x2) = -(5 / 2) * E1 k a := by
  rw [eq_8_26 a k ha hpolar, E1]
  field_simp
  ring

/-- Griffiths Eq. (8.32) in terms of `E₁`: `⟨Vee⟩ = 5Zk/(8a) = −(5Z/4) E₁` for the trial
function `ψ₁` of charge `Z` (conditional on Eq. 8.23, see `Vee_expectation`). -/
theorem eq_8_32_E1 (Z a k : ℝ) (hZ : 0 < Z) (ha : 0 < a)
    (hpolar : polarR2_statement (2 * Z / a)) :
    expectVee Z a k = -(5 * Z / 4) * E1 k a := by
  rw [Vee_expectation Z a k hZ ha hpolar, E1]
  field_simp
  ring

/-- Griffiths Eq. (8.30): `⟨H⟩ = 2Z²E₁ + 2(Z−2)·k⟨1/r⟩ + ⟨Vee⟩` for the trial function `ψ₁`.
The three ingredients are taken as hypotheses: `Tz` is the expectation of the hydrogenic part
`−(ħ²/2m)(∇₁²+∇₂²) − (Zk)(1/r₁+1/r₂)` (equal to `2Z²E₁` by the hydrogen eigen-equation, Eq.
4.80 scaled, i.e. `hydrogen_TISE_statement`), `W = ⟨1/r₁ + 1/r₂⟩ = 2Z/a` (Eq. 8.31 per electron),
and `V = ⟨Vee⟩ = 5Zk/(8a)` (Eq. 8.32). Given these, the algebra of Eq. (8.30)–(8.33) follows. -/
theorem eq_8_30 (Z k a Tz W V : ℝ) (ha : 0 < a)
    (hT : Tz = 2 * Z ^ 2 * E1 k a) (hW : W = 2 * (Z / a)) (hV : V = 5 * Z * k / (8 * a)) :
    Tz + k * (Z - 2) * W + V = (-2 * Z ^ 2 + 27 / 4 * Z) * E1 k a := by
  rw [hT, hW, hV, ← eq_8_33 Z k a ha]
  ring

/-- Griffiths Eq. (8.20) (statement only): with the Eq. (8.19) action `Hψ₀ = (−(ak/2)(∇₁²+∇₂²) +
V)ψ₀` and normalised `ψ₀`, `⟨H⟩ = ∫∫ ψ₀* Hψ₀ = 8E₁ + ⟨Vee⟩`. Not proved in Lean (needs the
Eq. 8.19 eigen-equation and Fubini for `∫∫|ψ₀|² = 1`). -/
def eq_8_20_statement (a k : ℝ) : Prop :=
  (∫ x1 : E3, ∫ x2 : E3,
      starRingEnd ℂ (psi0 a x1 x2) *
        (-(a * k / 2) * (lap3 (fun y => psi0 a y x2) x1 + lap3 (fun y => psi0 a x1 y) x2)
          + (heliumPotential k x1 x2 : ℂ) * psi0 a x1 x2))
    = ((8 * E1 k a + ∫ x1 : E3, ∫ x2 : E3, ‖psi0 a x1 x2‖ ^ 2 * coulombVee k x1 x2 : ℝ) : ℂ)

end Griffiths.Ch8

namespace Griffiths.Ch8.Problem8_7

open Griffiths.Ch8

/-- Griffiths Problem 8.7: the ionisation energy `E_ion = E(He⁺) − E_gs`, where the helium-ion
ground state has energy `Z² E₁` with `Z = 2` (Eq. 4.80 scaling). Here `E_ion` is expressed
with `E₁` and the helium ground-state energy `Egs`. -/
def ionizationEnergy (E1v Egs : ℝ) : ℝ := (2 : ℝ) ^ 2 * E1v - Egs

/-- Griffiths Problem 8.7, numerical: with `E_gs = −79.0 eV` and `E₁ = −13.6 eV`,
`E_ion = −54.4 eV − (−79.0 eV) = 24.6 eV`. -/
theorem ionization_energy_numeric : ionizationEnergy (-13.6) (-79.0) = 24.6 := by
  unfold ionizationEnergy
  norm_num

/-- Griffiths Problem 8.7, general form: `E_ion = 4E₁ − E_gs`. -/
theorem ionization_energy_formula (E1v Egs : ℝ) : ionizationEnergy E1v Egs = 4 * E1v - Egs := by
  unfold ionizationEnergy
  norm_num

end Griffiths.Ch8.Problem8_7

namespace Griffiths.Ch8.Problem8_8

open Griffiths.Ch8

/-- Griffiths Problem 8.8: for an ion of nuclear charge `N` (two electrons), the variational
energy with trial charge `Z` is `(−2Z² + (4N − 5/4)Z)E₁`, by the same algebra as Eq. (8.33). -/
theorem trial_energy (N Z k a : ℝ) (ha : 0 < a) :
    2 * Z ^ 2 * E1 k a + 2 * (Z - N) * (k * (Z / a)) + 5 * Z * k / (8 * a)
      = (-2 * Z ^ 2 + (4 * N - 5 / 4) * Z) * E1 k a :=
  expH_general N Z k a ha

/-- Griffiths Problem 8.8, effective nuclear charge and best bound: for an ion of nuclear charge
`N`, the optimal screened charge is `Z = N − 5/16`, giving `⟨H⟩ = 2(N − 5/16)² E₁`. -/
theorem best_bound (N E1v : ℝ) (hE : E1v < 0) :
    ∀ Z : ℝ, 2 * (N - 5 / 16) ^ 2 * E1v ≤ (-2 * Z ^ 2 + (4 * N - 5 / 4) * Z) * E1v :=
  fun Z => (variational_min N E1v hE Z).1

/-- Griffiths Problem 8.8, H⁻ (`N = 1`): the optimal charge is `Z = 11/16` and the bound is
`⟨H⟩ = (121/128) E₁`, which is `−12.86 eV` for `E₁ = −13.6 eV`; in particular `⟨H⟩ > −13.6 eV`,
the book's observation that this trial function alone does not show a bound state. -/
theorem Hminus_bound :
    (1 - 5 / 16 : ℝ) = 11 / 16
    ∧ 2 * ((11 : ℝ) / 16) ^ 2 * (-13.6 : ℝ) = -12.85625
    ∧ 2 * ((11 : ℝ) / 16) ^ 2 * (-13.6 : ℝ) > -13.6 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Griffiths Problem 8.8, Li⁺ (`N = 3`): the optimal charge is `Z = 43/16` and the bound is
`⟨H⟩ = 2(43/16)² E₁ = (1849/128) E₁`, which is `−196.4 eV` for `E₁ = −13.6 eV`. -/
theorem Liplus_bound :
    (3 - 5 / 16 : ℝ) = 43 / 16
    ∧ 2 * ((43 : ℝ) / 16) ^ 2 * (-13.6 : ℝ) = -196.45625 := by
  refine ⟨by norm_num, ?_⟩
  norm_num

end Griffiths.Ch8.Problem8_8
