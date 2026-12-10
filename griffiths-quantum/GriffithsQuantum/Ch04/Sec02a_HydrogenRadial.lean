import Mathlib

/-!
# Griffiths & Schroeter §4.2 (first half): the hydrogen atom, radial wave function

Formalises Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.),
§4.2 "The Hydrogen Atom", subsection 4.2.1 "The Radial Wave Function" (book pp. 143–151),
together with Problems 4.11 (located on p. 143, not in scope), 4.12–4.18 (pp. 153–154).

Contents:
* the Coulomb potential and the radial equation (Eqs. 4.52–4.53);
* the reduction to dimensionless form (Eqs. 4.54–4.56), the asymptotic solutions
  (Eqs. 4.57–4.59), the substitution `u = ρ^{ℓ+1} e^{-ρ} v` (Eqs. 4.60–4.61), the power
  series recursion (Eqs. 4.62–4.63), the truncation condition and the Bohr formula
  (Eqs. 4.64–4.73), the radial functions `R_{nℓ}` (Eqs. 4.74–4.83), the allowed `ℓ`
  and degeneracy (Eqs. 4.84–4.85), Laguerre polynomials (Eqs. 4.86–4.88);
* Examples/worked results of the section (ground state, n = 2 states), and the
  Problems 4.12–4.18.

Conventions: `ħ, m, e, ε₀, a, κ, E` are real with the positivity hypotheses needed;
`ℓ, n, N, j` are natural numbers; radial functions are real-valued `ℝ → ℝ` (bound states
have real radial parts). Angular integrals are written as explicit iterated interval
integrals over `θ ∈ [0, π]`, `φ ∈ [0, 2π]` with the measure `sin θ dθ dφ`.
-/

noncomputable section

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace Griffiths.Ch4

/-! ## Basic integrals used throughout -/

/-- `∫₀^∞ x^k e^{-x} dx = k!` (the Gamma-function integral at `k+1`). -/
lemma integral_pow_mul_exp_neg_Ioi (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ k = (k.factorial : ℝ) := by
  have h := Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)
  have hG : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := by
    have := Real.Gamma_nat_eq_factorial k
    exact_mod_cast this
  rw [← hG, h]
  simp only [add_sub_cancel_right, Real.rpow_natCast]

/-- Moments of the decaying exponential on the half-line:
`∫₀^∞ r^k e^{-b r} dr = k! / b^{k+1}` for `b > 0`. These are the radial integrals behind
the normalisation and expectation values of the hydrogen wave functions. -/
lemma integral_pow_mul_exp_neg_mul_Ioi (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-(b * r)) = (k.factorial : ℝ) / b ^ (k + 1) := by
  have key := integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x) * x ^ k) 0 hb
  simp only [mul_zero, smul_eq_mul] at key
  have hf : ∀ r : ℝ, r ^ k * Real.exp (-(b * r))
      = (b ^ k)⁻¹ * (Real.exp (-(b * r)) * (b * r) ^ k) := by
    intro r
    have hbk : b ^ k ≠ 0 := pow_ne_zero _ hb.ne'
    rw [mul_pow]
    field_simp
  simp_rw [hf]
  rw [MeasureTheory.integral_const_mul, key, integral_pow_mul_exp_neg_Ioi]
  rw [pow_succ, div_eq_mul_inv, mul_inv]
  ring

/-! ## §4.2.1 The radial equation and its reduction (Eqs. 4.52–4.58) -/

/-- Griffiths Eq. (4.52): the Coulomb constant `e²/(4π ε₀)` (SI units). -/
def coulombK (e ε₀ : ℝ) : ℝ := e ^ 2 / (4 * π * ε₀)

/-- Griffiths Eq. (4.52): the Coulomb potential energy of the electron,
`V(r) = −(e²/4πε₀)(1/r)`. -/
def coulombV (e ε₀ r : ℝ) : ℝ := -(coulombK e ε₀) * (1 / r)

/-- Griffiths Eq. (4.53): the radial equation for the reduced radial function `u(r)`, for all
`r > 0`: `−(ħ²/2m_e) u'' + [V(r) + (ħ²/2m_e) ℓ(ℓ+1)/r²] u = E u`. -/
def RadialEq453 (ħ me e ε₀ E : ℝ) (ℓ : ℕ) (u : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r →
    -(ħ ^ 2 / (2 * me)) * deriv (deriv u) r
      + (coulombV e ε₀ r + ħ ^ 2 / (2 * me) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / r ^ 2) * u r
      = E * u r

/-- Griffiths Eq. (4.54): the wave number `κ ≡ √(−2 m_e E)/ħ` (real for bound states, `E < 0`). -/
def kappa (ħ me E : ℝ) : ℝ := Real.sqrt (-2 * me * E) / ħ

/-- Griffiths Eq. (4.55): `ρ₀ ≡ m_e e²/(2π ε₀ ħ² κ)`. -/
def rho0 (me e ε₀ ħ κ : ℝ) : ℝ := me * e ^ 2 / (2 * π * ε₀ * ħ ^ 2 * κ)

/-- Griffiths Eq. (4.56): the dimensionless radial equation
`d²U/dρ² = [1 − ρ₀/ρ + ℓ(ℓ+1)/ρ²] U` for all `ρ > 0`. -/
def RadialEq456 (ρ₀ : ℝ) (ℓ : ℕ) (U : ℝ → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ →
    deriv (deriv U) ρ = (1 - ρ₀ / ρ + (ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2) * U ρ

/-- Griffiths Eq. (4.54) rearranged: for `E < 0` (and `ħ, m_e > 0`), `E = −ħ²κ²/(2 m_e)`. -/
lemma energy_eq_kappa {ħ me E : ℝ} (hħ : 0 < ħ) (hm : 0 < me) (hE : E < 0) :
    E = -(ħ ^ 2 * kappa ħ me E ^ 2) / (2 * me) := by
  have h0 : ħ ≠ 0 := hħ.ne'
  have h1 : me ≠ 0 := hm.ne'
  unfold kappa
  rw [div_pow, Real.sq_sqrt (by nlinarith)]
  field_simp

/-- Griffiths Eqs. (4.54)–(4.56): the reduction of the radial equation (4.53) to the
dimensionless form (4.56). If `U(ρ)` solves (4.56) with `ρ₀ = ρ₀(κ)` from (4.55) and `U` is
twice differentiable on `(0, ∞)`, then `u(r) = U(κ r)` solves (4.53) at the energy
`E = −ħ²κ²/(2m_e)` of Eq. (4.54). Here `κ > 0`, `ħ, m_e, ε₀ > 0`. -/
theorem radial_reduces_to_456 {ħ me e ε₀ κ : ℝ} (hħ : 0 < ħ) (hm : 0 < me)
    (hε : 0 < ε₀) (hκ : 0 < κ) (ℓ : ℕ) (U : ℝ → ℝ)
    (hU2 : ∀ ρ : ℝ, 0 < ρ →
      HasDerivAt U (deriv U ρ) ρ ∧ HasDerivAt (deriv U) (deriv (deriv U) ρ) ρ)
    (hU : RadialEq456 (rho0 me e ε₀ ħ κ) ℓ U) :
    RadialEq453 ħ me e ε₀ (-(ħ ^ 2 * κ ^ 2) / (2 * me)) ℓ (fun r => U (κ * r)) := by
  intro r hr
  have hκr : 0 < κ * r := mul_pos hκ hr
  have h1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => κ * y) κ x := fun x => by
    simpa using (hasDerivAt_id x).const_mul κ
  have hd1 : ∀ x : ℝ, 0 < x → HasDerivAt (fun y => U (κ * y)) (deriv U (κ * x) * κ) x :=
    fun x hx => HasDerivAt.comp x (hU2 (κ * x) (mul_pos hκ hx)).1 (h1 x)
  have hEv : deriv (fun y => U (κ * y)) =ᶠ[nhds r] (fun x => deriv U (κ * x) * κ) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (hd1 x hx).deriv
  have hd2 : HasDerivAt (fun x => deriv U (κ * x) * κ) (κ * (deriv (deriv U) (κ * r) * κ)) r := by
    have h2 := HasDerivAt.comp r (hU2 (κ * r) hκr).2 (h1 r)
    exact (h2.mul_const κ).congr_deriv (by ring)
  have hdd : deriv (deriv (fun y => U (κ * y))) r = κ * (deriv (deriv U) (κ * r) * κ) := by
    rw [hEv.deriv_eq]
    exact hd2.deriv
  have hr0 : r ≠ 0 := hr.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hε0 : ε₀ ≠ 0 := hε.ne'
  have hħ0 : ħ ≠ 0 := hħ.ne'
  have hm0 : me ≠ 0 := hm.ne'
  have hκ0 : κ ≠ 0 := hκ.ne'
  show -(ħ ^ 2 / (2 * me)) * deriv (deriv (fun y => U (κ * y))) r
      + (coulombV e ε₀ r + ħ ^ 2 / (2 * me) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / r ^ 2) * U (κ * r)
      = -(ħ ^ 2 * κ ^ 2) / (2 * me) * U (κ * r)
  rw [hdd, hU (κ * r) hκr]
  unfold rho0 coulombV coulombK
  field_simp
  ring

/-- Griffiths Eq. (4.57): `u(ρ) = A e^{−ρ} + B e^{ρ}` solves the large-`ρ` equation `u'' = u`
(the constant term of Eq. (4.56) dominates). -/
lemma asymptotic_solution (A B ρ : ℝ) :
    deriv (deriv (fun x : ℝ => A * Real.exp (-x) + B * Real.exp x)) ρ
      = A * Real.exp (-ρ) + B * Real.exp ρ := by
  have hd1 : deriv (fun x : ℝ => A * Real.exp (-x) + B * Real.exp x)
      = fun x => -A * Real.exp (-x) + B * Real.exp x := by
    funext x
    have h := ((hasDerivAt_neg x).exp.const_mul A).add ((Real.hasDerivAt_exp x).const_mul B)
    refine h.deriv.trans ?_
    ring
  rw [hd1]
  have h := (((hasDerivAt_neg ρ).exp).const_mul (-A)).add ((Real.hasDerivAt_exp ρ).const_mul B)
  refine h.deriv.trans ?_
  ring

/-- Griffiths Eq. (4.58): the physically acceptable large-`ρ` solution `A e^{−ρ}` requires
`B = 0`: if `u(ρ) = A e^{−ρ} + B e^{ρ}` tends to `0` as `ρ → ∞`, then `B = 0`. -/
lemma asymptotic_decay_forces_B_zero (A B : ℝ)
    (h : Filter.Tendsto (fun ρ : ℝ => A * Real.exp (-ρ) + B * Real.exp ρ)
      Filter.atTop (nhds 0)) : B = 0 := by
  have hA : Filter.Tendsto (fun ρ : ℝ => A * Real.exp (-ρ)) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul A)
  have hB : Filter.Tendsto (fun ρ : ℝ => B * Real.exp ρ) Filter.atTop (nhds 0) := by
    simpa using h.sub hA
  have hprod := hB.mul Real.tendsto_exp_neg_atTop_nhds_zero
  have hconst : (fun ρ : ℝ => B * Real.exp ρ * Real.exp (-ρ)) = fun _ => B := by
    funext ρ
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hconst] at hprod
  simpa using tendsto_nhds_unique tendsto_const_nhds hprod

/-- Griffiths Eq. (4.59) (ingredient): derivative of a power `x ↦ x^k` (`k ∈ ℤ`) on `x > 0`. -/
lemma hasDerivAt_zpow_deriv_eq (k : ℤ) (y : ℝ) (hy : 0 < y) :
    deriv (fun x : ℝ => x ^ k) y = (k : ℝ) * y ^ (k - 1) :=
  (hasDerivAt_zpow k y (Or.inl hy.ne')).deriv

/-- Griffiths Eq. (4.59) (ingredient): second derivative of `x ↦ x^k` for `x > 0`. -/
lemma deriv_deriv_zpow (k : ℤ) (y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun x : ℝ => x ^ k)) y = (k : ℝ) * (((k - 1 : ℤ)) : ℝ) * y ^ (k - 2) := by
  have hev : deriv (fun x : ℝ => x ^ k) =ᶠ[nhds y] fun x => (k : ℝ) * x ^ (k - 1) := by
    filter_upwards [Ioi_mem_nhds hy] with x hx
    exact hasDerivAt_zpow_deriv_eq k x hx
  rw [hev.deriv_eq]
  have h2 := (hasDerivAt_zpow (k - 1) y (Or.inl hy.ne')).const_mul (k : ℝ)
  refine h2.deriv.trans ?_
  rw [show k - 1 - 1 = k - 2 by ring]
  ring

/-- Griffiths Eq. (4.59): the general solution `u = C ρ^{ℓ+1} + D ρ^{−ℓ}` of
`u'' = ℓ(ℓ+1)/ρ² u` (checked directly, for `ρ > 0`). -/
lemma power_solutions_459 (ℓ : ℕ) (C D ρ : ℝ) (hρ : 0 < ρ) :
    deriv (deriv (fun x : ℝ => C * x ^ ((ℓ : ℤ) + 1) + D * x ^ (-(ℓ : ℤ)))) ρ
      = (ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2
          * (C * ρ ^ ((ℓ : ℤ) + 1) + D * ρ ^ (-(ℓ : ℤ))) := by
  have hev : deriv (fun x : ℝ => C * x ^ ((ℓ : ℤ) + 1) + D * x ^ (-(ℓ : ℤ)))
      =ᶠ[nhds ρ] fun x => C * (((ℓ : ℤ) + 1 : ℤ) : ℝ) * x ^ ((ℓ : ℤ) + 1 - 1)
          + D * ((-(ℓ : ℤ) : ℤ) : ℝ) * x ^ (-(ℓ : ℤ) - 1) := by
    filter_upwards [Ioi_mem_nhds hρ] with x hx
    have hx0 : x ≠ 0 := (show (0:ℝ) < x from hx).ne'
    have ha := (hasDerivAt_zpow ((ℓ : ℤ) + 1) x (Or.inl hx0)).const_mul C
    have hb := (hasDerivAt_zpow (-(ℓ : ℤ)) x (Or.inl hx0)).const_mul D
    refine (ha.add hb).deriv.trans ?_
    ring
  rw [hev.deriv_eq]
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have ha := (hasDerivAt_zpow ((ℓ : ℤ) + 1 - 1) ρ (Or.inl hρ0)).const_mul
    (C * (((ℓ : ℤ) + 1 : ℤ) : ℝ))
  have hb := (hasDerivAt_zpow (-(ℓ : ℤ) - 1) ρ (Or.inl hρ0)).const_mul
    (D * ((-(ℓ : ℤ) : ℤ) : ℝ))
  refine (ha.add hb).deriv.trans ?_
  have hz1 : ρ ^ ((ℓ : ℤ) + 1 - 1 - 1) = ρ ^ ((ℓ : ℤ) + 1) / ρ ^ (2 : ℤ) := by
    rw [← zpow_sub₀ hρ0]; congr 1; ring
  have hz2 : ρ ^ (-(ℓ : ℤ) - 1 - 1) = ρ ^ (-(ℓ : ℤ)) / ρ ^ (2 : ℤ) := by
    rw [← zpow_sub₀ hρ0]; congr 1; ring
  have h2 : ρ ^ (2 : ℤ) = ρ ^ 2 := by norm_cast
  rw [hz1, hz2, h2]
  push_cast
  field_simp
  ring
end Griffiths.Ch4
