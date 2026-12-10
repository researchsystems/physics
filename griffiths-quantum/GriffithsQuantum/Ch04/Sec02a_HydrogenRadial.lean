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

/-! ## §4.2.1 (continued): the substitution, the series, and the Bohr energies (Eqs. 4.60–4.73) -/

/-- The substituted function `u(ρ) = ρ^{ℓ+1} e^{−ρ} v(ρ)` of Griffiths Eq. (4.60). -/
def usub (ℓ : ℕ) (v : ℝ → ℝ) (ρ : ℝ) : ℝ := ρ ^ (ℓ + 1) * Real.exp (-ρ) * v ρ

/-- Griffiths Eq. (4.60), first derivative: `du/dρ = ρ^ℓ e^{−ρ} [(ℓ+1−ρ) v + ρ dv/dρ]`
(at a point where `v` is differentiable). -/
lemma usub_deriv (ℓ : ℕ) (v : ℝ → ℝ) (ρ : ℝ) (hv : HasDerivAt v (deriv v ρ) ρ) :
    deriv (usub ℓ v) ρ
      = ρ ^ ℓ * Real.exp (-ρ) * (((ℓ : ℝ) + 1 - ρ) * v ρ + ρ * deriv v ρ) := by
  have hp : HasDerivAt (fun x : ℝ => x ^ (ℓ + 1)) (((ℓ + 1 : ℕ) : ℝ) * ρ ^ (ℓ + 1 - 1)) ρ :=
    hasDerivAt_pow (ℓ + 1) ρ
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-ρ) * -1) ρ :=
    (hasDerivAt_neg ρ).exp
  have h := (hp.mul he).mul hv
  unfold usub
  refine h.deriv.trans ?_
  simp only [Pi.mul_apply, Nat.add_sub_cancel]
  rw [pow_succ]
  push_cast
  ring

/-- Griffiths Eq. (4.60), second derivative:
`d²u/dρ² = ρ^ℓ e^{−ρ} {[−2ℓ−2+ρ+ℓ(ℓ+1)/ρ] v + 2(ℓ+1−ρ) dv/dρ + ρ d²v/dρ²}`
(for `v` twice differentiable on `(0, ∞)`). -/
lemma usub_second_deriv (ℓ : ℕ) (v : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hv : ∀ x : ℝ, 0 < x → HasDerivAt v (deriv v x) x)
    (hv2 : ∀ x : ℝ, 0 < x → HasDerivAt (deriv v) (deriv (deriv v) x) x) :
    deriv (deriv (usub ℓ v)) ρ
      = ρ ^ ℓ * Real.exp (-ρ) *
          ((-2 * (ℓ : ℝ) - 2 + ρ + (ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ) * v ρ
            + 2 * ((ℓ : ℝ) + 1 - ρ) * deriv v ρ + ρ * deriv (deriv v) ρ) := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hev : deriv (usub ℓ v) =ᶠ[nhds ρ]
      fun x => x ^ ℓ * Real.exp (-x) * (((ℓ : ℝ) + 1 - x) * v x + x * deriv v x) := by
    filter_upwards [Ioi_mem_nhds hρ] with x hx
    exact usub_deriv ℓ v x (hv x hx)
  rw [hev.deriv_eq]
  have hA : HasDerivAt (fun x : ℝ => x ^ ℓ * Real.exp (-x))
      ((ℓ : ℝ) * ρ ^ (ℓ - 1) * Real.exp (-ρ) + ρ ^ ℓ * (Real.exp (-ρ) * -1)) ρ :=
    (hasDerivAt_pow ℓ ρ).mul ((hasDerivAt_neg ρ).exp)
  have hl : HasDerivAt (fun x : ℝ => (ℓ : ℝ) + 1 - x) (-1) ρ := by
    simpa using (hasDerivAt_id ρ).const_sub ((ℓ : ℝ) + 1)
  have hB : HasDerivAt (fun x : ℝ => ((ℓ : ℝ) + 1 - x) * v x + x * deriv v x)
      (-1 * v ρ + ((ℓ : ℝ) + 1 - ρ) * deriv v ρ + (1 * deriv v ρ + ρ * deriv (deriv v) ρ)) ρ :=
    (hl.mul (hv ρ hρ)).add ((hasDerivAt_id' ρ).mul (hv2 ρ hρ))
  refine (hA.mul hB).deriv.trans ?_
  have hpow : (ℓ : ℝ) * ρ ^ (ℓ - 1) = (ℓ : ℝ) * ρ ^ ℓ / ρ := by
    cases ℓ with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, pow_succ]
      field_simp
  rw [hpow]
  field_simp
  ring

/-- Griffiths Eq. (4.61): if `U = ρ^{ℓ+1} e^{−ρ} v` solves the dimensionless radial equation
(4.56) at `ρ > 0`, then `v` satisfies `ρ v'' + 2(ℓ+1−ρ) v' + [ρ₀ − 2(ℓ+1)] v = 0` at `ρ`. -/
lemma v_equation_461 (ℓ : ℕ) (ρ0 : ℝ) (v : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hv : ∀ x : ℝ, 0 < x → HasDerivAt v (deriv v x) x)
    (hv2 : ∀ x : ℝ, 0 < x → HasDerivAt (deriv v) (deriv (deriv v) x) x)
    (hode : deriv (deriv (usub ℓ v)) ρ
      = (1 - ρ0 / ρ + (ℓ : ℝ) * ((ℓ : ℝ) + 1) / ρ ^ 2) * usub ℓ v ρ) :
    ρ * deriv (deriv v) ρ + 2 * ((ℓ : ℝ) + 1 - ρ) * deriv v ρ
      + (ρ0 - 2 * ((ℓ : ℝ) + 1)) * v ρ = 0 := by
  rw [usub_second_deriv ℓ v ρ hρ hv hv2] at hode
  unfold usub at hode
  have hF : ρ ^ ℓ * Real.exp (-ρ) ≠ 0 := by positivity
  have hq : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
  have key : ρ ^ ℓ * Real.exp (-ρ) *
      (ρ * deriv (deriv v) ρ + 2 * ((ℓ : ℝ) + 1 - ρ) * deriv v ρ
        + (ρ0 - 2 * ((ℓ : ℝ) + 1)) * v ρ) = 0 := by
    linear_combination hode
      + (ρ ^ ℓ * Real.exp (-ρ) * v ρ * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * ρ⁻¹ - ρ0)) * hq
  exact (mul_eq_zero.mp key).resolve_left hF

/-- Griffiths Eq. (4.63): the recursion `c_{j+1} = [2(j+ℓ+1) − ρ₀]/[(j+1)(j+2ℓ+2)] c_j`,
obtained from the coefficient equation
`j(j+1)c_{j+1} + 2(ℓ+1)(j+1)c_{j+1} − 2j c_j + [ρ₀ − 2(ℓ+1)] c_j = 0` (the coefficient of
`ρ^j` in Eq. (4.61) for `v = Σ c_j ρ^j`, Eq. (4.62)). -/
lemma recursion_463 (ℓ j : ℕ) (ρ0 cj cj1 : ℝ)
    (h : (j : ℝ) * ((j : ℝ) + 1) * cj1 + 2 * ((ℓ : ℝ) + 1) * ((j : ℝ) + 1) * cj1
      - 2 * (j : ℝ) * cj + (ρ0 - 2 * ((ℓ : ℝ) + 1)) * cj = 0) :
    cj1 = (2 * ((j : ℝ) + ℓ + 1) - ρ0) / (((j : ℝ) + 1) * ((j : ℝ) + 2 * ℓ + 2)) * cj := by
  have hD : ((j : ℝ) + 1) * ((j : ℝ) + 2 * ℓ + 2) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hD]
  linear_combination h

/-- Griffiths Eq. (4.64) (exact content): if the large-`j` recursion takes the form
`c_{j+1} = 2c_j/(j+1)`, then `c_j = (2^j/j!) c_0`. -/
lemma coeff_large_j_464 (c : ℕ → ℝ) (hc : ∀ j : ℕ, c (j + 1) = 2 / ((j : ℝ) + 1) * c j)
    (j : ℕ) : c j = 2 ^ j / (j.factorial : ℝ) * c 0 := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [hc k, ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- Griffiths Eq. (4.65): the exact series `Σ_j c_0 (2^j/j!) ρ^j = c_0 e^{2ρ}`, hence
`u = ρ^{ℓ+1} e^{−ρ} v = c_0 ρ^{ℓ+1} e^{ρ}` (the blow-up that the series must avoid). -/
lemma exp_series_465 (ρ c0 : ℝ) (ℓ : ℕ) :
    HasSum (fun j : ℕ => c0 * (2 ^ j / (j.factorial : ℝ)) * ρ ^ j) (c0 * Real.exp (2 * ρ))
    ∧ ρ ^ (ℓ + 1) * Real.exp (-ρ) * (c0 * Real.exp (2 * ρ)) = c0 * ρ ^ (ℓ + 1) * Real.exp ρ := by
  refine ⟨?_, ?_⟩
  · have h : HasSum (fun j : ℕ => (2 * ρ) ^ j / (j.factorial : ℝ)) (Real.exp (2 * ρ)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (2 * ρ)
    convert h.mul_left c0 using 1
    funext j
    rw [mul_pow]
    ring
  · have h2 : Real.exp (2 * ρ) = Real.exp ρ * Real.exp ρ := by
      rw [← Real.exp_add]; ring_nf
    have h1 : Real.exp (-ρ) * Real.exp ρ = 1 := by
      rw [← Real.exp_add]; simp
    rw [h2]
    linear_combination (c0 * ρ ^ (ℓ + 1) * Real.exp ρ) * h1

/-- Griffiths Eqs. (4.66)–(4.68): if the series terminates, i.e. `c_{N−1} ≠ 0` but `c_N = 0`
for the recursion (4.63), then `ρ₀ = 2(N + ℓ)`; with `n ≡ N + ℓ` (Eq. 4.67) this is `ρ₀ = 2n`. -/
lemma truncation_468 (ℓ N : ℕ) (ρ0 : ℝ) (c : ℕ → ℝ) (hN : 1 ≤ N)
    (hrec : ∀ j : ℕ, c (j + 1)
      = (2 * ((j : ℝ) + ℓ + 1) - ρ0) / (((j : ℝ) + 1) * ((j : ℝ) + 2 * ℓ + 2)) * c j)
    (hnz : c (N - 1) ≠ 0) (hzero : c N = 0) :
    ρ0 = 2 * ((N : ℝ) + ℓ) := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  have h := hrec j
  simp only [Nat.add_sub_cancel] at hnz
  rw [hzero] at h
  have hD : ((j : ℝ) + 1) * ((j : ℝ) + 2 * ℓ + 2) ≠ 0 := by positivity
  have h2 : (2 * ((j : ℝ) + ℓ + 1) - ρ0) / (((j : ℝ) + 1) * ((j : ℝ) + 2 * ℓ + 2)) = 0 := by
    rcases mul_eq_zero.mp h.symm with h3 | h3
    · exact h3
    · exact absurd h3 hnz
  have h4 : 2 * ((j : ℝ) + ℓ + 1) - ρ0 = 0 := by
    rcases div_eq_zero_iff.mp h2 with h5 | h5
    · exact h5
    · exact absurd h5 hD
  push_cast
  linarith

/-- Griffiths Eq. (4.69): the energy in terms of `ρ₀`:
`E = −m_e e⁴/(8π² ε₀² ħ² ρ₀²)`, from `E = −ħ²κ²/(2m_e)` and `ρ₀ = m_e e²/(2π ε₀ ħ² κ)`. -/
lemma energy_from_rho0_469 {ħ me e ε₀ κ E : ℝ} (hħ : 0 < ħ) (hm : 0 < me) (hε : 0 < ε₀)
    (he : e ≠ 0) (hκ : 0 < κ) (hE : E = -(ħ ^ 2 * κ ^ 2) / (2 * me)) :
    E = -(me * e ^ 4) / (8 * π ^ 2 * ε₀ ^ 2 * ħ ^ 2 * (rho0 me e ε₀ ħ κ) ^ 2) := by
  have h0 : ħ ≠ 0 := hħ.ne'
  have h1 : me ≠ 0 := hm.ne'
  have h2 : ε₀ ≠ 0 := hε.ne'
  have h3 : κ ≠ 0 := hκ.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rw [hE]
  unfold rho0
  field_simp
  ring

/-- Griffiths Eq. (4.70): the Bohr energies `E_n = −(m_e/2ħ²)(e²/4πε₀)² (1/n²)`. -/
def bohrEnergy (me e ε₀ ħ : ℝ) (n : ℕ) : ℝ :=
  -(me / (2 * ħ ^ 2)) * (e ^ 2 / (4 * π * ε₀)) ^ 2 * (1 / (n : ℝ) ^ 2)

/-- Griffiths Eq. (4.70): with `ρ₀ = 2n` (Eq. 4.68), the energy of Eq. (4.69) is the Bohr
energy `E_n` (for `n ≥ 1`). -/
lemma energy_eq_bohr_470 {ħ me e ε₀ ρ0 E : ℝ} (hħ : 0 < ħ) (hε : 0 < ε₀) (he : e ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) (hρ0 : ρ0 = 2 * (n : ℝ))
    (hE : E = -(me * e ^ 4) / (8 * π ^ 2 * ε₀ ^ 2 * ħ ^ 2 * ρ0 ^ 2)) :
    E = bohrEnergy me e ε₀ ħ n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h0 : ħ ≠ 0 := hħ.ne'
  have h2 : ε₀ ≠ 0 := hε.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rw [hE, hρ0]
  unfold bohrEnergy
  field_simp
  ring

/-- Griffiths Eq. (4.72): the Bohr radius `a ≡ 4π ε₀ ħ²/(m_e e²)`. -/
def bohrRadius (me e ε₀ ħ : ℝ) : ℝ := 4 * π * ε₀ * ħ ^ 2 / (me * e ^ 2)

/-- Griffiths Eq. (4.71): for `ρ₀ = 2n`, `κ = (m_e e²/(4π ε₀ ħ²))(1/n) = 1/(a n)`. -/
lemma kappa_eq_bohr_471 {me e ε₀ ħ κ : ℝ} (hħ : 0 < ħ) (hm : 0 < me) (hε : 0 < ε₀)
    (he : e ≠ 0) (hκ : 0 < κ) (n : ℕ) (hn : 1 ≤ n) (hρ : rho0 me e ε₀ ħ κ = 2 * (n : ℝ)) :
    κ = 1 / (bohrRadius me e ε₀ ħ * n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h0 : ħ ≠ 0 := hħ.ne'
  have h1 : me ≠ 0 := hm.ne'
  have h2 : ε₀ ≠ 0 := hε.ne'
  have h3 : κ ≠ 0 := hκ.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold rho0 at hρ
  unfold bohrRadius
  field_simp at hρ ⊢
  linear_combination (-1 : ℝ) * hρ

/-- Griffiths Eq. (4.73): `ρ = κ r = r/(a n)` for `κ = 1/(a n)`. -/
lemma rho_eq_473 (a n r κ : ℝ) (hκ : κ = 1 / (a * n)) : κ * r = r / (a * n) := by
  rw [hκ]; ring

/-- Griffiths Eq. (4.72) (numerical value): `a = 0.529 × 10⁻¹⁰ m`, evaluated with the SI values
`m_e = 9.109×10⁻³¹ kg`, `e = 1.602×10⁻¹⁹ C`, `ε₀ = 8.854×10⁻¹² C²/J m`,
`ħ = 1.054573×10⁻³⁴ J s`. -/
lemma bohrRadius_numeric :
    (0.5293e-10 : ℝ) < bohrRadius 9.109e-31 1.602e-19 8.854e-12 1.054573e-34 ∧
    bohrRadius 9.109e-31 1.602e-19 8.854e-12 1.054573e-34 < 0.5294e-10 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  unfold bohrRadius
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    norm_num
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    norm_num
    linarith

/-- Griffiths Eq. (4.76): the coefficients of the series (4.62) for `v`, generated by the
recursion `c_{j+1} = 2(j+ℓ+1−n)/[(j+1)(j+2ℓ+2)] c_j` with normalisation `c_0 = 1`
(the overall constant `c_0` of the text is restored in `hydR`). -/
def hydCoeff (n ℓ : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => 2 * ((j : ℝ) + ℓ + 1 - n) / (((j : ℝ) + 1) * ((j : ℝ) + 2 * ℓ + 2)) * hydCoeff n ℓ j

/-- The polynomial `v(ρ) = Σ_{j ≤ n} c_j ρ^j` of Griffiths Eq. (4.75) (with `c_0 = 1`); the
series terminates at `N = n − ℓ − 1 + 1` by Eq. (4.66), so the finite sum is exact. -/
def hydV (n ℓ : ℕ) (ρ : ℝ) : ℝ := ∑ j ∈ Finset.range (n + 1), hydCoeff n ℓ j * ρ ^ j

/-- Griffiths Eq. (4.75): the radial wave function `R_{nℓ}(r) = (1/r) ρ^{ℓ+1} e^{−ρ} v(ρ)` with
`ρ = r/(n a)` (Eq. 4.73) and overall constant `c₀`. -/
def hydR (n ℓ : ℕ) (a c0 r : ℝ) : ℝ :=
  c0 * (1 / r) * (r / (n * a)) ^ (ℓ + 1) * Real.exp (-(r / (n * a))) * hydV n ℓ (r / (n * a))

/-- Griffiths Eq. (4.74): `ψ_{nℓm}(r,θ,φ) = R_{nℓ}(r) Y_ℓ^m(θ,φ)`. -/
def hydPsi (R : ℝ → ℝ) (Y : ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ := (R r : ℂ) * Y θ φ

/-- Griffiths Eq. (4.76) is the recursion (4.63) with `ρ₀ = 2n` (Eq. 4.68): `2(n) − ρ₀ = 0`
is absorbed, leaving `2(j+ℓ+1−n)`. -/
lemma hydCoeff_is_476 (n ℓ j : ℕ) :
    hydCoeff n ℓ (j + 1)
      = (2 * ((j : ℝ) + ℓ + 1) - 2 * (n : ℝ)) / (((j : ℝ) + 1) * ((j : ℝ) + 2 * ℓ + 2))
          * hydCoeff n ℓ j := by
  simp only [hydCoeff]
  ring

/-- Griffiths Eq. (4.84): the allowed azimuthal quantum numbers `ℓ = 0, …, n−1` are exactly
those with `n = N + ℓ` for some `N ≥ 1` (Eq. 4.67). -/
lemma allowed_ell_484 (n ℓ : ℕ) : ℓ < n ↔ ∃ N : ℕ, 1 ≤ N ∧ n = N + ℓ := by
  constructor
  · intro h
    exact ⟨n - ℓ, by omega, by omega⟩
  · rintro ⟨N, hN, rfl⟩
    omega

/-- Griffiths Eq. (4.85): the total degeneracy `d(n) = Σ_{ℓ=0}^{n−1} (2ℓ+1) = n²`. -/
theorem degeneracy_485 (n : ℕ) : ∑ ℓ ∈ Finset.range n, (2 * ℓ + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end Griffiths.Ch4
