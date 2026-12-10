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


/-! ## §4.2.1 (continued): radial integrals, normalisation, Laguerre polynomials (Eqs. 4.77–4.90) -/

/-- Integrability of `r^k e^{−br}` on `(0, ∞)` for `b > 0`. -/
lemma integrableOn_pow_mul_exp (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-(b * r))) (Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := b)
    (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith) one_pos hb
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast, Real.rpow_one, neg_mul]

/-- `∫₀^∞ (c₀ + c₁ r + c₂ r² + c₃ r³ + c₄ r⁴) e^{−br} dr` for `b > 0`, from the moments
`∫₀^∞ r^k e^{−br} dr = k!/b^{k+1}`. -/
lemma integral_poly_mul_exp {b : ℝ} (hb : 0 < b) (c0 c1 c2 c3 c4 : ℝ) :
    ∫ r in Ioi (0 : ℝ), (c0 + c1 * r + c2 * r ^ 2 + c3 * r ^ 3 + c4 * r ^ 4)
        * Real.exp (-(b * r))
      = c0 * (1 / b) + c1 * (1 / b ^ 2) + c2 * (2 / b ^ 3) + c3 * (6 / b ^ 4)
          + c4 * (24 / b ^ 5) := by
  have hfun : (fun r : ℝ => (c0 + c1 * r + c2 * r ^ 2 + c3 * r ^ 3 + c4 * r ^ 4)
        * Real.exp (-(b * r)))
      = fun r => c0 * (r ^ 0 * Real.exp (-(b * r))) + c1 * (r ^ 1 * Real.exp (-(b * r)))
          + c2 * (r ^ 2 * Real.exp (-(b * r))) + c3 * (r ^ 3 * Real.exp (-(b * r)))
          + c4 * (r ^ 4 * Real.exp (-(b * r))) := by
    funext r
    ring
  have i0 : IntegrableOn (fun r : ℝ => c0 * (r ^ 0 * Real.exp (-(b * r)))) (Ioi (0 : ℝ)) :=
    (integrableOn_pow_mul_exp 0 hb).const_mul c0
  have i1 : IntegrableOn (fun r : ℝ => c1 * (r ^ 1 * Real.exp (-(b * r)))) (Ioi (0 : ℝ)) :=
    (integrableOn_pow_mul_exp 1 hb).const_mul c1
  have i2 : IntegrableOn (fun r : ℝ => c2 * (r ^ 2 * Real.exp (-(b * r)))) (Ioi (0 : ℝ)) :=
    (integrableOn_pow_mul_exp 2 hb).const_mul c2
  have i3 : IntegrableOn (fun r : ℝ => c3 * (r ^ 3 * Real.exp (-(b * r)))) (Ioi (0 : ℝ)) :=
    (integrableOn_pow_mul_exp 3 hb).const_mul c3
  have i4 : IntegrableOn (fun r : ℝ => c4 * (r ^ 4 * Real.exp (-(b * r)))) (Ioi (0 : ℝ)) :=
    (integrableOn_pow_mul_exp 4 hb).const_mul c4
  have i01 : IntegrableOn (fun r : ℝ => c0 * (r ^ 0 * Real.exp (-(b * r)))
      + c1 * (r ^ 1 * Real.exp (-(b * r)))) (Ioi (0 : ℝ)) := i0.add i1
  have i012 : IntegrableOn (fun r : ℝ => c0 * (r ^ 0 * Real.exp (-(b * r)))
      + c1 * (r ^ 1 * Real.exp (-(b * r))) + c2 * (r ^ 2 * Real.exp (-(b * r)))) (Ioi (0 : ℝ)) :=
    i01.add i2
  have i0123 : IntegrableOn (fun r : ℝ => c0 * (r ^ 0 * Real.exp (-(b * r)))
      + c1 * (r ^ 1 * Real.exp (-(b * r))) + c2 * (r ^ 2 * Real.exp (-(b * r)))
      + c3 * (r ^ 3 * Real.exp (-(b * r)))) (Ioi (0 : ℝ)) := i012.add i3
  rw [hfun, integral_add i0123 i4, integral_add i012 i3, integral_add i01 i2, integral_add i0 i1]
  simp only [MeasureTheory.integral_const_mul]
  rw [integral_pow_mul_exp_neg_mul_Ioi 0 hb, integral_pow_mul_exp_neg_mul_Ioi 1 hb,
    integral_pow_mul_exp_neg_mul_Ioi 2 hb, integral_pow_mul_exp_neg_mul_Ioi 3 hb,
    integral_pow_mul_exp_neg_mul_Ioi 4 hb]
  norm_num [Nat.factorial] <;> ring

/-- Griffiths Eq. (4.79) (normalisation): for `R₁₀ = (c₀/a) e^{−r/a}`,
`∫₀^∞ |R₁₀|² r² dr = |c₀|² a/4`; so `∫ |R₁₀|² r² dr = 1` forces `c₀ = 2/√a`. -/
lemma integral_R10_sq (c0 a : ℝ) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), (c0 / a * Real.exp (-(r / a))) ^ 2 * r ^ 2 = c0 ^ 2 * a / 4 := by
  have hfun : (fun r : ℝ => (c0 / a * Real.exp (-(r / a))) ^ 2 * r ^ 2)
      = fun r => (0 + 0 * r + (c0 / a) ^ 2 * r ^ 2 + 0 * r ^ 3 + 0 * r ^ 4)
          * Real.exp (-((2 / a) * r)) := by
    funext r
    have h : Real.exp (-(r / a)) ^ 2 = Real.exp (-((2 / a) * r)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, h]
    ring
  rw [hfun, integral_poly_mul_exp (by positivity)]
  field_simp
  ring

/-- Griffiths Eq. (4.79): the ground-state radial function `R₁₀ = (c₀/a) e^{−r/a}` with
`c₀ = 2/√a` (normalised, Eq. 4.79–4.80). -/
def R10 (a r : ℝ) : ℝ := 2 / Real.sqrt a / a * Real.exp (-(r / a))

/-- Griffiths Table 4.7 (normalised): `R₂₀ = (1/√2) a^{−3/2} (1 − r/2a) e^{−r/2a}`. -/
def R20 (a r : ℝ) : ℝ :=
  1 / (Real.sqrt 2 * (a * Real.sqrt a)) * (1 - r / (2 * a)) * Real.exp (-(r / (2 * a)))

/-- Griffiths Table 4.7 (normalised): `R₂₁ = (1/(2√6)) a^{−3/2} (r/a) e^{−r/2a}`. -/
def R21 (a r : ℝ) : ℝ :=
  1 / (2 * Real.sqrt 6 * (a * Real.sqrt a)) * (r / a) * Real.exp (-(r / (2 * a)))

/-- Griffiths Eq. (4.79): `∫₀^∞ |R₁₀|² r² dr = 1` for the normalised ground state. -/
theorem R10_normalized (a : ℝ) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), R10 a r ^ 2 * r ^ 2 = 1 := by
  unfold R10
  rw [integral_R10_sq _ _ ha]
  have h2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  field_simp
  rw [h2]
  ring

/-- Griffiths Eq. (4.80) (ingredient): `∫₀^∞` of `(C (1 − r/2a) e^{−r/2a})² r² dr = C² · 2a³`. -/
lemma integral_R20_general (C a : ℝ) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), (C * (1 - r / (2 * a)) * Real.exp (-(r / (2 * a)))) ^ 2 * r ^ 2
      = C ^ 2 * (2 * a ^ 3) := by
  have hfun : (fun r : ℝ => (C * (1 - r / (2 * a)) * Real.exp (-(r / (2 * a)))) ^ 2 * r ^ 2)
      = fun r => (0 + 0 * r + C ^ 2 * r ^ 2 + (C ^ 2 * (-(1 / a))) * r ^ 3
          + (C ^ 2 * (1 / (4 * a ^ 2))) * r ^ 4) * Real.exp (-((1 / a) * r)) := by
    funext r
    have h : Real.exp (-(r / (2 * a))) ^ 2 = Real.exp (-((1 / a) * r)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, mul_pow, h]
    ring
  rw [hfun, integral_poly_mul_exp (by positivity)]
  field_simp
  ring

/-- Griffiths Table 4.7 / Problem 4.13(a): `∫₀^∞ |R₂₀|² r² dr = 1`. -/
theorem R20_normalized (a : ℝ) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), R20 a r ^ 2 * r ^ 2 = 1 := by
  unfold R20
  rw [integral_R20_general _ _ ha]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2a : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  rw [div_pow, one_pow, mul_pow, mul_pow, h2, h2a]
  field_simp

/-- Griffiths Eq. (4.83) / Problem 4.13(b) (ingredient): `∫₀^∞ (C (r/a) e^{−r/2a})² r² dr
= C² · 24 a³`. -/
lemma integral_R21_general (C a : ℝ) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), (C * (r / a) * Real.exp (-(r / (2 * a)))) ^ 2 * r ^ 2
      = C ^ 2 * (24 * a ^ 3) := by
  have hfun : (fun r : ℝ => (C * (r / a) * Real.exp (-(r / (2 * a)))) ^ 2 * r ^ 2)
      = fun r => (0 + 0 * r + 0 * r ^ 2 + 0 * r ^ 3 + (C ^ 2 / a ^ 2) * r ^ 4)
          * Real.exp (-((1 / a) * r)) := by
    funext r
    have h : Real.exp (-(r / (2 * a))) ^ 2 = Real.exp (-((1 / a) * r)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, mul_pow, h]
    ring
  rw [hfun, integral_poly_mul_exp (by positivity)]
  field_simp
  ring

/-- Griffiths Problem 4.13(b) (normalisation): `∫₀^∞ |R₂₁|² r² dr = 1`. -/
theorem R21_normalized (a : ℝ) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), R21 a r ^ 2 * r ^ 2 = 1 := by
  unfold R21
  rw [integral_R21_general _ _ ha]
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2a : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  rw [div_pow, one_pow]
  simp only [mul_pow, h6, h2a]
  field_simp
  try ring

/-- Griffiths Eq. (4.80) (ingredient): `R₁₀ Y₀₀ = e^{−r/a}/√(π a³)` with
`Y₀₀ = 1/√(4π) = 1/(2√π)`, i.e. `ψ₁₀₀ = e^{−r/a}/√(πa³)`. -/
theorem psi100_radial_eq (a r : ℝ) (ha : 0 < a) :
    R10 a r * (1 / Real.sqrt (4 * π)) = 1 / Real.sqrt (π * a ^ 3) * Real.exp (-(r / a)) := by
  have hpi : 0 < π := Real.pi_pos
  have h4 : Real.sqrt (4 * π) = 2 * Real.sqrt π := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h3 : Real.sqrt (π * a ^ 3) = Real.sqrt π * (a * Real.sqrt a) := by
    rw [Real.sqrt_mul hpi.le, show a ^ 3 = a ^ 2 * a by ring, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq ha.le]
    try ring
  unfold R10
  rw [h4, h3]
  have hs : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  field_simp

/-- Griffiths Eq. (4.82) (from the recursion (4.76) with `n = 2`, `ℓ = 0`):
`R₂₀ = (c₀/2a)(1 − r/2a) e^{−r/2a}`. -/
lemma hydR_2_0_eq (a c0 r : ℝ) (ha : a ≠ 0) (hr : r ≠ 0) :
    hydR 2 0 a c0 r = c0 / (2 * a) * (1 - r / (2 * a)) * Real.exp (-(r / (2 * a))) := by
  unfold hydR hydV
  norm_num [hydCoeff, Finset.sum_range_succ]
  field_simp
  ring

/-- Griffiths Eq. (4.83) (from the recursion (4.76) with `n = 2`, `ℓ = 1`):
`R₂₁ = c₀ r/(4a²) e^{−r/2a}`. -/
lemma hydR_2_1_eq (a c0 r : ℝ) (ha : a ≠ 0) (hr : r ≠ 0) :
    hydR 2 1 a c0 r = c0 * r / (4 * a ^ 2) * Real.exp (-(r / (2 * a))) := by
  unfold hydR hydV
  norm_num [hydCoeff, Finset.sum_range_succ]
  field_simp
  ring

/-- Griffiths Eq. (4.75) for `n = 1`: `R₁₀ = (c₀/a) e^{−r/a}` (no polynomial correction). -/
lemma hydR_1_0_eq (a c0 r : ℝ) (ha : a ≠ 0) (hr : r ≠ 0) :
    hydR 1 0 a c0 r = c0 / a * Real.exp (-(r / a)) := by
  unfold hydR hydV
  norm_num [hydCoeff, Finset.sum_range_succ]
  field_simp
  try ring

/-- Griffiths Eq. (4.88): the `q`th Laguerre polynomial, in its explicit (Leibniz-rule) form
`L_q(x) = Σ_{k=0}^{q} C(q,k) (−1)^k x^k/k!`. -/
def laguerreL (q : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (q + 1), (q.choose k : ℝ) * (-1) ^ k * x ^ k / (k.factorial : ℝ)

/-- Griffiths Eq. (4.87): the associated Laguerre polynomial `L_q^p(x) = (−1)^p (d/dx)^p L_{p+q}(x)`,
in the explicit form `Σ_{k=0}^{q} C(p+q, p+k) (−1)^k x^k/k!`. -/
def assocLaguerre (p q : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (q + 1), ((p + q).choose (p + k) : ℝ) * (-1) ^ k * x ^ k / (k.factorial : ℝ)

/-- Griffiths Table 4.5 (and Problem 4.14(a)): the first four Laguerre polynomials. -/
theorem laguerre_table_455 (x : ℝ) :
    laguerreL 0 x = 1 ∧ laguerreL 1 x = 1 - x ∧ laguerreL 2 x = x ^ 2 / 2 - 2 * x + 1
      ∧ laguerreL 3 x = -x ^ 3 / 6 + 3 * x ^ 2 / 2 - 3 * x + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [laguerreL, Finset.sum_range_succ, Nat.choose] <;> ring

/-- Griffiths Table 4.6: some associated Laguerre polynomials. -/
theorem assoc_table_456 (x : ℝ) :
    assocLaguerre 1 1 x = 2 - x ∧ assocLaguerre 0 2 x = x ^ 2 / 2 - 2 * x + 1
      ∧ assocLaguerre 2 1 x = 3 - x ∧ assocLaguerre 1 2 x = x ^ 2 / 2 - 3 * x + 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [assocLaguerre, Finset.sum_range_succ, Nat.choose] <;> ring

/-- Griffiths Eq. (4.86) (checked for `n = 2`, `ℓ = 0`): `v(ρ) = L^{2ℓ+1}_{n−ℓ−1}(2ρ)` up to the
normalisation `C(n+ℓ, 2ℓ+1)`; here `L¹₁(2ρ) = 2(1 − ρ) = 2 v(ρ)`. -/
theorem eq486_check_n2_l0 (ρ : ℝ) :
    assocLaguerre 1 1 (2 * ρ) = 2 * hydV 2 0 ρ := by
  norm_num [assocLaguerre, hydV, hydCoeff, Finset.sum_range_succ]
  ring

/-- Griffiths Eq. (4.86) (general statement, not formalised): for all `0 ≤ ℓ < n`,
`L^{2ℓ+1}_{n−ℓ−1}(2ρ) = C(n+ℓ, 2ℓ+1) · v_{nℓ}(ρ)` with `v_{nℓ}` the series of Eq. (4.76). -/
def eq486_statement : Prop :=
  ∀ n ℓ : ℕ, ℓ < n → ∀ ρ : ℝ,
    assocLaguerre (2 * ℓ + 1) (n - ℓ - 1) (2 * ρ) = ((n + ℓ).choose (2 * ℓ + 1) : ℝ) * hydV n ℓ ρ

/-- Griffiths Problem 4.14(b),(c) (n = 5, ℓ = 2): `v(ρ) = L⁵₂(2ρ) = 21 − 14ρ + 2ρ²`
from Eq. (4.87)–(4.88) ... -/
theorem problem414_b (ρ : ℝ) : assocLaguerre 5 2 (2 * ρ) = 21 - 14 * ρ + 2 * ρ ^ 2 := by
  norm_num [assocLaguerre, Finset.sum_range_succ, Nat.choose]
  ring

/-- Griffiths Problem 4.14(c): the same `v(ρ)` from the recursion (4.76) with `c₀ = 1`
(`n = 5`, `ℓ = 2`): `v = 1 − (2/3)ρ + (2/21)ρ²`, i.e. `21 v = 21 − 14ρ + 2ρ²`. -/
theorem problem414_c (ρ : ℝ) : hydV 5 2 ρ = (21 - 14 * ρ + 2 * ρ ^ 2) / 21 := by
  norm_num [hydV, hydCoeff, Finset.sum_range_succ]
  ring


/-! ## Problems 4.12–4.18 (Section 4.2.1 problems) -/

/-- Griffiths Problem 4.12: `R₃₀` from the recursion (4.76) (not normalised):
`R₃₀ = (c₀/3a)(1 − 2ρ + (2/3)ρ²) e^{−ρ}` with `ρ = r/3a`. -/
lemma hydR_3_0_eq (a c0 r : ℝ) (ha : a ≠ 0) (hr : r ≠ 0) :
    hydR 3 0 a c0 r
      = c0 / (3 * a) * (1 - 2 * (r / (3 * a)) + 2 / 3 * (r / (3 * a)) ^ 2)
          * Real.exp (-(r / (3 * a))) := by
  unfold hydR hydV
  norm_num [hydCoeff, Finset.sum_range_succ]
  field_simp
  ring

/-- Griffiths Problem 4.12: `R₃₁ = c₀ r/(9a²) (1 − r/6a) e^{−r/3a}`. -/
lemma hydR_3_1_eq (a c0 r : ℝ) (ha : a ≠ 0) (hr : r ≠ 0) :
    hydR 3 1 a c0 r = c0 * r / (9 * a ^ 2) * (1 - r / (6 * a)) * Real.exp (-(r / (3 * a))) := by
  unfold hydR hydV
  norm_num [hydCoeff, Finset.sum_range_succ]
  field_simp
  ring

/-- Griffiths Problem 4.12: `R₃₂ = c₀ r²/(27a³) e^{−r/3a}`. -/
lemma hydR_3_2_eq (a c0 r : ℝ) (ha : a ≠ 0) (hr : r ≠ 0) :
    hydR 3 2 a c0 r = c0 * r ^ 2 / (27 * a ^ 3) * Real.exp (-(r / (3 * a))) := by
  unfold hydR hydV
  norm_num [hydCoeff, Finset.sum_range_succ]
  field_simp
  ring

/-- Griffiths Eq. (4.80) (angular factor): the spherical harmonic `Y₀₀ = 1/√(4π) = 1/(2√π)`. -/
def Y00 : ℝ := 1 / (2 * Real.sqrt π)

/-- Griffiths Table 4.2 (angular part): `Y₁⁰(θ) = √(3/4π) cos θ`. -/
def Y10 (θ : ℝ) : ℝ := Real.sqrt (3 / (4 * π)) * Real.cos θ

/-- Griffiths Table 4.2 (angular part): `Y₁¹(θ,φ) = −√(3/8π) sin θ e^{iφ}`. -/
def Y11 (θ φ : ℝ) : ℂ :=
  -((Real.sqrt (3 / (8 * π)) * Real.sin θ : ℝ) : ℂ) * Complex.exp (φ * Complex.I)

/-- Griffiths Table 4.2 (angular part): `Y₁⁻¹(θ,φ) = √(3/8π) sin θ e^{−iφ}`. -/
def Y1m1 (θ φ : ℝ) : ℂ :=
  ((Real.sqrt (3 / (8 * π)) * Real.sin θ : ℝ) : ℂ) * Complex.exp (-(φ * Complex.I))

/-- Griffiths Problem 4.13(a): `ψ₂₀₀ = R₂₀ Y₀₀` (normalised). -/
def psi200 (a r : ℝ) : ℝ := R20 a r * Y00

/-- Griffiths Problem 4.13(b): `ψ₂₁₀ = R₂₁ Y₁⁰`. -/
def psi210 (a r θ : ℝ) : ℝ := R21 a r * Y10 θ

/-- Griffiths Problem 4.13(b): `ψ₂₁₁ = R₂₁ Y₁¹`. -/
def psi211 (a r θ φ : ℝ) : ℂ := (R21 a r : ℂ) * Y11 θ φ

/-- Griffiths Problem 4.13(b): `ψ₂₁₋₁ = R₂₁ Y₁⁻¹`. -/
def psi21m1 (a r θ φ : ℝ) : ℂ := (R21 a r : ℂ) * Y1m1 θ φ

/-- Griffiths Problem 4.15(a) (ingredient): `∫₀^∞ r · |R₁₀|² r² dr = 3a/2`. -/
theorem integral_r_ground_state (a : ℝ) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), r * (R10 a r ^ 2 * r ^ 2) = 3 * a / 2 := by
  have hfun : (fun r : ℝ => r * (R10 a r ^ 2 * r ^ 2))
      = fun r => (0 + 0 * r + 0 * r ^ 2 + (2 / Real.sqrt a / a) ^ 2 * r ^ 3 + 0 * r ^ 4)
          * Real.exp (-((2 / a) * r)) := by
    funext r
    have h : Real.exp (-(r / a)) ^ 2 = Real.exp (-((2 / a) * r)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    unfold R10
    rw [mul_pow, h]
    ring
  rw [hfun, integral_poly_mul_exp (by positivity)]
  have h2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  field_simp
  rw [h2]
  ring

/-- Griffiths Problem 4.15(a) (ingredient): `∫₀^∞ r² · |R₁₀|² r² dr = 3a²`. -/
theorem integral_r2_ground_state (a : ℝ) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * (R10 a r ^ 2 * r ^ 2) = 3 * a ^ 2 := by
  have hfun : (fun r : ℝ => r ^ 2 * (R10 a r ^ 2 * r ^ 2))
      = fun r => (0 + 0 * r + 0 * r ^ 2 + 0 * r ^ 3 + (2 / Real.sqrt a / a) ^ 2 * r ^ 4)
          * Real.exp (-((2 / a) * r)) := by
    funext r
    have h : Real.exp (-(r / a)) ^ 2 = Real.exp (-((2 / a) * r)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    unfold R10
    rw [mul_pow, h]
    ring
  rw [hfun, integral_poly_mul_exp (by positivity)]
  have h2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  field_simp
  rw [h2]
  ring

/-- Griffiths Problem 4.15(a): in the ground state, `⟨r⟩ = 3a/2` and `⟨r²⟩ = 3a²`. -/
theorem problem415a (a : ℝ) (ha : 0 < a) :
    (∫ r in Ioi (0 : ℝ), r * (R10 a r ^ 2 * r ^ 2) = 3 * a / 2)
      ∧ (∫ r in Ioi (0 : ℝ), r ^ 2 * (R10 a r ^ 2 * r ^ 2) = 3 * a ^ 2) :=
  ⟨integral_r_ground_state a ha, integral_r2_ground_state a ha⟩

/-- Griffiths Problem 4.15(b),(c) (statement only): the expectation value of a function
`g(r,θ,φ)` in a state with `|ψ|² = P(r)·|Y(θ,φ)|²`, written as the iterated integral
`∫₀^∞ ∫₀^π ∫₀^{2π} g |ψ|² r² sin θ dφ dθ dr` (the angular measure is `sin θ dθ dφ`).
The values of `⟨x⟩`, `⟨x²⟩` (ground state, and `n=2, ℓ=1, m=1`) are the outputs of this
integral; the book gives no closed form, so only the defining integral is recorded. -/
def expect3_radial_angular (P : ℝ → ℝ) (Yabs2 : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
    g r θ φ * (P r * Yabs2 θ φ) * r ^ 2 * Real.sin θ

/-- Griffiths Problem 4.16: the most probable radius in the ground state. The radial probability
density is `P(r) ∝ r² e^{−2r/a}`; it is maximal exactly at `r = a` (for `r > 0`). -/
theorem problem416_most_probable (a : ℝ) (ha : 0 < a) :
    (∀ r : ℝ, 0 < r → r ^ 2 * Real.exp (-(2 * (r / a))) ≤ a ^ 2 * Real.exp (-2))
      ∧ a ^ 2 * Real.exp (-(2 * (a / a))) = a ^ 2 * Real.exp (-2) := by
  refine ⟨fun r hr => ?_, by rw [div_self ha.ne']; ring_nf⟩
  have ht : 0 < r / a := div_pos hr ha
  have hlog : Real.log (r / a) ≤ r / a - 1 := Real.log_le_sub_one_of_pos ht
  have hsq : (r / a) ^ 2 ≤ Real.exp (2 * (r / a) - 2) := by
    calc (r / a) ^ 2 = Real.exp (2 * Real.log (r / a)) := by
          rw [show 2 * Real.log (r / a) = Real.log ((r / a) ^ 2) by
            rw [Real.log_pow]; norm_num]
          rw [Real.exp_log (by positivity)]
      _ ≤ Real.exp (2 * (r / a) - 2) := Real.exp_le_exp.mpr (by linarith)
  have key : (r / a) ^ 2 * Real.exp (-(2 * (r / a))) ≤ Real.exp (-2) := by
    have h1 := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-(2 * (r / a))) ).le
    have h2 : Real.exp (2 * (r / a) - 2) * Real.exp (-(2 * (r / a))) = Real.exp (-2) := by
      rw [← Real.exp_add]
      ring_nf
    linarith
  have e1 : r ^ 2 * Real.exp (-(2 * (r / a))) = a ^ 2 * ((r / a) ^ 2 * Real.exp (-(2 * (r / a)))) := by
    field_simp
  rw [e1]
  exact mul_le_mul_of_nonneg_left key (sq_nonneg a)

/-- Griffiths Problem 4.18(a): the time-evolved state `Ψ(r,θ,φ,t)` for the initial state
`Ψ(r,0) = (1/√2)(ψ₂₁₁ + ψ₂₁₋₁)`; both components have energy `E₂`, so each acquires the same
phase `e^{−iE₂t/ħ}`. -/
def psi418 (ħ E a : ℝ) (r θ φ t : ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    (psi211 a r θ φ * Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ)))
      + psi21m1 a r θ φ * Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ))))

/-- Griffiths Problem 4.18(a): `Ψ(r,t) = e^{−iE₂t/ħ} Ψ(r,0)`, with `Ψ(r,0) = (ψ₂₁₁ + ψ₂₁₋₁)/√2`. -/
theorem problem418a_factor (ħ E a r θ φ t : ℝ) :
    psi418 ħ E a r θ φ t
      = Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ)))
        * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (psi211 a r θ φ + psi21m1 a r θ φ)) := by
  unfold psi418
  ring

/-- Griffiths Problem 4.18(a) (time independence of the density): `|Ψ(r,t)|² = |Ψ(r,0)|²`. -/
theorem problem418a_density (ħ E a r θ φ t : ℝ) :
    ‖psi418 ħ E a r θ φ t‖ = ‖psi418 ħ E a r θ φ 0‖ := by
  rw [problem418a_factor, problem418a_factor, norm_mul, norm_mul]
  congr 1
  simp [Complex.norm_exp]

/-- Griffiths Problem 4.18(b) (radial part): the Coulomb term `V = −(e²/4πε₀)(1/r)` averaged
over the radial density of `R₂₁`: `∫₀^∞ V R₂₁² r² dr = −(e²/4πε₀)/(4a)`. -/
theorem integral_coulomb_R21 (e ε0 a : ℝ) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), coulombV e ε0 r * R21 a r ^ 2 * r ^ 2
      = -(coulombK e ε0) * (1 / (4 * a)) := by
  have hfun : ∀ r ∈ Ioi (0 : ℝ), coulombV e ε0 r * R21 a r ^ 2 * r ^ 2
      = -(coulombK e ε0) * ((1 / (2 * Real.sqrt 6 * (a * Real.sqrt a))) ^ 2 / a ^ 2
          * (r ^ 3 * Real.exp (-((1 / a) * r)))) := by
    intro r hr
    have hr0 : r ≠ 0 := (show (0 : ℝ) < r from hr).ne'
    have h : Real.exp (-(r / (2 * a))) ^ 2 = Real.exp (-((1 / a) * r)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    unfold coulombV R21
    rw [mul_pow, mul_pow, h]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => hfun r hr)]
  simp only [MeasureTheory.integral_const_mul]
  rw [integral_pow_mul_exp_neg_mul_Ioi 3 (by positivity)]
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2a : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hC : (1 / (2 * Real.sqrt 6 * (a * Real.sqrt a))) ^ 2 = 1 / (24 * a ^ 3) := by
    rw [div_pow, one_pow]
    simp only [mul_pow, h6, h2a]
    ring
  congr 1
  rw [hC]
  norm_num [Nat.factorial]
  field_simp
  ring

/-- Griffiths Problem 4.18(b): the Coulomb relation `e²/(4πε₀) = ħ²/(m_e a)` for the Bohr radius
`a = 4πε₀ħ²/(m_e e²)` (Eq. 4.72). -/
lemma coulombK_eq_bohr (me e ε0 ħ : ℝ) (hme : me ≠ 0) (he : e ≠ 0) (hε : ε0 ≠ 0) (hħ : ħ ≠ 0) :
    coulombK e ε0 = ħ ^ 2 / (me * bohrRadius me e ε0 ħ) := by
  unfold coulombK bohrRadius
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Griffiths Problem 4.18(b) (formula): the expectation value of the potential energy in the
state `Ψ(r,0)` (radial part; the angular cross term vanishes, since `∫ e^{−2iφ} dφ = 0`) is
`⟨V⟩ = 2 E₂ = −ħ²/(4 m_e a²)`, independent of `t`. -/
theorem problem418b_expectV (me e ε0 ħ : ℝ) (hme : 0 < me) (he : e ≠ 0) (hε : 0 < ε0)
    (hħ : 0 < ħ) :
    ∫ r in Ioi (0 : ℝ), coulombV e ε0 r * R21 (bohrRadius me e ε0 ħ) r ^ 2 * r ^ 2
      = 2 * bohrEnergy me e ε0 ħ 2 := by
  have ha : 0 < bohrRadius me e ε0 ħ := by
    unfold bohrRadius
    have : 0 < e ^ 2 := by positivity
    positivity
  rw [integral_coulomb_R21 e ε0 _ ha]
  rw [coulombK_eq_bohr me e ε0 ħ hme.ne' he hε.ne' hħ.ne']
  unfold bohrEnergy
  unfold bohrRadius
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have h0 : ħ ≠ 0 := hħ.ne'
  have h1 : me ≠ 0 := hme.ne'
  have h2 : ε0 ≠ 0 := hε.ne'
  have h3 : e ≠ 0 := he
  field_simp
  ring


/-! ## Energies (Eqs. 4.77, 4.81), the full radial functions (Eq. 4.89) and orthogonality (Eq. 4.90) -/

/-- Griffiths Eq. (4.78) (ingredient): `Y₀₀ = 1/√(4π)`. -/
lemma Y00_eq : Y00 = 1 / Real.sqrt (4 * π) := by
  have h4 : Real.sqrt (4 * π) = 2 * Real.sqrt π := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h4]
  unfold Y00
  ring

/-- Griffiths Eq. (4.78): the ground state `ψ₁₀₀ = R₁₀ Y₀₀`, which equals `e^{−r/a}/√(πa³)`
(Eq. 4.80). -/
def psi100 (a r : ℝ) : ℝ := R10 a r * Y00

/-- Griffiths Eq. (4.80): `ψ₁₀₀(r) = (1/√(π a³)) e^{−r/a}`. -/
theorem psi100_eq (a r : ℝ) (ha : 0 < a) :
    psi100 a r = 1 / Real.sqrt (π * a ^ 3) * Real.exp (-(r / a)) := by
  unfold psi100
  rw [Y00_eq]
  exact psi100_radial_eq a r ha

/-- Griffiths Eq. (4.77) (closed form): `E₁ = −(m_e/2ħ²)(e²/4πε₀)² = −m_e e⁴/(32π²ε₀²ħ²)`. -/
lemma bohrEnergy_one_closed (me e ε0 ħ : ℝ) (hε : ε0 ≠ 0) (hħ : ħ ≠ 0) :
    bohrEnergy me e ε0 ħ 1 = -(me * e ^ 4) / (32 * π ^ 2 * ε0 ^ 2 * ħ ^ 2) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold bohrEnergy
  field_simp
  ring

/-- Griffiths Eq. (4.81): `E₂ = E₁/4` (from Eq. 4.70 with `n = 2`). -/
lemma bohrEnergy_two_eq (me e ε0 ħ : ℝ) :
    bohrEnergy me e ε0 ħ 2 = bohrEnergy me e ε0 ħ 1 / 4 := by
  unfold bohrEnergy
  norm_num
  ring

/-- Griffiths Eq. (4.77) (numerical value): `E₁ ≈ −13.6 eV`, with `1 eV = 1.602×10⁻¹⁹ J`
and the SI constants of Griffiths: `−13.61 < E₁/eV < −13.59`. -/
theorem E1_numeric :
    (-13.61 : ℝ) < bohrEnergy 9.109e-31 1.602e-19 8.854e-12 1.054573e-34 1 / 1.602e-19
    ∧ bohrEnergy 9.109e-31 1.602e-19 8.854e-12 1.054573e-34 1 / 1.602e-19 < -13.59 := by
  rw [bohrEnergy_one_closed _ _ _ _ (by norm_num) (by norm_num)]
  have hX1 : (9.8696 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_d6]
  have hX2 : π ^ 2 < 9.8697 := by
    nlinarith [mul_lt_mul'' Real.pi_lt_d6 Real.pi_lt_d6 Real.pi_pos.le Real.pi_pos.le]
  constructor
  · rw [div_div, lt_div_iff₀ (by positivity)]
    norm_num
    nlinarith
  · rw [div_div, div_lt_iff₀ (by positivity)]
    norm_num
    nlinarith

/-- Griffiths Eq. (4.81) (numerical value): `E₂ ≈ −3.40 eV`. -/
theorem E2_numeric :
    (-3.41 : ℝ) < bohrEnergy 9.109e-31 1.602e-19 8.854e-12 1.054573e-34 2 / 1.602e-19
    ∧ bohrEnergy 9.109e-31 1.602e-19 8.854e-12 1.054573e-34 2 / 1.602e-19 < -3.39 := by
  rw [bohrEnergy_two_eq, div_right_comm]
  have h := E1_numeric
  constructor <;> linarith [h.1, h.2]

/-- Griffiths Eq. (4.89): the normalisation constant
`√((2/na)³ (n−ℓ−1)!/(2n(n+ℓ)!))` of the general hydrogen radial function. -/
def norm89 (n ℓ : ℕ) (a : ℝ) : ℝ :=
  Real.sqrt ((2 / ((n : ℝ) * a)) ^ 3 * ((n - ℓ - 1).factorial : ℝ)
    / (2 * (n : ℝ) * ((n + ℓ).factorial : ℝ)))

/-- Griffiths Eq. (4.89): the radial part of `ψ_{nℓm}`,
`√((2/na)³ (n−ℓ−1)!/(2n(n+ℓ)!)) e^{−r/na} (2r/na)^ℓ L^{2ℓ+1}_{n−ℓ−1}(2r/na)`. -/
def radial89 (n ℓ : ℕ) (a r : ℝ) : ℝ :=
  norm89 n ℓ a * Real.exp (-(r / ((n : ℝ) * a))) * (2 * r / ((n : ℝ) * a)) ^ ℓ
    * assocLaguerre (2 * ℓ + 1) (n - ℓ - 1) (2 * r / ((n : ℝ) * a))

/-- `√X = Y` when `X = Y²` and `Y ≥ 0` (used to identify the constants of Eq. 4.89). -/
lemma norm89_eq (n ℓ : ℕ) (a Y : ℝ) (hY : 0 ≤ Y)
    (h : (2 / ((n : ℝ) * a)) ^ 3 * ((n - ℓ - 1).factorial : ℝ)
      / (2 * (n : ℝ) * ((n + ℓ).factorial : ℝ)) = Y ^ 2) :
    norm89 n ℓ a = Y := by
  unfold norm89
  rw [h]
  exact Real.sqrt_sq hY

/-- Griffiths Eq. (4.89) for `(n,ℓ) = (1,0)` reproduces the ground state `R₁₀`. -/
theorem radial89_1_0 (a r : ℝ) (ha : 0 < a) : radial89 1 0 a r = R10 a r := by
  have hn : norm89 1 0 a = 2 / Real.sqrt a / a := by
    apply norm89_eq 1 0 a _ (by positivity)
    have h2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    norm_num [Nat.factorial, div_pow, h2]
    field_simp
    ring
  unfold radial89 R10
  rw [hn]
  norm_num [assocLaguerre, Finset.sum_range_succ, Nat.choose]

/-- Griffiths Eq. (4.89) for `(n,ℓ) = (2,0)` reproduces `R₂₀` (Table 4.7). -/
theorem radial89_2_0 (a r : ℝ) (ha : 0 < a) : radial89 2 0 a r = R20 a r := by
  have hn : norm89 2 0 a = 1 / (2 * Real.sqrt 2 * (a * Real.sqrt a)) := by
    apply norm89_eq 2 0 a _ (by positivity)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2a : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    norm_num [Nat.factorial, div_pow, mul_pow, h2, h2a]
    field_simp
    try ring
  unfold radial89 R20
  rw [hn]
  have hL : assocLaguerre 1 1 (2 * r / (((2 : ℕ) : ℝ) * a)) = 2 - r / a := by
    rw [(assoc_table_456 _).1]
    congr 1
    field_simp
    ring
  rw [hL]
  norm_num
  field_simp
  try ring

/-- Griffiths Eq. (4.89) for `(n,ℓ) = (2,1)` reproduces `R₂₁` (Table 4.7). -/
theorem radial89_2_1 (a r : ℝ) (ha : 0 < a) : radial89 2 1 a r = R21 a r := by
  have hn : norm89 2 1 a = 1 / (2 * Real.sqrt 6 * (a * Real.sqrt a)) := by
    apply norm89_eq 2 1 a _ (by positivity)
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h2a : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    norm_num [Nat.factorial, div_pow, mul_pow, h6, h2a]
    field_simp
    try ring
  unfold radial89 R21
  rw [hn]
  norm_num [assocLaguerre, Finset.sum_range_succ, Nat.choose]
  field_simp
  try ring

/-- Griffiths Eq. (4.90) (radial part, special case): `∫₀^∞ R₁₀ R₂₀ r² dr = 0`, the
orthogonality of the `n = 1` and `n = 2` (`ℓ = 0`) radial functions. -/
theorem orth_R10_R20 (a : ℝ) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), R10 a r * R20 a r * r ^ 2 = 0 := by
  have hfun : (fun r : ℝ => R10 a r * R20 a r * r ^ 2)
      = fun r => (0 + 0 * r + (2 / Real.sqrt a / a * (1 / (Real.sqrt 2 * (a * Real.sqrt a))))
          * r ^ 2 + (2 / Real.sqrt a / a * (1 / (Real.sqrt 2 * (a * Real.sqrt a)))
          * (-(1 / (2 * a)))) * r ^ 3 + 0 * r ^ 4) * Real.exp (-((3 / (2 * a)) * r)) := by
    funext r
    have h : Real.exp (-(r / a)) * Real.exp (-(r / (2 * a)))
        = Real.exp (-((3 / (2 * a)) * r)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold R10 R20
    linear_combination (2 / Real.sqrt a / a * (1 / (Real.sqrt 2 * (a * Real.sqrt a)))
      * (1 - r / (2 * a)) * r ^ 2) * h
  rw [hfun, integral_poly_mul_exp (by positivity)]
  field_simp
  ring

/-- Griffiths Eq. (4.90) (general statement, not formalised): the radial functions of Eq. (4.89)
satisfy `∫₀^∞ R_{nℓ} R_{n'ℓ} r² dr = δ_{nn'}` for `ℓ < n, n'`; the full orthogonality of Eq. (4.90)
also needs the orthogonality of the spherical harmonics `Y_ℓ^m`, which is not formalised here. -/
def eq490_radial_statement : Prop :=
  ∀ n n' ℓ : ℕ, ℓ < n → ℓ < n' → ∀ a : ℝ, 0 < a →
    ∫ r in Ioi (0 : ℝ), radial89 n ℓ a r * radial89 n' ℓ a r * r ^ 2
      = if n = n' then 1 else 0

/-! ## Remaining items: the large-`j` limit (Eq. 4.64), numerical ⟨V⟩, and claim statements -/

/-- Griffiths Eq. (4.64) (the `≈` in the large-`j` recursion): the ratio of the exact recursion
coefficient (4.63) to `2/(j+1)` tends to `1` as `j → ∞`. -/
theorem ratio_464_tendsto_one (ℓ : ℕ) (ρ0 : ℝ) :
    Tendsto (fun j : ℕ => ((2 * ((j : ℝ) + ℓ + 1) - ρ0)
        / (((j : ℝ) + 1) * ((j : ℝ) + 2 * ℓ + 2))) / (2 / ((j : ℝ) + 1)))
      atTop (nhds 1) := by
  have hf : (fun j : ℕ => ((2 * ((j : ℝ) + ℓ + 1) - ρ0)
        / (((j : ℝ) + 1) * ((j : ℝ) + 2 * ℓ + 2))) / (2 / ((j : ℝ) + 1)))
      = fun j : ℕ => 1 - (2 * (ℓ : ℝ) + 2 + ρ0) / (2 * ((j : ℝ) + 2 * ℓ + 2)) := by
    funext j
    have h1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((j : ℝ) + 2 * ℓ + 2) ≠ 0 := by positivity
    field_simp
    ring
  rw [hf]
  have hlim : Tendsto (fun j : ℕ => (2 * (ℓ : ℝ) + 2 + ρ0) / (2 * ((j : ℝ) + 2 * ℓ + 2)))
      atTop (nhds 0) := by
    apply Tendsto.div_atTop tendsto_const_nhds
    apply Tendsto.const_mul_atTop (by norm_num)
    refine Filter.tendsto_atTop_add_const_right _ _ ?_
    refine Filter.tendsto_atTop_add_const_right _ _ ?_
    exact tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub hlim
  simpa using h

/-- Griffiths Problem 4.18(b) (numerical value): `⟨V⟩ = 2E₂ ≈ −6.8 eV`. -/
theorem V_numeric :
    (-6.82 : ℝ) < 2 * bohrEnergy 9.109e-31 1.602e-19 8.854e-12 1.054573e-34 2 / 1.602e-19
    ∧ 2 * bohrEnergy 9.109e-31 1.602e-19 8.854e-12 1.054573e-34 2 / 1.602e-19 < -6.78 := by
  rw [mul_div_assoc]
  have h := E2_numeric
  constructor <;> linarith [h.1, h.2]

/-- Griffiths Problem 4.15(b),(c) (statement only): for the ground state, `⟨x⟩ = 0` and
`⟨x²⟩ = a²` (with `⟨x²⟩ = ⟨r²⟩/3`), evaluated with the defining iterated integral
`expect3_radial_angular` (`|ψ₁₀₀|² = R₁₀² Y₀₀²`). Not proved: the angular integrals are
not yet discharged. -/
def problem415b_statement (a : ℝ) : Prop :=
  expect3_radial_angular (fun r => R10 a r ^ 2) (fun _ _ => Y00 ^ 2)
      (fun r θ φ => r * Real.sin θ * Real.cos φ) = 0
  ∧ expect3_radial_angular (fun r => R10 a r ^ 2) (fun _ _ => Y00 ^ 2)
      (fun r θ φ => (r * Real.sin θ * Real.cos φ) ^ 2) = a ^ 2

/-- Griffiths Problem 4.15(c) (defining integral only): `⟨x²⟩` in the state `ψ₂₁₁`, with
`|ψ₂₁₁|² = R₂₁² |Y₁¹|²` and `|Y₁¹|² = (3/8π) sin²θ`. The book asks for this value; no closed
form is claimed here. -/
def problem415c_expectation (a : ℝ) : ℝ :=
  expect3_radial_angular (fun r => R21 a r ^ 2) (fun θ _ => 3 / (8 * π) * Real.sin θ ^ 2)
    (fun r θ φ => (r * Real.sin θ * Real.cos φ) ^ 2)

/-- Griffiths Table 4.2 / Problem 4.13: normalisation of the angular functions (statement only,
not yet proved): `∫∫ |Y|² sin θ dθ dφ = 1` for `Y₀₀`, `Y₁⁰`, `Y₁¹`, `Y₁⁻¹`. -/
def sph_norm_statement : Prop :=
  (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, Y00 ^ 2 * Real.sin θ) = 1
  ∧ (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, Y10 θ ^ 2 * Real.sin θ) = 1
  ∧ (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, ‖Y11 θ φ‖ ^ 2 * Real.sin θ) = 1
  ∧ (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, ‖Y1m1 θ φ‖ ^ 2 * Real.sin θ) = 1

end Griffiths.Ch4
