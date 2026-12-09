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

end Griffiths.Ch4
