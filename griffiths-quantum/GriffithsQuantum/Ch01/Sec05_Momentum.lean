import Mathlib
import GriffithsQuantum.Core.Basic

/-!
# Section 1.5 — Momentum (Griffiths & Schroeter, *Introduction to Quantum
Mechanics*, 3rd ed., pp. 16–18), with Problems 1.6–1.8

This file formalises the definitions of expectation values of position and
momentum, the "sandwich" recipe for dynamical variables, the time derivative of
`⟨x⟩` (which gives the momentum), and the Ehrenfest relation for `⟨p⟩`.

* Eq. (1.28): `⟨x⟩ = ∫ x |Ψ|² dx` (`expectX_eq_1_28`).
* Eq. (1.25): continuity equation in the bracket form (`eq_1_25_continuity`).
* Eq. (1.29): `d⟨x⟩/dt = ∫ x ∂|Ψ|²/∂t dx = (iħ/2m) ∫ x ∂/∂x[bracket] dx`
  (`eq_1_29_integrand` pointwise, `eq_1_29_ddt_expectX`).
* Eq. (1.30): one integration by parts, in complex form (`eq_1_30_ddt_expectX`) and in
  real-part form (`eq_1_30_ddt_expectX_re`, used in the proof of Eq. 1.31).
* Eq. (1.31): `d⟨x⟩/dt = −(iħ/m) ∫ Ψ* ∂Ψ/∂x dx` (`eq_1_31_ddt_expectX`).
* Eq. (1.32)–(1.33): `⟨v⟩ = d⟨x⟩/dt` and `⟨p⟩ = m d⟨x⟩/dt` (`eq_1_33_momentum`).
* Eq. (1.34)–(1.35): sandwich forms of `⟨x⟩` and `⟨p⟩` (`eq_1_34_position`,
  `eq_1_35_momentum`).
* Eq. (1.36): the general recipe `⟨Q(x,p)⟩ = ∫ Ψ* Q(x, −iħ∂/∂x) Ψ dx` (`expectOp`) for
  polynomial `Q` (`polyOp`, `expectOp_polyOp`), with the special cases `x` (`eq_1_36_position`),
  `p` (`eq_1_36_momentum`) and `p²/2m` (`eq_1_36_kinetic`).
* Eq. (1.37): kinetic energy `⟨T⟩ = −(ħ²/2m) ∫ Ψ* ∂²Ψ/∂x² dx` (`eq_1_37_kinetic`).
* Footnote 17: integration by parts on an interval (`footnote17_integration_by_parts`).
* Problem 1.6 is a discursive question (skipped; see the coverage report).
* Problem 1.7 (Ehrenfest, Eq. 1.38): `d⟨p⟩/dt = −⟨∂V/∂x⟩` (`Problem1_7.ehrenfest_momentum`),
  its `|Ψ|²` form (`ehrenfest_momentum_normSq`) and the position form
  `m d⟨v⟩/dt = −∫ (∂V/∂x)|Ψ|²` (`ehrenfest_position`).
* Problem 1.8 (constant shift of `V`): phase factor `exp(−iV₀t/ħ)` (`problem1_8_phase`), and
  invariance of `⟨x⟩`, `⟨p⟩`, `⟨T⟩` (`problem1_8_expectX_invariant`,
  `problem1_8_momentum_invariant`, `problem1_8_kinetic_invariant`), summarised in
  `problem1_8_summary`.

Regularity. Where the book differentiates under the integral sign, uses Schwarz's
theorem for mixed partials, or drops boundary terms at `±∞`, these steps are explicit
hypotheses (`hdiff`, `hdiffP`, `hmix`, `hA`, `hK`, `hxJb`, `hGb`, …). No conclusion is
assumed.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace Griffiths.Ch1

open Quantum

/-! ## Part A. Definitions and sandwich forms (Eqs. 1.28, 1.34–1.37) -/

/-- Griffiths Eq. (1.28): `⟨x⟩ = ∫ x |Ψ(x,t)|² dx`. This is the Core definition
`Quantum.expectX`; the statement records that the two coincide. -/
theorem expectX_eq_1_28 (Ψ : ℝ → ℝ → ℂ) (t : ℝ) :
    expectX Ψ t = ∫ x, x * normSq (Ψ x t) := rfl

/-- Griffiths Eq. (1.34): `⟨x⟩ = ∫ Ψ* [x] Ψ dx`, the position operator `x̂ = x`
sandwiched between `Ψ*` and `Ψ`, equal to `⟨x⟩ = expectX` (Eq. 1.28) at time `0`.
Here `ψ` is the time slice `x ↦ Ψ(x,t)`; the wave function is `(y, _) ↦ ψ y`, so the
statement is time-independent. No integrability is needed. -/
theorem eq_1_34_position (ψ : ℝ → ℂ) :
    ∫ x, conj (ψ x) * xOp ψ x = ((expectX (fun y _ => ψ y) 0 : ℝ) : ℂ) := by
  rw [expectX_eq_1_28, ← integral_complex_ofReal]
  congr 1
  funext x
  rw [xOp]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  ring

/-- Griffiths Eq. (1.35): `⟨p⟩ = ∫ Ψ* [−iħ ∂/∂x] Ψ dx`, the momentum operator
`p̂ = −iħ ∂/∂x` sandwiched between `Ψ*` and `Ψ`. This agrees with the Core
definition `Quantum.expectP` (Griffiths Eq. 1.33). -/
theorem eq_1_35_momentum (ħ : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) :
    expectP ħ Ψ t = ∫ x, conj (Ψ x t) * pOp ħ (fun y => Ψ y t) x := rfl

/-- Griffiths Eq. (1.36) recipe: `⟨Q(x,p)⟩ = ∫ Ψ* Q(x, −iħ∂/∂x) Ψ dx`, for a
dynamical variable given as an operator `Qop` on functions of `x`. -/
def expectOp (Qop : (ℝ → ℂ) → (ℝ → ℂ)) (ψ : ℝ → ℂ) : ℂ :=
  ∫ x, conj (ψ x) * Qop ψ x

/-- Companion to Eq. (1.36) for a dynamical variable depending on `x` only (e.g. `V(x)`,
`x²`, `∂V/∂x`): `⟨f(x)⟩ = ∫ Ψ* f(x) Ψ dx = ∫ f(x) |Ψ|² dx`. No integrability is needed,
since both sides are integrals of pointwise-equal functions. -/
theorem expectOp_function (f : ℝ → ℝ) (ψ : ℝ → ℂ) :
    expectOp (fun φ x => (f x : ℂ) * φ x) ψ = ((∫ x, f x * normSq (ψ x) : ℝ) : ℂ) := by
  unfold expectOp
  rw [← integral_complex_ofReal]
  congr 1
  funext x
  show conj (ψ x) * ((f x : ℂ) * ψ x) = ((f x * normSq (ψ x) : ℝ) : ℂ)
  rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
  ring

/-- The momentum operator is `ℂ`-homogeneous: `p̂(c ψ) = c p̂ψ` (Griffiths Eq. 1.35
operator `−iħ ∂/∂x`). -/
theorem pOp_const_mul (ħ : ℝ) (c : ℂ) (ψ : ℝ → ℂ) :
    pOp ħ (fun x => c * ψ x) = fun x => c * pOp ħ ψ x := by
  funext x
  simp only [pOp]
  rw [deriv_const_mul_field]
  ring

/-- Griffiths Eqs. (1.36)–(1.37): the momentum operator squared is
`(−iħ ∂/∂x)² = −ħ² ∂²/∂x²`, so the kinetic energy `p²/2m` gives
`⟨T⟩ = −(ħ²/2m) ∫ Ψ* ∂²Ψ/∂x² dx`. -/
theorem eq_1_37_kinetic (ħ m : ℝ) (ψ : ℝ → ℂ) :
    expectOp (fun φ x => (1 / (2 * (m : ℂ))) * pOp ħ (pOp ħ φ) x) ψ
      = -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * ∫ x, conj (ψ x) * deriv (deriv ψ) x := by
  have hsq : ∀ x, pOp ħ (pOp ħ ψ) x = -((ħ : ℂ) ^ 2) * deriv (deriv ψ) x := by
    intro x
    have hinner : pOp ħ ψ = fun y => -I * ħ * deriv ψ y := rfl
    rw [pOp, hinner, deriv_const_mul_field]
    linear_combination (ħ : ℂ) ^ 2 * deriv (deriv ψ) x * Complex.I_sq
  unfold expectOp
  simp only [hsq]
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext x
  ring

/-! ### The general recipe, Eq. (1.36), for polynomial `Q(x,p)`

A polynomial dynamical variable `Q(x,p) = ∑_{a<N} ∑_{b<N} c_{ab} x^a p^b` is represented by
the operator `Q(x, −iħ∂/∂x)`, i.e. `x^a p^b ↦ x^a p̂^b` with `p̂ = −iħ∂/∂x`. Eq. (1.36) then
reads `⟨Q⟩ = ∫ Ψ* Q(x, −iħ∂/∂x) Ψ dx`. -/

/-- The `n`-th power `p̂ⁿ ψ` of the momentum operator (`p̂⁰ = 1`, `p̂^{n+1} = p̂ ∘ p̂ⁿ`). -/
def pPow (ħ : ℝ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, ψ => ψ
  | n + 1, ψ => pOp ħ (pPow ħ n ψ)

/-- The operator `Q(x, −iħ∂/∂x) ψ` of the polynomial `Q(x,p) = ∑_{a<N} ∑_{b<N} c a b · x^a p^b`
(Griffiths Eq. 1.36). -/
def polyOp (ħ : ℝ) (N : ℕ) (c : ℕ → ℕ → ℂ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun x => ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, c a b * ((x : ℂ) ^ a * pPow ħ b ψ x)

/-- Griffiths Eq. (1.36) for a polynomial `Q(x,p)`: `⟨Q⟩ = ∑ c_{ab} ∫ Ψ* x^a p̂^b Ψ dx`, the
expectation value being linear in `Q`. Hypothesis `hint`: each monomial integrand is integrable. -/
theorem expectOp_polyOp (ħ : ℝ) (N : ℕ) (c : ℕ → ℕ → ℂ) (ψ : ℝ → ℂ)
    (hint : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N,
      Integrable (fun x => conj (ψ x) * ((x : ℂ) ^ a * pPow ħ b ψ x))) :
    expectOp (polyOp ħ N c) ψ
      = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
          c a b * ∫ x, conj (ψ x) * ((x : ℂ) ^ a * pPow ħ b ψ x) := by
  unfold expectOp polyOp
  have hexp : ∀ x, conj (ψ x) * (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
      c a b * ((x : ℂ) ^ a * pPow ħ b ψ x))
      = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
          c a b * (conj (ψ x) * ((x : ℂ) ^ a * pPow ħ b ψ x)) := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [hexp]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [integral_const_mul]
    · intro b hb
      exact (hint a ha b hb).const_mul _
  · intro a ha
    exact integrable_finsetSum _ fun b hb => (hint a ha b hb).const_mul _

/-- Eq. (1.36) with `Q = x` (the position operator, Eq. 1.34): the monomial table
`c 1 0 = 1`, all other coefficients zero, gives `⟨x⟩ = ∫ Ψ* x Ψ dx`. No integrability needed:
the integrands agree pointwise. -/
theorem eq_1_36_position (ħ : ℝ) (ψ : ℝ → ℂ) :
    expectOp (polyOp ħ 2 (fun a b => if a = 1 ∧ b = 0 then 1 else 0)) ψ
      = expectOp xOp ψ := by
  unfold expectOp polyOp
  congr 1
  funext x
  simp [pPow, xOp, Finset.sum_range_succ]

/-- Eq. (1.36) with `Q = p` (Eq. 1.35): `c 0 1 = 1` gives `⟨p⟩ = ∫ Ψ* (−iħ∂/∂x) Ψ dx`. -/
theorem eq_1_36_momentum (ħ : ℝ) (ψ : ℝ → ℂ) :
    expectOp (polyOp ħ 2 (fun a b => if a = 0 ∧ b = 1 then 1 else 0)) ψ
      = expectOp (pOp ħ) ψ := by
  unfold expectOp polyOp
  congr 1
  funext x
  simp [pPow, Finset.sum_range_succ]

/-- Eq. (1.36) with `Q = p²/2m` (Eq. 1.37): `c 0 2 = 1/(2m)` gives the kinetic-energy operator
`(1/2m) p̂²`. -/
theorem eq_1_36_kinetic (ħ m : ℝ) (ψ : ℝ → ℂ) :
    expectOp (polyOp ħ 3 (fun a b => if a = 0 ∧ b = 2 then 1 / (2 * (m : ℂ)) else 0)) ψ
      = expectOp (fun φ x => (1 / (2 * (m : ℂ))) * pOp ħ (pOp ħ φ) x) ψ := by
  unfold expectOp polyOp
  congr 1
  funext x
  simp [pPow, Finset.sum_range_succ]

/-- Classical input to Griffiths Eq. (1.37): with `p = m v`, the kinetic energy
`T = ½ m v²` equals `p²/2m`. -/
theorem kinetic_eq_p_sq (m v : ℝ) (hm : m ≠ 0) :
    (1 / 2) * m * v ^ 2 = (m * v) ^ 2 / (2 * m) := by
  field_simp

/-! ## Footnote 17: integration by parts on an interval -/

/-- Griffiths footnote 17: `∫ₐᵇ f (dg/dx) dx = [f g]ₐᵇ − ∫ₐᵇ (df/dx) g dx`, for
functions with continuous (interval-integrable) derivatives. -/
theorem footnote17_integration_by_parts (f g f' g' : ℝ → ℂ) (a b : ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hf' : IntervalIntegrable f' volume a b) (hg' : IntervalIntegrable g' volume a b) :
    ∫ x in a..b, f x * g' x = f b * g b - f a * g a - ∫ x in a..b, f' x * g x :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hf x) (fun x _ => hg x) hf' hg'

/-! ## Problem 1.8: a constant added to the potential -/
namespace Problem1_8


/-- The phase factor `exp(−i V₀ t/ħ)` of Griffiths Problem 1.8. -/
def shiftPhase (ħ V0 t : ℝ) : ℂ := exp (-I * V0 * t / ħ)

/-- `|exp(−i V₀ t/ħ)|² = 1` for real `ħ, V₀, t`. -/
theorem shiftPhase_conj_mul (ħ V0 t : ℝ) :
    conj (shiftPhase ħ V0 t) * shiftPhase ħ V0 t = 1 := by
  have h : shiftPhase ħ V0 t = exp (((-(V0 * t / ħ)) : ℝ) * I) := by
    unfold shiftPhase
    congr 1
    push_cast
    ring
  rw [h, ← Complex.exp_conj, ← Complex.exp_add]
  have : conj (((-(V0 * t / ħ)) : ℝ) * I) + ((-(V0 * t / ħ)) : ℝ) * I = 0 := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [this, Complex.exp_zero]

/-- The phase factor has derivative `(−iV₀/ħ) exp(−iV₀t/ħ)` in `t`. -/
theorem shiftPhase_hasDerivAt (ħ V0 t : ℝ) :
    HasDerivAt (fun s : ℝ => shiftPhase ħ V0 s)
      ((-I * V0 / ħ) * shiftPhase ħ V0 t) t := by
  have hl : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h2 := (hl.const_mul (-I * (V0 : ℂ) / (ħ : ℂ))).cexp
  have hfun : (fun s : ℝ => shiftPhase ħ V0 s)
      = fun s : ℝ => exp ((-I * (V0 : ℂ) / (ħ : ℂ)) * (s : ℂ)) := by
    funext s
    unfold shiftPhase
    congr 1
    ring
  have hval : shiftPhase ħ V0 t = exp ((-I * (V0 : ℂ) / (ħ : ℂ)) * (t : ℂ)) := by
    unfold shiftPhase
    congr 1
    ring
  rw [hfun, hval]
  convert h2 using 1
  ring

/-- Griffiths Problem 1.8 (phase factor): if `Ψ` solves the Schrödinger equation with
potential `V`, then `exp(−iV₀t/ħ) Ψ` solves it with potential `V + V₀`. -/
theorem problem1_8_phase (ħ m V0 : ℝ) (hħ : ħ ≠ 0) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ)
    (hS : SchrodingerEq ħ m V Ψ)
    (hdt : ∀ x t, DifferentiableAt ℝ (fun s => Ψ x s) t) :
    SchrodingerEq ħ m (fun x t => V x t + V0)
      (fun x t => shiftPhase ħ V0 t * Ψ x t) := by
  intro x t
  have hpt : pdt (fun a b => shiftPhase ħ V0 b * Ψ a b) x t
      = (-I * V0 / ħ) * shiftPhase ħ V0 t * Ψ x t
        + shiftPhase ħ V0 t * pdt Ψ x t := by
    have hd : HasDerivAt (fun s => shiftPhase ħ V0 s * Ψ x s)
        ((-I * V0 / ħ) * shiftPhase ħ V0 t * Ψ x t
          + shiftPhase ħ V0 t * deriv (fun s => Ψ x s) t) t :=
      (shiftPhase_hasDerivAt ħ V0 t).mul (hdt x t).hasDerivAt
    show deriv (fun s => shiftPhase ħ V0 s * Ψ x s) t = _
    rw [hd.deriv]
    simp only [pdt]
  have hx1 : ∀ y, pdx (fun a b => shiftPhase ħ V0 b * Ψ a b) y t
      = shiftPhase ħ V0 t * pdx Ψ y t := by
    intro y
    show deriv (fun z => shiftPhase ħ V0 t * Ψ z t) y = _
    exact deriv_const_mul_field _
  have hx2 : pdx2 (fun a b => shiftPhase ħ V0 b * Ψ a b) x t
      = shiftPhase ħ V0 t * pdx2 Ψ x t := by
    unfold pdx2
    simp only [hx1]
    exact deriv_const_mul_field _
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hħinv : (ħ : ℂ) * (ħ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hħc
  have hk : (I : ℂ) * ħ * (-I * V0 / ħ) = V0 := by
    linear_combination (-(V0 : ℂ) * (ħ : ℂ) * (ħ : ℂ)⁻¹) * Complex.I_sq + (V0 : ℂ) * hħinv
  have hS' := hS x t
  show I * ħ * pdt (fun a b => shiftPhase ħ V0 b * Ψ a b) x t
      = -((ħ : ℂ) ^ 2 / (2 * m)) * pdx2 (fun a b => shiftPhase ħ V0 b * Ψ a b) x t
        + (((V x t + V0 : ℝ)) : ℂ) * (shiftPhase ħ V0 t * Ψ x t)
  rw [hpt, hx2]
  push_cast
  linear_combination (shiftPhase ħ V0 t) * hS' + (shiftPhase ħ V0 t * Ψ x t) * hk

/-- Griffiths Problem 1.8 (effect on expectation values): multiplying the state by a
constant phase `c` with `|c| = 1` leaves `⟨Q⟩` unchanged, for any operator `Q̂` that is
homogeneous under constant multiples (in particular `x̂`, `p̂`, `T̂`). -/
theorem problem1_8_expect_invariant (Qop : (ℝ → ℂ) → (ℝ → ℂ))
    (hQ : ∀ (c : ℂ) (ψ : ℝ → ℂ), Qop (fun x => c * ψ x) = fun x => c * Qop ψ x)
    (c : ℂ) (hc : conj c * c = 1) (ψ : ℝ → ℂ) :
    expectOp Qop (fun x => c * ψ x) = expectOp Qop ψ := by
  unfold expectOp
  congr 1
  funext x
  rw [hQ c ψ]
  simp only [map_mul]
  linear_combination (conj (ψ x) * Qop ψ x) * hc

/-- Griffiths Problem 1.8: for the constant-shifted potential, the expectation value of
momentum is unchanged, `⟨p⟩ = ∫ Ψ* (−iħ∂/∂x) Ψ dx` is the same for `e^{−iV₀t/ħ}Ψ`. -/
theorem problem1_8_momentum_invariant (ħ V0 : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) :
    expectP ħ (fun a b => shiftPhase ħ V0 b * Ψ a b) t = expectP ħ Ψ t := by
  have key := problem1_8_expect_invariant (pOp ħ) (fun c ψ => pOp_const_mul ħ c ψ)
    (shiftPhase ħ V0 t) (shiftPhase_conj_mul ħ V0 t) (fun y => Ψ y t)
  show expectOp (pOp ħ) (fun y => shiftPhase ħ V0 t * Ψ y t) = expectOp (pOp ħ) (fun y => Ψ y t)
  exact key

/-- `|e^{−iV₀t/ħ}|² = 1` in `normSq` form. -/
theorem shiftPhase_normSq (ħ V0 t : ℝ) : normSq (shiftPhase ħ V0 t) = 1 := by
  have h := shiftPhase_conj_mul ħ V0 t
  rw [← Complex.normSq_eq_conj_mul_self] at h
  exact_mod_cast h

/-- Problem 1.8, effect on `⟨x⟩`: `⟨x⟩ = ∫ x |Ψ|² dx` (Eq. 1.28) is unchanged by the phase
`e^{−iV₀t/ħ}`, since the phase has modulus one. -/
theorem problem1_8_expectX_invariant (ħ V0 : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) :
    expectX (fun a b => shiftPhase ħ V0 b * Ψ a b) t = expectX Ψ t := by
  unfold expectX probDensity
  congr 1
  funext x
  simp only [Complex.normSq_mul, shiftPhase_normSq, one_mul]

/-- The kinetic-energy operator `(1/2m) p̂²` of Eq. (1.37), as a function of `ψ`. -/
def kineticOp (ħ m : ℝ) (φ : ℝ → ℂ) : ℝ → ℂ :=
  fun x => (1 / (2 * (m : ℂ))) * pOp ħ (pOp ħ φ) x

/-- The kinetic-energy operator is `ℂ`-homogeneous. -/
theorem kineticOp_const_mul (ħ m : ℝ) (c : ℂ) (ψ : ℝ → ℂ) :
    kineticOp ħ m (fun x => c * ψ x) = fun x => c * kineticOp ħ m ψ x := by
  funext x
  simp only [kineticOp, pOp_const_mul]
  ring

/-- Problem 1.8, effect on `⟨T⟩` (Eq. 1.37): the phase `e^{−iV₀t/ħ}` leaves `⟨T⟩` unchanged. -/
theorem problem1_8_kinetic_invariant (ħ m V0 : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) :
    expectOp (kineticOp ħ m) (fun x => shiftPhase ħ V0 t * Ψ x t)
      = expectOp (kineticOp ħ m) (fun x => Ψ x t) :=
  problem1_8_expect_invariant (kineticOp ħ m) (kineticOp_const_mul ħ m)
    (shiftPhase ħ V0 t) (shiftPhase_conj_mul ħ V0 t) (fun x => Ψ x t)

/-- Griffiths Problem 1.8, summary. If `Ψ` solves the Schrödinger equation with potential `V`,
then `e^{−iV₀t/ħ} Ψ` solves it with potential `V + V₀` (phase factor), and at every time it has the
same `⟨x⟩`, `⟨p⟩` and `⟨T⟩` as `Ψ`. -/
theorem problem1_8_summary (ħ m V0 : ℝ) (hħ : ħ ≠ 0) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ)
    (hS : SchrodingerEq ħ m V Ψ) (hdt : ∀ x t, DifferentiableAt ℝ (fun s => Ψ x s) t) :
    SchrodingerEq ħ m (fun x t => V x t + V0) (fun x t => shiftPhase ħ V0 t * Ψ x t) ∧
    ∀ t, expectX (fun a b => shiftPhase ħ V0 b * Ψ a b) t = expectX Ψ t ∧
      expectP ħ (fun a b => shiftPhase ħ V0 b * Ψ a b) t = expectP ħ Ψ t ∧
      expectOp (kineticOp ħ m) (fun x => shiftPhase ħ V0 t * Ψ x t)
        = expectOp (kineticOp ħ m) (fun x => Ψ x t) :=
  ⟨problem1_8_phase ħ m V0 hħ V Ψ hS hdt, fun t =>
    ⟨problem1_8_expectX_invariant ħ V0 Ψ t, problem1_8_momentum_invariant ħ V0 Ψ t,
      problem1_8_kinetic_invariant ħ m V0 Ψ t⟩⟩

end Problem1_8

/-! ## Part B. The time derivative of `⟨x⟩` (Eqs. 1.25, 1.29–1.31) -/

/-- The bracket `Ψ* ∂Ψ/∂x − (∂Ψ/∂x)* Ψ` appearing in Griffiths Eqs. (1.25), (1.26) and
(1.30). -/
def griffithsBracket (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  conj (Ψ x t) * pdx Ψ x t - conj (pdx Ψ x t) * Ψ x t

/-- Real part of a complex-differentiable path is differentiable, with derivative the real
part of the derivative. -/
theorem hasDerivAt_re_path {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun y => (g y).re) g'.re x := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  convert this using 1
  · funext y
    simp
  · simp

/-- The probability current `J = (iħ/2m)(Ψ ∂Ψ*/∂x − Ψ* ∂Ψ/∂x)` (Core `probCurrent`) written
through the bracket of Eq. (1.26): `J = −Re[(iħ/2m) (Ψ* ∂Ψ/∂x − ∂Ψ*/∂x Ψ)]`. -/
theorem probCurrent_eq_neg (ħ m : ℝ) (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    probCurrent ħ m Ψ x t = -((I * ħ / (2 * m)) * griffithsBracket Ψ x t).re := by
  unfold probCurrent griffithsBracket
  rw [← Complex.neg_re]
  congr 1
  ring

/-- The bracket of Eq. (1.26) is differentiable in `x` when `Ψ` is `C²` in `x`. -/
theorem griffithsBracket_hasDerivAt {Ψ : ℝ → ℝ → ℂ} {t : ℝ}
    (hC : ContDiff ℝ 2 (fun y => Ψ y t)) (x : ℝ) :
    HasDerivAt (fun y => griffithsBracket Ψ y t)
      (conj (Ψ x t) * pdx2 Ψ x t - conj (pdx2 Ψ x t) * Ψ x t) x := by
  have hd1 : Differentiable ℝ (fun y => Ψ y t) := hC.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv (fun y => Ψ y t)) :=
    (hC.deriv' (n := 1)).differentiable (by norm_num)
  have hA : HasDerivAt (fun y => Ψ y t) (pdx Ψ x t) x := (hd1 x).hasDerivAt
  have hB : HasDerivAt (fun y => pdx Ψ y t) (pdx2 Ψ x t) x := (hd2 x).hasDerivAt
  have hAc : HasDerivAt (fun y => conj (Ψ y t)) (conj (pdx Ψ x t)) x := hA.star
  have hBc : HasDerivAt (fun y => conj (pdx Ψ y t)) (conj (pdx2 Ψ x t)) x := hB.star
  have h := (hAc.mul hB).sub (hBc.mul hA)
  exact h.congr_deriv (by ring)

/-- Real-part derivative of the probability current `J(x,t)` in `x`. -/
theorem probCurrent_hasDerivAt {ħ m : ℝ} {Ψ : ℝ → ℝ → ℂ} {t : ℝ}
    (hC : ContDiff ℝ 2 (fun y => Ψ y t)) (x : ℝ) :
    HasDerivAt (fun y => probCurrent ħ m Ψ y t)
      (-((I * ħ / (2 * m)) *
        (conj (Ψ x t) * pdx2 Ψ x t - conj (pdx2 Ψ x t) * Ψ x t)).re) x := by
  have h := (hasDerivAt_re_path
    ((griffithsBracket_hasDerivAt hC x).const_mul (I * ħ / (2 * m)))).neg
  have hfun : (fun y => probCurrent ħ m Ψ y t)
      = fun y => -((I * ħ / (2 * m)) * griffithsBracket Ψ y t).re :=
    funext fun y => probCurrent_eq_neg ħ m Ψ y t
  rw [hfun]
  exact h

/-- Griffiths Eq. (1.25): `∂|Ψ|²/∂t = ∂/∂x [ (iħ/2m)(Ψ* ∂Ψ/∂x − ∂Ψ*/∂x Ψ) ]`, the
continuity equation for a solution of the Schrödinger equation (Core
`continuity_equation`, written with the bracket of Eq. 1.26). -/
theorem eq_1_25_continuity {ħ m : ℝ} {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ}
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : SchrodingerEq ħ m V Ψ)
    (hC : ∀ t, ContDiff ℝ 2 (fun y => Ψ y t))
    (hdt : ∀ x t, DifferentiableAt ℝ (fun s => Ψ x s) t) (x t : ℝ) :
    deriv (fun s => probDensity Ψ x s) t
      = deriv (fun y => ((I * ħ / (2 * m)) * griffithsBracket Ψ y t).re) x := by
  have hfun : (fun y => probCurrent ħ m Ψ y t)
      = fun y => -((I * ħ / (2 * m)) * griffithsBracket Ψ y t).re :=
    funext fun y => probCurrent_eq_neg ħ m Ψ y t
  have hn : deriv (fun y => -((I * ħ / (2 * m)) * griffithsBracket Ψ y t).re) x
      = -deriv (fun y => ((I * ħ / (2 * m)) * griffithsBracket Ψ y t).re) x := deriv.neg
  rw [(continuity_equation hħ hm hS hC hdt x t).deriv, hfun, hn, neg_neg]

/-- The bracket of Eq. (1.26) is purely imaginary: `conj [Ψ*∂Ψ/∂x − (∂Ψ/∂x)*Ψ] = −[…]`. -/
theorem griffithsBracket_conj (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    conj (griffithsBracket Ψ x t) = -griffithsBracket Ψ x t := by
  unfold griffithsBracket
  simp only [map_sub, map_mul, Complex.conj_conj]
  ring

/-- For a purely imaginary `z` (`conj z = −z`), the number `(iħ/2m) z` is real. -/
theorem iħ_mul_imag_re (ħ m : ℝ) (z : ℂ) (hz : conj z = -z) :
    (((I * ħ / (2 * m)) * z).re : ℂ) = (I * ħ / (2 * m)) * z := by
  have hc : conj (I * ħ / (2 * m)) = -(I * ħ / (2 * m)) := by
    simp only [map_div₀, map_mul, Complex.conj_I, map_ofNat, Complex.conj_ofReal]
    ring
  have hr : conj ((I * ħ / (2 * m)) * z) = (I * ħ / (2 * m)) * z := by
    rw [map_mul, hc, hz]
    ring
  exact Complex.conj_eq_iff_re.mp hr

/-- Pointwise form of Eq. (1.29): the time derivative of `|Ψ|²` at fixed `x` equals
`(iħ/2m) ∂/∂x [Ψ* ∂Ψ/∂x − (∂Ψ/∂x)* Ψ]`. This is the continuity equation (Eq. 1.25) with the
real part removed: the bracket times `iħ/2m` is real, so its real part is itself. -/
theorem eq_1_29_integrand {ħ m : ℝ} {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ}
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : SchrodingerEq ħ m V Ψ)
    (hC : ∀ t, ContDiff ℝ 2 (fun y => Ψ y t))
    (hdt : ∀ x t, DifferentiableAt ℝ (fun s => Ψ x s) t) (x t : ℝ) :
    ((deriv (fun s => probDensity Ψ x s) t : ℝ) : ℂ)
      = (I * ħ / (2 * m)) * deriv (fun y => griffithsBracket Ψ y t) x := by
  have hD := griffithsBracket_hasDerivAt (hC t) x
  have hg := hD.const_mul (I * ħ / (2 * m))
  rw [eq_1_25_continuity hħ hm hS hC hdt x t, (hasDerivAt_re_path hg).deriv, hD.deriv]
  apply iħ_mul_imag_re ħ m
  simp only [map_sub, map_mul, Complex.conj_conj]
  ring

/-- Griffiths Eq. (1.29): `d⟨x⟩/dt = ∫ x ∂|Ψ|²/∂t dx = (iħ/2m) ∫ x ∂/∂x[Ψ* ∂Ψ/∂x − (∂Ψ/∂x)* Ψ] dx`.
The first equality is differentiation under the integral sign, taken as the hypothesis `hdiff`;
the second is the continuity equation (Eq. 1.25) and needs no integrability. -/
theorem eq_1_29_ddt_expectX (ħ m : ℝ) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ)
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : SchrodingerEq ħ m V Ψ)
    (hC : ∀ t, ContDiff ℝ 2 (fun y => Ψ y t))
    (hdt : ∀ x t, DifferentiableAt ℝ (fun s => Ψ x s) t)
    (hdiff : ∀ t, HasDerivAt (fun s => expectX Ψ s)
      (∫ x, x * deriv (fun s => probDensity Ψ x s) t) t)
    (t : ℝ) :
    ((deriv (fun s => expectX Ψ s) t : ℝ) : ℂ)
      = ∫ x : ℝ, (x : ℂ) * ((I * ħ / (2 * m)) * deriv (fun y => griffithsBracket Ψ y t) x) := by
  rw [(hdiff t).deriv, ← integral_complex_ofReal]
  congr 1
  funext x
  rw [← eq_1_29_integrand hħ hm hS hC hdt x t]
  push_cast
  ring

/-- Griffiths Eq. (1.30) (real form): `d⟨x⟩/dt = −Re[(iħ/2m) ∫ (Ψ* ∂Ψ/∂x − ∂Ψ*/∂x Ψ) dx]`.
Obtained from Eq. (1.29) by inserting the continuity equation (Eq. 1.25) and
integrating by parts once; the boundary term `x J(x,t)` is assumed to vanish at `±∞`.
Regularity hypotheses: `hdiff` is differentiation under the integral sign (first equality
of Eq. 1.29); `hA`, `hK` are integrability of `Ψ* ∂Ψ/∂x` and its conjugate; `hxJ'`, `hxJb`
are integrability of `x ∂J/∂x` and vanishing of `xJ` at `±∞`. Used in `eq_1_30_ddt_expectX`. -/
theorem eq_1_30_ddt_expectX_re (ħ m : ℝ) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ)
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : SchrodingerEq ħ m V Ψ)
    (hC : ∀ t, ContDiff ℝ 2 (fun y => Ψ y t))
    (hdt : ∀ x t, DifferentiableAt ℝ (fun s => Ψ x s) t)
    (hdiff : ∀ t, HasDerivAt (fun s => expectX Ψ s)
      (∫ x, x * deriv (fun s => probDensity Ψ x s) t) t)
    (hA : ∀ t, Integrable (fun y => conj (Ψ y t) * pdx Ψ y t))
    (hK : ∀ t, Integrable (fun y => conj (pdx Ψ y t) * Ψ y t))
    (hxJ' : ∀ t, Integrable (fun y => y * deriv (fun z => probCurrent ħ m Ψ z t) y))
    (hxJb : ∀ t, Tendsto (fun y => y * probCurrent ħ m Ψ y t) atBot (𝓝 0) ∧
      Tendsto (fun y => y * probCurrent ħ m Ψ y t) atTop (𝓝 0))
    (t : ℝ) :
    deriv (fun s => expectX Ψ s) t
      = -((I * ħ / (2 * m)) * ∫ x, griffithsBracket Ψ x t).re := by
  have hCt := hC t
  have hJd : ∀ y, HasDerivAt (fun z => probCurrent ħ m Ψ z t)
      (deriv (fun z => probCurrent ħ m Ψ z t) y) y := fun y =>
    (probCurrent_hasDerivAt (ħ := ħ) (m := m) (Ψ := Ψ) (t := t) hCt y).differentiableAt.hasDerivAt
  have hP : Integrable (fun y => griffithsBracket Ψ y t) := (hA t).sub (hK t)
  have hfun : (fun y => probCurrent ħ m Ψ y t)
      = fun y => -((I * ħ / (2 * m)) * griffithsBracket Ψ y t).re :=
    funext fun y => probCurrent_eq_neg ħ m Ψ y t
  have hJint : Integrable (fun y => probCurrent ħ m Ψ y t) := by
    rw [hfun]
    exact ((hP.const_mul (I * ħ / (2 * m))).re).neg
  -- integration by parts on the boundary term `x J`
  have hIBP1 : ∫ x, x * deriv (fun z => probCurrent ħ m Ψ z t) x
      = 0 - 0 - ∫ x, (1 : ℝ) * probCurrent ħ m Ψ x t :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul (u := fun x : ℝ => x) (u' := fun _ => (1 : ℝ))
      (v := fun y => probCurrent ħ m Ψ y t)
      (v' := fun y => deriv (fun z => probCurrent ħ m Ψ z t) y)
      (fun x _ => hasDerivAt_id' x) (fun x _ => hJd x) (hxJ' t) (hJint.const_mul (1 : ℝ))
      (hxJb t).1 (hxJb t).2
  have hD : deriv (fun s => expectX Ψ s) t = ∫ x, probCurrent ħ m Ψ x t := by
    rw [(hdiff t).deriv]
    have h1 : (∫ x, x * deriv (fun s => probDensity Ψ x s) t)
        = ∫ x, -(x * deriv (fun z => probCurrent ħ m Ψ z t) x) := by
      congr 1
      funext x
      rw [(continuity_equation hħ hm hS hC hdt x t).deriv]
      ring
    rw [h1, MeasureTheory.integral_neg, hIBP1]
    simp only [one_mul, sub_zero, zero_sub, neg_neg]
  have hre : ∫ x, ((I * ħ / (2 * m)) * griffithsBracket Ψ x t).re
      = (∫ x, (I * ħ / (2 * m)) * griffithsBracket Ψ x t).re := by
    have h := integral_re (hP.const_mul (I * ħ / (2 * m)))
    simpa using h
  rw [hD, hfun, MeasureTheory.integral_neg, hre, MeasureTheory.integral_const_mul]

/-- Griffiths Eq. (1.30) (complex form, as printed): `d⟨x⟩/dt = −(iħ/2m) ∫ (Ψ* ∂Ψ/∂x − ∂Ψ*/∂x Ψ) dx`.
The right-hand side is real because the integral of the bracket is purely imaginary, so the
real-part form `eq_1_30_ddt_expectX_re` is the same number. Same hypotheses. -/
theorem eq_1_30_ddt_expectX (ħ m : ℝ) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ)
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : SchrodingerEq ħ m V Ψ)
    (hC : ∀ t, ContDiff ℝ 2 (fun y => Ψ y t))
    (hdt : ∀ x t, DifferentiableAt ℝ (fun s => Ψ x s) t)
    (hdiff : ∀ t, HasDerivAt (fun s => expectX Ψ s)
      (∫ x, x * deriv (fun s => probDensity Ψ x s) t) t)
    (hA : ∀ t, Integrable (fun y => conj (Ψ y t) * pdx Ψ y t))
    (hK : ∀ t, Integrable (fun y => conj (pdx Ψ y t) * Ψ y t))
    (hxJ' : ∀ t, Integrable (fun y => y * deriv (fun z => probCurrent ħ m Ψ z t) y))
    (hxJb : ∀ t, Tendsto (fun y => y * probCurrent ħ m Ψ y t) atBot (𝓝 0) ∧
      Tendsto (fun y => y * probCurrent ħ m Ψ y t) atTop (𝓝 0))
    (t : ℝ) :
    ((deriv (fun s => expectX Ψ s) t : ℝ) : ℂ)
      = -((I * ħ / (2 * m)) * ∫ x, griffithsBracket Ψ x t) := by
  have h := eq_1_30_ddt_expectX_re ħ m V Ψ hħ hm hS hC hdt hdiff hA hK hxJ' hxJb t
  have hB : conj (∫ x, griffithsBracket Ψ x t) = -∫ x, griffithsBracket Ψ x t := by
    rw [← integral_conj]
    simp only [griffithsBracket_conj]
    rw [MeasureTheory.integral_neg]
  have hre := iħ_mul_imag_re ħ m (∫ x, griffithsBracket Ψ x t) (by rw [hB])
  rw [h]
  push_cast
  rw [hre]

/-- Griffiths Eq. (1.31): `d⟨x⟩/dt = −(iħ/m) ∫ Ψ* (∂Ψ/∂x) dx`. This follows from
Eq. (1.30) by a second integration by parts, which drops the boundary term
`Ψ* Ψ` at `±∞`; the resulting integral is purely imaginary, so the real derivative equals
the complex expression. Hypotheses as in `eq_1_30_ddt_expectX`, plus `hρb`: `Ψ*Ψ → 0`
at `±∞`. -/
theorem eq_1_31_ddt_expectX (ħ m : ℝ) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ)
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : SchrodingerEq ħ m V Ψ)
    (hC : ∀ t, ContDiff ℝ 2 (fun y => Ψ y t))
    (hdt : ∀ x t, DifferentiableAt ℝ (fun s => Ψ x s) t)
    (hdiff : ∀ t, HasDerivAt (fun s => expectX Ψ s)
      (∫ x, x * deriv (fun s => probDensity Ψ x s) t) t)
    (hA : ∀ t, Integrable (fun y => conj (Ψ y t) * pdx Ψ y t))
    (hK : ∀ t, Integrable (fun y => conj (pdx Ψ y t) * Ψ y t))
    (hρb : ∀ t, Tendsto (fun y => conj (Ψ y t) * Ψ y t) atBot (𝓝 0) ∧
      Tendsto (fun y => conj (Ψ y t) * Ψ y t) atTop (𝓝 0))
    (hxJ' : ∀ t, Integrable (fun y => y * deriv (fun z => probCurrent ħ m Ψ z t) y))
    (hxJb : ∀ t, Tendsto (fun y => y * probCurrent ħ m Ψ y t) atBot (𝓝 0) ∧
      Tendsto (fun y => y * probCurrent ħ m Ψ y t) atTop (𝓝 0))
    (t : ℝ) :
    ((deriv (fun s => expectX Ψ s) t : ℝ) : ℂ)
      = -(I * ħ / m) * ∫ x, conj (Ψ x t) * pdx Ψ x t := by
  have h30 := eq_1_30_ddt_expectX_re ħ m V Ψ hħ hm hS hC hdt hdiff hA hK hxJ' hxJb t
  have hvd : ∀ x, HasDerivAt (fun y => Ψ y t) (pdx Ψ x t) x := fun x =>
    ((hC t).differentiable (by norm_num) x).hasDerivAt
  have hAc : ∀ x, HasDerivAt (fun y => conj (Ψ y t)) (conj (pdx Ψ x t)) x := fun x =>
    (hvd x).star
  -- second integration by parts: `∫ Ψ* Ψ' = −∫ Ψ*' Ψ`
  have hIBP2 : ∫ x, conj (Ψ x t) * pdx Ψ x t
      = 0 - 0 - ∫ x, conj (pdx Ψ x t) * Ψ x t :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul
      (u := fun y => conj (Ψ y t)) (u' := fun y => conj (pdx Ψ y t))
      (v := fun y => Ψ y t) (v' := fun y => pdx Ψ y t)
      (fun x _ => hAc x) (fun x _ => hvd x) (hA t) (hK t) (hρb t).1 (hρb t).2
  have hconj : conj (∫ x, conj (Ψ x t) * pdx Ψ x t) = ∫ x, conj (pdx Ψ x t) * Ψ x t := by
    rw [← integral_conj]
    congr 1
    funext x
    rw [map_mul, Complex.conj_conj]
    ring
  have hA0 : ∫ x, conj (Ψ x t) * pdx Ψ x t = -∫ x, conj (pdx Ψ x t) * Ψ x t := by
    rw [hIBP2]
    ring
  set A := ∫ x, conj (Ψ x t) * pdx Ψ x t with hAdef
  have hcA : conj A = -A := by
    rw [hconj, hA0, neg_neg]
  have hP2 : ∫ x, griffithsBracket Ψ x t = 2 * A := by
    have hsub : ∫ x, griffithsBracket Ψ x t
        = (∫ x, conj (Ψ x t) * pdx Ψ x t) - ∫ x, conj (pdx Ψ x t) * Ψ x t :=
      MeasureTheory.integral_sub (hA t) (hK t)
    rw [hsub, ← hAdef]
    linear_combination (-1 : ℂ) * hA0
  have hcI : conj ((I : ℂ) * ħ / m) = -(I * ħ / m) := by
    rw [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    ring
  have hz : conj ((I * ħ / m) * A) = (I * ħ / m) * A := by
    rw [map_mul, hcI, hcA]
    ring
  have hzre := Complex.conj_eq_iff_re.mp hz
  have hc2 : (I * ħ / (2 * m)) * (2 * A) = (I * ħ / m) * A := by
    ring
  rw [h30, hP2]
  push_cast
  rw [hc2, hzre]
  ring

/-- Griffiths Eq. (1.32): the expectation value of velocity is `⟨v⟩ = d⟨x⟩/dt`
(postulated in the book; here the definition). -/
def expectVelocity (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ := deriv (fun s => expectX Ψ s) t

/-- Griffiths Eq. (1.33): `⟨p⟩ = m d⟨x⟩/dt = −iħ ∫ Ψ* (∂Ψ/∂x) dx`. Hypotheses as in
`eq_1_31_ddt_expectX`. -/
theorem eq_1_33_momentum (ħ m : ℝ) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ)
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : SchrodingerEq ħ m V Ψ)
    (hC : ∀ t, ContDiff ℝ 2 (fun y => Ψ y t))
    (hdt : ∀ x t, DifferentiableAt ℝ (fun s => Ψ x s) t)
    (hdiff : ∀ t, HasDerivAt (fun s => expectX Ψ s)
      (∫ x, x * deriv (fun s => probDensity Ψ x s) t) t)
    (hA : ∀ t, Integrable (fun y => conj (Ψ y t) * pdx Ψ y t))
    (hK : ∀ t, Integrable (fun y => conj (pdx Ψ y t) * Ψ y t))
    (hρb : ∀ t, Tendsto (fun y => conj (Ψ y t) * Ψ y t) atBot (𝓝 0) ∧
      Tendsto (fun y => conj (Ψ y t) * Ψ y t) atTop (𝓝 0))
    (hxJ' : ∀ t, Integrable (fun y => y * deriv (fun z => probCurrent ħ m Ψ z t) y))
    (hxJb : ∀ t, Tendsto (fun y => y * probCurrent ħ m Ψ y t) atBot (𝓝 0) ∧
      Tendsto (fun y => y * probCurrent ħ m Ψ y t) atTop (𝓝 0))
    (t : ℝ) :
    (m : ℂ) * ((expectVelocity Ψ t : ℝ) : ℂ) = expectP ħ Ψ t := by
  have h31 := eq_1_31_ddt_expectX ħ m V Ψ hħ hm hS hC hdt hdiff hA hK hρb hxJ' hxJb t
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hint : ∫ x, conj (Ψ x t) * (-I * ħ * pdx Ψ x t)
      = (-I * ħ) * ∫ x, conj (Ψ x t) * pdx Ψ x t := by
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  unfold expectP
  unfold expectVelocity
  rw [hint, h31]
  field_simp

/-! ## Problem 1.6 (discursive; skipped as a question, with a supporting corollary)

Problem 1.6 asks why one cannot simply integrate `∂|Ψ|²/∂t` by parts in `t` to conclude
`d⟨x⟩/dt = 0`. We do not formalise the discursive answer. The corollary below shows the
conclusion is false in general: whenever `⟨p⟩ ≠ 0`, `d⟨x⟩/dt ≠ 0`, by Eq. (1.33). -/

/-- Supporting corollary for Problem 1.6: under the hypotheses of `eq_1_33_momentum`, if
`⟨p⟩ ≠ 0` at time `t` then `d⟨x⟩/dt ≠ 0` at `t`. -/
theorem problem1_6_ddt_expectX_ne_zero (ħ m : ℝ) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ)
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : SchrodingerEq ħ m V Ψ)
    (hC : ∀ t, ContDiff ℝ 2 (fun y => Ψ y t))
    (hdt : ∀ x t, DifferentiableAt ℝ (fun s => Ψ x s) t)
    (hdiff : ∀ t, HasDerivAt (fun s => expectX Ψ s)
      (∫ x, x * deriv (fun s => probDensity Ψ x s) t) t)
    (hA : ∀ t, Integrable (fun y => conj (Ψ y t) * pdx Ψ y t))
    (hK : ∀ t, Integrable (fun y => conj (pdx Ψ y t) * Ψ y t))
    (hρb : ∀ t, Tendsto (fun y => conj (Ψ y t) * Ψ y t) atBot (𝓝 0) ∧
      Tendsto (fun y => conj (Ψ y t) * Ψ y t) atTop (𝓝 0))
    (hxJ' : ∀ t, Integrable (fun y => y * deriv (fun z => probCurrent ħ m Ψ z t) y))
    (hxJb : ∀ t, Tendsto (fun y => y * probCurrent ħ m Ψ y t) atBot (𝓝 0) ∧
      Tendsto (fun y => y * probCurrent ħ m Ψ y t) atTop (𝓝 0))
    (t : ℝ) (hp : expectP ħ Ψ t ≠ 0) :
    deriv (fun s => expectX Ψ s) t ≠ 0 := by
  intro h0
  apply hp
  rw [← eq_1_33_momentum ħ m V Ψ hħ hm hS hC hdt hdiff hA hK hρb hxJ' hxJb t]
  unfold expectVelocity
  rw [h0]
  simp

/-! ## Problem 1.7: Ehrenfest's theorem for momentum (Eq. 1.38) -/

namespace Problem1_7

/-- The Schrödinger equation (Eq. 1.1) solved for `∂Ψ/∂t`:
`∂Ψ/∂t = (iħ/2m) ∂²Ψ/∂x² − (i/ħ) V Ψ`. Used in Problem 1.7; not itself Eq. (1.38). -/
theorem pdt_eq_schrodinger {ħ m : ℝ} {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ}
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : SchrodingerEq ħ m V Ψ) (y t : ℝ) :
    pdt Ψ y t = (I * ħ / (2 * m)) * pdx2 Ψ y t - (I / ħ) * (V y t : ℂ) * Ψ y t := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hħinv : (ħ : ℂ) * (ħ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hħc
  have hIħ : I * (ħ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hħc
  apply mul_left_cancel₀ hIħ
  have h := hS y t
  linear_combination h
    + (-(((ħ : ℂ) ^ 2) / (2 * (m : ℂ))) * pdx2 Ψ y t + (V y t : ℂ) * Ψ y t) * Complex.I_sq
    + ((V y t : ℂ) * Ψ y t * I ^ 2) * hħinv

/-- Derivative in `x` of the right-hand side of the Schrödinger solution above (uses
`Ψ ∈ C³` in `x` and differentiability of `V` in `x`). -/
theorem rhs_hasDerivAt {ħ m : ℝ} {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ} {t : ℝ}
    (hC3 : ContDiff ℝ 3 (fun y => Ψ y t)) (hVd : Differentiable ℝ (fun y => V y t)) (x : ℝ) :
    HasDerivAt (fun y => (I * ħ / (2 * m)) * pdx2 Ψ y t - (I / ħ) * (V y t : ℂ) * Ψ y t)
      ((I * ħ / (2 * m)) * deriv (fun y => pdx2 Ψ y t) x
        - (I / ħ) * ((deriv (fun z => V z t) x : ℝ) * Ψ x t + (V x t : ℂ) * pdx Ψ x t)) x := by
  have hC2d : ContDiff ℝ 2 (deriv (fun y => Ψ y t)) := hC3.deriv' (n := 2)
  have hC1dd : ContDiff ℝ 1 (deriv (deriv (fun y => Ψ y t))) := hC2d.deriv' (n := 1)
  have hf1 : Differentiable ℝ (fun y => pdx Ψ y t) := hC2d.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (fun y => pdx2 Ψ y t) := hC1dd.differentiable (by norm_num)
  have hfΨ : HasDerivAt (fun y => Ψ y t) (pdx Ψ x t) x :=
    ((hC3.differentiable (by norm_num)) x).hasDerivAt
  have hV : HasDerivAt (fun y => (V y t : ℂ)) ((deriv (fun z => V z t) x : ℝ) : ℂ) x :=
    HasDerivAt.ofReal_comp (hVd x).hasDerivAt
  have hf := (hf2 x).hasDerivAt
  have h2 := ((hf.const_mul (I * ħ / (2 * m))).sub
    ((hV.mul hfΨ).const_mul (I / ħ)))
  have hfun : (fun y => (I * ħ / (2 * m)) * pdx2 Ψ y t - (I / ħ) * (V y t : ℂ) * Ψ y t)
      = fun y => (I * ħ / (2 * m)) * pdx2 Ψ y t - (I / ħ) * ((V y t : ℂ) * Ψ y t) :=
    funext fun y => by ring
  rw [hfun]
  exact h2

/-- Integrand of `d⟨p⟩/dt` (Griffiths Eq. 1.33 differentiated, with the product rule) written
with the Schrödinger equation: pointwise it equals `(ħ²/2m)(Ψ* ∂³Ψ/∂x³ − ∂²Ψ*/∂x² ∂Ψ/∂x)
− Ψ* (∂V/∂x) Ψ`. -/
theorem integrand_identity {ħ m : ℝ} {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ} {t : ℝ}
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : SchrodingerEq ħ m V Ψ)
    (hC3 : ContDiff ℝ 3 (fun y => Ψ y t)) (hVd : Differentiable ℝ (fun y => V y t))
    (x : ℝ) (hmix : deriv (fun s => pdx Ψ x s) t = deriv (fun y => pdt Ψ y t) x) :
    conj (pdt Ψ x t) * (-I * ħ * pdx Ψ x t)
        + conj (Ψ x t) * (-I * ħ * deriv (fun s => pdx Ψ x s) t)
      = ((ħ : ℂ) ^ 2 / (2 * m)) * (conj (Ψ x t) * deriv (fun y => pdx2 Ψ y t) x
          - conj (pdx2 Ψ x t) * pdx Ψ x t)
        - conj (Ψ x t) * ((deriv (fun z => V z t) x : ℝ) : ℂ) * Ψ x t := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hħinv : (ħ : ℂ) * (ħ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hħc
  have hfunR : (fun y => pdt Ψ y t) = fun y => (I * ħ / (2 * m)) * pdx2 Ψ y t
      - (I / ħ) * (V y t : ℂ) * Ψ y t :=
    funext fun y => pdt_eq_schrodinger hħ hm hS y t
  rw [hmix, hfunR, (rhs_hasDerivAt hC3 hVd x).deriv, pdt_eq_schrodinger hħ hm hS x t]
  simp only [map_mul, map_sub, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  linear_combination ((conj (pdx2 Ψ x t) * pdx Ψ x t - conj (Ψ x t) * deriv (fun y => pdx2 Ψ y t) x)
      * ((ħ : ℂ) ^ 2 / (2 * m)) + ((deriv (fun z => V z t) x : ℝ) : ℂ) * conj (Ψ x t) * Ψ x t)
      * Complex.I_sq
    + (((deriv (fun z => V z t) x : ℝ) : ℂ) * conj (Ψ x t) * Ψ x t * I ^ 2) * hħinv

/-- Griffiths Problem 1.7, Eq. (1.38) (Ehrenfest): `d⟨p⟩/dt = −⟨∂V/∂x⟩ = −∫ Ψ* (∂V/∂x) Ψ dx`.

Hypotheses (regularity, as in the book's manipulations):
* `hS`: `Ψ` solves the Schrödinger equation with potential `V(x,t)`; `hC3`: `Ψ` is `C³` in `x`;
  `hVd`: `V` is differentiable in `x`.
* `hdt`: `Ψ` is differentiable in `t`; `hmix` (Schwarz): `∂_t ∂_x Ψ = ∂_x ∂_t Ψ`.
* `hdiffP`: differentiation of `⟨p⟩ = ∫ Ψ*(−iħ∂_xΨ)dx` under the integral sign, with
  the product-rule integrand.
* `hGb`, `hDint`, `hVint`: the boundary term `Ψ*∂²Ψ/∂x² − ∂Ψ*/∂x ∂Ψ/∂x` vanishes at `±∞`,
  and the integrands are integrable. -/
theorem ehrenfest_momentum (ħ m : ℝ) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ)
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : SchrodingerEq ħ m V Ψ)
    (hC3 : ∀ t, ContDiff ℝ 3 (fun y => Ψ y t))
    (hVd : ∀ t, Differentiable ℝ (fun y => V y t))
    (hmix : ∀ x t, deriv (fun s => pdx Ψ x s) t = deriv (fun y => pdt Ψ y t) x)
    (hdiffP : ∀ t, HasDerivAt (fun s => expectP ħ Ψ s)
      (∫ x, (conj (pdt Ψ x t) * (-I * ħ * pdx Ψ x t)
        + conj (Ψ x t) * (-I * ħ * deriv (fun s => pdx Ψ x s) t))) t)
    (hGb : ∀ t, Tendsto (fun y => conj (Ψ y t) * pdx2 Ψ y t - conj (pdx Ψ y t) * pdx Ψ y t)
        atBot (𝓝 0) ∧
      Tendsto (fun y => conj (Ψ y t) * pdx2 Ψ y t - conj (pdx Ψ y t) * pdx Ψ y t) atTop (𝓝 0))
    (hDint : ∀ t, Integrable (fun x => conj (Ψ x t) * deriv (fun y => pdx2 Ψ y t) x
        - conj (pdx2 Ψ x t) * pdx Ψ x t))
    (hVint : ∀ t, Integrable (fun x => conj (Ψ x t) * ((deriv (fun z => V z t) x : ℝ) : ℂ)
        * Ψ x t))
    (t : ℝ) :
    deriv (fun s => expectP ħ Ψ s) t
      = -∫ x, conj (Ψ x t) * ((deriv (fun z => V z t) x : ℝ) : ℂ) * Ψ x t := by
  have hC := hC3 t
  have hC2d : ContDiff ℝ 2 (deriv (fun y => Ψ y t)) := hC.deriv' (n := 2)
  have hC1dd : ContDiff ℝ 1 (deriv (deriv (fun y => Ψ y t))) := hC2d.deriv' (n := 1)
  have hf1 : Differentiable ℝ (fun y => pdx Ψ y t) := hC2d.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (fun y => pdx2 Ψ y t) := hC1dd.differentiable (by norm_num)
  have hvd : ∀ x, HasDerivAt (fun y => Ψ y t) (pdx Ψ x t) x := fun x =>
    ((hC.differentiable (by norm_num)) x).hasDerivAt
  have hAc : ∀ x, HasDerivAt (fun y => conj (Ψ y t)) (conj (pdx Ψ x t)) x := fun x =>
    (hvd x).star
  have hf1d : ∀ x, HasDerivAt (fun y => pdx Ψ y t) (pdx2 Ψ x t) x := fun x =>
    (hf1 x).hasDerivAt
  have hf2d : ∀ x, HasDerivAt (fun y => pdx2 Ψ y t) (deriv (fun y => pdx2 Ψ y t) x) x :=
    fun x => (hf2 x).hasDerivAt
  have hf1c : ∀ x, HasDerivAt (fun y => conj (pdx Ψ y t)) (conj (pdx2 Ψ x t)) x := fun x =>
    (hf1d x).star
  have hG : ∀ x, HasDerivAt
      (fun y => conj (Ψ y t) * pdx2 Ψ y t - conj (pdx Ψ y t) * pdx Ψ y t)
      (conj (Ψ x t) * deriv (fun y => pdx2 Ψ y t) x - conj (pdx2 Ψ x t) * pdx Ψ x t) x := by
    intro x
    have h := ((hAc x).mul (hf2d x)).sub ((hf1c x).mul (hf1d x))
    exact h.congr_deriv (by ring)
  have hGint : ∫ x, (conj (Ψ x t) * deriv (fun y => pdx2 Ψ y t) x
      - conj (pdx2 Ψ x t) * pdx Ψ x t) = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hG (hDint t) (hGb t).1 (hGb t).2
    simpa using h
  have hcongr : (∫ x, (conj (pdt Ψ x t) * (-I * ħ * pdx Ψ x t)
        + conj (Ψ x t) * (-I * ħ * deriv (fun s => pdx Ψ x s) t)))
      = ∫ x, (((ħ : ℂ) ^ 2 / (2 * m)) * (conj (Ψ x t) * deriv (fun y => pdx2 Ψ y t) x
          - conj (pdx2 Ψ x t) * pdx Ψ x t)
        - conj (Ψ x t) * ((deriv (fun z => V z t) x : ℝ) : ℂ) * Ψ x t) := by
    congr 1
    funext x
    exact integrand_identity hħ hm hS hC (hVd t) x (hmix x t)
  rw [(hdiffP t).deriv, hcongr, MeasureTheory.integral_sub ((hDint t).const_mul _) (hVint t),
    MeasureTheory.integral_const_mul, hGint]
  simp

/-- Eq. (1.38) in the sandwich form of Eq. (1.36): `d⟨p⟩/dt = −⟨∂V/∂x⟩`, where the dynamical
variable `∂V/∂x` is the operator `φ ↦ (∂V/∂x) φ` (a function of `x` only, see `expectOp_function`).
Same hypotheses as `ehrenfest_momentum`. -/
theorem ehrenfest_momentum_expectOp (ħ m : ℝ) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ)
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : SchrodingerEq ħ m V Ψ)
    (hC3 : ∀ t, ContDiff ℝ 3 (fun y => Ψ y t))
    (hVd : ∀ t, Differentiable ℝ (fun y => V y t))
    (hmix : ∀ x t, deriv (fun s => pdx Ψ x s) t = deriv (fun y => pdt Ψ y t) x)
    (hdiffP : ∀ t, HasDerivAt (fun s => expectP ħ Ψ s)
      (∫ x, (conj (pdt Ψ x t) * (-I * ħ * pdx Ψ x t)
        + conj (Ψ x t) * (-I * ħ * deriv (fun s => pdx Ψ x s) t))) t)
    (hGb : ∀ t, Tendsto (fun y => conj (Ψ y t) * pdx2 Ψ y t - conj (pdx Ψ y t) * pdx Ψ y t)
        atBot (𝓝 0) ∧
      Tendsto (fun y => conj (Ψ y t) * pdx2 Ψ y t - conj (pdx Ψ y t) * pdx Ψ y t) atTop (𝓝 0))
    (hDint : ∀ t, Integrable (fun x => conj (Ψ x t) * deriv (fun y => pdx2 Ψ y t) x
        - conj (pdx2 Ψ x t) * pdx Ψ x t))
    (hVint : ∀ t, Integrable (fun x => conj (Ψ x t) * ((deriv (fun z => V z t) x : ℝ) : ℂ)
        * Ψ x t))
    (t : ℝ) :
    deriv (fun s => expectP ħ Ψ s) t
      = -expectOp (fun φ x => ((deriv (fun z => V z t) x : ℝ) : ℂ) * φ x) (fun x => Ψ x t) := by
  rw [ehrenfest_momentum ħ m V Ψ hħ hm hS hC3 hVd hmix hdiffP hGb hDint hVint t]
  unfold expectOp
  simp only [mul_assoc]

/-- Problem 1.7, Eq. (1.38) with the expectation value written with `|Ψ|²`:
`d⟨p⟩/dt = −∫ (∂V/∂x)|Ψ|² dx`, because `Ψ* (∂V/∂x) Ψ = (∂V/∂x)|Ψ|²`. Same hypotheses as
`ehrenfest_momentum`. -/
theorem ehrenfest_momentum_normSq (ħ m : ℝ) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ)
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : SchrodingerEq ħ m V Ψ)
    (hC3 : ∀ t, ContDiff ℝ 3 (fun y => Ψ y t))
    (hVd : ∀ t, Differentiable ℝ (fun y => V y t))
    (hmix : ∀ x t, deriv (fun s => pdx Ψ x s) t = deriv (fun y => pdt Ψ y t) x)
    (hdiffP : ∀ t, HasDerivAt (fun s => expectP ħ Ψ s)
      (∫ x, (conj (pdt Ψ x t) * (-I * ħ * pdx Ψ x t)
        + conj (Ψ x t) * (-I * ħ * deriv (fun s => pdx Ψ x s) t))) t)
    (hGb : ∀ t, Tendsto (fun y => conj (Ψ y t) * pdx2 Ψ y t - conj (pdx Ψ y t) * pdx Ψ y t)
        atBot (𝓝 0) ∧
      Tendsto (fun y => conj (Ψ y t) * pdx2 Ψ y t - conj (pdx Ψ y t) * pdx Ψ y t) atTop (𝓝 0))
    (hDint : ∀ t, Integrable (fun x => conj (Ψ x t) * deriv (fun y => pdx2 Ψ y t) x
        - conj (pdx2 Ψ x t) * pdx Ψ x t))
    (hVint : ∀ t, Integrable (fun x => conj (Ψ x t) * ((deriv (fun z => V z t) x : ℝ) : ℂ)
        * Ψ x t))
    (t : ℝ) :
    deriv (fun s => expectP ħ Ψ s) t
      = -((∫ x, deriv (fun z => V z t) x * normSq (Ψ x t) : ℝ) : ℂ) := by
  rw [ehrenfest_momentum ħ m V Ψ hħ hm hS hC3 hVd hmix hdiffP hGb hDint hVint t,
    ← integral_complex_ofReal]
  congr 1
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  ring

/-- Problem 1.7, Ehrenfest for position. Since `⟨p⟩ = m d⟨x⟩/dt` (Eqs. 1.32–1.33), the
statement `d⟨p⟩/dt = −⟨∂V/∂x⟩` gives `m d²⟨x⟩/dt² = −∫ (∂V/∂x)|Ψ|² dx`, written here with the
velocity `⟨v⟩ = d⟨x⟩/dt` (Eq. 1.32) as `m d⟨v⟩/dt`. Hypotheses: those of `eq_1_33_momentum`
together with those of `ehrenfest_momentum_normSq`. -/
theorem ehrenfest_position (ħ m : ℝ) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ)
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : SchrodingerEq ħ m V Ψ)
    (hC : ∀ t, ContDiff ℝ 2 (fun y => Ψ y t))
    (hC3 : ∀ t, ContDiff ℝ 3 (fun y => Ψ y t))
    (hVd : ∀ t, Differentiable ℝ (fun y => V y t))
    (hdt : ∀ x t, DifferentiableAt ℝ (fun s => Ψ x s) t)
    (hdiff : ∀ t, HasDerivAt (fun s => expectX Ψ s)
      (∫ x, x * deriv (fun s => probDensity Ψ x s) t) t)
    (hA : ∀ t, Integrable (fun y => conj (Ψ y t) * pdx Ψ y t))
    (hK : ∀ t, Integrable (fun y => conj (pdx Ψ y t) * Ψ y t))
    (hρb : ∀ t, Tendsto (fun y => conj (Ψ y t) * Ψ y t) atBot (𝓝 0) ∧
      Tendsto (fun y => conj (Ψ y t) * Ψ y t) atTop (𝓝 0))
    (hxJ' : ∀ t, Integrable (fun y => y * deriv (fun z => probCurrent ħ m Ψ z t) y))
    (hxJb : ∀ t, Tendsto (fun y => y * probCurrent ħ m Ψ y t) atBot (𝓝 0) ∧
      Tendsto (fun y => y * probCurrent ħ m Ψ y t) atTop (𝓝 0))
    (hmix : ∀ x t, deriv (fun s => pdx Ψ x s) t = deriv (fun y => pdt Ψ y t) x)
    (hdiffP : ∀ t, HasDerivAt (fun s => expectP ħ Ψ s)
      (∫ x, (conj (pdt Ψ x t) * (-I * ħ * pdx Ψ x t)
        + conj (Ψ x t) * (-I * ħ * deriv (fun s => pdx Ψ x s) t))) t)
    (hGb : ∀ t, Tendsto (fun y => conj (Ψ y t) * pdx2 Ψ y t - conj (pdx Ψ y t) * pdx Ψ y t)
        atBot (𝓝 0) ∧
      Tendsto (fun y => conj (Ψ y t) * pdx2 Ψ y t - conj (pdx Ψ y t) * pdx Ψ y t) atTop (𝓝 0))
    (hDint : ∀ t, Integrable (fun x => conj (Ψ x t) * deriv (fun y => pdx2 Ψ y t) x
        - conj (pdx2 Ψ x t) * pdx Ψ x t))
    (hVint : ∀ t, Integrable (fun x => conj (Ψ x t) * ((deriv (fun z => V z t) x : ℝ) : ℂ)
        * Ψ x t))
    (t : ℝ) :
    m * deriv (fun s => expectVelocity Ψ s) t
      = -∫ x, deriv (fun z => V z t) x * normSq (Ψ x t) := by
  have h33 : ∀ s, (m : ℂ) * ((expectVelocity Ψ s : ℝ) : ℂ) = expectP ħ Ψ s := fun s =>
    eq_1_33_momentum ħ m V Ψ hħ hm hS hC hdt hdiff hA hK hρb hxJ' hxJb s
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hfun : (fun s => (((m⁻¹ : ℝ)) : ℂ) * expectP ħ Ψ s)
      = fun s => ((expectVelocity Ψ s : ℝ) : ℂ) := by
    funext s
    rw [← h33 s]
    push_cast
    field_simp
  have hD := (hdiffP t).const_mul (((m⁻¹ : ℝ)) : ℂ)
  rw [hfun] at hD
  have hv : HasDerivAt (fun s => expectVelocity Ψ s)
      (((((m⁻¹ : ℝ)) : ℂ) * ∫ x, (conj (pdt Ψ x t) * (-I * ħ * pdx Ψ x t)
        + conj (Ψ x t) * (-I * ħ * deriv (fun s => pdx Ψ x s) t))).re) t :=
    hasDerivAt_re_path hD
  have hDval := ehrenfest_momentum_normSq ħ m V Ψ hħ hm hS hC3 hVd hmix hdiffP hGb hDint hVint t
  rw [hv.deriv, ← (hdiffP t).deriv, hDval]
  rw [mul_neg, Complex.neg_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  field_simp

end Problem1_7

end Griffiths.Ch1
