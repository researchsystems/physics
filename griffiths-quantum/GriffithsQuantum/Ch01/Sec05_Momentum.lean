import Mathlib
import GriffithsQuantum.Core.Basic

/-!
# Section 1.5 — Momentum (Griffiths & Schroeter, *Introduction to Quantum
Mechanics*, 3rd ed., pp. 16–18), with Problems 1.6–1.8

This file formalises the definitions of expectation values of position and
momentum, the "sandwich" recipe for dynamical variables, the time derivative of
`⟨x⟩` (which gives the momentum), and the Ehrenfest-type relation for `⟨p⟩`.

* Eq. (1.28): `⟨x⟩ = ∫ x |Ψ|² dx` (`expectX_eq_1_28`).
* Eq. (1.29)–(1.31): `d⟨x⟩/dt` computed from the Schrödinger equation, with the
  integrations by parts (`ddt_expectX_eq_1_31`).
* Eq. (1.32)–(1.33): `⟨v⟩ = d⟨x⟩/dt` and `⟨p⟩ = m d⟨x⟩/dt = −iħ ∫ Ψ* ∂Ψ/∂x dx`.
* Eq. (1.34)–(1.35): the sandwich forms of `⟨x⟩` and `⟨p⟩`.
* Eq. (1.36)–(1.37): the recipe `⟨Q(x,p)⟩ = ∫ Ψ* Q(x, −iħ∂/∂x) Ψ dx` and the kinetic
  energy `⟨T⟩ = −(ħ²/2m) ∫ Ψ* ∂²Ψ/∂x² dx`.
* Footnote 17: integration by parts on an interval.
* Problem 1.6 is a discursive question (skipped, see the coverage report).
* Problem 1.7 (Ehrenfest, Eq. 1.38): `d⟨p⟩/dt = −⟨∂V/∂x⟩`
  (`Griffiths.Ch1.Problem1_7`).
* Problem 1.8 (constant shift of `V`): the phase factor `exp(−iV₀t/ħ)` and the
  invariance of expectation values (`Griffiths.Ch1.Problem1_8`).

Regularity. Where the book differentiates under the integral sign or drops
boundary terms at `±∞`, these steps are stated as explicit hypotheses
(`hint`, `hbdry`, `hint_f`, …). No conclusion is assumed.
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
sandwiched between `Ψ*` and `Ψ`. Here `ψ` is a time slice `x ↦ Ψ(x,t)`. -/
theorem eq_1_34_position (ψ : ℝ → ℂ) :
    ∫ x, conj (ψ x) * xOp ψ x = ∫ x, ((x * normSq (ψ x) : ℝ) : ℂ) := by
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

/-- The phase factor `exp(−i V₀ t/ħ)` of Griffiths Problem 1.8. -/
def momentumPhase (ħ V0 t : ℝ) : ℂ := exp (-I * V0 * t / ħ)

/-- `|exp(−i V₀ t/ħ)|² = 1` for real `ħ, V₀, t`. -/
theorem momentumPhase_conj_mul (ħ V0 t : ℝ) :
    conj (momentumPhase ħ V0 t) * momentumPhase ħ V0 t = 1 := by
  have h : momentumPhase ħ V0 t = exp (((-(V0 * t / ħ)) : ℝ) * I) := by
    unfold momentumPhase
    congr 1
    push_cast
    ring
  rw [h, ← Complex.exp_conj, ← Complex.exp_add]
  have : conj (((-(V0 * t / ħ)) : ℝ) * I) + ((-(V0 * t / ħ)) : ℝ) * I = 0 := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [this, Complex.exp_zero]

/-- The phase factor has derivative `(−iV₀/ħ) exp(−iV₀t/ħ)` in `t`. -/
theorem momentumPhase_hasDerivAt (ħ V0 t : ℝ) :
    HasDerivAt (fun s : ℝ => momentumPhase ħ V0 s)
      ((-I * V0 / ħ) * momentumPhase ħ V0 t) t := by
  have hl : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h2 := (hl.const_mul (-I * (V0 : ℂ) / (ħ : ℂ))).cexp
  have hfun : (fun s : ℝ => momentumPhase ħ V0 s)
      = fun s : ℝ => exp ((-I * (V0 : ℂ) / (ħ : ℂ)) * (s : ℂ)) := by
    funext s
    unfold momentumPhase
    congr 1
    ring
  have hval : momentumPhase ħ V0 t = exp ((-I * (V0 : ℂ) / (ħ : ℂ)) * (t : ℂ)) := by
    unfold momentumPhase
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
      (fun x t => momentumPhase ħ V0 t * Ψ x t) := by
  intro x t
  have hpt : pdt (fun a b => momentumPhase ħ V0 b * Ψ a b) x t
      = (-I * V0 / ħ) * momentumPhase ħ V0 t * Ψ x t
        + momentumPhase ħ V0 t * pdt Ψ x t := by
    have hd : HasDerivAt (fun s => momentumPhase ħ V0 s * Ψ x s)
        ((-I * V0 / ħ) * momentumPhase ħ V0 t * Ψ x t
          + momentumPhase ħ V0 t * deriv (fun s => Ψ x s) t) t :=
      (momentumPhase_hasDerivAt ħ V0 t).mul (hdt x t).hasDerivAt
    show deriv (fun s => momentumPhase ħ V0 s * Ψ x s) t = _
    rw [hd.deriv]
    simp only [pdt]
  have hx1 : ∀ y, pdx (fun a b => momentumPhase ħ V0 b * Ψ a b) y t
      = momentumPhase ħ V0 t * pdx Ψ y t := by
    intro y
    show deriv (fun z => momentumPhase ħ V0 t * Ψ z t) y = _
    exact deriv_const_mul_field _
  have hx2 : pdx2 (fun a b => momentumPhase ħ V0 b * Ψ a b) x t
      = momentumPhase ħ V0 t * pdx2 Ψ x t := by
    unfold pdx2
    simp only [hx1]
    exact deriv_const_mul_field _
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hħinv : (ħ : ℂ) * (ħ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hħc
  have hk : (I : ℂ) * ħ * (-I * V0 / ħ) = V0 := by
    linear_combination (-(V0 : ℂ) * (ħ : ℂ) * (ħ : ℂ)⁻¹) * Complex.I_sq + (V0 : ℂ) * hħinv
  have hS' := hS x t
  show I * ħ * pdt (fun a b => momentumPhase ħ V0 b * Ψ a b) x t
      = -((ħ : ℂ) ^ 2 / (2 * m)) * pdx2 (fun a b => momentumPhase ħ V0 b * Ψ a b) x t
        + (((V x t + V0 : ℝ)) : ℂ) * (momentumPhase ħ V0 t * Ψ x t)
  rw [hpt, hx2]
  push_cast
  linear_combination (momentumPhase ħ V0 t) * hS' + (momentumPhase ħ V0 t * Ψ x t) * hk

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
    expectP ħ (fun a b => momentumPhase ħ V0 b * Ψ a b) t = expectP ħ Ψ t := by
  have key := problem1_8_expect_invariant (pOp ħ) (fun c ψ => pOp_const_mul ħ c ψ)
    (momentumPhase ħ V0 t) (momentumPhase_conj_mul ħ V0 t) (fun y => Ψ y t)
  show expectOp (pOp ħ) (fun y => momentumPhase ħ V0 t * Ψ y t) = expectOp (pOp ħ) (fun y => Ψ y t)
  exact key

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

/-- Griffiths Eq. (1.30) (real form): `d⟨x⟩/dt = −Re[(iħ/2m) ∫ (Ψ* ∂Ψ/∂x − ∂Ψ*/∂x Ψ) dx]`.
Obtained from Eq. (1.29) by inserting the continuity equation (Eq. 1.25) and
integrating by parts once; the boundary term `x J(x,t)` is assumed to vanish at `±∞`.
Regularity hypotheses: `hdiff` is differentiation under the integral sign (first equality
of Eq. 1.29); `hA`, `hK` are integrability of `Ψ* ∂Ψ/∂x` and its conjugate; `hxJ'`, `hxJb`
are integrability of `x ∂J/∂x` and vanishing of `xJ` at `±∞`. -/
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
  have h30 := eq_1_30_ddt_expectX ħ m V Ψ hħ hm hS hC hdt hdiff hA hK hxJ' hxJb t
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

end Griffiths.Ch1
