import Mathlib

/-!
# Wave mechanics in one dimension (Griffiths, Chapters 1–2)

Core definitions shared by the whole formalisation.

## Conventions
* A time-dependent wave function is `Ψ : ℝ → ℝ → ℂ`, evaluated as `Ψ x t`.
* A time-independent wave function is `ψ : ℝ → ℂ`.
* `ħ`, `m` are real parameters; positivity hypotheses are added where needed.
* Partial derivatives are expressed with Mathlib's `deriv` (which is `0` at
  points of non-differentiability, so theorems carry explicit
  differentiability hypotheses).
-/

noncomputable section

open Complex MeasureTheory
open scoped ComplexConjugate

namespace Quantum

/-! ## Partial derivatives -/

/-- `∂Ψ/∂x (x,t)`. -/
def pdx (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := deriv (fun y => Ψ y t) x

/-- `∂Ψ/∂t (x,t)`. -/
def pdt (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := deriv (fun s => Ψ x s) t

/-- `∂²Ψ/∂x² (x,t)`. -/
def pdx2 (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := deriv (fun y => pdx Ψ y t) x

/-! ## The Schrödinger equation and the statistical interpretation -/

/-- The (time-dependent) Schrödinger equation, Griffiths Eq. (1.1), with a
potential `V(x,t)`:
`iħ ∂Ψ/∂t = -(ħ²/2m) ∂²Ψ/∂x² + V Ψ`. -/
def SchrodingerEq (ħ m : ℝ) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t, I * ħ * pdt Ψ x t = -((ħ : ℂ) ^ 2 / (2 * m)) * pdx2 Ψ x t + (V x t : ℂ) * Ψ x t

/-- Probability density `|Ψ(x,t)|² = Ψ* Ψ` (Griffiths Eq. 1.3 and footnote 3). -/
def probDensity (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ := normSq (Ψ x t)

/-- Probability of finding the particle between `a` and `b` at time `t`
(Griffiths Eq. 1.3). -/
def probBetween (Ψ : ℝ → ℝ → ℂ) (a b t : ℝ) : ℝ := ∫ x in a..b, probDensity Ψ x t

/-- `Ψ` is normalized at time `t` (Griffiths Eq. 1.20). Since the Bochner
integral of a non-integrable function is `0`, this also forces integrability. -/
def IsNormalizedAt (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : Prop := ∫ x, probDensity Ψ x t = 1

/-- Probability current
`J(x,t) = (iħ/2m) (Ψ ∂Ψ*/∂x − Ψ* ∂Ψ/∂x)` (Griffiths Problem 1.14). -/
def probCurrent (ħ m : ℝ) (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  ((I * ħ / (2 * m)) * (Ψ x t * conj (pdx Ψ x t) - conj (Ψ x t) * pdx Ψ x t)).re

/-- Expectation value of position `⟨x⟩ = ∫ x |Ψ|² dx` (Griffiths Eq. 1.28). -/
def expectX (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ := ∫ x, x * probDensity Ψ x t

/-- Expectation value of momentum `⟨p⟩ = ∫ Ψ* (−iħ ∂/∂x) Ψ dx`
(Griffiths Eq. 1.33). -/
def expectP (ħ : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x, conj (Ψ x t) * (-I * ħ * pdx Ψ x t)

/-! ## Operators on functions of one variable -/

/-- The `L²` inner product `⟨f|g⟩ = ∫ f* g dx` (Griffiths Eq. 3.6). -/
def l2inner (f g : ℝ → ℂ) : ℂ := ∫ x, conj (f x) * g x

/-- Position operator `x̂ ψ = x ψ`. -/
def xOp (ψ : ℝ → ℂ) : ℝ → ℂ := fun x => (x : ℂ) * ψ x

/-- Momentum operator `p̂ ψ = −iħ dψ/dx` (Griffiths Eq. 1.38). -/
def pOp (ħ : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := fun x => -I * ħ * deriv ψ x

/-- The Hamiltonian `Ĥ ψ = −(ħ²/2m) ψ'' + V ψ` (Griffiths Eq. 2.11). -/
def hamiltonian (ħ m : ℝ) (V : ℝ → ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun x => -((ħ : ℂ) ^ 2 / (2 * m)) * deriv (deriv ψ) x + (V x : ℂ) * ψ x

/-- The time-independent Schrödinger equation `Ĥ ψ = E ψ`
(Griffiths Eq. 2.5 / 2.12). -/
def TISE (ħ m : ℝ) (V : ℝ → ℝ) (ψ : ℝ → ℂ) (E : ℝ) : Prop :=
  ∀ x, hamiltonian ħ m V ψ x = (E : ℂ) * ψ x

/-- Stationary state `Ψ(x,t) = ψ(x) e^{−iEt/ħ}` (Griffiths Eq. 2.7). -/
def stationaryState (ħ E : ℝ) (ψ : ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x t => ψ x * exp (-I * E * t / ħ)

/-! ## Basic theorems -/

/-- The probability density of a stationary state is time independent
(Griffiths Eq. 2.8). -/
theorem probDensity_stationaryState (ħ E : ℝ) (ψ : ℝ → ℂ) (x t : ℝ) :
    probDensity (stationaryState ħ E ψ) x t = normSq (ψ x) := by
  unfold probDensity stationaryState
  rw [Complex.normSq_mul]
  have h : normSq (exp (-I * E * t / ħ)) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have : (-I * E * t / ħ) = ((-(E * t / ħ) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [h, mul_one]

/-- Separable solutions: if `ψ` solves the time-independent Schrödinger
equation with energy `E`, then `ψ(x) e^{−iEt/ħ}` solves the time-dependent
Schrödinger equation (Griffiths §2.1, Eqs. 2.1–2.7). -/
theorem stationaryState_solves {ħ m E : ℝ} {V : ℝ → ℝ} {ψ : ℝ → ℂ} (hħ : ħ ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (h : TISE ħ m V ψ E) :
    SchrodingerEq ħ m (fun x _ => V x) (stationaryState ħ E ψ) := by
  intro x t
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hD : ∀ y, deriv (fun w => ψ w * exp (-I * E * t / ħ)) y
      = deriv ψ y * exp (-I * E * t / ħ) := fun y => deriv_mul_const_field _
  have hpdx : ∀ y, pdx (stationaryState ħ E ψ) y t = deriv ψ y * exp (-I * E * t / ħ) :=
    fun y => deriv_mul_const_field _
  have hpdx2 : pdx2 (stationaryState ħ E ψ) x t = deriv (deriv ψ) x * exp (-I * E * t / ħ) := by
    unfold pdx2
    simp only [hpdx]
    exact deriv_mul_const_field _
  have hlin : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hexp : HasDerivAt (fun s : ℝ => exp (-I * E * s / ħ))
      (exp (-I * E * t / ħ) * (-I * E / ħ)) t := by
    have h2 := (hlin.const_mul (-I * E / ħ)).cexp
    have hfun : (fun s : ℝ => exp (-I * E * s / ħ))
        = fun s : ℝ => exp ((-I * E / ħ) * (s : ℂ)) := by
      funext s
      have harg : -I * E * (s : ℂ) / ħ = (-I * E / ħ) * (s : ℂ) := by ring
      rw [harg]
    have hval : exp (-I * E * t / ħ) * (-I * E / ħ)
        = exp ((-I * E / ħ) * (t : ℂ)) * ((-I * E / ħ) * 1) := by
      have harg : -I * E * (t : ℂ) / ħ = (-I * E / ħ) * (t : ℂ) := by ring
      rw [mul_one, harg]
    rw [hfun, hval]
    exact h2
  have hpdt : pdt (stationaryState ħ E ψ) x t
      = ψ x * (exp (-I * E * t / ħ) * (-I * E / ħ)) := by
    unfold pdt stationaryState
    exact ((hexp.const_mul (ψ x))).deriv
  have hT : -((ħ : ℂ) ^ 2 / (2 * m)) * deriv (deriv ψ) x + (V x : ℂ) * ψ x = (E : ℂ) * ψ x :=
    h x
  have hk : (I : ℂ) * ħ * (-I * E / ħ) = E := by
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [hpdt, hpdx2]
  simp only [stationaryState]
  linear_combination (ψ x * exp (-I * E * t / ħ)) * hk + (-exp (-I * E * t / ħ)) * hT


/-- The continuity equation `∂|Ψ|²/∂t = −∂J/∂x` (Griffiths Eq. 1.25 and
Problem 1.14), for a real potential and a sufficiently smooth solution. -/
theorem continuity_equation {ħ m : ℝ} {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ}
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : SchrodingerEq ħ m V Ψ)
    (hx : ∀ t, ContDiff ℝ 2 (fun y => Ψ y t))
    (ht : ∀ x t, DifferentiableAt ℝ (fun s => Ψ x s) t) (x t : ℝ) :
    HasDerivAt (fun s => probDensity Ψ x s)
      (-(deriv (fun y => probCurrent ħ m Ψ y t) x)) t := by
  sorry

end Quantum
