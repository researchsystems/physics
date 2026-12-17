import Mathlib
import GriffithsQuantum.Core.Basic
import GriffithsQuantum.Core.Constants

/-!
# Section 1.1–1.2 — The Schrödinger equation; the statistical interpretation

Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.), §1.1 and
§1.2 (book pp. 3–8).

* §1.1. The time-dependent Schrödinger equation, Eq. (1.1), as a predicate on
  wave functions `Ψ x t` (`TDSE`), together with its linearity (superposition
  of solutions). The constant `ħ = h/2π`, Eq. (1.2), with its quoted numerical
  value. The classical description of a conservative force `F = −∂V/∂x` and
  Newton's law with energy conservation.
* §1.2. Born's statistical interpretation, Eq. (1.3): the density `|Ψ|² = Ψ*Ψ`
  (footnote 3), the probability of finding the particle between `a` and `b` as
  an integral of `|Ψ|²`, and its additivity. The interference formulas behind
  Example 1.1.

Figures 1.1–1.4 and the qualitative discussions (the realist, orthodox and
agnostic positions, Bell's theorem, collapse of the wave function, and the
claim that the Schrödinger equation determines `Ψ(x,t)` for all future time)
are not formalised; see the coverage report.
-/

noncomputable section

open Complex MeasureTheory
open scoped ComplexConjugate
open Quantum

namespace Griffiths.Ch1

/-! ## §1.1 The Schrödinger equation -/

/-- Griffiths Eq. (1.1): the time-dependent Schrödinger equation
`iħ ∂Ψ/∂t = −(ħ²/2m) ∂²Ψ/∂x² + V Ψ` for a potential `V(x)` that does not
depend on time. (This is `Quantum.SchrodingerEq` with `V(x,t) = V(x)`; the book's
general Eq. (1.1) allows `V(x,t)`, see `SchrodingerEq_superpose`.)
The parameters `ħ` and `m` are not assumed positive in this predicate; the
physical positivity hypotheses `0 < ħ`, `0 < m` should be added by any downstream
result that uses the physical constants.

Warning: `∂Ψ/∂t` and `∂²Ψ/∂x²` are Lean's `deriv`, which returns `0` where a function is
not differentiable. So `TDSE` alone accepts junk "solutions" (e.g. with `V = 0`,
`Ψ(x,t) = 1_ℚ(x) · 1_ℚ(t)` satisfies it). The predicate is meaningful only together
with differentiability hypotheses (in `t`, and twice in `x`), which downstream results
must state explicitly. -/
def TDSE (ħ m : ℝ) (V : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) : Prop :=
  SchrodingerEq ħ m (fun x _ => V x) Ψ

/-- Griffiths Eq. (1.1), written out in full (unfolding of `TDSE`). -/
theorem TDSE_iff (ħ m : ℝ) (V : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) :
    TDSE ħ m V Ψ ↔ ∀ x t, I * ħ * pdt Ψ x t = -((ħ : ℂ) ^ 2 / (2 * m)) * pdx2 Ψ x t
      + (V x : ℂ) * Ψ x t :=
  Iff.rfl

/-- Linearity of `∂/∂x` on a superposition `a Ψ₁ + b Ψ₂`. Supporting lemma (not stated in
§1.1–1.2): Eq. (1.1) is linear, which underlies the interference of Example 1.1; used
explicitly in §2.1. Differentiability in `x` is a standing regularity hypothesis. -/
theorem pdx_superpose (Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (a b : ℂ) (t : ℝ)
    (h₁ : Differentiable ℝ (fun y => Ψ₁ y t)) (h₂ : Differentiable ℝ (fun y => Ψ₂ y t)) :
    (fun y => pdx (fun y s => a * Ψ₁ y s + b * Ψ₂ y s) y t) =
      fun y => a * pdx Ψ₁ y t + b * pdx Ψ₂ y t := by
  funext y
  unfold pdx
  show deriv (fun z => a * Ψ₁ z t + b * Ψ₂ z t) y = _
  have hA : DifferentiableAt ℝ (fun z => a * Ψ₁ z t) y := (h₁ y).const_mul a
  have hB : DifferentiableAt ℝ (fun z => b * Ψ₂ z t) y := (h₂ y).const_mul b
  rw [deriv_fun_add, deriv_const_mul_field, deriv_const_mul_field]
  · exact hA
  · exact hB

/-- Linearity of `∂/∂t` on a superposition. Supporting lemma (not stated in §1.1–1.2);
see `pdx_superpose`. -/
theorem pdt_superpose (Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (a b : ℂ) (x t : ℝ)
    (h₁ : Differentiable ℝ (fun s => Ψ₁ x s)) (h₂ : Differentiable ℝ (fun s => Ψ₂ x s)) :
    pdt (fun y s => a * Ψ₁ y s + b * Ψ₂ y s) x t = a * pdt Ψ₁ x t + b * pdt Ψ₂ x t := by
  unfold pdt
  show deriv (fun s => a * Ψ₁ x s + b * Ψ₂ x s) t = _
  have hA : DifferentiableAt ℝ (fun s => a * Ψ₁ x s) t := (h₁ t).const_mul a
  have hB : DifferentiableAt ℝ (fun s => b * Ψ₂ x s) t := (h₂ t).const_mul b
  rw [deriv_fun_add, deriv_const_mul_field, deriv_const_mul_field]
  · exact hA
  · exact hB

/-- Linearity of `∂²/∂x²` on a superposition. Supporting lemma (not stated in §1.1–1.2);
see `pdx_superpose`. -/
theorem pdx2_superpose (Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (a b : ℂ) (x t : ℝ)
    (h₁ : Differentiable ℝ (fun y => Ψ₁ y t)) (h₂ : Differentiable ℝ (fun y => Ψ₂ y t))
    (h₁' : Differentiable ℝ (fun y => pdx Ψ₁ y t))
    (h₂' : Differentiable ℝ (fun y => pdx Ψ₂ y t)) :
    pdx2 (fun y s => a * Ψ₁ y s + b * Ψ₂ y s) x t = a * pdx2 Ψ₁ x t + b * pdx2 Ψ₂ x t := by
  unfold pdx2
  rw [pdx_superpose Ψ₁ Ψ₂ a b t h₁ h₂]
  have hA : DifferentiableAt ℝ (fun y => a * pdx Ψ₁ y t) x := (h₁' x).const_mul a
  have hB : DifferentiableAt ℝ (fun y => b * pdx Ψ₂ y t) x := (h₂' x).const_mul b
  rw [deriv_fun_add, deriv_const_mul_field, deriv_const_mul_field]
  · exact hA
  · exact hB

/-- Griffiths Eq. (1.1) superposition, for the general potential `V(x,t)` of the book's
Eq. (1.1) (Core `SchrodingerEq`): if `Ψ₁` and `Ψ₂` solve the time-dependent Schrödinger
equation with the same potential, so does any linear combination `a Ψ₁ + b Ψ₂`.
Supporting lemma (not stated in §1.1–1.2; the linearity underlies Example 1.1 and is used
explicitly in §2.1). Standing regularity hypotheses: `Ψ_i` is differentiable in `t` for
each `x`, and in `x` (together with `∂Ψ_i/∂x`) for each `t`. -/
theorem SchrodingerEq_superpose {ħ m : ℝ} {V : ℝ → ℝ → ℝ} (Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (a b : ℂ)
    (h₁ : SchrodingerEq ħ m V Ψ₁) (h₂ : SchrodingerEq ħ m V Ψ₂)
    (ht₁ : ∀ x, Differentiable ℝ (fun s => Ψ₁ x s))
    (ht₂ : ∀ x, Differentiable ℝ (fun s => Ψ₂ x s))
    (hx₁ : ∀ t, Differentiable ℝ (fun y => Ψ₁ y t))
    (hx₂ : ∀ t, Differentiable ℝ (fun y => Ψ₂ y t))
    (hxx₁ : ∀ t, Differentiable ℝ (fun y => pdx Ψ₁ y t))
    (hxx₂ : ∀ t, Differentiable ℝ (fun y => pdx Ψ₂ y t)) :
    SchrodingerEq ħ m V (fun y s => a * Ψ₁ y s + b * Ψ₂ y s) := by
  intro x t
  rw [pdt_superpose Ψ₁ Ψ₂ a b x t (ht₁ x) (ht₂ x),
    pdx2_superpose Ψ₁ Ψ₂ a b x t (hx₁ t) (hx₂ t) (hxx₁ t) (hxx₂ t)]
  have e₁ := h₁ x t
  have e₂ := h₂ x t
  linear_combination a * e₁ + b * e₂

/-- Griffiths Eq. (1.1) superposition for the time-independent potential `V(x)`
(the `TDSE` special case of `SchrodingerEq_superpose`). Same regularity hypotheses. -/
theorem TDSE_superpose {ħ m : ℝ} {V : ℝ → ℝ} (Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (a b : ℂ)
    (h₁ : TDSE ħ m V Ψ₁) (h₂ : TDSE ħ m V Ψ₂)
    (ht₁ : ∀ x, Differentiable ℝ (fun s => Ψ₁ x s))
    (ht₂ : ∀ x, Differentiable ℝ (fun s => Ψ₂ x s))
    (hx₁ : ∀ t, Differentiable ℝ (fun y => Ψ₁ y t))
    (hx₂ : ∀ t, Differentiable ℝ (fun y => Ψ₂ y t))
    (hxx₁ : ∀ t, Differentiable ℝ (fun y => pdx Ψ₁ y t))
    (hxx₂ : ∀ t, Differentiable ℝ (fun y => pdx Ψ₂ y t)) :
    TDSE ħ m V (fun y s => a * Ψ₁ y s + b * Ψ₂ y s) :=
  SchrodingerEq_superpose (V := fun x _ => V x) Ψ₁ Ψ₂ a b h₁ h₂ ht₁ ht₂ hx₁ hx₂ hxx₁ hxx₂

/-- Griffiths Eq. (1.2): `ħ = h / 2π`, with `h` Planck's (original) constant. -/
def reducedPlanck (h : ℝ) : ℝ := h / (2 * Real.pi)

/-- Griffiths Eq. (1.2): `ħ · 2π = h`. -/
theorem reducedPlanck_mul_two_pi (h : ℝ) : reducedPlanck h * (2 * Real.pi) = h := by
  unfold reducedPlanck
  exact div_mul_cancel₀ h (by positivity)

/-- Griffiths Eq. (1.2), numerical value. With the SI value `h = 6.62607015 × 10⁻³⁴ J s`,
`h/2π` agrees with the printed `ħ = 1.054573 × 10⁻³⁴ J s` to within `2 × 10⁻⁴⁰ J s`
(`|Δ| ≈ 1.2 × 10⁻⁴⁰ J s`, a relative difference of about `1.1 × 10⁻⁶`, i.e. the last
printed digit is off by one; the printed value matches CODATA 1986, `1.05457266 × 10⁻³⁴`,
and appears to be a stale constant). -/
theorem reducedPlanck_numerical :
    |reducedPlanck 6.62607015e-34 - 1.054573e-34| < 2e-40 := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : 6.62607015e-34 / (2 * Real.pi) < 1.054573e-34 + 2e-40 := by
    rw [div_lt_iff₀ hpos]
    nlinarith [Real.pi_gt_d6]
  have h2 : 1.054573e-34 - 2e-40 < 6.62607015e-34 / (2 * Real.pi) := by
    rw [lt_div_iff₀ hpos]
    nlinarith [Real.pi_lt_d6]
  unfold reducedPlanck
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- Griffiths Eq. (1.2), tied to the Core constant: the Core value `Quantum.Constants.hbar`
(`1.054573 × 10⁻³⁴ J s`) is within `2 × 10⁻⁴⁰ J s` of `h/2π` for the SI Planck constant. -/
theorem reducedPlanck_close_core_hbar :
    |reducedPlanck 6.62607015e-34 - Quantum.Constants.hbar| < 2e-40 := by
  unfold Quantum.Constants.hbar
  exact reducedPlanck_numerical

/-- Griffiths §1.1: a force `F(x,t)` is conservative when it is the negative
gradient of a potential, `F = −∂V/∂x` (independent of `t`). -/
def IsConservative (F : ℝ → ℝ → ℝ) (V : ℝ → ℝ) : Prop :=
  ∀ x t, F x t = -deriv V x

/-- Griffiths §1.1: Newton's second law `m d²x/dt² = F(x,t)` for a particle of mass `m`
on the `x` axis (here `x : ℝ → ℝ` is the trajectory `x(t)`). -/
def NewtonLaw (m : ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t, m * deriv (deriv x) t = F (x t) t

/-- Griffiths §1.1 (classical mechanics, the reason conservative systems are singled out):
for a conservative force, Newton's law `m ẍ = −∂V/∂x` conserves the energy
`E = (1/2) m ẋ² + V(x)`. Regularity hypotheses: `V` is differentiable, `x` is
differentiable and `ẋ = dx/dt` is differentiable. -/
theorem energy_conserved {m : ℝ} {F : ℝ → ℝ → ℝ} {V : ℝ → ℝ} {x : ℝ → ℝ}
    (hC : IsConservative F V) (hN : NewtonLaw m F x)
    (hV : Differentiable ℝ V) (hx : Differentiable ℝ x) (hx' : Differentiable ℝ (deriv x)) :
    ∀ s t, m / 2 * (deriv x s * deriv x s) + V (x s)
      = m / 2 * (deriv x t * deriv x t) + V (x t) := by
  have hderiv : ∀ t, HasDerivAt (fun s => m / 2 * (deriv x s * deriv x s) + V (x s))
      (m / 2 * (deriv (deriv x) t * deriv x t + deriv x t * deriv (deriv x) t)
        + deriv V (x t) * deriv x t) t := by
    intro t
    have hxd : HasDerivAt (deriv x) (deriv (deriv x) t) t := (hx' t).hasDerivAt
    have hxt : HasDerivAt x (deriv x t) t := (hx t).hasDerivAt
    exact ((hxd.mul hxd).const_mul (m / 2)).add ((hV (x t)).hasDerivAt.comp t hxt)
  have hzero : ∀ t, m / 2 * (deriv (deriv x) t * deriv x t + deriv x t * deriv (deriv x) t)
      + deriv V (x t) * deriv x t = 0 := by
    intro t
    linear_combination (deriv x t) * hN t + (deriv x t) * (hC (x t) t)
  have hdiff : Differentiable ℝ (fun s => m / 2 * (deriv x s * deriv x s) + V (x s)) :=
    fun t => (hderiv t).differentiableAt
  intro s t
  exact is_const_of_deriv_eq_zero hdiff (fun u => by rw [(hderiv u).deriv, hzero u]) s t

/-- Griffiths §1.1 (statement only; the proof needs ODE uniqueness for the first-order system
`(x, ẋ)' = (ẋ, −V'(x)/m)` via Mathlib's `ODE_solution_unique`, not carried out here): Newton's
law with a Lipschitz force, together with the initial position and velocity at `t = 0`,
determines the trajectory for all `t`. Two twice-differentiable solutions with the same
`x(0)` and `ẋ(0)` coincide. The hypotheses are `m ≠ 0`, `V'` Lipschitz, and differentiability
of `x` and `ẋ`. -/
def NewtonDeterminism_statement (m : ℝ) (V : ℝ → ℝ) : Prop :=
  (m ≠ 0) → (∃ K : NNReal, LipschitzWith K (deriv V)) →
    ∀ x₁ x₂ : ℝ → ℝ,
      NewtonLaw m (fun x _ => -deriv V x) x₁ → NewtonLaw m (fun x _ => -deriv V x) x₂ →
      Differentiable ℝ x₁ → Differentiable ℝ x₂ →
      Differentiable ℝ (deriv x₁) → Differentiable ℝ (deriv x₂) →
      x₁ 0 = x₂ 0 → deriv x₁ 0 = deriv x₂ 0 →
      ∀ t, x₁ t = x₂ t

/-! ## §1.2 The statistical interpretation -/

/-- Griffiths Eq. (1.3) and footnote 3: the probability density `|Ψ|² = Ψ* Ψ` is real and
non-negative. Here we record the identity `|Ψ|² = Ψ*Ψ` (as a complex number). -/
theorem probDensity_eq_conj_mul (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    (probDensity Ψ x t : ℂ) = conj (Ψ x t) * Ψ x t := by
  unfold probDensity
  exact normSq_eq_conj_mul_self

/-- Griffiths footnote 3: `|Ψ|²` is non-negative (as a probability must be). -/
theorem probDensity_nonneg (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) : 0 ≤ probDensity Ψ x t :=
  normSq_nonneg _

/-- Griffiths Eq. (1.3): the probability of finding the particle between `a` and `b` is
`∫_a^b |Ψ(x,t)|² dx` (Core `probBetween`). This is non-negative for `a ≤ b`. -/
theorem probBetween_nonneg (Ψ : ℝ → ℝ → ℂ) {a b t : ℝ} (hab : a ≤ b) :
    0 ≤ probBetween Ψ a b t := by
  unfold probBetween
  exact intervalIntegral.integral_nonneg hab (fun x _ => probDensity_nonneg Ψ x t)

/-- Griffiths Eq. (1.3), additivity: the probability between `a` and `c` is the sum of the
probabilities between `a` and `b`, and between `b` and `c`. The integrability of `|Ψ|²`
on the two intervals is a standing hypothesis. -/
theorem probBetween_add (Ψ : ℝ → ℝ → ℂ) {a b c t : ℝ}
    (hab : IntervalIntegrable (fun x => probDensity Ψ x t) volume a b)
    (hbc : IntervalIntegrable (fun x => probDensity Ψ x t) volume b c) :
    probBetween Ψ a b t + probBetween Ψ b c t = probBetween Ψ a c t := by
  unfold probBetween
  exact intervalIntegral.integral_add_adjacent_intervals hab hbc

/-- Griffiths Eq. (1.3), "probability is the area under the graph of |Ψ|²": for `a ≤ b`,
`probBetween` is the Lebesgue integral of `|Ψ|²` over the closed interval `[a, b]`. -/
theorem probBetween_eq_setIntegral (Ψ : ℝ → ℝ → ℂ) {a b t : ℝ} (hab : a ≤ b) :
    probBetween Ψ a b t = ∫ x in Set.Icc a b, probDensity Ψ x t := by
  unfold probBetween
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

/-- Griffiths Eq. (1.3): an empty interval carries no probability. -/
theorem probBetween_self (Ψ : ℝ → ℝ → ℂ) (a t : ℝ) : probBetween Ψ a a t = 0 := by
  unfold probBetween
  exact intervalIntegral.integral_same

/-! ## Example 1.1 — electron interference (mathematical content)

The example asserts that two waves in phase interfere constructively and out of phase
destructively, and that the superposition of two slit amplitudes produces the
interference pattern. The following are the exact identities behind that statement. -/

/-- Example 1.1: for two amplitudes `ψ₁`, `ψ₂` arriving at a point of the screen
(from the two slits), the detected density is
`|ψ₁ + ψ₂|² = |ψ₁|² + |ψ₂|² + 2 Re(ψ₁* ψ₂)`; the last term is the interference term. -/
theorem two_slit_density (ψ₁ ψ₂ : ℂ) :
    normSq (ψ₁ + ψ₂) = normSq ψ₁ + normSq ψ₂ + 2 * (conj ψ₁ * ψ₂).re := by
  simp only [normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]
  ring

/-- Example 1.1 (phase dependence): two equal-modulus waves with phase difference `θ`
give the density `|ψ|² (2 + 2 cos θ)`. -/
theorem interference_phase (ψ : ℂ) (θ : ℝ) :
    normSq (ψ + exp ((θ : ℂ) * I) * ψ) = normSq ψ * (2 + 2 * Real.cos θ) := by
  have h1 : normSq (1 + exp ((θ : ℂ) * I)) = 2 + 2 * Real.cos θ := by
    rw [normSq_apply]
    simp only [add_re, add_im, one_re, one_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have e : ψ + exp ((θ : ℂ) * I) * ψ = (1 + exp ((θ : ℂ) * I)) * ψ := by ring
  rw [e, normSq_mul, h1, mul_comm]

/-- Example 1.1: waves in phase interfere constructively (density `4|ψ|²`), while waves
out of phase interfere destructively (density `0`). -/
theorem interference_in_and_out_of_phase (ψ : ℂ) :
    normSq (ψ + exp ((0 : ℝ) * I : ℂ) * ψ) = 4 * normSq ψ ∧
      normSq (ψ + exp ((Real.pi : ℂ) * I) * ψ) = 0 := by
  constructor
  · rw [interference_phase]
    simp only [Real.cos_zero]
    ring
  · rw [interference_phase]
    simp [Real.cos_pi]

end Griffiths.Ch1
