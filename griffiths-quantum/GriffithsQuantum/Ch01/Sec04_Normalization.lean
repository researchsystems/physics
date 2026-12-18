import Mathlib
import GriffithsQuantum.Core.Basic

/-!
# Section 1.4 — Normalization (Griffiths & Schroeter, *Introduction to Quantum
Mechanics*, 3rd ed., pp. 14–15), with Problems 1.4 and 1.5

This file formalises the normalization condition for the wave function and the
proof that the Schrödinger equation preserves it.

* Eq. (1.20): `∫ |Ψ(x,t)|² dx = 1`, i.e. `IsNormalizedAt Ψ t` (Core).
* Eq. (1.21)–(1.22): differentiating the normalization integral under the
  integral sign, with the product rule for `∂|Ψ|²/∂t`
  (`hasDerivAt_integral_density`, `hasDerivAt_normSq_path`).
* Eq. (1.23)–(1.24): the Schrödinger equation solved for `∂Ψ/∂t` and for its
  complex conjugate (`eq_1_23`, `eq_1_24`).
* Eq. (1.25): `∂|Ψ|²/∂t = ∂/∂x [(iħ/2m)(Ψ* ∂Ψ/∂x − ∂Ψ*/∂x Ψ)]`
  (`eq_1_25`, `hasDerivAt_normBracket`).
* Eq. (1.26)–(1.27): the integral of `∂|Ψ|²/∂t` is a boundary term, which
  vanishes when `Ψ` and `∂Ψ/∂x` go to zero at `±∞`. Hence the normalization
  integral is constant in time (`normalized_preserved`).

Regularity. The book's argument tacitly assumes that the wave function is
smooth, square-integrable, and that differentiation under the integral sign is
allowed, together with the footnote that `Ψ` and all its derivatives vanish at
infinity. These are stated explicitly as hypotheses (`hdx`, `hdt`, `hdx2`,
`hint`, `hdom`, `hbdry`). No conclusion is assumed.

Problems 1.4 and 1.5 are formalised in `Griffiths.Ch1.Problem1_4` and
`Griffiths.Ch1.Problem1_5` at the end of this file.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace Griffiths.Ch1

open Quantum

/-- The probability-density time derivative `∂|Ψ|²/∂t`, written in the product-rule
form of Griffiths Eq. (1.22): `Ψ* ∂Ψ/∂t + (∂Ψ/∂t)* Ψ`, taken as its real part. -/
def densityTimeDeriv (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  (conj (Ψ x t) * pdt Ψ x t + Ψ x t * conj (pdt Ψ x t)).re

/-- The bracket `(iħ/2m)(Ψ* ∂Ψ/∂x − ∂Ψ*/∂x Ψ)` appearing in Griffiths Eqs. (1.25)–(1.26). -/
def normBracket (ħ m : ℝ) (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (I * (ħ : ℂ) / (2 * (m : ℂ))) * (conj (Ψ x t) * pdx Ψ x t - conj (pdx Ψ x t) * Ψ x t)

/-! ## Product rule for `|Ψ|²` (Eq. 1.22) -/

/-- Griffiths Eq. (1.22): for a differentiable path `g`, the derivative of `|g|²` is
`g* g' + (g')* g`, taken as its real part. -/
theorem hasDerivAt_normSq_path {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun s => normSq (g s)) (conj (g t) * g' + g t * conj g').re t := by
  have hc : HasDerivAt (fun s => conj (g s)) (conj g') t := by
    have := h.star
    simpa [Complex.star_def] using this
  have hP : HasDerivAt (fun s => g s * conj (g s)) (g' * conj (g t) + g t * conj g') t :=
    h.mul hc
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hP
  have hfun : (Complex.reCLM ∘ fun s => g s * conj (g s)) = fun s => normSq (g s) := by
    funext s
    simp [Complex.mul_conj]
  rw [hfun] at hre
  simpa [Complex.reCLM_apply, mul_comm, add_comm] using hre

/-- Griffiths Eq. (1.22), pointwise: the product rule for `∂|Ψ|²/∂t` in terms of the
partial derivative `∂Ψ/∂t` (real-part form). -/
theorem hasDerivAt_probDensity_time (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) (hdt : Differentiable ℝ (fun s => Ψ x s)) :
    HasDerivAt (fun s => probDensity Ψ x s) (densityTimeDeriv Ψ x t) t :=
  hasDerivAt_normSq_path (hdt t).hasDerivAt

/-! ## The Schrödinger equation in the forms (1.23)–(1.24) -/

/-- Griffiths Eq. (1.23): `∂Ψ/∂t = (iħ/2m) ∂²Ψ/∂x² − (i/ħ) V Ψ`, solved from Eq. (1.1). -/
theorem eq_1_23 {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ}
    (hSE : SchrodingerEq ħ m V Ψ) (x t : ℝ) :
    pdt Ψ x t = (I * (ħ : ℂ) / (2 * (m : ℂ))) * pdx2 Ψ x t
      - (I / (ħ : ℂ)) * (V x t : ℂ) * Ψ x t := by
  have h := hSE x t
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hħinv : (ħ : ℂ)⁻¹ * (ħ : ℂ) = 1 := inv_mul_cancel₀ hħc
  have hI : I * (ħ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hħc
  have e : pdt Ψ x t = (I * (ħ : ℂ))⁻¹ * (I * (ħ : ℂ) * pdt Ψ x t) := by
    field_simp
  rw [e, h, mul_inv, Complex.inv_I]
  linear_combination (I * (ħ : ℂ) * pdx2 Ψ x t / (2 * (m : ℂ))) * hħinv

/-- Griffiths Eq. (1.24): the complex conjugate of Eq. (1.23),
`∂Ψ*/∂t = −(iħ/2m) ∂²Ψ*/∂x² + (i/ħ) V Ψ*`. -/
theorem eq_1_24 {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ}
    (hSE : SchrodingerEq ħ m V Ψ) (x t : ℝ) :
    conj (pdt Ψ x t) = -(I * (ħ : ℂ) / (2 * (m : ℂ))) * conj (pdx2 Ψ x t)
      + (I / (ħ : ℂ)) * (V x t : ℂ) * conj (Ψ x t) := by
  rw [eq_1_23 hħ hm hSE x t]
  simp only [map_sub, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat]
  ring

/-- Griffiths Eq. (1.25), in the form used for the divergence: the product-rule expression
equals `(iħ/2m)(Ψ* ∂²Ψ/∂x² − ∂²Ψ*/∂x² Ψ)`. The potential terms cancel. -/
theorem eq_1_25 {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ}
    (hSE : SchrodingerEq ħ m V Ψ) (x t : ℝ) :
    conj (Ψ x t) * pdt Ψ x t + Ψ x t * conj (pdt Ψ x t)
      = (I * (ħ : ℂ) / (2 * (m : ℂ))) * (conj (Ψ x t) * pdx2 Ψ x t - conj (pdx2 Ψ x t) * Ψ x t) := by
  rw [eq_1_24 hħ hm hSE x t, eq_1_23 hħ hm hSE x t]
  ring

/-! ## Derivative of the bracket in `x` (Eq. 1.25, right-hand side) -/

/-- Griffiths Eq. (1.25): the `x`-derivative of the bracket `(iħ/2m)(Ψ* ∂Ψ/∂x − ∂Ψ*/∂x Ψ)`
is `(iħ/2m)(Ψ* ∂²Ψ/∂x² − ∂²Ψ*/∂x² Ψ)`. -/
theorem hasDerivAt_normBracket {ħ m : ℝ} {Ψ : ℝ → ℝ → ℂ} (x t : ℝ)
    (hdx : Differentiable ℝ (fun y => Ψ y t))
    (hdx2 : Differentiable ℝ (fun y => pdx Ψ y t)) :
    HasDerivAt (fun y => normBracket ħ m Ψ y t)
      ((I * (ħ : ℂ) / (2 * (m : ℂ))) * (conj (Ψ x t) * pdx2 Ψ x t - conj (pdx2 Ψ x t) * Ψ x t)) x := by
  have h1 : HasDerivAt (fun y => Ψ y t) (pdx Ψ x t) x := (hdx x).hasDerivAt
  have h2 : HasDerivAt (fun y => pdx Ψ y t) (pdx2 Ψ x t) x := (hdx2 x).hasDerivAt
  have c1 : HasDerivAt (fun y => conj (Ψ y t)) (conj (pdx Ψ x t)) x := by
    have := h1.star
    simpa [Complex.star_def] using this
  have c2 : HasDerivAt (fun y => conj (pdx Ψ y t)) (conj (pdx2 Ψ x t)) x := by
    have := h2.star
    simpa [Complex.star_def] using this
  have hA := c1.mul h2
  have hB := c2.mul h1
  have hall := (hA.sub hB).const_mul (I * (ħ : ℂ) / (2 * (m : ℂ)))
  convert hall using 1
  · funext y
    simp only [normBracket, Pi.mul_apply, Pi.sub_apply]
  · ring

/-- Griffiths Eq. (1.25), real form: the real part of the bracket has derivative
`densityTimeDeriv` (the `∂|Ψ|²/∂t` of Eq. 1.22, using Eqs. 1.23–1.25). -/
theorem hasDerivAt_bracket_re {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ}
    (hSE : SchrodingerEq ħ m V Ψ) (t : ℝ)
    (hdx : Differentiable ℝ (fun y => Ψ y t))
    (hdx2 : Differentiable ℝ (fun y => pdx Ψ y t)) (x : ℝ) :
    HasDerivAt (fun y => (normBracket ħ m Ψ y t).re) (densityTimeDeriv Ψ x t) x := by
  have hd := hasDerivAt_normBracket (ħ := ħ) (m := m) x t hdx hdx2
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
  have hfun : (Complex.reCLM ∘ fun y => normBracket ħ m Ψ y t) = fun y => (normBracket ħ m Ψ y t).re := by
    funext y; rfl
  rw [hfun] at hre
  convert hre using 1
  unfold densityTimeDeriv
  rw [eq_1_25 hħ hm hSE x t]
  simp [Complex.reCLM_apply]

/-! ## Eqs. (1.21), (1.26), (1.27): the normalization integral is constant -/

/-- Griffiths Eq. (1.21): `d/dt ∫|Ψ|² dx = ∫ ∂|Ψ|²/∂t dx`, justified by dominated
differentiation under the integral sign (the regularity hypothesis `hdom` supplies
an integrable bound, uniform for `t` near `t₀`). -/
theorem hasDerivAt_integral_density {ħ m : ℝ} {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ}
    (hSE : SchrodingerEq ħ m V Ψ)
    (hdx : ∀ t, Differentiable ℝ (fun x => Ψ x t))
    (hdt : ∀ x, Differentiable ℝ (fun t => Ψ x t))
    (hint : ∀ t, Integrable (fun x => probDensity Ψ x t))
    (hdom : ∀ t₀, ∃ ε > 0, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ t, dist t t₀ < ε → ∀ x, ‖densityTimeDeriv Ψ x t‖ ≤ bound x)
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (t₀ : ℝ) :
    Integrable (fun x => densityTimeDeriv Ψ x t₀) ∧
    HasDerivAt (fun s => ∫ x, probDensity Ψ x s) (∫ x, densityTimeDeriv Ψ x t₀) t₀ := by
  obtain ⟨ε, hε, bound, hbi, hb⟩ := hdom t₀
  have hmeasF : ∀ t, Measurable (fun x => Ψ x t) := fun t => (hdx t).continuous.measurable
  have hF'meas : AEStronglyMeasurable (fun x => densityTimeDeriv Ψ x t₀) volume := by
    have heq : (fun x => densityTimeDeriv Ψ x t₀) = fun x =>
        ((I * (ħ : ℂ) / (2 * (m : ℂ))) * (conj (Ψ x t₀) * pdx2 Ψ x t₀
          - conj (pdx2 Ψ x t₀) * Ψ x t₀)).re := by
      funext x
      unfold densityTimeDeriv
      rw [eq_1_25 hħ hm hSE x t₀]
    rw [heq]
    apply Measurable.aestronglyMeasurable
    have m2 : Measurable (fun x => pdx2 Ψ x t₀) := measurable_deriv _
    have m1 := hmeasF t₀
    fun_prop
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun x => probDensity Ψ x t) volume :=
    Filter.Eventually.of_forall fun t =>
      ((Complex.continuous_normSq.comp (hdx t).continuous).aestronglyMeasurable)
  have hdiff : ∀ᵐ x ∂(volume : Measure ℝ), ∀ s ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s' => probDensity Ψ x s') (densityTimeDeriv Ψ x s) s :=
    ae_of_all _ fun x s _ => hasDerivAt_probDensity_time Ψ x s (hdt x)
  have hbd : ∀ᵐ x ∂(volume : Measure ℝ), ∀ s ∈ Metric.ball t₀ ε,
      ‖densityTimeDeriv Ψ x s‖ ≤ bound x :=
    ae_of_all _ fun x s hs => hb s (Metric.mem_ball.mp hs) x
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x => probDensity Ψ x s) (F' := fun s x => densityTimeDeriv Ψ x s)
    (x₀ := t₀) (bound := bound) (s := Metric.ball t₀ ε) (Metric.ball_mem_nhds t₀ hε)
    hF_meas (hint t₀) hF'meas hbd hbi hdiff
  exact key

/-! ## Eqs. (1.26)–(1.27) and preservation of normalization -/

/-- Limit of the bracket: if `Ψ` and `∂Ψ/∂x` tend to `0` along a filter `l`, then the real part
of `(iħ/2m)(Ψ* ∂Ψ/∂x − ∂Ψ*/∂x Ψ)` tends to `0` along `l`. -/
theorem bracket_re_tendsto_zero {ħ m : ℝ} {Ψ : ℝ → ℝ → ℂ} {t : ℝ} {l : Filter ℝ}
    (h1 : Tendsto (fun x => Ψ x t) l (𝓝 0)) (h2 : Tendsto (fun x => pdx Ψ x t) l (𝓝 0)) :
    Tendsto (fun x => (normBracket ħ m Ψ x t).re) l (𝓝 0) := by
  have c1 : Tendsto (fun x => conj (Ψ x t)) l (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_conj.tendsto (0 : ℂ)).comp h1
  have c2 : Tendsto (fun x => conj (pdx Ψ x t)) l (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_conj.tendsto (0 : ℂ)).comp h2
  have hc := ((c1.mul h2).sub (c2.mul h1)).const_mul (I * (ħ : ℂ) / (2 * (m : ℂ)))
  have hcomplex : Tendsto (fun x => normBracket ħ m Ψ x t) l (𝓝 0) := by
    unfold normBracket
    simpa using hc
  have := (Complex.continuous_re.tendsto (0 : ℂ)).comp hcomplex
  simpa [Function.comp_def] using this

/-- Right-hand side of Griffiths Eq. (1.26), with general boundary values. The integral of
`∂|Ψ|²/∂t` (the right-hand side of Eq. (1.21) for `d/dt ∫|Ψ|² dx`) is the boundary term
`[Re((iħ/2m)(Ψ* ∂Ψ/∂x − ∂Ψ*/∂x Ψ))]` evaluated from `−∞` to `+∞`: if its limits are `Lp` at
`+∞` and `Lm` at `−∞`, the integral is `Lp − Lm`. The book's Eq. (1.26) is this with the
bracket's boundary values. -/
theorem integral_densityTimeDeriv_eq_boundary {ħ m : ℝ} {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ}
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hSE : SchrodingerEq ħ m V Ψ)
    (hdx : ∀ t, Differentiable ℝ (fun x => Ψ x t))
    (hdx2 : ∀ t, Differentiable ℝ (fun x => pdx Ψ x t))
    (t : ℝ) (hF'int : Integrable (fun x => densityTimeDeriv Ψ x t)) (Lp Lm : ℝ)
    (htop : Tendsto (fun x => (normBracket ħ m Ψ x t).re) atTop (𝓝 Lp))
    (hbot : Tendsto (fun x => (normBracket ħ m Ψ x t).re) atBot (𝓝 Lm)) :
    ∫ x, densityTimeDeriv Ψ x t = Lp - Lm := by
  have hderiv : ∀ x, HasDerivAt (fun y => (normBracket ħ m Ψ y t).re)
      (densityTimeDeriv Ψ x t) x :=
    fun x => hasDerivAt_bracket_re hħ hm hSE t (hdx t) (hdx2 t) x
  exact integral_of_hasDerivAt_of_tendsto hderiv hF'int hbot htop

/-- Intermediate step to Griffiths Eq. (1.27): if `Ψ` and `∂Ψ/∂x` go to zero at `±∞`
(footnote 15), the integral of `∂|Ψ|²/∂t` vanishes. This is the boundary form with both
boundary values `0`. The d/dt form of Eq. (1.27) is `hasDerivAt_normalization_zero`. -/
theorem integral_densityTimeDeriv_eq_zero {ħ m : ℝ} {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ}
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hSE : SchrodingerEq ħ m V Ψ)
    (hdx : ∀ t, Differentiable ℝ (fun x => Ψ x t))
    (hdx2 : ∀ t, Differentiable ℝ (fun x => pdx Ψ x t))
    (t : ℝ)
    (hF'int : Integrable (fun x => densityTimeDeriv Ψ x t))
    (hΨtop : Tendsto (fun x => Ψ x t) atTop (𝓝 0))
    (hΨbot : Tendsto (fun x => Ψ x t) atBot (𝓝 0))
    (hpxtop : Tendsto (fun x => pdx Ψ x t) atTop (𝓝 0))
    (hpxbot : Tendsto (fun x => pdx Ψ x t) atBot (𝓝 0)) :
    ∫ x, densityTimeDeriv Ψ x t = 0 := by
  rw [integral_densityTimeDeriv_eq_boundary hħ hm hSE hdx hdx2 t hF'int 0 0
    (bracket_re_tendsto_zero hΨtop hpxtop) (bracket_re_tendsto_zero hΨbot hpxbot), sub_self]

/-- Eqs. (1.21) and (1.27) combined, as a derivative statement: the normalization integral
`s ↦ ∫|Ψ(x,s)|² dx` has derivative `0` at every time `t`. -/
theorem hasDerivAt_normalization_zero {ħ m : ℝ} {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ}
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hSE : SchrodingerEq ħ m V Ψ)
    (hdx : ∀ t, Differentiable ℝ (fun x => Ψ x t))
    (hdt : ∀ x, Differentiable ℝ (fun t => Ψ x t))
    (hdx2 : ∀ t, Differentiable ℝ (fun x => pdx Ψ x t))
    (hint : ∀ t, Integrable (fun x => probDensity Ψ x t))
    (hdom : ∀ t₀, ∃ ε > 0, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ t, dist t t₀ < ε → ∀ x, ‖densityTimeDeriv Ψ x t‖ ≤ bound x)
    (hbdry : ∀ t, Tendsto (fun x => Ψ x t) atTop (𝓝 0) ∧ Tendsto (fun x => Ψ x t) atBot (𝓝 0) ∧
      Tendsto (fun x => pdx Ψ x t) atTop (𝓝 0) ∧ Tendsto (fun x => pdx Ψ x t) atBot (𝓝 0))
    (t : ℝ) : HasDerivAt (fun s => ∫ x, probDensity Ψ x s) 0 t := by
  obtain ⟨hF'int, hh⟩ := hasDerivAt_integral_density hSE hdx hdt hint hdom hħ hm t
  obtain ⟨h1, h2, h3, h4⟩ := hbdry t
  rw [integral_densityTimeDeriv_eq_zero hħ hm hSE hdx hdx2 t hF'int h1 h2 h3 h4] at hh
  exact hh

/-- Griffiths Eq. (1.26) as a derivative statement, with general boundary values: the normalization
integral `s ↦ ∫|Ψ(x,s)|² dx` has derivative `Lp − Lm` at `t`, where `Lp`, `Lm` are the limits at
`±∞` of the real part of the bracket in Eq. (1.25). Eq. (1.21) supplies the derivative and
`integral_densityTimeDeriv_eq_boundary` evaluates the integral. -/
theorem hasDerivAt_normalization_boundary {ħ m : ℝ} {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ}
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hSE : SchrodingerEq ħ m V Ψ)
    (hdx : ∀ t, Differentiable ℝ (fun x => Ψ x t))
    (hdt : ∀ x, Differentiable ℝ (fun t => Ψ x t))
    (hdx2 : ∀ t, Differentiable ℝ (fun x => pdx Ψ x t))
    (hint : ∀ t, Integrable (fun x => probDensity Ψ x t))
    (hdom : ∀ t₀, ∃ ε > 0, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ t, dist t t₀ < ε → ∀ x, ‖densityTimeDeriv Ψ x t‖ ≤ bound x)
    (t Lp Lm : ℝ)
    (htop : Tendsto (fun x => (normBracket ħ m Ψ x t).re) atTop (𝓝 Lp))
    (hbot : Tendsto (fun x => (normBracket ħ m Ψ x t).re) atBot (𝓝 Lm)) :
    HasDerivAt (fun s => ∫ x, probDensity Ψ x s) (Lp - Lm) t := by
  obtain ⟨hF'int, hh⟩ := hasDerivAt_integral_density hSE hdx hdt hint hdom hħ hm t
  rw [integral_densityTimeDeriv_eq_boundary hħ hm hSE hdx hdx2 t hF'int Lp Lm htop hbot] at hh
  exact hh

/-- Griffiths Eq. (1.27) and the closing argument of §1.4: if `Ψ` solves the
Schrödinger equation, is square-integrable, and satisfies the boundary conditions at
`±∞`, then the normalization integral is constant in time (`hasDerivAt_normalization_zero`).
Hence a wave function normalized at `t = 0` stays normalized for all `t`. -/
theorem normalized_preserved {ħ m : ℝ} {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ}
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hSE : SchrodingerEq ħ m V Ψ)
    (hdx : ∀ t, Differentiable ℝ (fun x => Ψ x t))
    (hdt : ∀ x, Differentiable ℝ (fun t => Ψ x t))
    (hdx2 : ∀ t, Differentiable ℝ (fun x => pdx Ψ x t))
    (hint : ∀ t, Integrable (fun x => probDensity Ψ x t))
    (hdom : ∀ t₀, ∃ ε > 0, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ t, dist t t₀ < ε → ∀ x, ‖densityTimeDeriv Ψ x t‖ ≤ bound x)
    (hbdry : ∀ t, Tendsto (fun x => Ψ x t) atTop (𝓝 0) ∧ Tendsto (fun x => Ψ x t) atBot (𝓝 0) ∧
      Tendsto (fun x => pdx Ψ x t) atTop (𝓝 0) ∧ Tendsto (fun x => pdx Ψ x t) atBot (𝓝 0))
    (h0 : IsNormalizedAt Ψ 0) :
    ∀ t, IsNormalizedAt Ψ t := by
  have hd : ∀ t, HasDerivAt (fun s => ∫ x, probDensity Ψ x s) 0 t :=
    hasDerivAt_normalization_zero hħ hm hSE hdx hdt hdx2 hint hdom hbdry
  have hconst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv)
  intro t
  exact (hconst t 0).trans h0

/-! ## Scaling and phase freedom (text after Eq. 1.20) -/

/-- Linearity of `∂/∂t`, used for the text after Eq. (1.20): `(cΨ)` has time derivative `c ∂Ψ/∂t`. -/
theorem pdt_smul (c : ℂ) (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    pdt (fun x t => c * Ψ x t) x t = c * pdt Ψ x t := by
  unfold pdt
  exact congrFun (deriv_const_mul_field' (v := fun s => Ψ x s) c) t

/-- Linearity of `∂/∂x`, used for the text after Eq. (1.20): `(cΨ)` has `x`-derivative `c ∂Ψ/∂x`. -/
theorem pdx_smul (c : ℂ) (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    pdx (fun x t => c * Ψ x t) x t = c * pdx Ψ x t := by
  unfold pdx
  exact congrFun (deriv_const_mul_field' (v := fun y => Ψ y t) c) x

/-- Linearity of `∂²/∂x²`, used for the text after Eq. (1.20): `(cΨ)` has second `x`-derivative
`c ∂²Ψ/∂x²`. -/
theorem pdx2_smul (c : ℂ) (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    pdx2 (fun x t => c * Ψ x t) x t = c * pdx2 Ψ x t := by
  unfold pdx2
  have hp : (fun y => pdx (fun x t => c * Ψ x t) y t) = fun y => c * pdx Ψ y t :=
    funext fun y => pdx_smul c Ψ y t
  rw [hp]
  exact congrFun (deriv_const_mul_field' (v := fun y => pdx Ψ y t) c) x

/-- Griffiths Eq. (1.1) is linear: if `Ψ` solves the Schrödinger equation, so does `c Ψ` for
every complex constant `c` (the text's "a glance reveals"). -/
theorem schrodingerEq_smul {ħ m : ℝ} {V : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ} (c : ℂ)
    (hSE : SchrodingerEq ħ m V Ψ) :
    SchrodingerEq ħ m V (fun x t => c * Ψ x t) := by
  intro x t
  rw [pdt_smul, pdx2_smul]
  linear_combination c * hSE x t

/-- `|c Ψ|² = |c|² |Ψ|²`. -/
theorem probDensity_smul (c : ℂ) (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    probDensity (fun x t => c * Ψ x t) x t = ‖c‖ ^ 2 * probDensity Ψ x t := by
  simp only [probDensity, Complex.normSq_eq_norm_sq, norm_mul, mul_pow]

/-- A phase `e^{iθ}` leaves the probability density unchanged, so the phase of the normalization
constant is physically irrelevant (text after Eq. 1.20). -/
theorem probDensity_phase (θ : ℝ) (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    probDensity (fun x t => Complex.exp (θ * I) * Ψ x t) x t = probDensity Ψ x t := by
  rw [probDensity_smul, Complex.norm_exp_ofReal_mul_I]
  simp

/-- Normalization of `c Ψ` fixes only `|c|`: if `Ψ` is normalized at `t` and `c Ψ` is too,
then `|c|² = 1`. -/
theorem norm_sq_eq_one_of_normalized {Ψ : ℝ → ℝ → ℂ} {t : ℝ} (c : ℂ)
    (h1 : IsNormalizedAt Ψ t) (h2 : IsNormalizedAt (fun x s => c * Ψ x s) t) :
    ‖c‖ ^ 2 = 1 := by
  unfold IsNormalizedAt at h1 h2
  simp only [probDensity_smul, MeasureTheory.integral_const_mul] at h2
  rw [h1, mul_one] at h2
  exact h2

/-- If `|c|² = 1` and `Ψ` is normalized at `t`, so is `c Ψ`. -/
theorem isNormalizedAt_smul {Ψ : ℝ → ℝ → ℂ} {t : ℝ} (c : ℂ)
    (h : IsNormalizedAt Ψ t) (hc : ‖c‖ ^ 2 = 1) :
    IsNormalizedAt (fun x s => c * Ψ x s) t := by
  unfold IsNormalizedAt at h ⊢
  simp only [probDensity_smul, MeasureTheory.integral_const_mul]
  rw [hc, one_mul, h]

/-- Griffiths text (after Eq. 1.20): the zero function is not normalizable, since its integral is
`0 ≠ 1`. -/
theorem not_isNormalizedAt_zero (t : ℝ) : ¬ IsNormalizedAt (fun _ _ => (0 : ℂ)) t := by
  unfold IsNormalizedAt probDensity
  simp

/-- Modulus freedom (text after Eq. 1.20): `cΨ` is normalized at `t` iff `|c|² ∫|Ψ|² dx = 1`.
This holds for every `c` and every `Ψ`, so normalizing fixes only `|c|`. -/
theorem normalized_smul_iff (Ψ : ℝ → ℝ → ℂ) (t : ℝ) (c : ℂ) :
    IsNormalizedAt (fun x s => c * Ψ x s) t ↔ ‖c‖ ^ 2 * ∫ x, probDensity Ψ x t = 1 := by
  unfold IsNormalizedAt
  simp only [probDensity_smul]
  rw [MeasureTheory.integral_const_mul]

/-- Griffiths text after Eq. (1.20): `Ψ` can be normalized by a constant factor iff `∫|Ψ|² dx` is
finite and strictly positive. An infinite integral (or `Ψ = 0`) cannot be normalized by any
factor, and otherwise a constant `c` with `|c|² ∫|Ψ|² = 1` exists (here `c` is real and positive). -/
theorem normalizable_iff (Ψ : ℝ → ℝ → ℂ) (t : ℝ) :
    (∃ c : ℂ, IsNormalizedAt (fun x s => c * Ψ x s) t) ↔
      Integrable (fun x => probDensity Ψ x t) ∧ 0 < ∫ x, probDensity Ψ x t := by
  constructor
  · rintro ⟨c, h⟩
    rw [normalized_smul_iff] at h
    have hint : Integrable (fun x => probDensity Ψ x t) := by
      by_contra hn
      rw [MeasureTheory.integral_undef hn, mul_zero] at h
      exact zero_ne_one h
    refine ⟨hint, lt_of_le_of_ne (MeasureTheory.integral_nonneg fun x => Complex.normSq_nonneg _) ?_⟩
    intro h0
    rw [← h0, mul_zero] at h
    exact zero_ne_one h
  · rintro ⟨_, hpos⟩
    have hs : 0 < Real.sqrt (∫ x, probDensity Ψ x t) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (∫ x, probDensity Ψ x t) ^ 2 = ∫ x, probDensity Ψ x t :=
      Real.sq_sqrt hpos.le
    refine ⟨(((Real.sqrt (∫ x, probDensity Ψ x t))⁻¹ : ℝ) : ℂ), ?_⟩
    rw [normalized_smul_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs), inv_pow, hsq]
    exact inv_mul_cancel₀ hpos.ne'

end Griffiths.Ch1

/-! ## Helper integrals used in Problems 1.4 and 1.5 -/

namespace Griffiths.Ch1.Helpers

/-- `∫_0^c (A x / c)² dx = A² c / 3`. -/
theorem integral_sq_linear {A c : ℝ} (hc : 0 < c) :
    ∫ x in (0 : ℝ)..c, (A * x / c) ^ 2 = A ^ 2 * c / 3 := by
  have e : (fun x : ℝ => (A * x / c) ^ 2) = fun x => (A ^ 2 / c ^ 2) * x ^ 2 := by
    funext x; ring
  rw [e, intervalIntegral.integral_const_mul, integral_pow]
  have hc' : c ≠ 0 := ne_of_gt hc
  (try field_simp) <;> (try norm_num) 

/-- `∫_0^c (b − u)(A u / c)² du = A² (b c/3 − c²/4)`. -/
theorem integral_weighted_sq {A b c : ℝ} (hc : c ≠ 0) :
    ∫ u in (0 : ℝ)..c, (b - u) * (A * u / c) ^ 2 = A ^ 2 * (b * c / 3 - c ^ 2 / 4) := by
  have e : (fun u : ℝ => (b - u) * (A * u / c) ^ 2)
      = fun u => (A ^ 2 / c ^ 2) * (b * u ^ 2 - u ^ 3) := by
    funext u; (try field_simp) <;> (try ring)
  rw [e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  (try field_simp) <;> (try norm_num) <;> (try ring)

/-- An interval integrable function on a degenerate interval. -/
theorem intervalIntegrable_degenerate (g : ℝ → ℝ) (a : ℝ) :
    IntervalIntegrable g volume a a := by
  rw [intervalIntegrable_iff]
  simp

/-- Integrability from an equality with a continuous function on a nondegenerate interval. -/
theorem intervalIntegrable_of_eqOn {g p : ℝ → ℝ} {c d : ℝ} (hp : Continuous p)
    (heq : Set.EqOn g p (Set.uIcc c d)) : IntervalIntegrable g volume c d :=
  (hp.continuousOn.congr heq).intervalIntegrable

/-- Splitting a normalization-type integral over `ℝ` at `a ≤ b`, for a function vanishing
outside `(0, b]`. -/
theorem integral_split {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hzero : ∀ x, x ∉ Set.Ioc 0 b → g x = 0)
    (h1 : IntervalIntegrable g volume 0 a) (h2 : IntervalIntegrable g volume a b) :
    ∫ x, g x = (∫ x in (0 : ℝ)..a, g x) + ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ b)]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm

end Griffiths.Ch1.Helpers

/-! ## Problem 1.4 -/

namespace Griffiths.Ch1.Problem1_4

open Griffiths.Ch1.Helpers Quantum

/-- Griffiths Problem 1.4: at `t = 0`, `Ψ(x,0) = A x/a` for `0 ≤ x ≤ a`,
`A(b−x)/(b−a)` for `a ≤ x ≤ b`, and `0` otherwise (`A, a, b` positive). At `x = a` both
branches equal `A`, so `Ψ` is continuous. The book takes `b > a`; the lemmas below that
assume only `a ≤ b` also cover the degenerate case `a = b` (the limiting check in part (d),
where the second branch is empty and `Ψ` is `A x/a` on `[0, a]`). -/
def psi (A a b : ℝ) (x : ℝ) : ℂ :=
  if 0 ≤ x ∧ x ≤ a then ((A * x / a : ℝ) : ℂ)
  else if a < x ∧ x ≤ b then ((A * (b - x) / (b - a) : ℝ) : ℂ)
  else 0

/-- The real density `|Ψ(x,0)|²` of Problem 1.4. -/
def dens (A a b : ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ a then (A * x / a) ^ 2
  else if a < x ∧ x ≤ b then (A * (b - x) / (b - a)) ^ 2
  else 0

/-- `|Ψ|²` computed from the complex wave function equals `dens`. -/
theorem normSq_psi (A a b x : ℝ) : normSq (psi A a b x) = dens A a b x := by
  unfold psi dens
  split_ifs
  · rw [Complex.normSq_ofReal, sq]
  · rw [Complex.normSq_ofReal, sq]
  · exact Complex.normSq_zero

/-- Griffiths Problem 1.4, density via Core: `|Ψ(x,0)|²` for the time-independent state. -/
theorem probDensity_psi (A a b x : ℝ) :
    probDensity (fun y _ => psi A a b y) x 0 = dens A a b x :=
  normSq_psi A a b x

/-- The density on the first branch `0 ≤ x ≤ a`: `(A x/a)²`. -/
theorem dens_first {A a b x : ℝ} (h0 : 0 ≤ x) (ha : x ≤ a) :
    dens A a b x = (A * x / a) ^ 2 := by
  unfold dens; rw [if_pos ⟨h0, ha⟩]

/-- The density on the second branch `a < x ≤ b`: `(A(b−x)/(b−a))²`. -/
theorem dens_second {A a b x : ℝ} (hax : a < x) (hxb : x ≤ b) :
    dens A a b x = (A * (b - x) / (b - a)) ^ 2 := by
  unfold dens
  rw [if_neg (fun h => absurd h.2 (not_le.mpr hax)), if_pos ⟨hax, hxb⟩]

/-- The density vanishes outside `(0, b]` (`0 < a ≤ b`). -/
theorem dens_outside {A a b x : ℝ} (ha : 0 < a) (hx : x ∉ Set.Ioc 0 b)
    (hab : a ≤ b) : dens A a b x = 0 := by
  unfold dens
  split_ifs with h1 h2
  · have hx0 : x = 0 := by
      rcases eq_or_lt_of_le h1.1 with h | h
      · exact h.symm
      · exact absurd ⟨h, by linarith [h1.2]⟩ hx
    rw [hx0]; simp
  · exact absurd ⟨by linarith [h2.1], h2.2⟩ hx
  · rfl

/-- On `[a,b]` the density agrees with the second-branch formula (including the endpoint `x = a`,
where both branches give `A²`). -/
theorem dens_eq_second_on {A a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Set.EqOn (dens A a b) (fun x => (A * (b - x) / (b - a)) ^ 2) (Set.uIcc a b) := by
  intro x hx
  rw [Set.uIcc_of_le hab.le] at hx
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h, dens_first ha.le le_rfl]
    have h1 : A * a / a = A := by field_simp
    have h2 : A * (b - a) / (b - a) = A := by
      have : b - a ≠ 0 := by linarith
      field_simp
    dsimp only
    rw [h1, h2]
  · exact dens_second h hx.2

/-- `∫_0^a |Ψ|² dx = A² a / 3` (the probability `P(0 ≤ x ≤ a)` times normalization). -/
theorem integral_dens_first {A a b : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, dens A a b x = A ^ 2 * a / 3 := by
  have heq : Set.EqOn (dens A a b) (fun x => (A * x / a) ^ 2) (Set.uIcc 0 a) := by
    intro x hx
    rw [Set.uIcc_of_le ha.le] at hx
    exact dens_first hx.1 hx.2
  rw [intervalIntegral.integral_congr heq, integral_sq_linear ha]

/-- `∫_a^b |Ψ|² dx = A² (b−a) / 3`. -/
theorem integral_dens_second {A a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, dens A a b x = A ^ 2 * (b - a) / 3 := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  · rw [intervalIntegral.integral_congr (dens_eq_second_on ha h)]
    have hcomp : ∫ x in a..b, (A * (b - x) / (b - a)) ^ 2
        = ∫ x in (0 : ℝ)..(b - a), (A * x / (b - a)) ^ 2 := by
      have := intervalIntegral.integral_comp_sub_left
        (f := fun u : ℝ => (A * u / (b - a)) ^ 2) (a := a) (b := b) b
      simpa [sub_self] using this
    rw [hcomp, integral_sq_linear (sub_pos.mpr h)]

/-- `∫_ℝ |Ψ|² dx = A² b / 3` (for `0 < a ≤ b`). This is the normalization integral. -/
theorem integral_dens {A a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x, dens A a b x = A ^ 2 * b / 3 := by
  have h1 : IntervalIntegrable (dens A a b) volume 0 a := by
    apply intervalIntegrable_of_eqOn (p := fun x => (A * x / a) ^ 2) (by fun_prop)
    intro x hx
    rw [Set.uIcc_of_le ha.le] at hx
    exact dens_first hx.1 hx.2
  have h2 : IntervalIntegrable (dens A a b) volume a b := by
    rcases eq_or_lt_of_le hab with h | h
    · subst h; exact intervalIntegrable_degenerate _ _
    · exact intervalIntegrable_of_eqOn (p := fun x => (A * (b - x) / (b - a)) ^ 2)
        (by fun_prop) (dens_eq_second_on ha h)
  rw [integral_split ha hab (fun x hx => dens_outside ha hx hab) h1 h2,
    integral_dens_first ha, integral_dens_second ha hab]
  ring

/-- Griffiths Problem 1.4(a): `Ψ(x,0)` is normalized iff `A = √(3/b)` (taking `A > 0`). -/
theorem normalized_iff {A a b : ℝ} (hA : 0 < A) (ha : 0 < a) (hab : a ≤ b) :
    IsNormalizedAt (fun y _ => psi A a b y) 0 ↔ A = Real.sqrt (3 / b) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hfun : (fun x => probDensity (fun y _ => psi A a b y) x 0) = dens A a b :=
    funext fun x => probDensity_psi A a b x
  unfold IsNormalizedAt
  rw [hfun, integral_dens ha hab]
  constructor
  · intro h
    have hA2 : A ^ 2 = 3 / b := by
      rw [eq_div_iff hb.ne']
      linarith
    rw [← hA2, Real.sqrt_sq hA.le]
  · intro h
    rw [h, Real.sq_sqrt (by positivity)]
    field_simp

/-- Griffiths Problem 1.4(b), sketch: the graph of `Ψ(x,0)` is continuous at the junctions
and vanishes at the ends. (The sketch itself is graphical; only these values are formalised.) -/
theorem sketch_values {A a b : ℝ} (ha : 0 < a) (hab : a < b) :
    psi A a b a = (A : ℂ) ∧ psi A a b 0 = 0 ∧ psi A a b b = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold psi
    rw [if_pos ⟨ha.le, le_rfl⟩]
    congr 1
    field_simp
  · unfold psi
    rw [if_pos ⟨le_rfl, ha.le⟩]
    simp
  · unfold psi
    rw [if_neg (fun h => absurd h.2 (not_le.mpr hab)), if_pos ⟨hab, le_rfl⟩]
    simp

/-- Griffiths Problem 1.4(c): the density `|Ψ(x,0)|²` is maximal at `x = a`, where it equals
`A²`. So the particle is most likely to be found near `x = a`. -/
theorem most_likely {A a b : ℝ} (hA : 0 < A) (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    dens A a b x ≤ dens A a b a := by
  have hda : dens A a b a = A ^ 2 := by
    rw [dens_first ha.le le_rfl]
    field_simp
  rw [hda]
  by_cases h1 : 0 ≤ x ∧ x ≤ a
  · rw [dens_first h1.1 h1.2]
    have ht : x / a ≤ 1 := (div_le_one ha).mpr h1.2
    have ht0 : 0 ≤ x / a := div_nonneg h1.1 ha.le
    have ht2 : (x / a) ^ 2 ≤ 1 := by nlinarith
    have e : A * x / a = A * (x / a) := by ring
    rw [e, mul_pow]
    have := mul_le_mul_of_nonneg_left ht2 (sq_nonneg A)
    linarith
  · by_cases h2 : a < x ∧ x ≤ b
    · rw [dens_second h2.1 h2.2]
      have hba : 0 < b - a := by linarith [h2.1, h2.2]
      have ht : (b - x) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith [h2.1])
      have ht0 : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith [h2.2]) hba.le
      have ht2 : ((b - x) / (b - a)) ^ 2 ≤ 1 := by nlinarith
      have e : A * (b - x) / (b - a) = A * ((b - x) / (b - a)) := by ring
      rw [e, mul_pow]
      have := mul_le_mul_of_nonneg_left ht2 (sq_nonneg A)
      linarith
    · unfold dens
      rw [if_neg h1, if_neg h2]
      positivity

/-- Griffiths Problem 1.4(c), uniqueness: the maximum is attained only at `x = a`. For every
`x ≠ a`, `|Ψ(x,0)|² < A² = |Ψ(a,0)|²`. (Degenerate case `a = b` included: then the second
branch is empty and the density is `< A²` off `[0,a]` trivially.) -/
theorem most_likely_unique {A a b : ℝ} (hA : 0 < A) (ha : 0 < a) (hab : a ≤ b) {x : ℝ}
    (hx : x ≠ a) : dens A a b x < dens A a b a := by
  have hda : dens A a b a = A ^ 2 := by
    rw [dens_first ha.le le_rfl]
    field_simp
  rw [hda]
  by_cases h1 : 0 ≤ x ∧ x ≤ a
  · rw [dens_first h1.1 h1.2]
    have hxa : x < a := lt_of_le_of_ne h1.2 hx
    have ht : x / a < 1 := (div_lt_one ha).mpr hxa
    have ht0 : 0 ≤ x / a := div_nonneg h1.1 ha.le
    have ht2 : (x / a) ^ 2 < 1 := by nlinarith
    have e : A * x / a = A * (x / a) := by ring
    rw [e, mul_pow]
    have := mul_lt_mul_of_pos_left ht2 (pow_pos hA 2)
    linarith
  · by_cases h2 : a < x ∧ x ≤ b
    · rw [dens_second h2.1 h2.2]
      have hba : 0 < b - a := by linarith [h2.1, h2.2]
      have ht : (b - x) / (b - a) < 1 := (div_lt_one hba).mpr (by linarith [h2.1])
      have ht0 : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith [h2.2]) hba.le
      have ht2 : ((b - x) / (b - a)) ^ 2 < 1 := by nlinarith
      have e : A * (b - x) / (b - a) = A * ((b - x) / (b - a)) := by ring
      rw [e, mul_pow]
      have := mul_lt_mul_of_pos_left ht2 (pow_pos hA 2)
      linarith
    · unfold dens
      rw [if_neg h1, if_neg h2]
      exact pow_pos hA 2

/-- `P(x ≤ a)`: the probability of finding the particle to the left of `a`, equal to
`∫_{−∞}^{a} |Ψ|² dx = A² a / 3` (Griffiths Problem 1.4(d)). -/
theorem prob_left_formula {A a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in Set.Iic a, dens A a b x = A ^ 2 * a / 3 := by
  have hz : ∀ x, x ∉ Set.Ioc 0 a → (Set.Iic a).indicator (dens A a b) x = 0 := by
    intro x hx
    by_cases hxa : x ∈ Set.Iic a
    · rw [Set.indicator_of_mem hxa]
      apply dens_outside ha _ (hab)
      intro hb
      exact hx ⟨hb.1, Set.mem_Iic.mp hxa⟩
    · simp [hxa]
  rw [← MeasureTheory.integral_indicator measurableSet_Iic,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← intervalIntegral.integral_of_le ha.le]
  have heq : Set.EqOn ((Set.Iic a).indicator (dens A a b)) (fun x => (A * x / a) ^ 2)
      (Set.uIcc 0 a) := by
    intro x hx
    rw [Set.uIcc_of_le ha.le] at hx
    rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx.2)]
    exact dens_first hx.1 hx.2
  rw [intervalIntegral.integral_congr heq, integral_sq_linear ha]

/-- Griffiths Problem 1.4(d), normalized: `P(x < a) = a/b`. Checks: `b = a` gives `1`
(all of the particle lies to the left of `a`), and `b = 2a` gives `1/2`. -/
theorem prob_left_normalized {A a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hnorm : A ^ 2 * b / 3 = 1) : ∫ x in Set.Iic a, dens A a b x = a / b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [prob_left_formula ha hab]
  have hA2 : A ^ 2 = 3 / b := by
    rw [eq_div_iff hb.ne']
    linarith
  rw [hA2]
  field_simp

/-- Griffiths Problem 1.4(d), limiting case `b = a`: the whole normalized particle lies to
the left of `a`, so `P(x < a) = 1`. -/
theorem prob_left_b_eq_a {A a : ℝ} (ha : 0 < a) (hnorm : A ^ 2 * a / 3 = 1) :
    ∫ x in Set.Iic a, dens A a a x = 1 := by
  rw [prob_left_normalized ha le_rfl (by linarith [hnorm]), div_self ha.ne']

/-- Griffiths Problem 1.4(d), limiting case `b = 2a`: `P(x < a) = 1/2`. -/
theorem prob_left_b_eq_two_a {A a : ℝ} (ha : 0 < a) (hnorm : A ^ 2 * (2 * a) / 3 = 1) :
    ∫ x in Set.Iic a, dens A a (2 * a) x = 1 / 2 := by
  rw [prob_left_normalized ha (by linarith) hnorm]
  all_goals (try field_simp)
  all_goals (try ring)

/-- `∫_0^c x (A x / c)² dx`-type integral used for `⟨x⟩`: `∫_0^a x (A x/a)² dx = A² a²/4`. -/
theorem integral_cubic {A a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, x * (A * x / a) ^ 2 = A ^ 2 * a ^ 2 / 4 := by
  have e : (fun x : ℝ => x * (A * x / a) ^ 2) = fun x => (A ^ 2 / a ^ 2) * x ^ 3 := by
    funext x
    (try field_simp) <;> (try ring)
  rw [e, intervalIntegral.integral_const_mul, integral_pow]
  have ha' : a ≠ 0 := ha.ne'
  (try field_simp) <;> (try norm_num) <;> (try ring)

/-- The second-piece weighted integral: `∫_a^b x (A(b−x)/(b−a))² dx = A² (b(b−a)/3 − (b−a)²/4)`. -/
theorem integral_weighted_second {A a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, x * (A * (b - x) / (b - a)) ^ 2
      = A ^ 2 * (b * (b - a) / 3 - (b - a) ^ 2 / 4) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  · have hcomp : ∫ x in a..b, x * (A * (b - x) / (b - a)) ^ 2
        = ∫ u in (0 : ℝ)..(b - a), (b - u) * (A * u / (b - a)) ^ 2 := by
      have := intervalIntegral.integral_comp_sub_left
        (f := fun u : ℝ => (b - u) * (A * u / (b - a)) ^ 2) (a := a) (b := b) b
      simpa [sub_sub_cancel, sub_self] using this
    rw [hcomp, integral_weighted_sq (sub_ne_zero.mpr h.ne')]

/-- Griffiths Problem 1.4(e): `⟨x⟩ = ∫ x |Ψ(x,0)|² dx = A²(a²/4 + b(b−a)/3 − (b−a)²/4)`. -/
theorem expect_x_formula {A a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x, x * dens A a b x = A ^ 2 * a ^ 2 / 4 + A ^ 2 * (b * (b - a) / 3 - (b - a) ^ 2 / 4) := by
  have h1 : IntervalIntegrable (fun x => x * dens A a b x) volume 0 a := by
    apply intervalIntegrable_of_eqOn (p := fun x => x * (A * x / a) ^ 2) (by fun_prop)
    intro x hx
    rw [Set.uIcc_of_le ha.le] at hx
    show x * dens A a b x = x * (A * x / a) ^ 2
    rw [dens_first hx.1 hx.2]
  have h2 : IntervalIntegrable (fun x => x * dens A a b x) volume a b := by
    rcases eq_or_lt_of_le hab with h | h
    · subst h; exact intervalIntegrable_degenerate _ _
    · apply intervalIntegrable_of_eqOn (p := fun x => x * (A * (b - x) / (b - a)) ^ 2)
        (by fun_prop)
      intro x hx
      show x * dens A a b x = x * (A * (b - x) / (b - a)) ^ 2
      rw [dens_eq_second_on ha h hx]
  have hzero : ∀ x, x ∉ Set.Ioc 0 b → x * dens A a b x = 0 := by
    intro x hx
    rw [dens_outside ha hx hab, mul_zero]
  rw [integral_split ha hab hzero h1 h2]
  have e1 : ∫ x in (0 : ℝ)..a, x * dens A a b x = A ^ 2 * a ^ 2 / 4 := by
    have heq : Set.EqOn (fun x => x * dens A a b x) (fun x => x * (A * x / a) ^ 2)
        (Set.uIcc 0 a) := by
      intro x hx
      rw [Set.uIcc_of_le ha.le] at hx
      show x * dens A a b x = x * (A * x / a) ^ 2
      rw [dens_first hx.1 hx.2]
    rw [intervalIntegral.integral_congr heq, integral_cubic ha]
  have e2 : ∫ x in a..b, x * dens A a b x
      = A ^ 2 * (b * (b - a) / 3 - (b - a) ^ 2 / 4) := by
    rcases eq_or_lt_of_le hab with h | h
    · subst h; simp
    · have heq : Set.EqOn (fun x => x * dens A a b x)
          (fun x => x * (A * (b - x) / (b - a)) ^ 2) (Set.uIcc a b) := by
        intro x hx
        show x * dens A a b x = x * (A * (b - x) / (b - a)) ^ 2
        rw [dens_eq_second_on ha h hx]
      rw [intervalIntegral.integral_congr heq, integral_weighted_second hab]
  rw [e1, e2]

/-- Griffiths Problem 1.4(e), normalized: `⟨x⟩ = (b + 2a)/4`. Checks: for `b = a` this
gives `3a/4`, which is the direct value for `Ψ = A x/a` on `[0,a]`. -/
theorem expect_x_normalized {A a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hnorm : A ^ 2 * b / 3 = 1) : ∫ x, x * dens A a b x = (b + 2 * a) / 4 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [expect_x_formula ha hab]
  have hA2 : A ^ 2 = 3 / b := by
    rw [eq_div_iff hb.ne']
    linarith
  rw [hA2]
  field_simp
  ring

/-- Problem 1.4 in Core terms: `∫ |Ψ(x,0)|² dx = A² b/3` for the state `psi`. -/
theorem integral_probDensity_psi {A a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x, probDensity (fun y _ => psi A a b y) x 0 = A ^ 2 * b / 3 := by
  have hfun : (fun x => probDensity (fun y _ => psi A a b y) x 0) = dens A a b :=
    funext fun x => probDensity_psi A a b x
  rw [hfun, integral_dens ha hab]

/-- Problem 1.4(d) in Core terms: under normalization, `P(x < a) = a/b` for the state `psi`,
written with `probDensity`. -/
theorem prob_left_psi_normalized {A a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hnorm : IsNormalizedAt (fun y _ => psi A a b y) 0) :
    ∫ x in Set.Iic a, probDensity (fun y _ => psi A a b y) x 0 = a / b := by
  have hA : A ^ 2 * b / 3 = 1 := by
    unfold IsNormalizedAt at hnorm
    rwa [integral_probDensity_psi ha hab] at hnorm
  have hfun : (fun x => probDensity (fun y _ => psi A a b y) x 0) = dens A a b :=
    funext fun x => probDensity_psi A a b x
  rw [hfun]
  exact prob_left_normalized ha hab hA

/-- Problem 1.4(e) in Core terms: under normalization, `⟨x⟩ = Quantum.expectX Ψ 0 = (b + 2a)/4`
for the state `psi`. -/
theorem expectX_psi_normalized {A a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hnorm : IsNormalizedAt (fun y _ => psi A a b y) 0) :
    Quantum.expectX (fun y _ => psi A a b y) 0 = (b + 2 * a) / 4 := by
  have hA : A ^ 2 * b / 3 = 1 := by
    unfold IsNormalizedAt at hnorm
    rwa [integral_probDensity_psi ha hab] at hnorm
  have hfun : (fun x => x * probDensity (fun y _ => psi A a b y) x 0)
      = fun x => x * dens A a b x :=
    funext fun x => by rw [probDensity_psi]
  unfold Quantum.expectX
  rw [hfun]
  exact expect_x_normalized ha hab hA

end Griffiths.Ch1.Problem1_4

/-! ## Problem 1.5 -/

namespace Griffiths.Ch1.Problem1_5

open Griffiths.Ch1.Helpers Quantum MeasureTheory Set

/-- Griffiths Problem 1.5: `Ψ(x,t) = A e^{−λ|x|} e^{−iωt}` (`A, λ, ω` positive). -/
def psi (A lam ω : ℝ) (x t : ℝ) : ℂ :=
  ((A * Real.exp (-lam * |x|) : ℝ) : ℂ) * Complex.exp (-I * (ω : ℂ) * (t : ℂ))

/-- The probability density `|Ψ|² = A² e^{−2λ|x|}` is time independent. -/
theorem probDensity_psi (A lam ω x t : ℝ) :
    probDensity (psi A lam ω) x t = A ^ 2 * Real.exp (-(2 * lam) * |x|) := by
  unfold probDensity psi
  have hexp : Complex.normSq (Complex.exp (-I * (ω : ℂ) * (t : ℂ))) = 1 := by
    rw [show -I * (ω : ℂ) * (t : ℂ) = (((-(ω * t)) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [Complex.normSq_mul, hexp, mul_one, Complex.normSq_ofReal]
  rw [show -(2 * lam) * |x| = (-lam * |x|) + (-lam * |x|) by ring, Real.exp_add]
  ring

/-- `∫_ℝ e^{−2λ|x|} dx = 1/λ`. -/
theorem integral_exp_abs {lam : ℝ} (hl : 0 < lam) :
    ∫ x : ℝ, Real.exp (-(2 * lam) * |x|) = 1 / lam := by
  have h := integral_comp_abs (f := fun u : ℝ => Real.exp (-(2 * lam) * u))
  rw [h, integral_exp_mul_Ioi (by linarith) 0]
  have : lam ≠ 0 := hl.ne'
  all_goals (try simp)
  all_goals (try field_simp)
  all_goals (try ring)

/-- `∫_0^∞ u² e^{−cu} du = 2/c³` (for `c > 0`), via the Gamma-function integral. -/
theorem moment2 {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-c * u) = 2 / c ^ 3 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 2) (b := c)
    one_pos (by norm_num) hc
  simp only [Real.rpow_one, Real.rpow_two] at h
  rw [h]
  rw [show (-((2 : ℝ) + 1)) / 1 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc.le,
    Real.rpow_natCast, show ((2 : ℝ) + 1) / 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial]
  have hc' : c ≠ 0 := hc.ne'
  (try field_simp) <;> (try norm_num [Nat.factorial]) <;> (try ring)

/-- `∫_ℝ x² e^{−2λ|x|} dx = 1/(2λ³)`. -/
theorem integral_sq_exp_abs {lam : ℝ} (hl : 0 < lam) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-(2 * lam) * |x|) = 1 / (2 * lam ^ 3) := by
  have h := integral_comp_abs (f := fun u : ℝ => u ^ 2 * Real.exp (-(2 * lam) * u))
  have e : ∫ x : ℝ, x ^ 2 * Real.exp (-(2 * lam) * |x|)
      = ∫ x : ℝ, |x| ^ 2 * Real.exp (-(2 * lam) * |x|) := by
    simp only [sq_abs]
  rw [e, h, moment2 (c := 2 * lam) (by linarith)]
  have : lam ≠ 0 := hl.ne'
  field_simp

/-- Griffiths Problem 1.5(a): `Ψ(x,t)` is normalized (at any time `t`) iff `A = √λ`. The density
is time independent (`probDensity_psi`). -/
theorem normalized_iff {A lam ω : ℝ} (hA : 0 < A) (hl : 0 < lam) (t : ℝ) :
    IsNormalizedAt (psi A lam ω) t ↔ A = Real.sqrt lam := by
  unfold IsNormalizedAt
  simp only [probDensity_psi]
  rw [MeasureTheory.integral_const_mul, integral_exp_abs hl]
  constructor
  · intro h
    have hA2 : A ^ 2 = lam := by
      field_simp at h
      linarith
    rw [← hA2, Real.sqrt_sq hA.le]
  · intro h
    rw [h, Real.sq_sqrt hl.le]
    field_simp

/-- `⟨x⟩ = ∫ x |Ψ|² dx = 0` (Griffiths Problem 1.5(b)), by symmetry of `|Ψ|²`. -/
theorem expectX_eq_zero (A lam ω t : ℝ) :
    Quantum.expectX (psi A lam ω) t = 0 := by
  unfold Quantum.expectX
  simp only [probDensity_psi]
  have h : ∫ x : ℝ, (-x) * (A ^ 2 * Real.exp (-(2 * lam) * |-x|))
      = ∫ x : ℝ, x * (A ^ 2 * Real.exp (-(2 * lam) * |x|)) :=
    MeasureTheory.integral_neg_eq_self (fun x : ℝ => x * (A ^ 2 * Real.exp (-(2 * lam) * |x|))) volume
  have e2 : ∫ x : ℝ, (-x) * (A ^ 2 * Real.exp (-(2 * lam) * |-x|))
      = -∫ x : ℝ, x * (A ^ 2 * Real.exp (-(2 * lam) * |x|)) := by
    rw [← MeasureTheory.integral_neg]
    congr 1
    funext x
    rw [abs_neg]
    ring
  linarith

/-- `⟨x²⟩ = ∫ x² |Ψ|² dx = 1/(2λ²)` (Griffiths Problem 1.5(b)), with `A² = λ`. -/
theorem expectX2_eq {A lam ω t : ℝ} (hl : 0 < lam) (hA2 : A ^ 2 = lam) :
    ∫ x, x ^ 2 * probDensity (psi A lam ω) x t = 1 / (2 * lam ^ 2) := by
  simp only [probDensity_psi]
  have e : (fun x : ℝ => x ^ 2 * (A ^ 2 * Real.exp (-(2 * lam) * |x|)))
      = fun x => A ^ 2 * (x ^ 2 * Real.exp (-(2 * lam) * |x|)) := by
    funext x; ring
  rw [e, MeasureTheory.integral_const_mul, integral_sq_exp_abs hl, hA2]
  have : lam ≠ 0 := hl.ne'
  all_goals (try field_simp)

/-- The spread `σ = √(⟨x²⟩ − ⟨x⟩²)` (Griffiths Problem 1.5(c)), built from the expectation
values `⟨x⟩ = ∫ x|Ψ|² dx` (`Quantum.expectX`) and `⟨x²⟩ = ∫ x²|Ψ|² dx`. -/
def spreadX (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.sqrt ((∫ x, x ^ 2 * probDensity Ψ x t) - Quantum.expectX Ψ t ^ 2)

/-- Griffiths Problem 1.5(c): `σ = √(⟨x²⟩ − ⟨x⟩²) = 1/(√2 λ)` for the state of Problem 1.5 at
any time `t`, derived from `⟨x⟩ = 0` (`expectX_eq_zero`) and `⟨x²⟩ = 1/(2λ²)` (`expectX2_eq`). -/
theorem spreadX_psi {A lam ω : ℝ} (hl : 0 < lam) (hA2 : A ^ 2 = lam) (t : ℝ) :
    spreadX (psi A lam ω) t = 1 / (Real.sqrt 2 * lam) := by
  unfold spreadX
  rw [expectX_eq_zero, expectX2_eq (t := t) hl hA2]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : (1 : ℝ) / (2 * lam ^ 2) - 0 ^ 2 = (1 / (Real.sqrt 2 * lam)) ^ 2 := by
    rw [div_pow, mul_pow, h2]
    ring
  rw [key, Real.sqrt_sq (by positivity)]

/-- Tail integral over `|x| > σ` (for `σ > 0`): `∫_{|x|>σ} |Ψ|² dx = (A²/λ) e^{−2λσ}`. -/
theorem prob_outside_formula {A lam ω : ℝ} (hl : 0 < lam) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x in {x : ℝ | σ < |x|}, probDensity (psi A lam ω) x 0
      = A ^ 2 / lam * Real.exp (-(2 * lam) * σ) := by
  have hS : MeasurableSet {x : ℝ | σ < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hind : (fun x : ℝ => ({x : ℝ | σ < |x|}).indicator
      (fun y => probDensity (psi A lam ω) y 0) x)
      = fun x => (Ioi σ).indicator (fun y => probDensity (psi A lam ω) y 0) |x| := by
    funext x
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Set.mem_Ioi, probDensity_psi, abs_abs]
  rw [← MeasureTheory.integral_indicator hS, hind]
  have hc := integral_comp_abs (f := (Ioi σ).indicator
    (fun y => probDensity (psi A lam ω) y 0))
  rw [hc]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi]
  rw [Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hσ.le)]
  have hcongr : ∫ u in Ioi σ, probDensity (psi A lam ω) u 0
      = ∫ u in Ioi σ, A ^ 2 * Real.exp (-(2 * lam) * u) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [probDensity_psi]
    rw [abs_of_pos (show 0 < u from lt_trans hσ hu)]
  rw [hcongr, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith) σ]
  have : lam ≠ 0 := hl.ne'
  field_simp

/-- Griffiths Problem 1.5(c): at any time `t`, with `σ = spreadX Ψ t` and `⟨x⟩ = expectX Ψ t`,
the probability of finding the particle outside `⟨x⟩ ± σ`, i.e. on `{x | |x − ⟨x⟩| > σ}`, is
`e^{−√2}`. The expectation value `⟨x⟩` is `0` (`expectX_eq_zero`), so the range is `|x| > σ`. -/
theorem prob_outside_standard {A lam ω : ℝ} (hl : 0 < lam) (hnorm : A = Real.sqrt lam) (t : ℝ) :
    ∫ x in {x : ℝ | spreadX (psi A lam ω) t < |x - Quantum.expectX (psi A lam ω) t|},
      probDensity (psi A lam ω) x t = Real.exp (-Real.sqrt 2) := by
  have hA2 : A ^ 2 = lam := by
    rw [hnorm, Real.sq_sqrt hl.le]
  have hfun : (fun x => probDensity (psi A lam ω) x t) = fun x => probDensity (psi A lam ω) x 0 :=
    funext fun x => by rw [probDensity_psi, probDensity_psi]
  rw [hfun, expectX_eq_zero, spreadX_psi hl hA2]
  simp only [sub_zero]
  have hσ : 0 < 1 / (Real.sqrt 2 * lam) := by positivity
  rw [prob_outside_formula hl hσ, hA2]
  have hl0 : lam ≠ 0 := hl.ne'
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hexp : -(2 * lam) * (1 / (Real.sqrt 2 * lam)) = -Real.sqrt 2 := by
    have e : -(2 * lam) * (1 / (Real.sqrt 2 * lam)) = -(2 / Real.sqrt 2) := by
      field_simp
    rw [e, Real.div_sqrt]
  rw [hexp, div_self hl0, one_mul]

end Griffiths.Ch1.Problem1_5
