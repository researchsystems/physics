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

/-- Griffiths Eqs. (1.26)–(1.27): the time derivative of the normalization integral is a
boundary term `(iħ/2m)(Ψ* ∂Ψ/∂x − ∂Ψ*/∂x Ψ)` evaluated at `±∞`. If `Ψ` and `∂Ψ/∂x` go to
zero at `±∞` (the book's footnote 15), that term vanishes, so the integral of
`∂|Ψ|²/∂t` is zero. -/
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
  have hderiv : ∀ x, HasDerivAt (fun y => (normBracket ħ m Ψ y t).re)
      (densityTimeDeriv Ψ x t) x :=
    fun x => hasDerivAt_bracket_re hħ hm hSE t (hdx t) (hdx2 t) x
  have hB : ∀ {l : Filter ℝ}, Tendsto (fun x => Ψ x t) l (𝓝 0) →
      Tendsto (fun x => pdx Ψ x t) l (𝓝 0) →
      Tendsto (fun x => (normBracket ħ m Ψ x t).re) l (𝓝 0) := by
    intro l h1 h2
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
  have htop := hB hΨtop hpxtop
  have hbot := hB hΨbot hpxbot
  have := integral_of_hasDerivAt_of_tendsto hderiv hF'int hbot htop
  simpa using this

/-- Griffiths Eq. (1.27) and the closing argument of §1.4: if `Ψ` solves the
Schrödinger equation, is square-integrable, and satisfies the boundary conditions at
`±∞`, then the normalization integral is constant in time. Hence a wave function
normalized at `t = 0` stays normalized for all `t`. -/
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
  have hd : ∀ t, HasDerivAt (fun s => ∫ x, probDensity Ψ x s) 0 t := by
    intro t
    obtain ⟨hF'int, hh⟩ := hasDerivAt_integral_density hSE hdx hdt hint hdom hħ hm t
    obtain ⟨h1, h2, h3, h4⟩ := hbdry t
    rw [integral_densityTimeDeriv_eq_zero hħ hm hSE hdx hdx2 t hF'int h1 h2 h3 h4] at hh
    exact hh
  have hconst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv)
  intro t
  exact (hconst t 0).trans h0

end Griffiths.Ch1
