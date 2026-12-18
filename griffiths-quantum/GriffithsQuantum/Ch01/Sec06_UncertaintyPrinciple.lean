import Mathlib
import GriffithsQuantum.Core.Basic
import GriffithsQuantum.Core.Hilbert

/-!
# Section 1.6 — The Uncertainty Principle (Griffiths & Schroeter, *Introduction to
Quantum Mechanics*, 3rd ed., pp. 19–20), with Problem 1.9

This file formalises the section text:

* Eq. (1.39): the de Broglie formula `p = h/λ = 2πħ/λ` (`eq_1_39_deBroglie`).
* Eq. (1.40): Heisenberg's uncertainty principle `σ_x σ_p ≥ ħ/2`, in the abstract
  Hilbert-space setting of the Core (`eq_1_40_heisenberg`), and for wave functions in
  position space (`eq_1_40_wave`, proved under explicit regularity hypotheses).
* The qualitative discussion on pp. 19–20 is not a mathematical claim and is not
  formalised.

It also formalises Problem 1.9 (the Gaussian wave packet
`Ψ(x,t) = A e^{−a[(mx²/ħ) + it]}`): (a) normalisation, (b) the potential for which
it solves the Schrödinger equation, (c) the expectation values of `x, x², p, p²`,
and (d) `σ_x`, `σ_p` and their product.

Conventions: `ħ, m, a, A` are real parameters; `Ψ : ℝ → ℝ → ℂ`. Momentum-squared
expectation values use the standard sandwich `⟨p²⟩ = ∫ Ψ* (−ħ² ∂²Ψ/∂x²) dx`
(the operator `p̂² = (−iħ ∂/∂x)² = −ħ² ∂²/∂x²`).
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set Real
open scoped ComplexConjugate

namespace Griffiths.Ch1

open Quantum

/-! ## Section 1.6 text -/

/-- Griffiths Eq. (1.39), the de Broglie formula `p = h/λ = 2πħ/λ` (with `h = 2πħ`).
This is the algebraic content only (the physical postulate `p = h/λ` is not a theorem);
`lam` is the wavelength. See `eq_1_39_deBroglie_momentum` for the statement with `p`. -/
theorem eq_1_39_deBroglie (h ħ lam : ℝ) (hh : h = 2 * π * ħ) :
    h / lam = 2 * π * ħ / lam ∧ h / lam = ħ * (2 * π / lam) := by
  subst hh
  constructor
  · rfl
  · ring

/-- Griffiths Eq. (1.39) with the momentum: if `p = h/λ` and `h = 2πħ`, then `p = 2πħ/λ`. -/
theorem eq_1_39_deBroglie_momentum (p h ħ lam : ℝ) (hp : p = h / lam) (hh : h = 2 * π * ħ) :
    p = 2 * π * ħ / lam := by
  rw [hp, hh]

/-- Griffiths Eq. (1.39), wave form: the plane wave `ψ(x) = exp(2πi x/λ)` of wavelength `λ`
is an eigenfunction of `p̂ = −iħ d/dx` with eigenvalue `2πħ/λ = h/λ` (`h = 2πħ`).
The identification of this eigenvalue with the momentum is the de Broglie postulate
(footnote 21), which is not a theorem; this lemma records only the eigenvalue computation. -/
theorem eq_1_39_plane_wave (ħ lam : ℝ) (hlam : lam ≠ 0) (x : ℝ) :
    -I * ħ * deriv (fun y : ℝ => cexp (2 * π * I * (y : ℂ) / lam)) x
      = ((2 * π * ħ / lam : ℝ) : ℂ) * cexp (2 * π * I * (x : ℂ) / lam) := by
  have hl : HasDerivAt (fun y : ℝ => 2 * π * I * (y : ℂ) / (lam : ℂ))
      (2 * π * I / (lam : ℂ)) x := by
    have h0 : HasDerivAt (fun y : ℝ => 2 * π * I * (y : ℂ) / (lam : ℂ))
        (2 * π * I * ((1 : ℝ) : ℂ) / (lam : ℂ)) x :=
      ((hasDerivAt_id x).ofReal_comp.const_mul (2 * π * I)).div_const (lam : ℂ)
    exact h0.congr_deriv (by push_cast; ring)
  have hd := hl.cexp
  rw [hd.deriv]
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Griffiths Eq. (1.40), Heisenberg's uncertainty principle `σ_x σ_p ≥ ħ/2`, for a
normalized state of a pair of Hermitian operators `x̂, p̂` satisfying the canonical
commutation relation `[x̂, p̂] = iħ` (Griffiths Eq. 2.52). The inequality itself is
Eq. 3.63, a special case of the generalized principle Eq. 3.62 (proved in Chapter 3).
The proof is the Core theorem `Quantum.heisenberg_uncertainty`. -/
theorem eq_1_40_heisenberg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X P : H →ₗ[ℂ] H} (hX : IsHermitian X) (hP : IsHermitian P)
    {ħ : ℝ} (hħ : 0 ≤ ħ) (hcomm : ⁅X, P⁆ = (I * ħ) • (1 : H →ₗ[ℂ] H))
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    ħ / 2 ≤ stdDev X ψ * stdDev P ψ :=
  Quantum.heisenberg_uncertainty hX hP hħ hcomm hψ

/-- `⟨x²⟩ = ∫ x² |Ψ|² dx` for a wave function (Griffiths Eq. 1.18 with `f = x²`, §1.3). -/
def expectX2 (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ := ∫ x : ℝ, x ^ 2 * probDensity Ψ x t

/-- `⟨p²⟩ = ∫ Ψ* (−ħ² ∂²Ψ/∂x²) dx` (Griffiths §1.5, with `p̂² = −ħ² ∂²/∂x²`). -/
def expectP2 (ħ : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, conj (Ψ x t) * (-((ħ : ℂ) ^ 2) * pdx2 Ψ x t)

/-- `σ_x = √(⟨x²⟩ − ⟨x⟩²)` for a wave function (the standard deviation in `x`). -/
def sigmaX (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.sqrt (expectX2 Ψ t - expectX Ψ t ^ 2)

/-- `σ_p = √(⟨p²⟩ − ⟨p⟩²)` for a wave function (the real parts are the physical
expectation values). `Real.sqrt` of a negative number is `0` in Lean; under the hypotheses
of `eq_1_40_wave` the bracket is `ħ²·(∫|∂Ψ/∂x|² − (Im∫Ψ*∂Ψ/∂x)²) > 0`, so no truncation
occurs there. -/
def sigmaP (ħ : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.sqrt ((expectP2 ħ Ψ t).re - (expectP ħ Ψ t).re ^ 2)

lemma unc_int_mono {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {g : ℝ → ℝ}
    (hg : Integrable g) (hf : Continuous f) (h : ∀ x, ‖f x‖ ≤ g x) : Integrable f :=
  hg.mono' hf.aestronglyMeasurable (ae_of_all _ h)

lemma unc_int_congr_ofReal {r : ℝ → ℝ} {F : ℝ → ℂ} (hr : Integrable r)
    (h : ∀ x, F x = (r x : ℂ)) : Integrable F :=
  (hr.ofReal).congr (ae_of_all _ fun x => (h x).symm)

lemma unc_integrable_shift {S : ℝ → ℂ} (h1 : Integrable (fun x : ℝ => (x : ℂ) * S x))
    (h0 : Integrable S) (c : ℂ) : Integrable (fun x : ℝ => ((x : ℂ) - c) * S x) := by
  have := h1.sub (h0.const_mul c)
  convert this using 2 with x
  simp only [Pi.sub_apply]
  ring

lemma unc_cd_facts {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) :
    Continuous φ ∧ Continuous (deriv φ) ∧ Continuous (deriv (deriv φ)) ∧
    (∀ x, HasDerivAt φ (deriv φ x) x) ∧ (∀ x, HasDerivAt (deriv φ) (deriv (deriv φ) x) x) := by
  have h1 : ContDiff ℝ 1 (deriv φ) := ((contDiff_succ_iff_deriv (n := 1)).mp hφ).2.2
  have h2 : ContDiff ℝ 0 (deriv (deriv φ)) := ((contDiff_succ_iff_deriv (n := 0)).mp h1).2.2
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv φ) := h1.differentiable (by norm_num)
  exact ⟨hφ.continuous, h1.continuous, h2.continuous,
    fun x => (hd1 x).hasDerivAt, fun x => (hd2 x).hasDerivAt⟩

lemma unc_quad {A B R : ℝ} (hA : 0 ≤ A) (h : ∀ s : ℝ, 0 ≤ s ^ 2 * A - 2 * s * R + B) :
    R ^ 2 ≤ A * B := by
  have hB : 0 ≤ B := by simpa using h 0
  rcases eq_or_ne R 0 with hR | hR
  · subst hR
    simpa using mul_nonneg hA hB
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · exfalso
    have := h ((B + 1) / (2 * R))
    rw [← hA0] at this
    have e : 2 * ((B + 1) / (2 * R)) * R = B + 1 := by field_simp
    linarith
  · have := h (R / A)
    have e : (R / A) ^ 2 * A - 2 * (R / A) * R = -(R ^ 2 / A) := by
      field_simp
      ring
    have h2 : R ^ 2 / A ≤ B := by linarith
    rw [div_le_iff₀ hApos] at h2
    linarith [mul_comm A B]

/-- Cauchy–Schwarz for complex `L²` pairs, in quadratic form: `|⟨f|g⟩|² ≤ ‖f‖²‖g‖²`
(real parts). -/
lemma unc_cs {f g : ℝ → ℂ} (hff : Integrable (fun x => conj (f x) * f x))
    (hfg : Integrable (fun x => conj (f x) * g x)) (hgf : Integrable (fun x => conj (g x) * f x))
    (hgg : Integrable (fun x => conj (g x) * g x)) :
    (∫ x, conj (f x) * g x).re ^ 2 ≤ (∫ x, conj (f x) * f x).re * (∫ x, conj (g x) * g x).re := by
  have hgf_eq : ∫ x, conj (g x) * f x = conj (∫ x, conj (f x) * g x) := by
    rw [← integral_conj]
    congr 1
    funext x
    simp [mul_comm]
  have hA : 0 ≤ (∫ x, conj (f x) * f x).re := by
    have : ∫ x, conj (f x) * f x = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1
      funext x
      push_cast
      rw [Complex.conj_mul']
    rw [this, Complex.ofReal_re]
    exact integral_nonneg fun x => by positivity
  have key : ∀ s : ℝ, 0 ≤ s ^ 2 * (∫ x, conj (f x) * f x).re
      - 2 * s * (∫ x, conj (f x) * g x).re + (∫ x, conj (g x) * g x).re := by
    intro s
    have hpt : ∀ x, ((‖(s : ℂ) * f x - g x‖ ^ 2 : ℝ) : ℂ)
        = ((s ^ 2 : ℝ) : ℂ) * (conj (f x) * f x) - (s : ℂ) * (conj (f x) * g x)
          - (s : ℂ) * (conj (g x) * f x) + conj (g x) * g x := by
      intro x
      push_cast
      rw [← Complex.conj_mul']
      simp only [map_sub, map_mul, Complex.conj_ofReal]
      ring
    have hL : ∫ x, ((‖(s : ℂ) * f x - g x‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖(s : ℂ) * f x - g x‖ ^ 2 : ℝ) : ℂ) :=
      integral_ofReal
    have hI : ∫ x, ((‖(s : ℂ) * f x - g x‖ ^ 2 : ℝ) : ℂ)
        = ((s ^ 2 : ℝ) : ℂ) * (∫ x, conj (f x) * f x) - (s : ℂ) * (∫ x, conj (f x) * g x)
          - (s : ℂ) * conj (∫ x, conj (f x) * g x) + ∫ x, conj (g x) * g x := by
      have i1 : Integrable (fun x => ((s ^ 2 : ℝ) : ℂ) * (conj (f x) * f x)) := hff.const_mul _
      have i2 : Integrable (fun x => (s : ℂ) * (conj (f x) * g x)) := hfg.const_mul _
      have i3 : Integrable (fun x => (s : ℂ) * (conj (g x) * f x)) := hgf.const_mul _
      have j1 : Integrable (fun x => ((s ^ 2 : ℝ) : ℂ) * (conj (f x) * f x)
          - (s : ℂ) * (conj (f x) * g x)) := i1.sub i2
      have j2 : Integrable (fun x => ((s ^ 2 : ℝ) : ℂ) * (conj (f x) * f x)
          - (s : ℂ) * (conj (f x) * g x) - (s : ℂ) * (conj (g x) * f x)) := j1.sub i3
      simp_rw [hpt]
      rw [integral_add j2 hgg, integral_sub j1 i3, integral_sub i1 i2, integral_const_mul,
        integral_const_mul, integral_const_mul, hgf_eq]
    have hnn : 0 ≤ ∫ x, ‖(s : ℂ) * f x - g x‖ ^ 2 := integral_nonneg fun x => by positivity
    have h := congrArg Complex.re (hL.symm.trans hI)
    simp only [Complex.add_re, Complex.sub_re, Complex.conj_re,
      Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at h
    nlinarith [h, hnn]
  exact unc_quad hA key


lemma unc_key_ineq (x a b : ℝ) : |x| * (a * b) ≤ (x ^ 2 * a ^ 2 + b ^ 2) / 2 := by
  have h1 : (|x| * a) ^ 2 = x ^ 2 * a ^ 2 := by rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg (|x| * a - b), h1]

/-- Core of Eq. (1.40) for a wave function `φ` of one variable (time fixed):
`σ_x σ_p ≥ ħ/2` with `⟨x⟩`, `⟨x²⟩`, `⟨p⟩`, `⟨p²⟩` written as in Griffiths §1.4–1.5.
Proof: Cauchy–Schwarz applied to `f = (x−⟨x⟩)φ` and `g = φ' − ⟨φ|φ'⟩ φ`, with
`Re∫f*g = −1/2` from integration by parts and `Re⟨φ|φ'⟩ = 0`. -/
theorem unc_core (φ : ℝ → ℂ) (ħ : ℝ) (hħ : 0 < ħ) (hφ : ContDiff ℝ 2 φ)
    (hN : ∫ x, ‖φ x‖ ^ 2 = 1)
    (hX2 : Integrable (fun x : ℝ => x ^ 2 * ‖φ x‖ ^ 2))
    (hP2 : Integrable (fun x : ℝ => conj (φ x) * deriv (deriv φ) x))
    (hD : Integrable (fun x : ℝ => ‖deriv φ x‖ ^ 2)) :
    ħ / 2 ≤ √((∫ x, x ^ 2 * ‖φ x‖ ^ 2) - (∫ x, x * ‖φ x‖ ^ 2) ^ 2) *
      √((∫ x, conj (φ x) * (-((ħ : ℂ) ^ 2) * deriv (deriv φ) x)).re
        - (∫ x, conj (φ x) * (-I * ħ * deriv φ x)).re ^ 2) := by
  obtain ⟨hcφ, hcd, hcdd, hdφ, hddφ⟩ := unc_cd_facts hφ
  have hcj : Continuous (fun x => conj (φ x)) := Complex.continuous_conj.comp hcφ
  have hρ : Integrable (fun x : ℝ => ‖φ x‖ ^ 2) := by
    by_contra h
    rw [integral_undef h] at hN
    norm_num at hN
  have hXρ : Integrable (fun x : ℝ => x * ‖φ x‖ ^ 2) :=
    unc_int_mono ((hX2.add hρ).div_const 2) (continuous_id.mul (hcφ.norm.pow 2)) (fun x => by
      simp only [Pi.add_apply]
      have := unc_key_ineq x ‖φ x‖ ‖φ x‖
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖φ x‖)]
      nlinarith [this])
  have hF1 : Integrable (fun x : ℝ => conj (φ x) * deriv φ x) :=
    unc_int_mono ((hρ.add hD).div_const 2) (hcj.mul hcd) (fun x => by
      simp only [Pi.add_apply]
      rw [norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖φ x‖ - ‖deriv φ x‖)])
  have hF2 : Integrable (fun x : ℝ => conj (deriv φ x) * φ x) :=
    unc_int_mono ((hρ.add hD).div_const 2) ((Complex.continuous_conj.comp hcd).mul hcφ) (fun x => by
      simp only [Pi.add_apply]
      rw [norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖φ x‖ - ‖deriv φ x‖)])
  have hXF1 : Integrable (fun x : ℝ => (x : ℂ) * (conj (φ x) * deriv φ x)) :=
    unc_int_mono ((hX2.add hD).div_const 2) (Complex.continuous_ofReal.mul (hcj.mul hcd))
      (fun x => by
        simp only [Pi.add_apply]
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        have := unc_key_ineq x ‖φ x‖ ‖deriv φ x‖
        nlinarith [this])
  have hXF2 : Integrable (fun x : ℝ => (x : ℂ) * (conj (deriv φ x) * φ x)) :=
    unc_int_mono ((hX2.add hD).div_const 2)
      (Complex.continuous_ofReal.mul ((Complex.continuous_conj.comp hcd).mul hcφ))
      (fun x => by
        simp only [Pi.add_apply]
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        have := unc_key_ineq x ‖φ x‖ ‖deriv φ x‖
        nlinarith [this])
  have hρC : Integrable (fun x : ℝ => conj (φ x) * φ x) :=
    unc_int_congr_ofReal hρ (fun x => by simp [Complex.conj_mul'])
  have hDC : Integrable (fun x : ℝ => conj (deriv φ x) * deriv φ x) :=
    unc_int_congr_ofReal hD (fun x => by simp [Complex.conj_mul'])
  have hXρC : Integrable (fun x : ℝ => (x : ℂ) * (conj (φ x) * φ x)) :=
    unc_int_congr_ofReal hXρ (fun x => by simp [Complex.conj_mul'])
  have hderiv : ∀ x, HasDerivAt (fun y => conj (φ y) * φ y)
      (conj (deriv φ x) * φ x + conj (φ x) * deriv φ x) x := fun x => by
    have hs : HasDerivAt (fun y => conj (φ y)) (conj (deriv φ x)) x := (hdφ x).star
    have h : HasDerivAt (fun y => φ y * conj (φ y))
        (deriv φ x * conj (φ x) + φ x * conj (deriv φ x)) x := (hdφ x).mul hs
    rw [show (fun y => conj (φ y) * φ y) = fun y => φ y * conj (φ y) from
      funext fun y => mul_comm _ _]
    convert h using 1
    ring
  -- Re ∫ conj φ' φ = 0 ... J has zero real part
  have hIBP1 : ∫ x, (conj (deriv φ x) * φ x + conj (φ x) * deriv φ x) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable (f := fun y => conj (φ y) * φ y)
      (f' := fun x => conj (deriv φ x) * φ x + conj (φ x) * deriv φ x) hderiv
      (hF2.add hF1) hρC
  set J : ℂ := ∫ x, conj (φ x) * deriv φ x with hJ
  have hc2 : ∫ x, conj (deriv φ x) * φ x = conj J := by
    rw [hJ, ← integral_conj]
    congr 1
    funext x
    simp only [map_mul, Complex.conj_conj]
    ring
  have hJre : J.re = 0 := by
    rw [integral_add hF2 hF1, hc2] at hIBP1
    have := congrArg Complex.re hIBP1
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at this
    linarith
  -- ∫ conj φ φ'' = − ∫ |φ'|²
  have hIBP2 : ∫ x, conj (φ x) * deriv (deriv φ) x = -∫ x, conj (deriv φ x) * deriv φ x :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x => conj (φ x))
      (v := deriv φ) (u' := fun x => conj (deriv φ x)) (v' := deriv (deriv φ))
      (fun x _ => (hdφ x).star) (fun x _ => hddφ x) hP2 hDC hF1
  have hDval : ∫ x, conj (deriv φ x) * deriv φ x = ((∫ x, ‖deriv φ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext x
    simp [Complex.conj_mul']
  have hP2val : ∫ x, conj (φ x) * (-((ħ : ℂ) ^ 2) * deriv (deriv φ) x)
      = ((ħ ^ 2 * ∫ x, ‖deriv φ x‖ ^ 2 : ℝ) : ℂ) := by
    have e : (fun x => conj (φ x) * (-((ħ : ℂ) ^ 2) * deriv (deriv φ) x))
        = fun x => (-((ħ : ℂ) ^ 2)) * (conj (φ x) * deriv (deriv φ) x) := by
      funext x; ring
    rw [e, integral_const_mul, hIBP2, hDval]
    push_cast
    ring
  have hP1val : ∫ x, conj (φ x) * (-I * ħ * deriv φ x) = (-I * ħ) * J := by
    have e : (fun x => conj (φ x) * (-I * ħ * deriv φ x))
        = fun x => (-I * ħ) * (conj (φ x) * deriv φ x) := by
      funext x; ring
    rw [e, integral_const_mul]
  have hP1re : ((-I * ħ) * J).re = ħ * J.im := by
    simp [Complex.mul_re, Complex.mul_im, hJre]
  have hρCint : ∫ x : ℝ, conj (φ x) * φ x = 1 := by
    have : ∫ x : ℝ, conj (φ x) * φ x = ((∫ x : ℝ, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1
      funext x
      simp [Complex.conj_mul']
    rw [this, hN]
    simp
  obtain ⟨x0, hx0⟩ : ∃ r : ℝ, ∫ x : ℝ, x * ‖φ x‖ ^ 2 = r := ⟨_, rfl⟩
  rw [hx0]
  have hfin : Integrable (fun x : ℝ => (x - x0) ^ 2 * ‖φ x‖ ^ 2) := by
    refine ((hX2.sub (hXρ.const_mul (2 * x0))).add (hρ.const_mul (x0 ^ 2))).congr
      (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hVexpr : ∫ x : ℝ, (x - x0) ^ 2 * ‖φ x‖ ^ 2 = (∫ x, x ^ 2 * ‖φ x‖ ^ 2) - x0 ^ 2 := by
    have e : (fun x : ℝ => (x - x0) ^ 2 * ‖φ x‖ ^ 2)
        = fun x => (x ^ 2 * ‖φ x‖ ^ 2 - (2 * x0) * (x * ‖φ x‖ ^ 2)) + x0 ^ 2 * ‖φ x‖ ^ 2 := by
      funext x; ring
    have ia : Integrable (fun x : ℝ => x ^ 2 * ‖φ x‖ ^ 2 - (2 * x0) * (x * ‖φ x‖ ^ 2)) :=
      hX2.sub (hXρ.const_mul (2 * x0))
    have ib : Integrable (fun x : ℝ => x0 ^ 2 * ‖φ x‖ ^ 2) := hρ.const_mul (x0 ^ 2)
    rw [e, integral_add ia ib, integral_sub hX2 (hXρ.const_mul (2 * x0))]
    simp only [integral_const_mul]
    rw [hN, hx0]
    ring
  have hVnn : 0 ≤ (∫ x : ℝ, x ^ 2 * ‖φ x‖ ^ 2) - x0 ^ 2 := by
    rw [← hVexpr]
    exact integral_nonneg fun x => by positivity
  have h1 : Integrable (fun x : ℝ => conj (((x : ℂ) - x0) * φ x) * (((x : ℂ) - x0) * φ x)) :=
    unc_int_congr_ofReal hfin (fun x => by
      simp only [map_mul, map_sub, Complex.conj_ofReal]
      push_cast
      linear_combination ((x : ℂ) - x0) ^ 2 * Complex.conj_mul' (φ x))
  have e2 : ∀ x : ℝ, conj (((x : ℂ) - x0) * φ x) * (deriv φ x - J * φ x)
      = ((x : ℂ) - x0) * (conj (φ x) * deriv φ x) - J * (((x : ℂ) - x0) * (conj (φ x) * φ x)) := by
    intro x
    simp only [map_mul, map_sub, Complex.conj_ofReal]
    ring
  have h2 : Integrable (fun x : ℝ => conj (((x : ℂ) - x0) * φ x) * (deriv φ x - J * φ x)) := by
    simp_rw [e2]
    exact (unc_integrable_shift hXF1 hF1 (x0 : ℂ)).sub
      ((unc_integrable_shift hXρC hρC (x0 : ℂ)).const_mul J)
  have e3 : ∀ x : ℝ, conj (deriv φ x - J * φ x) * (((x : ℂ) - x0) * φ x)
      = ((x : ℂ) - x0) * (conj (deriv φ x) * φ x)
        - conj J * (((x : ℂ) - x0) * (conj (φ x) * φ x)) := by
    intro x
    simp only [map_mul, map_sub]
    ring
  have h3 : Integrable (fun x : ℝ => conj (deriv φ x - J * φ x) * (((x : ℂ) - x0) * φ x)) := by
    simp_rw [e3]
    exact (unc_integrable_shift hXF2 hF2 (x0 : ℂ)).sub
      ((unc_integrable_shift hXρC hρC (x0 : ℂ)).const_mul (conj J))
  have e4 : ∀ x : ℝ, conj (deriv φ x - J * φ x) * (deriv φ x - J * φ x)
      = conj (deriv φ x) * deriv φ x - J * (conj (deriv φ x) * φ x)
        - conj J * (conj (φ x) * deriv φ x) + (J * conj J) * (conj (φ x) * φ x) := by
    intro x
    simp only [map_mul, map_sub]
    ring
  have h4 : Integrable (fun x : ℝ => conj (deriv φ x - J * φ x) * (deriv φ x - J * φ x)) := by
    simp_rw [e4]
    exact ((hDC.sub (hF2.const_mul J)).sub (hF1.const_mul (conj J))).add
      (hρC.const_mul (J * conj J))
  have hIff : ∫ x : ℝ, conj (((x : ℂ) - x0) * φ x) * (((x : ℂ) - x0) * φ x)
      = ((∫ x : ℝ, (x - x0) ^ 2 * ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext x
    simp only [map_mul, map_sub, Complex.conj_ofReal]
    push_cast
    linear_combination ((x : ℂ) - x0) ^ 2 * Complex.conj_mul' (φ x)
  have hB0 : ∫ x : ℝ, ((x : ℂ) - x0) * (conj (φ x) * φ x) = 0 := by
    have e1 : ∫ x : ℝ, (x : ℂ) * (conj (φ x) * φ x) = (x0 : ℂ) := by
      rw [← hx0, ← integral_complex_ofReal]
      congr 1
      funext x
      simp [Complex.conj_mul']
    simp_rw [sub_mul]
    rw [integral_sub hXρC (hρC.const_mul (x0 : ℂ)), integral_const_mul, e1, hρCint]
    ring
  have hKfg : ∫ x : ℝ, conj (((x : ℂ) - x0) * φ x) * (deriv φ x - J * φ x)
      = ∫ x : ℝ, ((x : ℂ) - x0) * (conj (φ x) * deriv φ x) := by
    simp_rw [e2]
    rw [integral_sub (unc_integrable_shift hXF1 hF1 (x0 : ℂ))
      ((unc_integrable_shift hXρC hρC (x0 : ℂ)).const_mul J), integral_const_mul, hB0, mul_zero,
      sub_zero]
  obtain ⟨K, hK⟩ : ∃ K : ℂ, ∫ x : ℝ, ((x : ℂ) - x0) * (conj (φ x) * deriv φ x) = K := ⟨_, rfl⟩
  have hXS : Integrable (fun x : ℝ => (x : ℂ) * (conj (deriv φ x) * φ x + conj (φ x) * deriv φ x)) := by
    refine (hXF2.add hXF1).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, mul_add]
  have hS : Integrable (fun x : ℝ => conj (deriv φ x) * φ x + conj (φ x) * deriv φ x) :=
    hF2.add hF1
  have hIBP3 : ∫ x : ℝ, ((x : ℂ) - x0) * (conj (deriv φ x) * φ x + conj (φ x) * deriv φ x)
      = -∫ x : ℝ, conj (φ x) * φ x := by
    have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x : ℝ => (x : ℂ) - x0)
      (v := fun x : ℝ => conj (φ x) * φ x) (u' := fun _ => (1 : ℂ))
      (v' := fun x : ℝ => conj (deriv φ x) * φ x + conj (φ x) * deriv φ x)
      (fun x _ => by simpa using ((hasDerivAt_id x).ofReal_comp).sub_const (x0 : ℂ))
      (fun x _ => hderiv x) (unc_integrable_shift hXS hS (x0 : ℂ))
      (hρC.congr (ae_of_all _ fun x => by simp))
      (unc_integrable_shift hXρC hρC (x0 : ℂ))
    simpa only [one_mul] using this
  have hconjK : conj K = ∫ x : ℝ, ((x : ℂ) - x0) * (conj (deriv φ x) * φ x) := by
    rw [← hK, ← integral_conj]
    congr 1
    funext x
    simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have hsplit : ∫ x : ℝ, ((x : ℂ) - x0) * (conj (deriv φ x) * φ x + conj (φ x) * deriv φ x)
      = conj K + K := by
    simp_rw [mul_add]
    rw [integral_add (unc_integrable_shift hXF2 hF2 (x0 : ℂ)) (unc_integrable_shift hXF1 hF1 (x0 : ℂ)),
      ← hconjK, hK]
  have hF5 : conj K + K = -1 := by
    rw [← hsplit, hIBP3, hρCint]
  have hKre : K.re = -1 / 2 := by
    have := congrArg Complex.re hF5
    simp only [Complex.add_re, Complex.conj_re, Complex.neg_re, Complex.one_re] at this
    linarith
  have hcJ : conj J * J = (normSq J : ℂ) := by
    rw [mul_comm]
    exact Complex.mul_conj J
  have hIgg : ∫ x : ℝ, conj (deriv φ x - J * φ x) * (deriv φ x - J * φ x)
      = (((∫ x : ℝ, ‖deriv φ x‖ ^ 2) - normSq J : ℝ) : ℂ) := by
    simp_rw [e4]
    have i1 : Integrable (fun x : ℝ => conj (deriv φ x) * deriv φ x - J * (conj (deriv φ x) * φ x)) :=
      hDC.sub (hF2.const_mul J)
    have i2 : Integrable (fun x : ℝ => conj (deriv φ x) * deriv φ x - J * (conj (deriv φ x) * φ x)
        - conj J * (conj (φ x) * deriv φ x)) := i1.sub (hF1.const_mul (conj J))
    rw [integral_add i2 (hρC.const_mul (J * conj J)), integral_sub i1 (hF1.const_mul (conj J)),
      integral_sub hDC (hF2.const_mul J), integral_const_mul, integral_const_mul,
      integral_const_mul, hDval, ← hJ, hc2, hρCint]
    rw [Complex.mul_conj, hcJ]
    push_cast
    ring
  have hCS := unc_cs (f := fun x : ℝ => ((x : ℂ) - x0) * φ x)
    (g := fun x : ℝ => deriv φ x - J * φ x) h1 h2 h3 h4
  beta_reduce at hCS
  rw [hKfg, hK, hIff, hIgg, hKre, Complex.ofReal_re, Complex.ofReal_re, hVexpr] at hCS
  have hVB : 1 / 4 ≤ ((∫ x : ℝ, x ^ 2 * ‖φ x‖ ^ 2) - x0 ^ 2)
      * ((∫ x : ℝ, ‖deriv φ x‖ ^ 2) - normSq J) := by
    norm_num at hCS
    linarith
  have hBnn : 0 ≤ (∫ x : ℝ, ‖deriv φ x‖ ^ 2) - normSq J := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_nonneg hVnn (neg_nonneg.mpr hc.le)]
  have hW : (∫ x, conj (φ x) * (-((ħ : ℂ) ^ 2) * deriv (deriv φ) x)).re
      - (∫ x, conj (φ x) * (-I * ħ * deriv φ x)).re ^ 2
      = ħ ^ 2 * ((∫ x : ℝ, ‖deriv φ x‖ ^ 2) - normSq J) := by
    rw [hP2val, hP1val, hP1re, Complex.ofReal_re, Complex.normSq_apply, hJre]
    ring
  rw [hW, ← Real.sqrt_mul hVnn]
  calc ħ / 2 = √((ħ / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ √(((∫ x : ℝ, x ^ 2 * ‖φ x‖ ^ 2) - x0 ^ 2) * (ħ ^ 2 * ((∫ x : ℝ, ‖deriv φ x‖ ^ 2) - normSq J))) :=
      Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hVB (sq_nonneg ħ)])

/-- Griffiths Eq. (1.40) for wave functions in position space (proved; the proof
is `unc_core` after rewriting `probDensity` as `‖Ψ‖²`). For a normalized
`Ψ(·,t)` that is `C²` in `x`, with `x²|Ψ|²`, `Ψ* ∂²Ψ/∂x²` and `|∂Ψ/∂x|²` integrable (the
regularity side conditions of the integrations by parts), one has `σ_x σ_p ≥ ħ/2` with the
`σ`'s of `sigmaX`, `sigmaP`. No boundary condition at `±∞` is assumed:
integrability of the integrands forces the boundary terms of the integrations by parts to
vanish. §1.6 states the result without proof (proved in §3.5). -/
theorem eq_1_40_wave (ħ : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) (hħ : 0 ≤ ħ) (hN : IsNormalizedAt Ψ t)
    (hC : ContDiff ℝ 2 (fun y => Ψ y t))
    (hX2 : Integrable (fun x : ℝ => x ^ 2 * probDensity Ψ x t))
    (hP2 : Integrable (fun x : ℝ => conj (Ψ x t) * pdx2 Ψ x t))
    (hD : Integrable (fun x : ℝ => ‖pdx Ψ x t‖ ^ 2)) :
    ħ / 2 ≤ sigmaX Ψ t * sigmaP ħ Ψ t := by
  rcases hħ.eq_or_lt with h0 | hpos
  · rw [← h0, zero_div]
    unfold sigmaX sigmaP
    positivity
  · have hpd : ∀ x, probDensity Ψ x t = ‖Ψ x t‖ ^ 2 := fun x => by
      unfold probDensity
      rw [Complex.normSq_eq_norm_sq]
    have hN' : ∫ x : ℝ, ‖Ψ x t‖ ^ 2 = 1 := by
      unfold IsNormalizedAt at hN
      simpa only [hpd] using hN
    have hX2' : Integrable (fun x : ℝ => x ^ 2 * ‖Ψ x t‖ ^ 2) := by
      simpa only [hpd] using hX2
    have key := unc_core (fun y => Ψ y t) ħ hpos hC hN' hX2' hP2 hD
    unfold sigmaX sigmaP expectX2 expectX expectP2 expectP
    simp only [hpd]
    exact key


/-! ## Problem 1.9: the Gaussian wave packet -/

/-- The wave function of Griffiths Problem 1.9,
`Ψ(x,t) = A e^{−a[(m x²/ħ) + i t]}`. -/
def gaussPsi (A a m ħ : ℝ) : ℝ → ℝ → ℂ :=
  fun x t => (A : ℂ) * cexp (-(a : ℂ) * (((m * x ^ 2 / ħ : ℝ) : ℂ) + I * (t : ℂ)))

/-- Polynomial form of `gaussPsi`: `Ψ = A exp(−α x² − i a t)` with `α = a m/ħ`. -/
theorem gaussPsi_eq (A a m ħ : ℝ) (x t : ℝ) :
    gaussPsi A a m ħ x t
      = (A : ℂ) * cexp (-((a * m / ħ : ℝ) : ℂ) * (x : ℂ) ^ 2 - (a : ℂ) * I * (t : ℂ)) := by
  unfold gaussPsi
  congr 2
  push_cast
  ring

/-- The probability density of Problem 1.9: `|Ψ|² = A² e^{−(2am/ħ) x²}`
(time-independent, since `|e^{−iat}| = 1`). -/
theorem probDensity_gaussPsi (A a m ħ : ℝ) (hA : 0 ≤ A) (x t : ℝ) :
    probDensity (gaussPsi A a m ħ) x t = A ^ 2 * Real.exp (-(2 * a * m / ħ) * x ^ 2) := by
  unfold probDensity
  rw [gaussPsi_eq, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp]
  have hre : (-((a * m / ħ : ℝ) : ℂ) * (x : ℂ) ^ 2 - (a : ℂ) * I * (t : ℂ)).re
      = -(a * m / ħ) * x ^ 2 := by
    have hx2 : ((x : ℂ) ^ 2).re = x ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simp [hx2]
  rw [hre, Complex.norm_real, Real.norm_of_nonneg hA, mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-! ### Derivatives of `gaussPsi` -/

/-- `∂/∂x` of `gaussPsi`: the derivative of `A e^{−αx² − iat}` (with `α = am/ħ`). -/
theorem hasDerivAt_gaussPsi_x (A a m ħ x t : ℝ) :
    HasDerivAt (fun y => gaussPsi A a m ħ y t)
      (-(2 * ((a * m / ħ : ℝ) : ℂ) * (x : ℂ)) * gaussPsi A a m ħ x t) x := by
  have hy : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have h2 : HasDerivAt (fun y : ℝ => -((a * m / ħ : ℝ) : ℂ) * (y : ℂ) ^ 2
      - (a : ℂ) * I * (t : ℂ)) (-((a * m / ħ : ℝ) : ℂ) * (2 * (x : ℂ))) x := by
    have := ((hy.pow 2).const_mul (-((a * m / ħ : ℝ) : ℂ))).sub_const ((a : ℂ) * I * (t : ℂ))
    convert this using 1
    norm_num
  have h3 := (h2.cexp).const_mul (A : ℂ)
  have hfun : (fun y : ℝ => gaussPsi A a m ħ y t)
      = fun y : ℝ => (A : ℂ) * cexp (-((a * m / ħ : ℝ) : ℂ) * (y : ℂ) ^ 2 - (a : ℂ) * I * (t : ℂ)) :=
    funext fun y => gaussPsi_eq A a m ħ y t
  rw [hfun, gaussPsi_eq]
  convert h3 using 1
  ring

/-- `∂Ψ/∂x = −2(am/ħ) x Ψ` for the Problem 1.9 wave function. -/
theorem pdx_gaussPsi (A a m ħ x t : ℝ) :
    pdx (gaussPsi A a m ħ) x t = -(2 * ((a * m / ħ : ℝ) : ℂ) * (x : ℂ)) * gaussPsi A a m ħ x t :=
  (hasDerivAt_gaussPsi_x A a m ħ x t).deriv

/-- `∂/∂t` of `gaussPsi`: `∂Ψ/∂t = −i a Ψ`. -/
theorem pdt_gaussPsi (A a m ħ x t : ℝ) :
    pdt (gaussPsi A a m ħ) x t = -((a : ℂ) * I) * gaussPsi A a m ħ x t := by
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => -((a * m / ħ : ℝ) : ℂ) * (x : ℂ) ^ 2
      - (a : ℂ) * I * (s : ℂ)) (-((a : ℂ) * I)) t := by
    have := ((hs.const_mul ((a : ℂ) * I)).const_sub (-((a * m / ħ : ℝ) : ℂ) * (x : ℂ) ^ 2))
    convert this using 1
    ring
  have h3 := (h2.cexp).const_mul (A : ℂ)
  have hfun : (fun s : ℝ => gaussPsi A a m ħ x s)
      = fun s : ℝ => (A : ℂ) * cexp (-((a * m / ħ : ℝ) : ℂ) * (x : ℂ) ^ 2
          - (a : ℂ) * I * (s : ℂ)) :=
    funext fun s => gaussPsi_eq A a m ħ x s
  unfold pdt
  rw [hfun, gaussPsi_eq]
  convert h3.deriv using 1
  ring

/-- `∂²Ψ/∂x² = (4α²x² − 2α) Ψ` with `α = am/ħ`. -/
theorem pdx2_gaussPsi (A a m ħ x t : ℝ) :
    pdx2 (gaussPsi A a m ħ) x t
      = (4 * ((a * m / ħ : ℝ) : ℂ) ^ 2 * (x : ℂ) ^ 2 - 2 * ((a * m / ħ : ℝ) : ℂ))
        * gaussPsi A a m ħ x t := by
  have hy : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hfun : (fun y : ℝ => pdx (gaussPsi A a m ħ) y t)
      = fun y : ℝ => (-(2 * ((a * m / ħ : ℝ) : ℂ)) * (y : ℂ)) * gaussPsi A a m ħ y t :=
    funext fun y : ℝ => by rw [pdx_gaussPsi]; ring
  unfold pdx2
  have key := ((hy.const_mul (-(2 * ((a * m / ħ : ℝ) : ℂ)))).mul
    (hasDerivAt_gaussPsi_x A a m ħ x t)).deriv
  simp only [Pi.mul_def] at key
  rw [hfun, key]
  ring

/-! ### Problem 1.9(b): the potential -/

/-- The Schrödinger equation holds for `Ψ` with the potential `V = 2ma²x²` (for any
`ħ, m ≠ 0`); the computation is `iħ ∂Ψ/∂t = ħaΨ` against the right-hand side. -/
theorem gauss_schrod_identity (A a m ħ : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (x t : ℝ) :
    I * ħ * pdt (gaussPsi A a m ħ) x t
      = -((ħ : ℂ) ^ 2 / (2 * m)) * pdx2 (gaussPsi A a m ħ) x t
        + ((2 * m * a ^ 2 * x ^ 2 : ℝ) : ℂ) * gaussPsi A a m ħ x t := by
  rw [pdt_gaussPsi, pdx2_gaussPsi]
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have e1 : (ħ : ℂ) ^ 2 / (2 * m) * (4 * ((a * m / ħ : ℝ) : ℂ) ^ 2 * (x : ℂ) ^ 2
      - 2 * ((a * m / ħ : ℝ) : ℂ)) = 2 * (m : ℂ) * (a : ℂ) ^ 2 * (x : ℂ) ^ 2 - (a : ℂ) * (ħ : ℂ) := by
    push_cast
    field_simp
    ring
  push_cast at e1 ⊢
  linear_combination (gaussPsi A a m ħ x t) * e1 - ((ħ : ℂ) * (a : ℂ) * gaussPsi A a m ħ x t) * I_mul_I

/-- Griffiths Problem 1.9(b): `Ψ` solves the Schrödinger equation with the potential
`V(x) = 2ma²x²` (for `ħ, m ≠ 0`). -/
theorem problem1_9_b_solves (A a m ħ : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) :
    SchrodingerEq ħ m (fun x _ => 2 * m * a ^ 2 * x ^ 2) (gaussPsi A a m ħ) :=
  fun x t => gauss_schrod_identity A a m ħ hħ hm x t

/-- Griffiths Problem 1.9(b), uniqueness: if `Ψ` (with `A ≠ 0`) solves the
Schrödinger equation for some potential `V(x,t)`, then `V(x,t) = 2ma²x²`. So the
potential is forced, and is time independent. -/
theorem problem1_9_b_unique (A a m ħ : ℝ) (hA : A ≠ 0) (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (V : ℝ → ℝ → ℝ) (hS : SchrodingerEq ħ m V (gaussPsi A a m ħ)) (x t : ℝ) :
    V x t = 2 * m * a ^ 2 * x ^ 2 := by
  have h1 := hS x t
  have h2 := gauss_schrod_identity A a m ħ hħ hm x t
  have hΨ : gaussPsi A a m ħ x t ≠ 0 := by
    rw [gaussPsi_eq]
    exact mul_ne_zero (by exact_mod_cast hA) (Complex.exp_ne_zero _)
  have hz : ((V x t : ℂ) - ((2 * m * a ^ 2 * x ^ 2 : ℝ) : ℂ)) * gaussPsi A a m ħ x t = 0 := by
    linear_combination h2 - h1
  have hz' := (mul_eq_zero.mp hz).resolve_right hΨ
  have : (V x t : ℂ) = ((2 * m * a ^ 2 * x ^ 2 : ℝ) : ℂ) := sub_eq_zero.mp hz'
  exact_mod_cast this

/-! ### Gaussian integrals -/

/-- `x² e^{−bx²}` is integrable on `ℝ` for `b > 0`. -/
theorem integrable_sq_mul_exp {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  simpa [Real.rpow_two] using h

/-- The Gaussian second moment `∫ x² e^{−bx²} dx = √(π/b)/(2b)` for `b > 0`
(integration by parts on `ℝ`, using `d/dx (x e^{−bx²}) = e^{−bx²} − 2b x² e^{−bx²}`). -/
theorem integral_sq_mul_exp {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = √(π / b) / (2 * b) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y * Real.exp (-b * y ^ 2))
      (Real.exp (-b * x ^ 2) - (2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-b * (2 * x)) x := by
      have := (hasDerivAt_pow 2 x).const_mul (-b)
      convert this using 1
      norm_num
    have h2 := (hasDerivAt_id' x).mul h1.exp
    convert h2 using 1
    ring
  have hint : Integrable (fun x : ℝ =>
      Real.exp (-b * x ^ 2) - (2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2))) :=
    (integrable_exp_neg_mul_sq hb).sub ((integrable_sq_mul_exp hb).const_mul (2 * b))
  have hco := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hb (1 : ℝ)
  have hatTop : Tendsto (fun y : ℝ => y * Real.exp (-b * y ^ 2)) atTop (𝓝 0) := by
    have hm := hco.mono_left (show atTop ≤ cocompact ℝ by
      rw [cocompact_eq_atBot_atTop]; exact le_sup_right)
    refine Tendsto.congr' ?_ hm
    filter_upwards [eventually_ge_atTop 0] with y hy
    simp [abs_of_nonneg hy]
  have hatBot : Tendsto (fun y : ℝ => y * Real.exp (-b * y ^ 2)) atBot (𝓝 0) := by
    have hm := (hco.mono_left (show atBot ≤ cocompact ℝ by
      rw [cocompact_eq_atBot_atTop]; exact le_sup_left)).neg
    rw [neg_zero] at hm
    refine Tendsto.congr' ?_ hm
    filter_upwards [eventually_le_atBot 0] with y hy
    simp [abs_of_nonpos hy]
  have key := integral_of_hasDerivAt_of_tendsto hderiv hint hatBot hatTop
  rw [integral_sub (integrable_exp_neg_mul_sq hb) ((integrable_sq_mul_exp hb).const_mul (2 * b)),
    integral_const_mul, integral_gaussian] at key
  rw [eq_div_iff (by positivity)]
  linear_combination -key

/-! ### Problem 1.9(a): normalization -/

/-- The normalization integral of `gaussPsi`: `∫|Ψ|² dx = A² √(π/b)` with `b = 2am/ħ`. -/
theorem integral_density_gaussPsi (A a m ħ t : ℝ) (hA : 0 ≤ A) :
    ∫ x : ℝ, probDensity (gaussPsi A a m ħ) x t = A ^ 2 * √(π / (2 * a * m / ħ)) := by
  simp_rw [probDensity_gaussPsi A a m ħ hA]
  rw [integral_const_mul, integral_gaussian]

/-- Griffiths Problem 1.9(a): for positive `A, a, m, ħ`, the wave function
`Ψ = A e^{−a[(mx²/ħ)+it]}` is normalized at time `t` exactly when
`A = (2am/πħ)^{1/4}`. -/
theorem problem1_9_a (A a m ħ t : ℝ) (hA : 0 < A) (ha : 0 < a) (hm : 0 < m) (hħ : 0 < ħ) :
    IsNormalizedAt (gaussPsi A a m ħ) t ↔ A = (2 * a * m / (π * ħ)) ^ ((1 : ℝ) / 4) := by
  have hb : 0 < 2 * a * m / ħ := by positivity
  have hc : 0 < 2 * a * m / (π * ħ) := by positivity
  have hpi : π / (2 * a * m / ħ) = (2 * a * m / (π * ħ))⁻¹ := by
    have := Real.pi_pos.ne'
    field_simp
  have hq : (2 * a * m / (π * ħ)) ^ ((1 : ℝ) / 4) = √(√(2 * a * m / (π * ħ))) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hc.le]
    norm_num
  have hs : 0 < √(2 * a * m / (π * ħ)) := Real.sqrt_pos.mpr hc
  unfold IsNormalizedAt
  rw [integral_density_gaussPsi A a m ħ t hA.le, hpi, Real.sqrt_inv, hq]
  constructor
  · intro h
    have hsq : A ^ 2 = √(2 * a * m / (π * ħ)) := (mul_inv_eq_one₀ hs.ne').mp h
    calc A = √(A ^ 2) := (Real.sqrt_sq hA.le).symm
      _ = √(√(2 * a * m / (π * ħ))) := by rw [hsq]
  · intro h
    have hsq : A ^ 2 = √(2 * a * m / (π * ħ)) := by
      rw [h, Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [hsq]
    exact (mul_inv_eq_one₀ hs.ne').mpr rfl

/-! ### Problem 1.9(c): expectation values -/

/-- `gaussPsi` is even in `x`. -/
theorem gaussPsi_neg (A a m ħ x t : ℝ) : gaussPsi A a m ħ (-x) t = gaussPsi A a m ħ x t := by
  simp [gaussPsi]

/-- The density `|Ψ|² = A² e^{−bx²}` of Problem 1.9 is integrable (`b = 2am/ħ > 0`). -/
theorem integrable_density_gaussPsi (A a m ħ t : ℝ) (hA : 0 ≤ A) (hb : 0 < 2 * a * m / ħ) :
    Integrable (fun x : ℝ => probDensity (gaussPsi A a m ħ) x t) := by
  simp_rw [probDensity_gaussPsi A a m ħ hA]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

/-- `x² |Ψ|²` is integrable (`b = 2am/ħ > 0`). -/
theorem integrable_sq_density_gaussPsi (A a m ħ t : ℝ) (hA : 0 ≤ A) (hb : 0 < 2 * a * m / ħ) :
    Integrable (fun x : ℝ => x ^ 2 * probDensity (gaussPsi A a m ħ) x t) := by
  simp_rw [probDensity_gaussPsi A a m ħ hA]
  have hfun : (fun x : ℝ => x ^ 2 * (A ^ 2 * Real.exp (-(2 * a * m / ħ) * x ^ 2)))
      = fun x : ℝ => A ^ 2 * (x ^ 2 * Real.exp (-(2 * a * m / ħ) * x ^ 2)) := by
    funext x; ring
  rw [hfun]
  exact (integrable_sq_mul_exp hb).const_mul _

/-- `∫ x² |Ψ|² dx = ⟨x²⟩ = 1/(2b) = ħ/(4am)` for a normalized Problem 1.9 state. -/
theorem integral_sq_density_gaussPsi (A a m ħ t : ℝ) (hA : 0 < A) (ha : 0 < a) (hm : 0 < m)
    (hħ : 0 < ħ) (hnorm : IsNormalizedAt (gaussPsi A a m ħ) t) :
    ∫ x : ℝ, x ^ 2 * probDensity (gaussPsi A a m ħ) x t = 1 / (2 * (2 * a * m / ħ)) := by
  have hb : 0 < 2 * a * m / ħ := by positivity
  have hN : A ^ 2 * √(π / (2 * a * m / ħ)) = 1 := by
    rw [← integral_density_gaussPsi A a m ħ t hA.le]
    exact hnorm
  simp_rw [probDensity_gaussPsi A a m ħ hA.le]
  have hfun : (fun x : ℝ => x ^ 2 * (A ^ 2 * Real.exp (-(2 * a * m / ħ) * x ^ 2)))
      = fun x : ℝ => A ^ 2 * (x ^ 2 * Real.exp (-(2 * a * m / ħ) * x ^ 2)) := by
    funext x; ring
  rw [hfun, integral_const_mul, integral_sq_mul_exp hb]
  calc A ^ 2 * (√(π / (2 * a * m / ħ)) / (2 * (2 * a * m / ħ)))
      = (A ^ 2 * √(π / (2 * a * m / ħ))) / (2 * (2 * a * m / ħ)) := by ring
    _ = 1 / (2 * (2 * a * m / ħ)) := by rw [hN]

/-- Griffiths Problem 1.9(c): for a normalized Problem 1.9 state at time `t`,
`⟨x⟩ = 0`, `⟨x²⟩ = ħ/(4am)`, `⟨p⟩ = 0`, `⟨p²⟩ = ħam`. -/
theorem problem1_9_c (A a m ħ t : ℝ) (hA : 0 < A) (ha : 0 < a) (hm : 0 < m) (hħ : 0 < ħ)
    (hnorm : IsNormalizedAt (gaussPsi A a m ħ) t) :
    expectX (gaussPsi A a m ħ) t = 0 ∧
    expectX2 (gaussPsi A a m ħ) t = ħ / (4 * a * m) ∧
    expectP ħ (gaussPsi A a m ħ) t = 0 ∧
    expectP2 ħ (gaussPsi A a m ħ) t = ((ħ * a * m : ℝ) : ℂ) := by
  have hb : 0 < 2 * a * m / ħ := by positivity
  have hI0 : ∫ x : ℝ, probDensity (gaussPsi A a m ħ) x t = 1 := hnorm
  have hI2 := integral_sq_density_gaussPsi A a m ħ t hA ha hm hħ hnorm
  have hint0 := integrable_density_gaussPsi A a m ħ t hA.le hb
  have hint2 := integrable_sq_density_gaussPsi A a m ħ t hA.le hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- ⟨x⟩ = 0 by oddness of x |Ψ|²
    unfold expectX
    have hodd : ∀ x : ℝ, (fun y : ℝ => y * probDensity (gaussPsi A a m ħ) y t) (-x)
        = -(fun y : ℝ => y * probDensity (gaussPsi A a m ħ) y t) x := by
      intro x
      simp only [probDensity_gaussPsi A a m ħ hA.le, neg_sq, neg_mul]
    have h1 := integral_neg_eq_self (fun y : ℝ => y * probDensity (gaussPsi A a m ħ) y t) volume
    simp only [hodd, integral_neg] at h1
    exact self_eq_neg.mp h1.symm
  · unfold expectX2
    rw [hI2]
    field_simp
    ring
  · -- ⟨p⟩ = 0 by oddness of −iħ Ψ* ∂Ψ/∂x
    unfold expectP
    have hodd : ∀ x : ℝ, (fun y : ℝ => conj (gaussPsi A a m ħ y t) * (-I * ħ * pdx (gaussPsi A a m ħ) y t)) (-x)
        = -(fun y : ℝ => conj (gaussPsi A a m ħ y t) * (-I * ħ * pdx (gaussPsi A a m ħ) y t)) x := by
      intro x
      simp only [pdx_gaussPsi, gaussPsi_neg, Complex.ofReal_neg]
      ring
    have h1 := integral_neg_eq_self
      (fun y : ℝ => conj (gaussPsi A a m ħ y t) * (-I * ħ * pdx (gaussPsi A a m ħ) y t)) volume
    simp only [hodd, integral_neg] at h1
    exact self_eq_neg.mp h1.symm
  · -- ⟨p²⟩ = ħ a m
    unfold expectP2
    have hpt : ∀ x : ℝ, conj (gaussPsi A a m ħ x t) * (-((ħ : ℂ) ^ 2) * pdx2 (gaussPsi A a m ħ) x t)
        = (((-(ħ ^ 2) * (4 * (a * m / ħ) ^ 2)) * (x ^ 2 * probDensity (gaussPsi A a m ħ) x t)
          + (2 * ħ ^ 2 * (a * m / ħ)) * probDensity (gaussPsi A a m ħ) x t : ℝ) : ℂ) := by
      intro x
      rw [pdx2_gaussPsi]
      unfold probDensity
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    simp only [hpt]
    rw [integral_complex_ofReal, integral_add ((hint2).const_mul _) (hint0.const_mul _),
      integral_const_mul, integral_const_mul, hI0, hI2]
    congr 1
    field_simp
    ring

/-! ### Problem 1.9(d): standard deviations and the uncertainty principle -/

/-- Griffiths Problem 1.9(d): for a normalized Problem 1.9 state,
`σ_x = √(ħ/(4am))`, `σ_p = √(ħam)`, and their product is exactly `ħ/2`, which
satisfies the uncertainty principle `σ_x σ_p ≥ ħ/2` (Eq. 1.40) with equality
(a minimum-uncertainty state). -/
theorem problem1_9_d (A a m ħ t : ℝ) (hA : 0 < A) (ha : 0 < a) (hm : 0 < m) (hħ : 0 < ħ)
    (hnorm : IsNormalizedAt (gaussPsi A a m ħ) t) :
    sigmaX (gaussPsi A a m ħ) t = √(ħ / (4 * a * m)) ∧
    sigmaP ħ (gaussPsi A a m ħ) t = √(ħ * a * m) ∧
    sigmaX (gaussPsi A a m ħ) t * sigmaP ħ (gaussPsi A a m ħ) t = ħ / 2 ∧
    ħ / 2 ≤ sigmaX (gaussPsi A a m ħ) t * sigmaP ħ (gaussPsi A a m ħ) t := by
  obtain ⟨h1, h2, h3, h4⟩ := problem1_9_c A a m ħ t hA ha hm hħ hnorm
  have sX : sigmaX (gaussPsi A a m ħ) t = √(ħ / (4 * a * m)) := by
    unfold sigmaX
    rw [h2, h1]
    simp
  have sP : sigmaP ħ (gaussPsi A a m ħ) t = √(ħ * a * m) := by
    unfold sigmaP
    rw [h4, h3]
    simp
  have hprod : sigmaX (gaussPsi A a m ħ) t * sigmaP ħ (gaussPsi A a m ħ) t = ħ / 2 := by
    rw [sX, sP, ← Real.sqrt_mul (by positivity)]
    rw [show ħ / (4 * a * m) * (ħ * a * m) = (ħ / 2) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  exact ⟨sX, sP, hprod, hprod.ge⟩

/-! ### Problem 1.9(d): consistency with Eq. (1.40), derived from the general theorem -/

/-- The Problem 1.9 wave function is `C²` in `x` (it is `A e^{−αx² − iat}`). -/
theorem gaussPsi_contDiff (A a m ħ t : ℝ) : ContDiff ℝ 2 (fun y => gaussPsi A a m ħ y t) := by
  have e : (fun y => gaussPsi A a m ħ y t)
      = fun y : ℝ => (A : ℂ) * cexp (-((a * m / ħ : ℝ) : ℂ) * (y : ℂ) ^ 2 - (a : ℂ) * I * (t : ℂ)) :=
    funext fun y => gaussPsi_eq A a m ħ y t
  rw [e]
  have hy : ContDiff ℝ 2 (fun y : ℝ => (y : ℂ)) := Complex.ofRealCLM.contDiff
  exact contDiff_const.mul (Complex.contDiff_exp.comp
    ((contDiff_const.mul (hy.pow 2)).sub contDiff_const))

/-- `conj(Ψ) ∂²Ψ/∂x²` is integrable for the Problem 1.9 wave function (`b = 2am/ħ > 0`). -/
theorem gauss_hP2 (A a m ħ t : ℝ) (hA : 0 ≤ A) (hb : 0 < 2 * a * m / ħ) :
    Integrable (fun x : ℝ => conj (gaussPsi A a m ħ x t) * pdx2 (gaussPsi A a m ħ) x t) := by
  have hr : Integrable (fun x : ℝ => 4 * (a * m / ħ) ^ 2 * (x ^ 2 * probDensity (gaussPsi A a m ħ) x t)
      - 2 * (a * m / ħ) * probDensity (gaussPsi A a m ħ) x t) :=
    ((integrable_sq_density_gaussPsi A a m ħ t hA hb).const_mul (4 * ((a * m / ħ) ^ 2))).sub
      ((integrable_density_gaussPsi A a m ħ t hA hb).const_mul (2 * (a * m / ħ)))
  refine unc_int_congr_ofReal hr (fun x => ?_)
  have hc := Complex.normSq_eq_conj_mul_self (z := gaussPsi A a m ħ x t)
  rw [pdx2_gaussPsi]
  unfold probDensity
  push_cast
  linear_combination (-(4 * ((a : ℂ) * m / ħ) ^ 2 * (x : ℂ) ^ 2 - 2 * ((a : ℂ) * m / ħ))) * hc

/-- `|∂Ψ/∂x|²` is integrable for the Problem 1.9 wave function. -/
theorem gauss_hD (A a m ħ t : ℝ) (hA : 0 ≤ A) (hb : 0 < 2 * a * m / ħ) :
    Integrable (fun x : ℝ => ‖pdx (gaussPsi A a m ħ) x t‖ ^ 2) := by
  have hr := (integrable_sq_density_gaussPsi A a m ħ t hA hb).const_mul (4 * ((a * m / ħ) ^ 2))
  refine hr.congr (ae_of_all _ fun x => ?_)
  show 4 * (a * m / ħ) ^ 2 * (x ^ 2 * probDensity (gaussPsi A a m ħ) x t)
    = ‖pdx (gaussPsi A a m ħ) x t‖ ^ 2
  unfold probDensity
  rw [pdx_gaussPsi, ← Complex.normSq_eq_norm_sq, map_mul]
  have hn : Complex.normSq (-(2 * ((a * m / ħ : ℝ) : ℂ) * (x : ℂ))) = (2 * (a * m / ħ) * x) ^ 2 := by
    rw [show -(2 * ((a * m / ħ : ℝ) : ℂ) * (x : ℂ)) = ((-(2 * (a * m / ħ) * x) : ℝ) : ℂ) by
      push_cast; ring, Complex.normSq_ofReal]
    ring
  rw [hn]
  ring

/-- Griffiths Problem 1.9(d), consistency with Eq. (1.40): the Gaussian packet satisfies
`σ_x σ_p ≥ ħ/2` as a consequence of the general wave-function theorem `eq_1_40_wave`
(for a normalized state, `A > 0`). Its explicit value `ħ/2` is `problem1_9_d`. -/
theorem problem1_9_uncertainty (A a m ħ t : ℝ) (hA : 0 < A) (ha : 0 < a) (hm : 0 < m)
    (hħ : 0 < ħ) (hnorm : IsNormalizedAt (gaussPsi A a m ħ) t) :
    ħ / 2 ≤ sigmaX (gaussPsi A a m ħ) t * sigmaP ħ (gaussPsi A a m ħ) t := by
  have hb : 0 < 2 * a * m / ħ := by positivity
  exact eq_1_40_wave ħ (gaussPsi A a m ħ) t hħ.le hnorm (gaussPsi_contDiff A a m ħ t)
    (integrable_sq_density_gaussPsi A a m ħ t hA.le hb) (gauss_hP2 A a m ħ t hA.le hb)
    (gauss_hD A a m ħ t hA.le hb)

end Griffiths.Ch1
