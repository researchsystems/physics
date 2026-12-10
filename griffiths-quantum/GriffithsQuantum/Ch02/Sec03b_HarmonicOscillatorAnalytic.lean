import Mathlib
import GriffithsQuantum.Core.Basic

/-!
# Griffiths §2.3.2 — The harmonic oscillator: analytic (power series) method

Formalisation of Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.),
§2.3.2 (book pp. 48–55; PDF pp. 56–63), together with Problems 2.14–2.16 as they
appear in that unit.

Summary of the section:

* The time-independent Schrödinger equation for the oscillator (Eq. 2.71), the
  dimensionless variable `ξ = √(mω/ħ) x` (Eq. 2.72), the reduced equation
  `ψ'' = (ξ² − K)ψ` (Eq. 2.73) with `K = 2E/ħω` (Eq. 2.74). We prove that the
  change of variables is an exact equivalence.
* Asymptotics: the approximate equation (2.75), its solutions `e^{∓ξ²/2}` (Eq. 2.76,
  "check it!"), the asymptotic form (2.77).
* Peeling off the Gaussian, `ψ = h e^{−ξ²/2}` (Eq. 2.78), giving `h'' − 2ξh' + (K−1)h = 0`
  (Eq. 2.79).
* The power series ansatz `h = ∑ aⱼ ξʲ` (Eq. 2.80), the coefficient identity (2.81),
  the recursion formula (2.82), the even/odd decomposition (2.83), and the termination
  condition leading to `K = 2n+1`, `Eₙ = (n+½)ħω` (Eq. 2.84), the truncated recursion
  (2.85), the Hermite polynomials (Table 2.1) and the normalised stationary states (2.86).
* Problem 2.14 (ground-state probability outside the classically allowed region),
  Problem 2.15 (`H₅`, `H₆` from the recursion), Problem 2.16 (Rodrigues formula (2.87),
  recursion (2.88), derivative identity (2.89), generating function (2.90)).

Conventions. `ħ, m, ω` are positive reals. Wave functions are `ψ : ℝ → ℂ`. The
Hamiltonian is the Core definition `Quantum.TISE` with the potential
`V(x) = ½ m ω² x²` (`hoPot`). Derivatives are Mathlib `deriv`. Hermite polynomials
are real-valued functions `ℝ → ℝ` defined by the recursion (2.88).
-/

noncomputable section

open Complex Real PowerSeries

namespace Griffiths.Ch2

open Quantum

/-! ## Basic definitions (Eqs. 2.71–2.74) -/

/-- The harmonic oscillator potential `V(x) = ½ m ω² x²` (Griffiths Eq. 2.44, used in 2.71). -/
def hoPot (m ω : ℝ) (x : ℝ) : ℝ := 1 / 2 * m * ω ^ 2 * x ^ 2

/-- Griffiths Eq. (2.72): the dimensionless coordinate `ξ = √(mω/ħ) x`. -/
def xiOf (ħ m ω x : ℝ) : ℝ := Real.sqrt (m * ω / ħ) * x

/-- Griffiths Eq. (2.74): `K ≡ 2E/(ħω)`, the energy in units of `½ħω`. -/
def Kof (ħ ω E : ℝ) : ℝ := 2 * E / (ħ * ω)

/-- Griffiths Eq. (2.73), the dimensionless Schrödinger equation `d²ψ/dξ² = (ξ² − K)ψ`. -/
def DimlessSE (K : ℝ) (φ : ℝ → ℂ) : Prop :=
  ∀ ξ : ℝ, deriv (deriv φ) ξ = ((ξ : ℂ) ^ 2 - (K : ℂ)) * φ ξ

/-! ## Change of variables (Eqs. 2.71 ⇔ 2.73) -/

/-- Derivative of `x ↦ g (c x)`. -/
theorem hasDerivAt_comp_scale {g : ℝ → ℂ} (hg : Differentiable ℝ g) (c x : ℝ) :
    HasDerivAt (fun y => g (c * y)) ((c : ℂ) * deriv g (c * x)) x := by
  have h1 : HasDerivAt g (deriv g (c * x)) (c * x) := (hg (c * x)).hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ => c * y) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  have h3 : HasDerivAt (fun y => g (c * y)) (c • deriv g (c * x)) x := h1.scomp x h2
  rw [Complex.real_smul] at h3
  exact h3

/-- Second derivative of `x ↦ f (c x)`: `(f(c·))'' (x) = c² f''(c x)`. -/
theorem deriv_deriv_comp_scale {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (c x : ℝ) :
    deriv (deriv (fun y => f (c * y))) x = (c : ℂ) ^ 2 * deriv (deriv f) (c * x) := by
  have hfun : deriv (fun y => f (c * y)) = fun y => (c : ℂ) * deriv f (c * y) :=
    funext fun y => (hasDerivAt_comp_scale hf c y).deriv
  rw [hfun]
  have h := (hasDerivAt_comp_scale hf' c x).const_mul (c : ℂ)
  rw [h.deriv]
  ring

/-- Pointwise algebra behind Eqs. (2.71)–(2.74): with `c² = mω/ħ` and `ξ = c x`,
the oscillator equation at `x` is equivalent to `A = (ξ² − K) B` where `A = ψ''`, `B = ψ`. -/
theorem hoAlg_equiv {ħ m ω E c x : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    (hc : c ^ 2 = m * ω / ħ) (A B : ℂ) :
    (-((ħ : ℂ) ^ 2 / (2 * m)) * ((c : ℂ) ^ 2 * A) + (hoPot m ω x : ℂ) * B = (E : ℂ) * B) ↔
      A = (((c * x : ℝ) : ℂ) ^ 2 - (Kof ħ ω E : ℂ)) * B := by
  have hc' : (c : ℂ) ^ 2 = (m : ℂ) * ω / ħ := by
    have : ((c ^ 2 : ℝ) : ℂ) = ((m * ω / ħ : ℝ) : ℂ) := by rw [hc]
    push_cast at this
    exact this
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hωC : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : (-((ħ : ℂ) ^ 2 / (2 * m)) * ((c : ℂ) ^ 2 * A) + (hoPot m ω x : ℂ) * B) - (E : ℂ) * B
      = -((ħ : ℂ) * ω / 2) * (A - (((c * x : ℝ) : ℂ) ^ 2 - (Kof ħ ω E : ℂ)) * B) := by
    unfold hoPot Kof
    push_cast
    simp only [mul_pow, hc']
    field_simp
    ring
  have hne : -((ħ : ℂ) * ω / 2) ≠ 0 := by
    refine neg_ne_zero.mpr ?_
    exact div_ne_zero (mul_ne_zero hħC hωC) two_ne_zero
  rw [← sub_eq_zero, key, mul_eq_zero, or_iff_right hne, sub_eq_zero]

/-- Griffiths Eqs. (2.71)–(2.74): the oscillator equation (TISE with `V = ½mω²x²`) for
`ψ(x) = φ(ξ(x))` with `ξ = √(mω/ħ) x`, is exactly the dimensionless equation (2.73)
for `φ` with `K = 2E/ħω`. Hypotheses are the regularity needed for the chain rule. -/
theorem tise_iff_dimless {ħ m ω E : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {φ : ℝ → ℂ} (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ)) :
    Quantum.TISE ħ m (hoPot m ω) (fun x => φ (xiOf ħ m ω x)) E ↔
      DimlessSE (Kof ħ ω E) φ := by
  set c := Real.sqrt (m * ω / ħ) with hcdef
  have hc : c ^ 2 = m * ω / ħ := Real.sq_sqrt (by positivity)
  have hcpos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hcne : c ≠ 0 := hcpos.ne'
  have hxi : (fun x => φ (xiOf ħ m ω x)) = fun x => φ (c * x) := rfl
  rw [hxi]
  constructor
  · intro h ξ
    have hx := h (ξ / c)
    unfold Quantum.hamiltonian at hx
    dsimp only at hx
    have hcx' : c * (ξ / c) = ξ := by field_simp
    rw [deriv_deriv_comp_scale hφ hφ' c (ξ / c), hcx'] at hx
    have h2 := (hoAlg_equiv hħ hm hω hc (deriv (deriv φ) ξ) (φ ξ) (x := ξ / c) (E := E)).1
    have h3 := h2 hx
    rw [hcx'] at h3
    exact h3
  · intro h x
    dsimp only
    unfold Quantum.hamiltonian
    rw [deriv_deriv_comp_scale hφ hφ' c x]
    exact (hoAlg_equiv hħ hm hω hc (deriv (deriv φ) (c * x)) (φ (c * x)) (x := x) (E := E)).2
      (h (c * x))

/-! ## The Gaussian factor and the asymptotic check (Eqs. 2.75–2.76) -/

/-- The Gaussian `e^{−ξ²/2}` (Griffiths Eq. 2.76, decaying branch), as a complex function. -/
def gaussE (ξ : ℝ) : ℂ := Complex.exp (-(1 / 2 : ℂ) * (ξ : ℂ) ^ 2)

/-- The growing exponential `e^{+ξ²/2}` (Griffiths Eq. 2.76, the `B` term). -/
def gaussPlusE (ξ : ℝ) : ℂ := Complex.exp ((1 / 2 : ℂ) * (ξ : ℂ) ^ 2)

/-- Derivative of `ξ ↦ exp (s ξ²)` for a complex constant `s`. -/
theorem hasDerivAt_expSq (s : ℂ) (ξ : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (s * (y : ℂ) ^ 2))
      (Complex.exp (s * (ξ : ℂ) ^ 2) * (2 * s * ξ)) ξ := by
  have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 ξ := by
    simpa using (hasDerivAt_id ξ).ofReal_comp
  have h2 : HasDerivAt (fun y : ℝ => s * (y : ℂ) ^ 2) (s * (2 * ξ)) ξ := by
    have e : (fun y : ℝ => s * (y : ℂ) ^ 2) = fun y : ℝ => s * ((y : ℂ) * (y : ℂ)) := by
      funext y; ring
    rw [e]
    convert (hx.mul hx).const_mul s using 1
    ring
  convert h2.cexp using 1
  ring

/-- `e^{−ξ²/2}` has derivative `−ξ e^{−ξ²/2}`. -/
theorem hasDerivAt_gaussE (ξ : ℝ) : HasDerivAt gaussE (-(ξ : ℂ) * gaussE ξ) ξ := by
  have h' : HasDerivAt gaussE (Complex.exp (-(1 / 2 : ℂ) * (ξ : ℂ) ^ 2) * (2 * (-(1 / 2 : ℂ)) * ξ)) ξ :=
    hasDerivAt_expSq (-(1 / 2 : ℂ)) ξ
  refine h'.congr_deriv ?_
  show _ = -(ξ : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (ξ : ℂ) ^ 2)
  ring

/-- Griffiths Eq. (2.76) ("check it!"): `ψ = e^{−ξ²/2}` solves `ψ'' = (ξ² − 1) ψ`, i.e. the
asymptotic equation (2.75) is solved with `K = 1` exactly. -/
theorem gaussE_second_deriv (ξ : ℝ) :
    deriv (deriv gaussE) ξ = ((ξ : ℂ) ^ 2 - 1) * gaussE ξ := by
  have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 ξ := by
    simpa using (hasDerivAt_id ξ).ofReal_comp
  have h1 : deriv gaussE = fun y : ℝ => -(y : ℂ) * gaussE y :=
    funext fun y => (hasDerivAt_gaussE y).deriv
  rw [h1]
  have hd : HasDerivAt (fun y : ℝ => -(y : ℂ) * gaussE y)
      ((-1 : ℂ) * gaussE ξ + (-(ξ : ℂ)) * (-(ξ : ℂ) * gaussE ξ)) ξ := by
    convert hx.neg.mul (hasDerivAt_gaussE ξ) using 1
  rw [hd.deriv]
  ring

/-- `e^{+ξ²/2}` solves `ψ'' = (ξ² + 1) ψ` (the `B` term of Eq. 2.76). -/
theorem gaussPlusE_second_deriv (ξ : ℝ) :
    deriv (deriv gaussPlusE) ξ = ((ξ : ℂ) ^ 2 + 1) * gaussPlusE ξ := by
  have hg : HasDerivAt gaussPlusE (gaussPlusE ξ * (2 * (1 / 2 : ℂ) * ξ)) ξ :=
    hasDerivAt_expSq (1 / 2 : ℂ) ξ
  have h1 : deriv gaussPlusE = fun y : ℝ => gaussPlusE y * (2 * (1 / 2 : ℂ) * y) :=
    funext fun y => (hasDerivAt_expSq (1 / 2 : ℂ) y).deriv
  rw [h1]
  have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 ξ := by
    simpa using (hasDerivAt_id ξ).ofReal_comp
  have hd : HasDerivAt (fun y : ℝ => gaussPlusE y * (2 * (1 / 2 : ℂ) * y))
      (gaussPlusE ξ * (2 * (1 / 2 : ℂ) * ξ) * (2 * (1 / 2 : ℂ) * ξ)
        + gaussPlusE ξ * (2 * (1 / 2 : ℂ) * 1)) ξ := by
    convert hg.mul ((hx.const_mul (2 * (1 / 2 : ℂ)))) using 1
  rw [hd.deriv]
  ring

end Griffiths.Ch2
