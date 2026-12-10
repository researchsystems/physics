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

/-! ## Peeling off the Gaussian (Eqs. 2.78–2.79) -/

/-- Product rule for `ψ = h · e^{−ξ²/2}`: `ψ' = (h' − ξh) e^{−ξ²/2}`. -/
theorem deriv_peel {h : ℝ → ℂ} (hh : Differentiable ℝ h) :
    deriv (fun y => h y * gaussE y) = fun y => (deriv h y - (y : ℂ) * h y) * gaussE y := by
  funext y
  have h2 : HasDerivAt (fun z => h z * gaussE z)
      (deriv h y * gaussE y + h y * (-(y : ℂ) * gaussE y)) y :=
    (hh y).hasDerivAt.mul (hasDerivAt_gaussE y)
  rw [h2.deriv]
  ring

/-- `ψ'' = (h'' − 2ξh' + (ξ² − 1)h) e^{−ξ²/2}` for `ψ = h e^{−ξ²/2}` (Griffiths Eq. 2.78). -/
theorem deriv_deriv_peel {h : ℝ → ℂ} (hh : Differentiable ℝ h) (hh' : Differentiable ℝ (deriv h))
    (ξ : ℝ) :
    deriv (deriv (fun y => h y * gaussE y)) ξ =
      (deriv (deriv h) ξ - 2 * (ξ : ℂ) * deriv h ξ + ((ξ : ℂ) ^ 2 - 1) * h ξ) * gaussE ξ := by
  rw [deriv_peel hh]
  have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 ξ := by
    simpa using (hasDerivAt_id ξ).ofReal_comp
  have hA : HasDerivAt (fun y => deriv h y - (y : ℂ) * h y)
      (deriv (deriv h) ξ - (1 * h ξ + (ξ : ℂ) * deriv h ξ)) ξ :=
    (hh' ξ).hasDerivAt.sub (hx.mul (hh ξ).hasDerivAt)
  have hB : HasDerivAt (fun y => (deriv h y - (y : ℂ) * h y) * gaussE y)
      ((deriv (deriv h) ξ - (1 * h ξ + (ξ : ℂ) * deriv h ξ)) * gaussE ξ
        + (deriv h ξ - (ξ : ℂ) * h ξ) * (-(ξ : ℂ) * gaussE ξ)) ξ :=
    hA.mul (hasDerivAt_gaussE ξ)
  rw [hB.deriv]
  ring

/-- Griffiths Eqs. (2.78)–(2.79): with `ψ = h e^{−ξ²/2}`, the equation `ψ'' = (ξ² − K)ψ` holds
at every `ξ` iff `h'' − 2ξh' + (K − 1)h = 0` holds at every `ξ`. -/
theorem peel_iff {h : ℝ → ℂ} (hh : Differentiable ℝ h) (hh' : Differentiable ℝ (deriv h))
    (K : ℂ) :
    (∀ ξ : ℝ, deriv (deriv (fun y => h y * gaussE y)) ξ = ((ξ : ℂ) ^ 2 - K) * (h ξ * gaussE ξ)) ↔
    (∀ ξ : ℝ, deriv (deriv h) ξ - 2 * (ξ : ℂ) * deriv h ξ + (K - 1) * h ξ = 0) := by
  constructor
  · intro H ξ
    have e3 : (deriv (deriv h) ξ - 2 * (ξ : ℂ) * deriv h ξ + ((ξ : ℂ) ^ 2 - 1) * h ξ) * gaussE ξ
        = ((ξ : ℂ) ^ 2 - K) * h ξ * gaussE ξ := by
      rw [← deriv_deriv_peel hh hh' ξ, H ξ]
      ring
    have e4 := mul_right_cancel₀ (Complex.exp_ne_zero _) e3
    linear_combination e4
  · intro H ξ
    rw [deriv_deriv_peel hh hh' ξ]
    linear_combination (gaussE ξ) * H ξ

/-! ## The power series and its recursion (Eqs. 2.80–2.82) -/

/-- The formal power series `h(ξ) = ∑ⱼ aⱼ ξʲ` of Griffiths Eq. (2.80). -/
def seriesH (a : ℕ → ℂ) : PowerSeries ℂ := PowerSeries.mk a

/-- The coefficient of `ξʲ` in `h'' − 2ξh'` is `(j+1)(j+2) a_{j+2} − 2j a_j` (Griffiths Eq. 2.81). -/
theorem coeff_X_mul_deriv_series (a : ℕ → ℂ) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.X * PowerSeries.derivative (seriesH a)) = (j : ℂ) * a j := by
  cases j with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp [seriesH]
    push_cast
    ring

/-- Griffiths Eq. (2.81): the `ξʲ` coefficient of `h'' − 2ξh' + (K−1)h` is
`(j+1)(j+2) a_{j+2} − 2j a_j + (K−1) a_j`. -/
theorem coeff_ode_series (K : ℂ) (a : ℕ → ℂ) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.derivative (PowerSeries.derivative (seriesH a))
      - (2 : ℂ) • (PowerSeries.X * PowerSeries.derivative (seriesH a)) + (K - 1) • seriesH a)
      = ((j : ℂ) + 1) * ((j : ℂ) + 2) * a (j + 2) - 2 * (j : ℂ) * a j + (K - 1) * a j := by
  rw [map_add, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    coeff_X_mul_deriv_series, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
  simp [seriesH]
  push_cast
  ring

/-- The recursion coefficient of Griffiths Eq. (2.82): `a_{j+2} = c_j a_j`,
`c_j = (2j + 1 − K) / ((j+1)(j+2))`. -/
def recCoef (K : ℂ) (j : ℕ) : ℂ := (2 * (j : ℂ) + 1 - K) / (((j : ℂ) + 1) * ((j : ℂ) + 2))

/-- The coefficient sequence determined by the two free constants `a₀`, `a₁` (Eq. 2.82). -/
def recSeq (K a0 a1 : ℂ) : ℕ → ℂ
  | 0 => a0
  | 1 => a1
  | (j + 2) => recCoef K j * recSeq K a0 a1 j

theorem recSeq_succ_succ (K a0 a1 : ℂ) (j : ℕ) :
    recSeq K a0 a1 (j + 2) = recCoef K j * recSeq K a0 a1 j := rfl

/-- Griffiths Eq. (2.81)–(2.82): `h = ∑ aⱼ ξʲ` solves `h'' − 2ξh' + (K−1)h = 0` (as formal power
series, i.e. coefficientwise) iff `a` obeys the recursion (2.82) with `a₀, a₁` free. -/
theorem series_ode_iff_recursion (K : ℂ) (a : ℕ → ℂ) :
    PowerSeries.derivative (PowerSeries.derivative (seriesH a))
      - (2 : ℂ) • (PowerSeries.X * PowerSeries.derivative (seriesH a)) + (K - 1) • seriesH a = 0
    ↔ ∀ j : ℕ, a (j + 2) = recCoef K j * a j := by
  rw [PowerSeries.ext_iff]
  have key : ∀ n, PowerSeries.coeff n (0 : PowerSeries ℂ) = 0 := fun n => map_zero _
  constructor
  · intro H j
    have hj := H j
    rw [coeff_ode_series, map_zero] at hj
    have h1 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have h2 : ((j : ℂ) + 2) ≠ 0 := by
      exact_mod_cast (show j + 2 ≠ 0 by omega)
    unfold recCoef
    field_simp
    linear_combination hj
  · intro H j
    rw [coeff_ode_series, H j, map_zero]
    have h1 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have h2 : ((j : ℂ) + 2) ≠ 0 := by
      exact_mod_cast (show j + 2 ≠ 0 by omega)
    unfold recCoef
    field_simp
    ring

/-- Griffiths Eq. (2.82): the recursion fixes `a` in terms of `a₀ = a 0` and `a₁ = a 1`. -/
theorem eq_recSeq_of_recursion (K : ℂ) (a : ℕ → ℂ) (h : ∀ j, a (j + 2) = recCoef K j * a j) :
    a = recSeq K (a 0) (a 1) := by
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | _ | k
    · rfl
    · rfl
    · show a (k + 2) = recSeq K (a 0) (a 1) (k + 2)
      rw [h k, recSeq_succ_succ, ih k (by omega)]

/-- Griffiths Eq. (2.83): with `a₀ = 0` the even coefficients all vanish (the odd series
`h_odd` is then the whole solution). -/
theorem recSeq_even_zero (K a1 : ℂ) (k : ℕ) : recSeq K 0 a1 (2 * k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [e, recSeq_succ_succ, ih, mul_zero]

/-- Griffiths Eq. (2.83): with `a₁ = 0` the odd coefficients all vanish (`h_even` only). -/
theorem recSeq_odd_zero (K a0 : ℂ) (k : ℕ) : recSeq K a0 0 (2 * k + 1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    rw [e, recSeq_succ_succ, ih, mul_zero]

/-- Griffiths Eq. (2.82), explicit low coefficients: `a₂ = (1−K)/2 · a₀`. -/
theorem recSeq_two (K a0 a1 : ℂ) : recSeq K a0 a1 2 = (1 - K) / 2 * a0 := by
  show recCoef K 0 * a0 = _
  unfold recCoef
  ring

/-- Griffiths Eq. (2.82): `a₃ = (3−K)/6 · a₁`. -/
theorem recSeq_three (K a0 a1 : ℂ) : recSeq K a0 a1 3 = (3 - K) / 6 * a1 := by
  show recCoef K 1 * a1 = _
  unfold recCoef
  ring

/-- Griffiths Eq. (2.82): `a₄ = (5−K)(1−K)/24 · a₀`. -/
theorem recSeq_four (K a0 a1 : ℂ) : recSeq K a0 a1 4 = (5 - K) * (1 - K) / 24 * a0 := by
  show recCoef K 2 * recSeq K a0 a1 2 = _
  rw [recSeq_two]
  unfold recCoef
  push_cast
  ring

/-- Griffiths Eq. (2.82): `a₅ = (7−K)(3−K)/120 · a₁`. -/
theorem recSeq_five (K a0 a1 : ℂ) : recSeq K a0 a1 5 = (7 - K) * (3 - K) / 120 * a1 := by
  show recCoef K 3 * recSeq K a0 a1 3 = _
  rw [recSeq_three]
  unfold recCoef
  push_cast
  ring

/-! ## Termination and quantization (Eqs. 2.84–2.85) -/

/-- Griffiths Eq. (2.85): for `K = 2n+1` the recursion reads `a_{j+2} = −2(n−j)/((j+1)(j+2)) a_j`. -/
theorem recCoef_quantized (n j : ℕ) :
    recCoef (2 * (n : ℂ) + 1) j = -2 * ((n : ℂ) - (j : ℂ)) / (((j : ℂ) + 1) * ((j : ℂ) + 2)) := by
  unfold recCoef
  congr 1
  ring

/-- Griffiths Eqs. (2.84)–(2.85): if `K = 2n+1` the series in the parity class of `n` terminates:
`a_{n+2+2k} = 0` for all `k`, so the series is a polynomial of degree `n`. -/
theorem recSeq_terminates (n : ℕ) (a0 a1 K : ℂ) (hK : K = 2 * (n : ℂ) + 1) (k : ℕ) :
    recSeq K a0 a1 (n + 2 + 2 * k) = 0 := by
  subst hK
  induction k with
  | zero =>
    show recCoef _ n * recSeq _ a0 a1 n = 0
    unfold recCoef
    simp
  | succ k ih =>
    have e : n + 2 + 2 * (k + 1) = (n + 2 + 2 * k) + 2 := by ring
    rw [e, recSeq_succ_succ, ih, mul_zero]

/-- Griffiths Eq. (2.84): the condition `K = 2E/(ħω) = 2n+1` is equivalent to
`E = (n + ½) ħω`. -/
theorem energy_of_K (ħ ω E : ℝ) (hħ : 0 < ħ) (hω : 0 < ω) (n : ℕ) :
    Kof ħ ω E = 2 * (n : ℝ) + 1 ↔ E = ((n : ℝ) + 1 / 2) * ħ * ω := by
  have hne : ħ * ω ≠ 0 := by positivity
  unfold Kof
  rw [div_eq_iff hne]
  constructor
  · intro h
    linear_combination h / 2
  · intro h
    linear_combination 2 * h

end Griffiths.Ch2
