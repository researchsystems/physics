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
  (2.85), the Hermite polynomials (Table 2.1) and the normalised stationary states (2.86), with their TISE (`psiHO_TISE`).
* Problem 2.14 (ground-state probability outside the classically allowed region),
  Problem 2.15 (`H₅`, `H₆` from the recursion), Problem 2.16 (Rodrigues formula (2.87),
  recursion (2.88), derivative identity (2.89), generating function (2.90)).

Conventions. `ħ, m, ω` are positive reals. Wave functions are `ψ : ℝ → ℂ`. The
Hamiltonian is the Core definition `Quantum.TISE` with the potential
`V(x) = ½ m ω² x²` (`hoPot`). Derivatives are Mathlib `deriv`. Hermite polynomials
`H_n` (`hermiteRod`) are defined from the Rodrigues formula (2.87) and are `ℂ`-valued on `ℝ`;
the recursion (2.88) and derivative rule (2.89) are proved from that definition.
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

/-! ## Hermite polynomials from the Rodrigues formula (Eqs. 2.86–2.89; Problems 2.15–2.16) -/

open scoped ContDiff

/-- Smoothness of `ξ ↦ (ξ : ℂ)`. -/
theorem contDiff_ofR : ContDiff ℝ ∞ (fun y : ℝ => (y : ℂ)) := Complex.ofRealCLM.contDiff

/-- The Gaussian `e^{−ξ²}` of the Rodrigues formula (Griffiths Eq. 2.87). -/
def gR (ξ : ℝ) : ℂ := Complex.exp ((-1 : ℂ) * (ξ : ℂ) ^ 2)

theorem contDiff_gR : ContDiff ℝ ∞ gR :=
  Complex.contDiff_exp.comp (contDiff_const.mul (contDiff_ofR.pow 2))

theorem contDiff_iter (n : ℕ) : ContDiff ℝ ∞ (deriv^[n] gR) :=
  ContDiff.iterate_deriv n contDiff_gR

/-- `d/dx (dᵐ G) = dᵐ⁺¹ G` at every point, for the iterated derivatives `G = e^{−ξ²}`. -/
theorem hasDerivAt_iter' (m : ℕ) (x : ℝ) :
    HasDerivAt (deriv^[m] gR) (deriv^[m + 1] gR x) x := by
  have e : deriv^[m + 1] gR = deriv (deriv^[m] gR) := Function.iterate_succ_apply' deriv m gR
  rw [e]
  exact (((contDiff_iter m).differentiable (by simp)) x).hasDerivAt

/-- Derivative of `e^{−ξ²}`: `(e^{−ξ²})' = −2ξ e^{−ξ²}`. -/
theorem hasDerivAt_gR (x : ℝ) : HasDerivAt gR (-2 * (x : ℂ) * gR x) x := by
  have h := hasDerivAt_expSq (-1) x
  unfold gR
  convert h using 1
  ring

theorem deriv_gR : deriv gR = fun x : ℝ => -2 * (x : ℂ) * gR x :=
  funext fun x => (hasDerivAt_gR x).deriv

/-- The product `e^{ξ²} · e^{−ξ²}` is `1`. -/
theorem exp_mul_gR (ξ : ℝ) : Complex.exp ((ξ : ℂ) ^ 2) * gR ξ = 1 := by
  unfold gR
  rw [← Complex.exp_add, show (ξ : ℂ) ^ 2 + (-1 : ℂ) * (ξ : ℂ) ^ 2 = 0 by ring, Complex.exp_zero]

/-- The Rodrigues-formula Hermite polynomial (Griffiths Eq. 2.87):
`H_n(ξ) = (−1)ⁿ e^{ξ²} (dⁿ/dξⁿ) e^{−ξ²}`. -/
def hermiteRod (n : ℕ) (ξ : ℝ) : ℂ :=
  (-1 : ℂ) ^ n * Complex.exp ((ξ : ℂ) ^ 2) * deriv^[n] gR ξ

theorem contDiff_hermiteRod (m : ℕ) : ContDiff ℝ ∞ (hermiteRod m) :=
  (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_ofR.pow 2))).mul (contDiff_iter m)

theorem hermiteRod_hasDerivAt (m : ℕ) (ξ : ℝ) :
    HasDerivAt (hermiteRod m) (deriv (hermiteRod m) ξ) ξ :=
  (((contDiff_hermiteRod m).differentiable (by simp)) ξ).hasDerivAt

/-- Leibniz-type recursion for the derivatives of `e^{−ξ²}` (the identity behind Eqs. 2.87–2.88):
`dⁿ⁺²G = −2ξ dⁿ⁺¹G − 2(n+1) dⁿG`, `G = e^{−ξ²}`. -/
theorem iter_rel_pt (n : ℕ) (x : ℝ) :
    deriv^[n + 2] gR x
      = -2 * (x : ℂ) * deriv^[n + 1] gR x - 2 * ((n : ℂ) + 1) * deriv^[n] gR x := by
  induction n generalizing x with
  | zero =>
    have e1 : deriv^[1] gR = fun y : ℝ => -2 * (y : ℂ) * gR y := by
      rw [Function.iterate_one, deriv_gR]
    have hd2 : ∀ y : ℝ, HasDerivAt (fun z : ℝ => -2 * (z : ℂ) * gR z)
        (-2 * 1 * gR y + -2 * (y : ℂ) * (-2 * (y : ℂ) * gR y)) y := by
      intro y
      have hx : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y := by
        simpa using (hasDerivAt_id y).ofReal_comp
      exact (hx.const_mul (-2)).mul (hasDerivAt_gR y)
    have e2 : deriv^[2] gR = fun y : ℝ => -2 * (y : ℂ) * (-2 * (y : ℂ) * gR y) - 2 * 1 * gR y := by
      show deriv (deriv gR) = _
      rw [deriv_gR]
      funext y
      rw [(hd2 y).deriv]
      ring
    have e3 : deriv^[0 + 2] gR x = deriv^[2] gR x := rfl
    rw [e3, e2, e1]
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_add]
  | succ n ih =>
    have e : deriv^[n + 1 + 2] gR = deriv (deriv^[n + 2] gR) :=
      Function.iterate_succ_apply' deriv (n + 2) gR
    have ih' : deriv^[n + 2] gR
        = fun y : ℝ => -2 * (y : ℂ) * deriv^[n + 1] gR y - 2 * ((n : ℂ) + 1) * deriv^[n] gR y :=
      funext ih
    have hF1 := hasDerivAt_iter' (n + 1) x
    have hF0 := hasDerivAt_iter' n x
    have hx : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have hA : HasDerivAt (fun y : ℝ => -2 * (y : ℂ) * deriv^[n + 1] gR y
        - 2 * ((n : ℂ) + 1) * deriv^[n] gR y)
        (-2 * 1 * deriv^[n + 1] gR x + -2 * (x : ℂ) * deriv^[n + 1 + 1] gR x
          - 2 * ((n : ℂ) + 1) * deriv^[n + 1] gR x) x :=
      ((hx.const_mul (-2)).mul hF1).sub (hF0.const_mul (2 * ((n : ℂ) + 1)))
    conv_lhs => rw [e, ih']
    rw [hA.deriv]
    push_cast
    ring

/-- Recursion (Griffiths Eq. 2.88): `H_{n+2} = 2ξ H_{n+1} − 2(n+1) H_n` (from the Rodrigues formula).
Stated for `n+2`; with `n = 0` it gives `H₂` from `H₁`, `H₀`. -/
theorem hermiteRod_rec (n : ℕ) (ξ : ℝ) :
    hermiteRod (n + 2) ξ = 2 * (ξ : ℂ) * hermiteRod (n + 1) ξ - 2 * ((n : ℂ) + 1) * hermiteRod n ξ := by
  unfold hermiteRod
  rw [iter_rel_pt n ξ]
  ring

theorem hermiteRod_zero (ξ : ℝ) : hermiteRod 0 ξ = 1 := by
  unfold hermiteRod
  rw [pow_zero, one_mul, Function.iterate_zero_apply]
  exact exp_mul_gR ξ

/-- Griffiths Table 2.1: `H₁(ξ) = 2ξ`. -/
theorem hermiteRod_one (ξ : ℝ) : hermiteRod 1 ξ = 2 * (ξ : ℂ) := by
  unfold hermiteRod
  rw [pow_one, Function.iterate_one, deriv_gR]
  beta_reduce
  linear_combination (2 * (ξ : ℂ)) * exp_mul_gR ξ

/-- Griffiths Eq. (2.89): `dH_{n+1}/dξ = 2(n+1) H_n`. -/
theorem hermite_deriv (n : ℕ) (ξ : ℝ) :
    deriv (hermiteRod (n + 1)) ξ = 2 * ((n : ℂ) + 1) * hermiteRod n ξ := by
  have hE : HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ) ^ 2))
      (Complex.exp ((ξ : ℂ) ^ 2) * (2 * (ξ : ℂ))) ξ := by
    have h := hasDerivAt_expSq 1 ξ
    simp only [one_mul, mul_one] at h
    exact h
  have hG : hermiteRod (n + 1)
      = fun y : ℝ => (-1 : ℂ) ^ (n + 1) * (Complex.exp ((y : ℂ) ^ 2) * deriv^[n + 1] gR y) := by
    funext y
    unfold hermiteRod
    ring
  have hP : HasDerivAt (fun y : ℝ => (-1 : ℂ) ^ (n + 1) * (Complex.exp ((y : ℂ) ^ 2) * deriv^[n + 1] gR y))
      ((-1 : ℂ) ^ (n + 1) * (Complex.exp ((ξ : ℂ) ^ 2) * (2 * (ξ : ℂ)) * deriv^[n + 1] gR ξ
        + Complex.exp ((ξ : ℂ) ^ 2) * deriv^[n + 1 + 1] gR ξ)) ξ :=
    ((hE.mul (hasDerivAt_iter' (n + 1) ξ)).const_mul ((-1 : ℂ) ^ (n + 1)))
  rw [hG, hP.deriv, iter_rel_pt n ξ]
  unfold hermiteRod
  ring

/-- Griffiths Eq. (2.79)-type Hermite equation: `h'' − 2ξh' + 2n h = 0` for `h = H_n`. -/
theorem hermite_ode (n : ℕ) (ξ : ℝ) :
    deriv (deriv (hermiteRod n)) ξ - 2 * (ξ : ℂ) * deriv (hermiteRod n) ξ
      + 2 * (n : ℂ) * hermiteRod n ξ = 0 := by
  match n with
  | 0 =>
    have h0 : hermiteRod 0 = fun _ : ℝ => 1 := funext hermiteRod_zero
    rw [h0]
    simp
  | 1 =>
    have h1 : hermiteRod 1 = fun y : ℝ => 2 * (y : ℂ) := funext hermiteRod_one
    have hd : deriv (hermiteRod 1) = fun _ : ℝ => 2 := by
      rw [h1]
      funext y
      have hx : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y := by
        simpa using (hasDerivAt_id y).ofReal_comp
      rw [((hx.const_mul 2).deriv)]
      ring
    rw [hd, h1]
    simp only [deriv_const, Nat.cast_one]
    ring
  | m + 2 =>
    have hd : deriv (hermiteRod (m + 2))
        = fun x : ℝ => 2 * (((m + 1 : ℕ) : ℂ) + 1) * hermiteRod (m + 1) x :=
      funext fun x => hermite_deriv (m + 1) x
    have hdd : deriv (deriv (hermiteRod (m + 2))) ξ
        = 2 * (((m + 1 : ℕ) : ℂ) + 1) * (2 * ((m : ℂ) + 1)) * hermiteRod m ξ := by
      rw [hd, ((hermiteRod_hasDerivAt (m + 1) ξ).const_mul (2 * (((m + 1 : ℕ) : ℂ) + 1))).deriv,
        hermite_deriv m ξ]
      ring
    have h1 : deriv (hermiteRod (m + 2)) ξ = 2 * (((m + 1 : ℕ) : ℂ) + 1) * hermiteRod (m + 1) ξ :=
      hermite_deriv (m + 1) ξ
    have h2 : hermiteRod (m + 2) ξ
        = 2 * (ξ : ℂ) * hermiteRod (m + 1) ξ - 2 * ((m : ℂ) + 1) * hermiteRod m ξ :=
      hermiteRod_rec m ξ
    rw [hdd, h1, h2]
    push_cast
    ring

/-- The Rodrigues Hermite functions satisfy `C¹`/`C^∞` regularity needed for calculus. -/
theorem differentiable_hermiteRod (m : ℕ) : Differentiable ℝ (hermiteRod m) :=
  (contDiff_hermiteRod m).differentiable (by simp)

/-- Griffiths Eq. (2.78)–(2.79) and Eq. (2.84): the normalisable stationary-state candidate
`ψₙ = H_n(ξ) e^{−ξ²/2}` solves `ψ'' = (ξ² − (2n+1))ψ`. -/
theorem hermite_dimless (n : ℕ) (ξ : ℝ) :
    deriv (deriv (fun y : ℝ => hermiteRod n y * gaussE y)) ξ
      = ((ξ : ℂ) ^ 2 - (2 * (n : ℂ) + 1)) * (hermiteRod n ξ * gaussE ξ) := by
  have hh : Differentiable ℝ (hermiteRod n) := differentiable_hermiteRod n
  have hh' : Differentiable ℝ (deriv (hermiteRod n)) :=
    ContDiff.differentiable (ContDiff.iterate_deriv 1 (contDiff_hermiteRod n)) (by simp)
  have P := (peel_iff hh hh' (2 * (n : ℂ) + 1)).2 (fun x => by linear_combination hermite_ode n x)
  exact P ξ

/-- Griffiths Eq. (2.84) and (2.86): with `E_n = (n + ½) ħω`, the function
`ψₙ(x) = H_n(ξ(x)) e^{−ξ²/2}` solves the time-independent Schrödinger equation (up to the
normalisation constant of Eq. 2.86, which is linear and does not affect the equation). -/
theorem hermite_TISE (ħ m w : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < w) (n : ℕ) :
    Quantum.TISE ħ m (hoPot m w)
      (fun x => hermiteRod n (xiOf ħ m w x) * gaussE (xiOf ħ m w x))
      (((n : ℝ) + 1 / 2) * ħ * w) := by
  have hK : Kof ħ w (((n : ℝ) + 1 / 2) * ħ * w) = 2 * (n : ℝ) + 1 :=
    (energy_of_K ħ w _ hħ hω n).2 rfl
  have hgE : ContDiff ℝ ∞ gaussE :=
    Complex.contDiff_exp.comp (contDiff_const.mul (contDiff_ofR.pow 2))
  have hφc : ContDiff ℝ ∞ (fun y : ℝ => hermiteRod n y * gaussE y) :=
    (contDiff_hermiteRod n).mul hgE
  have hφ : Differentiable ℝ (fun y : ℝ => hermiteRod n y * gaussE y) :=
    hφc.differentiable (by simp)
  have hφ' : Differentiable ℝ (deriv (fun y : ℝ => hermiteRod n y * gaussE y)) :=
    ContDiff.differentiable (ContDiff.iterate_deriv 1 hφc) (by simp)
  apply (tise_iff_dimless hħ hm hω (φ := fun y : ℝ => hermiteRod n y * gaussE y) hφ hφ').2
  unfold DimlessSE
  intro ξ
  rw [hK]
  push_cast
  exact hermite_dimless n ξ

/-- Griffiths Table 2.1 and Eq. (2.88): `H₂(ξ) = 4ξ² − 2`. -/
theorem hermite_two (ξ : ℝ) : hermiteRod 2 ξ = 4 * (ξ : ℂ) ^ 2 - 2 := by
  have h : hermiteRod 2 ξ = 2 * (ξ : ℂ) * hermiteRod 1 ξ - 2 * (((0 : ℕ) : ℂ) + 1) * hermiteRod 0 ξ :=
    hermiteRod_rec 0 ξ
  rw [h, hermiteRod_one, hermiteRod_zero]
  push_cast
  ring

/-- Griffiths Table 2.1: `H₃(ξ) = 8ξ³ − 12ξ`. -/
theorem hermite_three (ξ : ℝ) : hermiteRod 3 ξ = 8 * (ξ : ℂ) ^ 3 - 12 * (ξ : ℂ) := by
  have h : hermiteRod 3 ξ = 2 * (ξ : ℂ) * hermiteRod 2 ξ - 2 * (((1 : ℕ) : ℂ) + 1) * hermiteRod 1 ξ :=
    hermiteRod_rec 1 ξ
  rw [h, hermite_two, hermiteRod_one]
  push_cast
  ring

/-- Griffiths Table 2.1: `H₄(ξ) = 16ξ⁴ − 48ξ² + 12`. -/
theorem hermite_four (ξ : ℝ) : hermiteRod 4 ξ = 16 * (ξ : ℂ) ^ 4 - 48 * (ξ : ℂ) ^ 2 + 12 := by
  have h : hermiteRod 4 ξ = 2 * (ξ : ℂ) * hermiteRod 3 ξ - 2 * (((2 : ℕ) : ℂ) + 1) * hermiteRod 2 ξ :=
    hermiteRod_rec 2 ξ
  rw [h, hermite_three, hermite_two]
  push_cast
  ring

/-- Griffiths Table 2.1: `H₅(ξ) = 32ξ⁵ − 160ξ³ + 120ξ`. -/
theorem hermite_five (ξ : ℝ) :
    hermiteRod 5 ξ = 32 * (ξ : ℂ) ^ 5 - 160 * (ξ : ℂ) ^ 3 + 120 * (ξ : ℂ) := by
  have h : hermiteRod 5 ξ = 2 * (ξ : ℂ) * hermiteRod 4 ξ - 2 * (((3 : ℕ) : ℂ) + 1) * hermiteRod 3 ξ :=
    hermiteRod_rec 3 ξ
  rw [h, hermite_four, hermite_three]
  push_cast
  ring

/-- Griffiths Table 2.1: `H₆(ξ) = 64ξ⁶ − 480ξ⁴ + 720ξ² − 120`. -/
theorem hermite_six (ξ : ℝ) :
    hermiteRod 6 ξ = 64 * (ξ : ℂ) ^ 6 - 480 * (ξ : ℂ) ^ 4 + 720 * (ξ : ℂ) ^ 2 - 120 := by
  have h : hermiteRod 6 ξ = 2 * (ξ : ℂ) * hermiteRod 5 ξ - 2 * (((4 : ℕ) : ℂ) + 1) * hermiteRod 4 ξ :=
    hermiteRod_rec 4 ξ
  rw [h, hermite_five, hermite_four]
  push_cast
  ring

/-- Griffiths Eq. (2.89) at `n = 4, 5`, checked against Table 2.1: `dH₅/dξ = 10 H₄`. -/
theorem hermite_five_deriv (ξ : ℝ) : deriv (hermiteRod 5) ξ = 10 * hermiteRod 4 ξ := by
  rw [hermite_deriv 4 ξ]
  push_cast
  ring

/-- Griffiths Eq. (2.89) at `n = 5`: `dH₆/dξ = 12 H₅`. -/
theorem hermite_six_deriv (ξ : ℝ) : deriv (hermiteRod 6) ξ = 12 * hermiteRod 5 ξ := by
  rw [hermite_deriv 5 ξ]
  push_cast
  ring

/-- Coefficient `a₆` of the recursion (Griffiths Eq. 2.82): `a₆ = (9−K)(5−K)(1−K)/720 · a₀`. -/
theorem recSeq_six (K a0 a1 : ℂ) : recSeq K a0 a1 6 = (9 - K) * (5 - K) * (1 - K) / 720 * a0 := by
  show recCoef K 4 * recSeq K a0 a1 4 = _
  rw [recSeq_four]
  unfold recCoef
  push_cast
  ring

end Griffiths.Ch2

/-! ## Problem 2.15 and Problem 2.16(a)–(c)

Problem 2.15 (use the recursion (2.85) to get `H₅`, `H₆`), Problem 2.16(a) (Rodrigues formula gives
`H₃`, `H₄`), (b) (recursion (2.88) gives `H₅`, `H₆`), (c) (check `dH_n/dξ = 2n H_{n−1}`). -/

namespace Griffiths.Ch2.Problem2_15

open Griffiths.Ch2

/-- Problem 2.15: with `K = 11` (`n = 5`) and the odd-series constant `a₁ = 120`, the recursion
(2.85) generates the coefficients of `H₅`: `a₁ = 120, a₃ = −160, a₅ = 32`, and
`∑ aⱼ ξʲ = H₅(ξ) = 32ξ⁵ − 160ξ³ + 120ξ`. -/
theorem H5_from_recursion (ξ : ℝ) :
    ∑ j ∈ Finset.range 6, recSeq 11 0 120 j * (ξ : ℂ) ^ j
      = 32 * (ξ : ℂ) ^ 5 - 160 * (ξ : ℂ) ^ 3 + 120 * (ξ : ℂ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show recSeq 11 0 120 0 = 0 from rfl, show recSeq 11 0 120 1 = 120 from rfl,
    recSeq_two, recSeq_three, recSeq_four, recSeq_five]
  norm_num
  ring

/-- Problem 2.15: with `K = 13` (`n = 6`) and the even-series constant `a₀ = −120`, the recursion
(2.85) generates the coefficients of `H₆`: `a₀ = −120, a₂ = 720, a₄ = −480, a₆ = 64`. -/
theorem H6_from_recursion (ξ : ℝ) :
    ∑ j ∈ Finset.range 7, recSeq 13 (-120) 0 j * (ξ : ℂ) ^ j
      = 64 * (ξ : ℂ) ^ 6 - 480 * (ξ : ℂ) ^ 4 + 720 * (ξ : ℂ) ^ 2 - 120 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show recSeq 13 (-120) 0 0 = -120 from rfl, show recSeq 13 (-120) 0 1 = 0 from rfl,
    recSeq_two, recSeq_three, recSeq_four, recSeq_five, recSeq_six]
  norm_num
  ring

end Griffiths.Ch2.Problem2_15

namespace Griffiths.Ch2.Problem2_16

open Griffiths.Ch2

/-- Problem 2.16(a): the Rodrigues formula (Eq. 2.87) gives `H₃` and `H₄`; both follow from the
recursion (2.88), which is itself derived from the Rodrigues formula in `hermiteRod_rec`. -/
theorem H3_H4 (ξ : ℝ) :
    hermiteRod 3 ξ = 8 * (ξ : ℂ) ^ 3 - 12 * (ξ : ℂ) ∧
      hermiteRod 4 ξ = 16 * (ξ : ℂ) ^ 4 - 48 * (ξ : ℂ) ^ 2 + 12 :=
  ⟨hermite_three ξ, hermite_four ξ⟩

/-- Problem 2.16(b): the recursion (2.88) `H_{n+1} = 2ξH_n − 2nH_{n−1}` gives `H₅`, `H₆`. -/
theorem H5_H6_recursion (ξ : ℝ) :
    hermiteRod 5 ξ = 32 * (ξ : ℂ) ^ 5 - 160 * (ξ : ℂ) ^ 3 + 120 * (ξ : ℂ) ∧
      hermiteRod 6 ξ = 64 * (ξ : ℂ) ^ 6 - 480 * (ξ : ℂ) ^ 4 + 720 * (ξ : ℂ) ^ 2 - 120 :=
  ⟨hermite_five ξ, hermite_six ξ⟩

/-- Problem 2.16(c): `dH_n/dξ = 2n H_{n−1}` (Eq. 2.89), checked for `H₅` and `H₆`. -/
theorem deriv_H5_H6 (ξ : ℝ) :
    deriv (hermiteRod 5) ξ = 10 * hermiteRod 4 ξ ∧ deriv (hermiteRod 6) ξ = 12 * hermiteRod 5 ξ :=
  ⟨hermite_five_deriv ξ, hermite_six_deriv ξ⟩

end Griffiths.Ch2.Problem2_16

/-! ## Asymptotic ratio of the recursion (Eq. 2.82 at large j, Eq. 2.85) -/

namespace Griffiths.Ch2

/-- Griffiths Eqs. (2.82)/(2.85) at large `j`: the recursion ratio `a_{j+2}/a_j ≈ 2/j` is made
exact as `j · (2j+1−K)/((j+1)(j+2)) → 2` as `j → ∞` (for every real `K`). -/
theorem recCoef_ratio_tendsto (K : ℝ) :
    Filter.Tendsto (fun j : ℕ => (j : ℝ) * ((2 * (j : ℝ) + 1 - K) / (((j : ℝ) + 1) * ((j : ℝ) + 2))))
      Filter.atTop (nhds 2) := by
  have h1 : Filter.Tendsto (fun j : ℕ => 1 / (j : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto
      (fun j : ℕ => (2 + (1 - K) * (1 / (j : ℝ))) / ((1 + 1 / (j : ℝ)) * (1 + 2 * (1 / (j : ℝ)))))
      Filter.atTop (nhds ((2 + (1 - K) * 0) / ((1 + 0) * (1 + 2 * 0)))) := by
    refine Filter.Tendsto.div ?_ ?_ ?_
    · exact tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
    · exact (tendsto_const_nhds.add h1).mul (tendsto_const_nhds.add (tendsto_const_nhds.mul h1))
    · norm_num
  have h3 : (2 + (1 - K) * 0) / ((1 + 0) * (1 + 2 * 0)) = (2 : ℝ) := by norm_num
  rw [h3] at h2
  apply h2.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

end Griffiths.Ch2

/-! ## Problem 2.16(d): the generating function (Eq. 2.90) -/

namespace Griffiths.Ch2.Problem2_16d

open Griffiths.Ch2
open scoped ContDiff

/-- The generating-function kernel `e^{−z² + 2zξ}` (Griffiths Eq. 2.90), `z ∈ ℂ`, `ξ ∈ ℝ`. -/
def genF (ξ : ℝ) (z : ℂ) : ℂ := Complex.exp (-z ^ 2 + 2 * z * (ξ : ℂ))

theorem genF_hasDerivAt (ξ : ℝ) (z : ℂ) :
    HasDerivAt (genF ξ) ((2 * (ξ : ℂ) - 2 * z) * genF ξ z) z := by
  have h1 : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have h2 : HasDerivAt (fun w : ℂ => 2 * w * (ξ : ℂ)) (2 * (ξ : ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).mul_const (ξ : ℂ)
  have hp : HasDerivAt (fun w : ℂ => -w ^ 2 + 2 * w * (ξ : ℂ)) (-(2 * z) + 2 * (ξ : ℂ)) z :=
    h1.neg.add h2
  have hc := hp.cexp
  unfold genF
  convert hc using 1
  ring

theorem genF_differentiable (ξ : ℝ) : Differentiable ℂ (genF ξ) :=
  fun z => (genF_hasDerivAt ξ z).differentiableAt

theorem iter_diff (ξ : ℝ) (m : ℕ) : Differentiable ℂ (iteratedDeriv m (genF ξ)) := by
  have hc : ContDiff ℂ ∞ (genF ξ) := by
    unfold genF
    fun_prop
  rw [iteratedDeriv_eq_iterate]
  exact (hc.iterate_deriv m).differentiable (by simp)

theorem iter1_eq (ξ : ℝ) :
    iteratedDeriv 1 (genF ξ) = fun z : ℂ => (2 * (ξ : ℂ) - 2 * z) * genF ξ z := by
  rw [iteratedDeriv_one]
  funext z
  exact (genF_hasDerivAt ξ z).deriv

theorem hasDerivAt_iter (ξ : ℝ) (m : ℕ) (z : ℂ) :
    HasDerivAt (iteratedDeriv m (genF ξ)) (iteratedDeriv (m + 1) (genF ξ) z) z := by
  rw [iteratedDeriv_succ]
  exact ((iter_diff ξ m) z).hasDerivAt

/-- Recursion of the `z`-derivatives of the kernel: `F^{(n+2)} = (2ξ−2z)F^{(n+1)} − 2(n+1)F^{(n)}`.
(Leibniz rule applied to `F' = (2ξ−2z)F`.) -/
theorem gen_rec (ξ : ℝ) (n : ℕ) (z : ℂ) :
    iteratedDeriv (n + 2) (genF ξ) z
      = (2 * (ξ : ℂ) - 2 * z) * iteratedDeriv (n + 1) (genF ξ) z
        - 2 * ((n : ℂ) + 1) * iteratedDeriv n (genF ξ) z := by
  induction n generalizing z with
  | zero =>
    have hl : HasDerivAt (fun w : ℂ => 2 * (ξ : ℂ) - 2 * w) (-2) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).const_sub (2 * (ξ : ℂ))
    have hA : HasDerivAt (fun w : ℂ => (2 * (ξ : ℂ) - 2 * w) * genF ξ w)
        (-2 * genF ξ z + (2 * (ξ : ℂ) - 2 * z) * ((2 * (ξ : ℂ) - 2 * z) * genF ξ z)) z :=
      hl.mul (genF_hasDerivAt ξ z)
    show iteratedDeriv 2 (genF ξ) z
      = (2 * (ξ : ℂ) - 2 * z) * iteratedDeriv 1 (genF ξ) z
        - 2 * (((0 : ℕ) : ℂ) + 1) * iteratedDeriv 0 (genF ξ) z
    rw [iteratedDeriv_succ, iter1_eq, hA.deriv]
    simp only [iteratedDeriv_zero, Nat.cast_zero, zero_add]
    ring
  | succ n ih =>
    have hfun : iteratedDeriv (n + 2) (genF ξ)
        = fun w : ℂ => (2 * (ξ : ℂ) - 2 * w) * iteratedDeriv (n + 1) (genF ξ) w
          - 2 * ((n : ℂ) + 1) * iteratedDeriv n (genF ξ) w :=
      funext ih
    have hl : HasDerivAt (fun w : ℂ => 2 * (ξ : ℂ) - 2 * w) (-2) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).const_sub (2 * (ξ : ℂ))
    have hA : HasDerivAt
        (fun w : ℂ => (2 * (ξ : ℂ) - 2 * w) * iteratedDeriv (n + 1) (genF ξ) w
          - 2 * ((n : ℂ) + 1) * iteratedDeriv n (genF ξ) w)
        ((-2) * iteratedDeriv (n + 1) (genF ξ) z
          + (2 * (ξ : ℂ) - 2 * z) * iteratedDeriv (n + 2) (genF ξ) z
          - 2 * ((n : ℂ) + 1) * iteratedDeriv (n + 1) (genF ξ) z) z :=
      (hl.mul (hasDerivAt_iter ξ (n + 1) z)).sub ((hasDerivAt_iter ξ n z).const_mul (2 * ((n : ℂ) + 1)))
    have e : iteratedDeriv (n + 1 + 2) (genF ξ) = deriv (iteratedDeriv (n + 2) (genF ξ)) :=
      iteratedDeriv_succ
    rw [e]
    conv_lhs => rw [hfun]
    rw [hA.deriv]
    push_cast
    ring

/-- The `z`-Taylor coefficients of the kernel at `z = 0` are the Hermite polynomials:
`(dⁿ/dzⁿ) e^{−z²+2zξ}|_{z=0} = H_n(ξ)` (Griffiths Eq. 2.90 and Problem 2.16(d)). -/
theorem gen_at_zero_eq (ξ : ℝ) (n : ℕ) :
    iteratedDeriv n (genF ξ) 0 = hermiteRod n ξ := by
  have key : ∀ n : ℕ, iteratedDeriv n (genF ξ) 0 = hermiteRod n ξ
      ∧ iteratedDeriv (n + 1) (genF ξ) 0 = hermiteRod (n + 1) ξ := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [iteratedDeriv_zero, hermiteRod_zero]
        unfold genF
        simp
      · rw [iteratedDeriv_one, hermiteRod_one, (genF_hasDerivAt ξ 0).deriv]
        unfold genF
        simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, gen_rec ξ n 0, ih.2, ih.1, hermiteRod_rec n ξ]
      push_cast
      ring
  exact (key n).1

/-- Griffiths Eq. (2.90): `e^{−z²+2zξ} = ∑ₙ (zⁿ/n!) Hₙ(ξ)` for complex `z`, real `ξ`
(a convergent Taylor series of an entire function). -/
theorem generating_function (ξ : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => ((Nat.factorial n : ℂ))⁻¹ * z ^ n * hermiteRod n ξ)
      (Complex.exp (-z ^ 2 + 2 * z * (ξ : ℂ))) := by
  have h := Complex.hasSum_taylorSeries_of_entire (genF_differentiable ξ) 0 z
  have hfun : (fun n : ℕ => ((Nat.factorial n : ℂ))⁻¹ * z ^ n * hermiteRod n ξ)
      = (fun n : ℕ => ((Nat.factorial n : ℂ))⁻¹ • (z - 0) ^ n • iteratedDeriv n (genF ξ) 0) := by
    funext n
    rw [gen_at_zero_eq, sub_zero, smul_eq_mul, smul_eq_mul]
    ring
  rw [hfun]
  exact h

/-- Problem 2.16(d): the coefficients `H₁, H₂, H₃` read off from the generating function. -/
theorem H1_H2_H3_from_generating (ξ : ℝ) :
    iteratedDeriv 1 (genF ξ) 0 = 2 * (ξ : ℂ)
      ∧ iteratedDeriv 2 (genF ξ) 0 = 4 * (ξ : ℂ) ^ 2 - 2
      ∧ iteratedDeriv 3 (genF ξ) 0 = 8 * (ξ : ℂ) ^ 3 - 12 * (ξ : ℂ) :=
  ⟨by rw [gen_at_zero_eq, hermiteRod_one], by rw [gen_at_zero_eq, hermite_two],
    by rw [gen_at_zero_eq, hermite_three]⟩

end Griffiths.Ch2.Problem2_16d

/-! ## Problem 2.14: ground-state probability outside the classically allowed region -/

namespace Griffiths.Ch2.Problem2_14

open Griffiths.Ch2 MeasureTheory

/-- Ground-state probability density `|ψ₀(x)|² = √(mω/πħ) e^{−mωx²/ħ}` (Griffiths Eq. 2.59). -/
def rho0 (ħ m ω x : ℝ) : ℝ := Real.sqrt (m * ω / (Real.pi * ħ)) * Real.exp (-(m * ω / ħ) * x ^ 2)

/-- The classical amplitude `a = √(2E/(mω²))` of an oscillator of energy `E = ħω/2`
(hint of Problem 2.14); this is the boundary of the classically allowed region. -/
def classicalAmp (ħ m ω : ℝ) : ℝ := Real.sqrt (2 * (ħ * ω / 2) / (m * ω ^ 2))

/-- The probability of finding the ground-state particle outside the classically allowed region
`[−a, a]` (Problem 2.14). -/
def outsideProb (ħ m ω : ℝ) : ℝ :=
  ∫ x in (Set.Icc (-classicalAmp ħ m ω) (classicalAmp ħ m ω))ᶜ, rho0 ħ m ω x

theorem rho0_integrable (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Integrable (rho0 ħ m ω) := by
  have hb : 0 < m * ω / ħ := by positivity
  unfold rho0
  exact (integrable_exp_neg_mul_sq hb).const_mul _

/-- Griffiths Eq. (2.86) for `n = 0` (normalisation): `∫ |ψ₀|² dx = 1`. -/
theorem rho0_normalized (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    ∫ x, rho0 ħ m ω x = 1 := by
  unfold rho0
  rw [integral_const_mul, integral_gaussian]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hħ' : ħ ≠ 0 := hħ.ne'
  have hm' : m ≠ 0 := hm.ne'
  have hω' : ω ≠ 0 := hω.ne'
  rw [← Real.sqrt_mul (by positivity)]
  rw [show m * ω / (Real.pi * ħ) * (Real.pi / (m * ω / ħ)) = 1 by
    field_simp]
  exact Real.sqrt_one

/-- Griffiths Problem 2.14 (exact form): the outside probability is the complement of the
probability inside the classically allowed region, `P = 1 − ∫_{−a}^{a}|ψ₀|² dx`. -/
theorem outsideProb_eq (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    outsideProb ħ m ω
      = 1 - ∫ x in Set.Icc (-classicalAmp ħ m ω) (classicalAmp ħ m ω), rho0 ħ m ω x := by
  have h := integral_add_compl (μ := volume) (f := rho0 ħ m ω)
    (s := Set.Icc (-classicalAmp ħ m ω) (classicalAmp ħ m ω))
    (measurableSet_Icc (a := -classicalAmp ħ m ω) (b := classicalAmp ħ m ω))
    (rho0_integrable ħ m ω hħ hm hω)
  rw [rho0_normalized ħ m ω hħ hm hω] at h
  unfold outsideProb
  linarith

/-- The classical amplitude times `√(mω/ħ)` is `1`. -/
theorem sqrt_mul_amp (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Real.sqrt (m * ω / ħ) * classicalAmp ħ m ω = 1 := by
  unfold classicalAmp
  rw [← Real.sqrt_mul (by positivity)]
  rw [show m * ω / ħ * (2 * (ħ * ω / 2) / (m * ω ^ 2)) = 1 by
    field_simp]
  exact Real.sqrt_one

/-- Griffiths Problem 2.14 in the dimensionless variable `ξ = √(mω/ħ) x`: the inside probability is
`∫_{−a}^{a}|ψ₀|² dx = (1/√π) ∫_{−1}^{1} e^{−ξ²} dξ`, so the outside probability is
`1 − (1/√π) ∫_{−1}^{1} e^{−ξ²} dξ` (that is, `erfc(1)`). -/
theorem inside_eq_xi (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    ∫ x in Set.Icc (-classicalAmp ħ m ω) (classicalAmp ħ m ω), rho0 ħ m ω x
      = (1 / Real.sqrt Real.pi) * ∫ ξ in Set.Icc (-1 : ℝ) 1, Real.exp (-ξ ^ 2) := by
  set c := Real.sqrt (m * ω / ħ) with hc_def
  have hcpos : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 = m * ω / ħ := Real.sq_sqrt (by positivity)
  have hca : c * classicalAmp ħ m ω = 1 := sqrt_mul_amp ħ m ω hħ hm hω
  have ha0 : 0 ≤ classicalAmp ħ m ω := Real.sqrt_nonneg _
  have hrho : ∀ x : ℝ, rho0 ħ m ω x = (c / Real.sqrt Real.pi) * Real.exp (-(c * x) ^ 2) := by
    intro x
    unfold rho0
    have h1 : Real.sqrt (m * ω / (Real.pi * ħ)) = c / Real.sqrt Real.pi := by
      rw [show m * ω / (Real.pi * ħ) = (m * ω / ħ) / Real.pi by field_simp, Real.sqrt_div (by positivity)]
    have h2 : -(m * ω / ħ) * x ^ 2 = -(c * x) ^ 2 := by
      rw [mul_pow, hc2]
      ring
    rw [h1, h2]
  have hint := intervalIntegral.integral_comp_mul_left (a := -classicalAmp ħ m ω)
    (b := classicalAmp ħ m ω) (fun ξ : ℝ => Real.exp (-ξ ^ 2)) hcpos.ne'
  rw [show c * -classicalAmp ħ m ω = -1 by rw [mul_neg, hca],
    show c * classicalAmp ħ m ω = 1 from hca, smul_eq_mul] at hint
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  simp only [hrho]
  rw [intervalIntegral.integral_const_mul, hint]
  field_simp

/-- Problem 2.14, numerical value (statement only): the outside probability is `0.157` to three
significant digits. The closed form `1 − erfc`-type expression is proved in `inside_eq_xi`; the
decimal evaluation of `∫_{−1}^{1} e^{−ξ²}/√π` requires numerical bounds that are not formalised. -/
def outsideProb_numeric_statement : Prop :=
  ∀ ħ m ω : ℝ, 0 < ħ → 0 < m → 0 < ω → 0.1565 < outsideProb ħ m ω ∧ outsideProb ħ m ω < 0.1575

end Griffiths.Ch2.Problem2_14

/-! ## Griffiths Eq. (2.86): normalised stationary states -/

namespace Griffiths.Ch2

open MeasureTheory

/-- The normalised harmonic-oscillator stationary state of Griffiths Eq. (2.86):
`ψₙ(x) = (mω/πħ)^{1/4} (2ⁿ n!)^{−1/2} H_n(ξ) e^{−ξ²/2}`, `ξ = √(mω/ħ) x`. -/
def psiHO (ħ m ω : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((((m * ω / (Real.pi * ħ)) ^ ((1 : ℝ) / 4)) / Real.sqrt (2 ^ n * (n.factorial : ℝ)) : ℝ) : ℂ)
    * (hermiteRod n (xiOf ħ m ω x) * gaussE (xiOf ħ m ω x))

/-- Griffiths Eq. (2.86) with Eq. (2.84): `ψₙ` solves the time-independent Schrödinger equation
with energy `Eₙ = (n + ½)ħω`. -/
theorem psiHO_TISE (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.TISE ħ m (hoPot m ω) (psiHO ħ m ω n) (((n : ℝ) + 1 / 2) * ħ * ω) := by
  intro x
  have h := hermite_TISE ħ m ω hħ hm hω n x
  unfold Quantum.hamiltonian at h ⊢
  unfold psiHO
  simp only [deriv_const_mul_field']
  linear_combination
    ((((m * ω / (Real.pi * ħ)) ^ ((1 : ℝ) / 4)) / Real.sqrt (2 ^ n * (n.factorial : ℝ)) : ℝ) : ℂ) * h

/-- Griffiths Eq. (2.86) (statement only): for every `n`, `ψₙ` is normalised,
`∫ |ψₙ(x)|² dx = 1`. The case `n = 0` is proved via `Problem2_14.psiHO_zero_norm_sq` and
`Problem2_14.rho0_normalized`. -/
def psiHO_normalized_statement : Prop :=
  ∀ ħ m ω : ℝ, 0 < ħ → 0 < m → 0 < ω → ∀ n : ℕ, ∫ x : ℝ, ‖psiHO ħ m ω n x‖ ^ 2 = 1

/-- `|e^{−ξ²/2}|` is `e^{−ξ²/2}` (the modulus of the Gaussian `gaussE`). -/
theorem norm_gaussE (ξ : ℝ) : ‖gaussE ξ‖ = Real.exp (-(ξ ^ 2) / 2) := by
  unfold gaussE
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, pow_two] <;> ring

namespace Problem2_14

open MeasureTheory

/-- Griffiths Eq. (2.86) for `n = 0`: `|ψ₀(x)|² = √(mω/πħ) e^{−mωx²/ħ}`, the density used in
Problem 2.14. -/
theorem psiHO_zero_norm_sq (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (x : ℝ) :
    ‖psiHO ħ m ω 0 x‖ ^ 2 = rho0 ħ m ω x := by
  have hy : 0 ≤ m * ω / (Real.pi * ħ) := by positivity
  have hξ : xiOf ħ m ω x ^ 2 = m * ω / ħ * x ^ 2 := by
    unfold xiOf
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hc0 : Real.sqrt (2 ^ 0 * ((Nat.factorial 0 : ℕ) : ℝ)) = 1 := by norm_num
  have hq : ((m * ω / (Real.pi * ħ)) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (m * ω / (Real.pi * ħ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy, Real.sqrt_eq_rpow]
    norm_num
  unfold psiHO rho0
  rw [hermiteRod_zero, one_mul, hc0, div_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, norm_gaussE, hq, ← Real.exp_nat_mul, hξ]
  congr 2
  push_cast
  ring

end Problem2_14

/-! ## Statement-only records (claims not formalised as proofs) -/

/-- Griffiths Eq. (2.76)–(2.77) (statement only): the `B e^{+ξ²/2}` branch of the asymptotic
solution is not normalisable, `∫ e^{ξ²} dξ = ∞`, so only the `e^{−ξ²/2}` branch survives. -/
def asymptotic_B_not_normalisable_statement : Prop :=
  ¬ MeasureTheory.Integrable (fun ξ : ℝ => Real.exp (ξ ^ 2))

/-- Griffiths Eqs. (2.84)–(2.85) (statement only, necessity direction): let `h(ξ) = ∑ aⱼ ξʲ`
with coefficients obeying the recursion (2.82) for some `K`, converging for every real `ξ`. If
`ψ = h e^{−ξ²/2}` is normalisable and `h ≠ 0` (some free constant nonzero), then `K = 2n+1` for
some `n ∈ ℕ`. The sufficiency direction (`K = 2n+1` gives a terminating series) is proved in
`recSeq_terminates`. -/
def normalisable_forces_quantized_statement : Prop :=
  ∀ (K : ℂ) (a : ℕ → ℂ), (∀ j : ℕ, a (j + 2) = recCoef K j * a j) →
    (∀ ξ : ℝ, Summable (fun j : ℕ => ‖a j * (ξ : ℂ) ^ j‖)) →
    MeasureTheory.Integrable
      (fun ξ : ℝ => ‖(∑' j : ℕ, a j * (ξ : ℂ) ^ j) * gaussE ξ‖ ^ 2) →
    (a 0 ≠ 0 ∨ a 1 ≠ 0) → ∃ n : ℕ, K = 2 * (n : ℂ) + 1

/-- Griffiths Eq. (2.80)–(2.82) analytic content (statement only): for a coefficient sequence with
infinite radius of convergence, the function `h(ξ) = ∑ aⱼ ξʲ` satisfies
`h'' − 2ξh' + (K−1)h = 0` on `ℝ` iff the coefficients obey the recursion (2.82). The formal
(coefficientwise) version is proved in `series_ode_iff_recursion`. -/
def analytic_series_statement : Prop :=
  ∀ (K : ℂ) (a : ℕ → ℂ), (∀ ξ : ℝ, Summable (fun j : ℕ => ‖a j * (ξ : ℂ) ^ j‖)) →
    ((∀ ξ : ℝ,
        deriv (deriv (fun y : ℝ => ∑' j : ℕ, a j * (y : ℂ) ^ j)) ξ
          - 2 * (ξ : ℂ) * deriv (fun y : ℝ => ∑' j : ℕ, a j * (y : ℂ) ^ j) ξ
          + (K - 1) * (∑' j : ℕ, a j * (ξ : ℂ) ^ j) = 0)
      ↔ (∀ j : ℕ, a (j + 2) = recCoef K j * a j))

end Griffiths.Ch2
