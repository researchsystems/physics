import Mathlib
import GriffithsQuantum.Core.Basic

/-!
# Griffiths §2.3.1 — The harmonic oscillator: algebraic (ladder-operator) method

Formalisation of Griffiths & Schroeter, *Introduction to Quantum Mechanics*
(3rd ed.), §2.3.1 (book pp. 40–47; PDF pp. 47–56 of the uploaded file), together with
Problems 2.10–2.13 as they appear on book pp. 47–48.

Summary of the section:

* The oscillator frequency `ω = √(k/m)` and potential `V = ½kx² = ½mω²x²`
  (Eqs. 2.42–2.44); the Schrödinger equation (2.45) and its factored form (2.46–2.47).
* Ladder operators `â± = (1/√(2ħmω)) (∓ i p̂ + mωx)` (Eq. 2.48), the commutator
  `[A,B] = AB − BA` (Eq. 2.49), the identity `â₋â₊ = (1/2ħmω)[p² + (mωx)²] − (i/2ħ)[x,p]`
  (Eq. 2.50), the canonical commutation relation `[x,p] = iħ` (Eqs. 2.51–2.52),
  and the consequences `â₋â₊ = Ĥ/ħω + ½`, `Ĥ = ħω(â₋â₊ − ½)`, `â₊â₋ = Ĥ/ħω − ½`,
  `[â₋,â₊] = 1`, `Ĥ = ħω(â₊â₋ + ½)` (Eqs. 2.53–2.57), and the ladder equations (2.58).
* Raising and lowering shift the energy by `±ħω` (boxed claim after Eq. 2.58).
* The ground state `ψ₀` (Eq. 2.60), annihilated by `â₋` (Eq. 2.59), with `E₀ = ħω/2`
  (Eq. 2.61); the excited states `ψₙ = Aₙ(â₊)ⁿψ₀`, `Eₙ = (n+½)ħω` (Eq. 2.62).
* Example 2.4 (the first excited state, Eq. 2.63), the ladder relations (2.64–2.67),
  and Example 2.5 (the decomposition of `x`, `p` in ladder operators, Eq. 2.70).

Conventions. `ħ`, `m`, `ω` are real parameters with positivity hypotheses. Wave
functions are `ψ : ℝ → ℂ`. The Hamiltonian and the momentum operator are the
Core definitions `Quantum.hamiltonian` and `Quantum.pOp`. The ladder operators are
defined here on functions, the constant `1/√(2ħmω)` being `ladderC`. Pointwise
identities between derivatives of ladder-operator images use the hypothesis
`ContDiff ℝ ∞ ψ` (smoothness of the wave function, a standard regularity assumption).
-/

noncomputable section

open Complex MeasureTheory Real
open scoped ComplexConjugate

/-- Smoothness index `∞` (`C^∞`). -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Griffiths.Ch2

/-! ## Frequency, potential and Hamiltonian (Eqs. 2.42–2.47) -/

/-- Griffiths Eq. (2.42): the angular frequency `ω ≡ √(k/m)`. -/
def omegaOf (k m : ℝ) : ℝ := Real.sqrt (k / m)

/-- Griffiths Eq. (2.43): the spring potential `V(x) = ½ k x²`. -/
def springV (k : ℝ) (x : ℝ) : ℝ := 1 / 2 * k * x ^ 2

/-- Griffiths Eq. (2.44): the harmonic potential `V(x) = ½ m ω² x²`. -/
def harmV (m ω : ℝ) (x : ℝ) : ℝ := 1 / 2 * m * ω ^ 2 * x ^ 2

/-- Griffiths Eqs. (2.42)–(2.44): for `k, m > 0` with `ω = √(k/m)`, the spring potential
`½ k x²` equals `½ m ω² x²`. -/
theorem springV_eq_harmV {k m : ℝ} (hk : 0 < k) (hm : 0 < m) (x : ℝ) :
    springV k x = harmV m (omegaOf k m) x := by
  unfold springV harmV omegaOf
  rw [Real.sq_sqrt (by positivity)]
  have hm' : m ≠ 0 := hm.ne'
  field_simp

/-- Griffiths Eq. (2.45): the time-independent Schrödinger equation for the harmonic
potential, `−(ħ²/2m) ψ'' + ½ m ω² x² ψ = E ψ`. -/
theorem harmonic_TISE_iff (ħ m ω E : ℝ) (ψ : ℝ → ℂ) :
    Quantum.TISE ħ m (harmV m ω) ψ E ↔
      ∀ x, -((ħ : ℂ) ^ 2 / (2 * m)) * deriv (deriv ψ) x
        + ((harmV m ω x : ℝ) : ℂ) * ψ x = (E : ℂ) * ψ x :=
  Iff.rfl

/-- `p̂² ψ = −ħ² ψ''` (used in Griffiths Eq. 2.46). -/
theorem pOp_pOp (ħ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    Quantum.pOp ħ (Quantum.pOp ħ ψ) x = -((ħ : ℂ) ^ 2) * deriv (deriv ψ) x := by
  have h := congrFun (deriv_const_mul_field' (u := -I * (ħ : ℂ)) (v := deriv ψ)) x
  have hp : Quantum.pOp ħ ψ = fun y => -I * ħ * deriv ψ y := rfl
  show -I * ħ * deriv (Quantum.pOp ħ ψ) x = _
  rw [hp, h]
  linear_combination (ħ : ℂ) ^ 2 * deriv (deriv ψ) x * I_sq

/-- Griffiths Eqs. (2.46)–(2.47): the oscillator Hamiltonian in the factored form
`Ĥ = (1/2m) [p̂² + (mωx)²]`. -/
theorem hamiltonian_factored (ħ m ω : ℝ) (hm : m ≠ 0) (ψ : ℝ → ℂ) (x : ℝ) :
    Quantum.hamiltonian ħ m (harmV m ω) ψ x
      = (1 / (2 * m) : ℂ) * (Quantum.pOp ħ (Quantum.pOp ħ ψ) x
          + (((m * ω * x : ℝ) : ℂ)) ^ 2 * ψ x) := by
  unfold Quantum.hamiltonian
  rw [pOp_pOp]
  simp only [harmV]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  push_cast
  field_simp

/-! ## Ladder operators (Eqs. 2.48–2.49) -/

/-- The normalising constant `1/√(2ħmω)` of Griffiths Eq. (2.48), as a complex number. -/
def ladderC (ħ m ω : ℝ) : ℂ := ((Real.sqrt (2 * ħ * m * ω))⁻¹ : ℝ)

/-- The raising operator `â₊ = (1/√(2ħmω)) (−i p̂ + mωx)` (Griffiths Eq. 2.48, upper sign). -/
def aPlus (ħ m ω : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun x => ladderC ħ m ω * (-I * Quantum.pOp ħ ψ x + ((m * ω * x : ℝ) : ℂ) * ψ x)

/-- The lowering operator `â₋ = (1/√(2ħmω)) (+i p̂ + mωx)` (Griffiths Eq. 2.48, lower sign). -/
def aMinus (ħ m ω : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun x => ladderC ħ m ω * (I * Quantum.pOp ħ ψ x + ((m * ω * x : ℝ) : ℂ) * ψ x)

/-- The commutator of two operators acting on functions,
`[Â,B̂] ψ = Â(B̂ψ) − B̂(Âψ)`, evaluated at `x` (Griffiths Eq. 2.49). -/
def opComm (A B : (ℝ → ℂ) → (ℝ → ℂ)) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  A (B ψ) x - B (A ψ) x

/-- `(ladderC)² · 2ħmω = 1`, the normalisation of the ladder operators. -/
theorem ladderC_sq' {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    ladderC ħ m ω ^ 2 * (2 * (ħ : ℂ) * m * ω) = 1 := by
  have hpos : 0 < 2 * ħ * m * ω := by positivity
  unfold ladderC
  set s := Real.sqrt (2 * ħ * m * ω) with hsdef
  have hs : s * s = 2 * ħ * m * ω := Real.mul_self_sqrt hpos.le
  have hs0 : s ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have key : (s⁻¹) ^ 2 * (2 * ħ * m * ω) = 1 := by
    rw [← hs]; field_simp
  exact_mod_cast key

/-- Simplified form of `â₊` with `p̂ = −iħ d/dx` (Griffiths Eq. 2.48). -/
theorem aPlus_eq (ħ m ω : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    aPlus ħ m ω ψ x = ladderC ħ m ω * (-(ħ : ℂ) * deriv ψ x + ((m * ω * x : ℝ) : ℂ) * ψ x) := by
  unfold aPlus Quantum.pOp
  congr 1
  linear_combination ((ħ : ℂ) * deriv ψ x) * I_sq

/-- Simplified form of `â₋` with `p̂ = −iħ d/dx` (Griffiths Eq. 2.48). -/
theorem aMinus_eq (ħ m ω : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    aMinus ħ m ω ψ x = ladderC ħ m ω * ((ħ : ℂ) * deriv ψ x + ((m * ω * x : ℝ) : ℂ) * ψ x) := by
  unfold aMinus Quantum.pOp
  congr 1
  linear_combination (-(ħ : ℂ) * deriv ψ x) * I_sq

theorem aPlus_const_mul (ħ m ω : ℝ) (c : ℂ) (ψ : ℝ → ℂ) :
    aPlus ħ m ω (fun y => c * ψ y) = fun x => c * aPlus ħ m ω ψ x := by
  funext x
  simp only [aPlus, Quantum.pOp]
  have h := congrFun (deriv_const_mul_field' (u := c) (v := ψ)) x
  rw [h]
  ring

theorem aMinus_const_mul (ħ m ω : ℝ) (c : ℂ) (ψ : ℝ → ℂ) :
    aMinus ħ m ω (fun y => c * ψ y) = fun x => c * aMinus ħ m ω ψ x := by
  funext x
  simp only [aMinus, Quantum.pOp]
  have h := congrFun (deriv_const_mul_field' (u := c) (v := ψ)) x
  rw [h]
  ring

/-- Smoothness of the raising operator image of a smooth function. -/
theorem aPlus_contDiff (ħ m ω : ℝ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (aPlus ħ m ω ψ) := by
  have hd : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  have hx : ContDiff ℝ ∞ (fun x : ℝ => ((m * ω * x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := m * ω)).mul contDiff_id)
  have hf : aPlus ħ m ω ψ = fun x => ladderC ħ m ω *
      (-(ħ : ℂ) * deriv ψ x + ((m * ω * x : ℝ) : ℂ) * ψ x) := funext (aPlus_eq ħ m ω ψ)
  rw [hf]
  exact contDiff_const.mul (((contDiff_const (c := -(ħ : ℂ))).mul hd).add (hx.mul hψ))

/-- Smoothness of the lowering operator image of a smooth function. -/
theorem aMinus_contDiff (ħ m ω : ℝ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (aMinus ħ m ω ψ) := by
  have hd : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  have hx : ContDiff ℝ ∞ (fun x : ℝ => ((m * ω * x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := m * ω)).mul contDiff_id)
  have hf : aMinus ħ m ω ψ = fun x => ladderC ħ m ω *
      ((ħ : ℂ) * deriv ψ x + ((m * ω * x : ℝ) : ℂ) * ψ x) := funext (aMinus_eq ħ m ω ψ)
  rw [hf]
  exact contDiff_const.mul (((contDiff_const (c := (ħ : ℂ))).mul hd).add (hx.mul hψ))

/-- Derivative of `â₊ψ` for smooth `ψ`. -/
theorem deriv_aPlus (ħ m ω : ℝ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (x : ℝ) :
    deriv (aPlus ħ m ω ψ) x = ladderC ħ m ω *
      (-(ħ : ℂ) * deriv (deriv ψ) x + ((m * ω : ℝ) : ℂ) * ψ x
        + ((m * ω * x : ℝ) : ℂ) * deriv ψ x) := by
  have hd : Differentiable ℝ (deriv ψ) :=
    ((contDiff_infty_iff_deriv.mp hψ).2).differentiable (by simp)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have h1 : HasDerivAt ψ (deriv ψ x) x := (hψd x).hasDerivAt
  have h2 : HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x := (hd x).hasDerivAt
  have hl : HasDerivAt (fun y : ℝ => ((m * ω * y : ℝ) : ℂ)) ((m * ω : ℝ) : ℂ) x := by
    have := ((hasDerivAt_id x).const_mul (m * ω)).ofReal_comp
    simpa using this
  have hmain : HasDerivAt (fun y => ladderC ħ m ω * (-(ħ : ℂ) * deriv ψ y
      + ((m * ω * y : ℝ) : ℂ) * ψ y))
      (ladderC ħ m ω * (-(ħ : ℂ) * deriv (deriv ψ) x
        + (((m * ω : ℝ) : ℂ) * ψ x + ((m * ω * x : ℝ) : ℂ) * deriv ψ x))) x :=
    ((h2.const_mul (-(ħ : ℂ))).add (hl.mul h1)).const_mul _
  have hf : aPlus ħ m ω ψ = fun y => ladderC ħ m ω *
      (-(ħ : ℂ) * deriv ψ y + ((m * ω * y : ℝ) : ℂ) * ψ y) := funext (aPlus_eq ħ m ω ψ)
  rw [hf, hmain.deriv]
  ring

/-- Derivative of `â₋ψ` for smooth `ψ`. -/
theorem deriv_aMinus (ħ m ω : ℝ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (x : ℝ) :
    deriv (aMinus ħ m ω ψ) x = ladderC ħ m ω *
      ((ħ : ℂ) * deriv (deriv ψ) x + ((m * ω : ℝ) : ℂ) * ψ x
        + ((m * ω * x : ℝ) : ℂ) * deriv ψ x) := by
  have hd : Differentiable ℝ (deriv ψ) :=
    ((contDiff_infty_iff_deriv.mp hψ).2).differentiable (by simp)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have h1 : HasDerivAt ψ (deriv ψ x) x := (hψd x).hasDerivAt
  have h2 : HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x := (hd x).hasDerivAt
  have hl : HasDerivAt (fun y : ℝ => ((m * ω * y : ℝ) : ℂ)) ((m * ω : ℝ) : ℂ) x := by
    have := ((hasDerivAt_id x).const_mul (m * ω)).ofReal_comp
    simpa using this
  have hmain : HasDerivAt (fun y => ladderC ħ m ω * ((ħ : ℂ) * deriv ψ y
      + ((m * ω * y : ℝ) : ℂ) * ψ y))
      (ladderC ħ m ω * ((ħ : ℂ) * deriv (deriv ψ) x
        + (((m * ω : ℝ) : ℂ) * ψ x + ((m * ω * x : ℝ) : ℂ) * deriv ψ x))) x :=
    ((h2.const_mul (ħ : ℂ)).add (hl.mul h1)).const_mul _
  have hf : aMinus ħ m ω ψ = fun y => ladderC ħ m ω *
      ((ħ : ℂ) * deriv ψ y + ((m * ω * y : ℝ) : ℂ) * ψ y) := funext (aMinus_eq ħ m ω ψ)
  rw [hf, hmain.deriv]
  ring

/-! ## Commutators (Eqs. 2.50–2.52) -/

/-- Griffiths Eq. (2.51): `[x̂, p̂] f = iħ f` for a differentiable test function `f`,
evaluated pointwise: `x (p̂ f)(x) − p̂ (x f)(x) = iħ f(x)`. -/
theorem commutator_x_p (ħ : ℝ) {f : ℝ → ℂ} (hf : Differentiable ℝ f) (x : ℝ) :
    opComm (fun g => Quantum.xOp g) (fun g => Quantum.pOp ħ g) f x = I * ħ * f x := by
  have hxf : HasDerivAt (fun y : ℝ => (y : ℂ) * f y) (1 * f x + (x : ℂ) * deriv f x) x := by
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    exact h1.mul ((hf x).hasDerivAt)
  have hd : deriv (fun y : ℝ => (y : ℂ) * f y) x = 1 * f x + (x : ℂ) * deriv f x := hxf.deriv
  show Quantum.xOp (Quantum.pOp ħ f) x - Quantum.pOp ħ (Quantum.xOp f) x = I * ħ * f x
  rw [show Quantum.xOp f = fun y : ℝ => (y : ℂ) * f y from rfl]
  simp only [Quantum.xOp, Quantum.pOp]
  rw [hd]
  ring

/-- Griffiths Eq. (2.52), the canonical commutation relation `[x̂, p̂] = iħ`, stated on
differentiable test functions (Griffiths: "throw away the test function"). -/
theorem canonical_commutation_relation (ħ : ℝ) :
    ∀ f : ℝ → ℂ, Differentiable ℝ f → ∀ x,
      opComm (fun g => Quantum.xOp g) (fun g => Quantum.pOp ħ g) f x = I * ħ * f x :=
  fun f hf x => commutator_x_p ħ hf x

/-- Griffiths Eq. (2.50): `â₋â₊ = (1/2ħmω)[p̂² + (mωx)²] − (i/2ħ)[x̂,p̂]`, pointwise on smooth
`ψ`. -/
theorem aMinus_aPlus_eq_50 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (x : ℝ) :
    aMinus ħ m ω (aPlus ħ m ω ψ) x
      = (1 / (2 * (ħ : ℂ) * m * ω)) * (Quantum.pOp ħ (Quantum.pOp ħ ψ) x
          + (((m * ω * x : ℝ) : ℂ)) ^ 2 * ψ x)
        - (I / (2 * (ħ : ℂ))) * opComm (fun g => Quantum.xOp g) (fun g => Quantum.pOp ħ g) ψ x := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hsq := ladderC_sq' hħ hm hω
  have hc : (I / (2 * (ħ : ℂ))) * (I * ħ * ψ x) = -(ψ x) / 2 := by
    field_simp
    linear_combination (ψ x) * I_sq
  rw [aMinus_eq, deriv_aPlus ħ m ω hψ, aPlus_eq, commutator_x_p ħ hψd, pOp_pOp, hc]
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hne : (2 * (ħ : ℂ) * m * ω) ≠ 0 := by simp [hħc, hmc, hωc]
  have hinv : (1 / (2 * (ħ : ℂ) * m * ω)) = ladderC ħ m ω ^ 2 := by
    calc (1 / (2 * (ħ : ℂ) * m * ω)) = (ladderC ħ m ω ^ 2 * (2 * (ħ : ℂ) * m * ω))
          / (2 * (ħ : ℂ) * m * ω) := by rw [hsq]
      _ = ladderC ħ m ω ^ 2 := by field_simp
  rw [hinv]
  push_cast
  linear_combination (ψ x / 2) * hsq


/-! ## Consequences of the factorisation (Eqs. 2.53–2.58) -/

/-- Griffiths Eq. (2.53): `â₋â₊ = (1/ħω) Ĥ + ½`, pointwise on smooth `ψ`. -/
theorem aMinus_aPlus_eq_53 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (x : ℝ) :
    aMinus ħ m ω (aPlus ħ m ω ψ) x
      = (1 / ((ħ : ℂ) * ω)) * Quantum.hamiltonian ħ m (harmV m ω) ψ x + 1 / 2 * ψ x := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hsq := ladderC_sq' hħ hm hω
  have hR : (1 / ((ħ : ℂ) * ω)) * (1 / (2 * (m : ℂ)) *
      (-((ħ : ℂ) ^ 2) * deriv (deriv ψ) x + (((m * ω * x : ℝ) : ℂ)) ^ 2 * ψ x))
      = (1 / (2 * (ħ : ℂ) * m * ω)) * (-((ħ : ℂ) ^ 2) * deriv (deriv ψ) x
          + (((m * ω * x : ℝ) : ℂ)) ^ 2 * ψ x) := by
    field_simp
  have hinv : (1 / (2 * (ħ : ℂ) * m * ω)) = ladderC ħ m ω ^ 2 := by
    have hne : (2 * (ħ : ℂ) * m * ω) ≠ 0 := by simp [hħc, hmc, hωc]
    calc (1 / (2 * (ħ : ℂ) * m * ω)) = (ladderC ħ m ω ^ 2 * (2 * (ħ : ℂ) * m * ω))
          / (2 * (ħ : ℂ) * m * ω) := by rw [hsq]
      _ = ladderC ħ m ω ^ 2 := by field_simp
  rw [aMinus_eq, deriv_aPlus ħ m ω hψ, aPlus_eq, hamiltonian_factored ħ m ω hm.ne' ψ x,
    pOp_pOp, mul_add, hR, hinv]
  push_cast
  linear_combination (ψ x / 2) * hsq

/-- Griffiths Eq. (2.55): `â₊â₋ = (1/ħω) Ĥ − ½`, pointwise on smooth `ψ`. -/
theorem aPlus_aMinus_eq_55 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (x : ℝ) :
    aPlus ħ m ω (aMinus ħ m ω ψ) x
      = (1 / ((ħ : ℂ) * ω)) * Quantum.hamiltonian ħ m (harmV m ω) ψ x - 1 / 2 * ψ x := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hsq := ladderC_sq' hħ hm hω
  have hR : (1 / ((ħ : ℂ) * ω)) * (1 / (2 * (m : ℂ)) *
      (-((ħ : ℂ) ^ 2) * deriv (deriv ψ) x + (((m * ω * x : ℝ) : ℂ)) ^ 2 * ψ x))
      = (1 / (2 * (ħ : ℂ) * m * ω)) * (-((ħ : ℂ) ^ 2) * deriv (deriv ψ) x
          + (((m * ω * x : ℝ) : ℂ)) ^ 2 * ψ x) := by
    field_simp
  have hinv : (1 / (2 * (ħ : ℂ) * m * ω)) = ladderC ħ m ω ^ 2 := by
    have hne : (2 * (ħ : ℂ) * m * ω) ≠ 0 := by simp [hħc, hmc, hωc]
    calc (1 / (2 * (ħ : ℂ) * m * ω)) = (ladderC ħ m ω ^ 2 * (2 * (ħ : ℂ) * m * ω))
          / (2 * (ħ : ℂ) * m * ω) := by rw [hsq]
      _ = ladderC ħ m ω ^ 2 := by field_simp
  rw [aPlus_eq, deriv_aMinus ħ m ω hψ, aMinus_eq, hamiltonian_factored ħ m ω hm.ne' ψ x,
    pOp_pOp, mul_add, hR, hinv]
  push_cast
  linear_combination (-(ψ x) / 2) * hsq

/-- Griffiths Eq. (2.54): `Ĥ = ħω (â₋â₊ − ½)`, pointwise on smooth `ψ`. -/
theorem hamiltonian_eq_54 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (x : ℝ) :
    Quantum.hamiltonian ħ m (harmV m ω) ψ x
      = (ħ : ℂ) * ω * (aMinus ħ m ω (aPlus ħ m ω ψ) x - 1 / 2 * ψ x) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  rw [aMinus_aPlus_eq_53 hħ hm hω hψ x]
  field_simp
  try ring

/-- Griffiths Eq. (2.57): `Ĥ = ħω (â₊â₋ + ½)`, pointwise on smooth `ψ`. -/
theorem hamiltonian_eq_57 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (x : ℝ) :
    Quantum.hamiltonian ħ m (harmV m ω) ψ x
      = (ħ : ℂ) * ω * (aPlus ħ m ω (aMinus ħ m ω ψ) x + 1 / 2 * ψ x) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  rw [aPlus_aMinus_eq_55 hħ hm hω hψ x]
  field_simp
  try ring

/-- Griffiths Eq. (2.56): `[â₋, â₊] = 1`, pointwise on smooth `ψ`. -/
theorem commutator_ladder_56 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (x : ℝ) :
    opComm (aMinus ħ m ω) (aPlus ħ m ω) ψ x = ψ x := by
  show aMinus ħ m ω (aPlus ħ m ω ψ) x - aPlus ħ m ω (aMinus ħ m ω ψ) x = ψ x
  rw [aMinus_aPlus_eq_53 hħ hm hω hψ x, aPlus_aMinus_eq_55 hħ hm hω hψ x]
  ring

/-- Griffiths Eq. (2.58), upper sign: `ħω (â₊â₋ + ½) ψ = E ψ` is equivalent to the
time-independent Schrödinger equation with energy `E`. -/
theorem eq_58_upper {ħ m ω E : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    Quantum.TISE ħ m (harmV m ω) ψ E ↔
      ∀ x, (ħ : ℂ) * ω * (aPlus ħ m ω (aMinus ħ m ω ψ) x + 1 / 2 * ψ x) = (E : ℂ) * ψ x := by
  unfold Quantum.TISE
  exact forall_congr' fun x => by rw [hamiltonian_eq_57 hħ hm hω hψ x]

/-- Griffiths Eq. (2.58), lower sign: `ħω (â₋â₊ − ½) ψ = E ψ` is equivalent to the
time-independent Schrödinger equation with energy `E`. -/
theorem eq_58_lower {ħ m ω E : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    Quantum.TISE ħ m (harmV m ω) ψ E ↔
      ∀ x, (ħ : ℂ) * ω * (aMinus ħ m ω (aPlus ħ m ω ψ) x - 1 / 2 * ψ x) = (E : ℂ) * ψ x := by
  unfold Quantum.TISE
  exact forall_congr' fun x => by rw [hamiltonian_eq_54 hħ hm hω hψ x]

/-! ## Raising and lowering the energy (boxed claims after Eq. 2.58) -/

/-- Griffiths boxed claim after Eq. (2.58): if `ψ` solves the Schrödinger equation with
energy `E`, then `â₊ψ` solves it with energy `E + ħω`. -/
theorem raise_TISE {ħ m ω E : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (h : Quantum.TISE ħ m (harmV m ω) ψ E) :
    Quantum.TISE ħ m (harmV m ω) (aPlus ħ m ω ψ) (E + ħ * ω) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hφ := aPlus_contDiff ħ m ω hψ
  have hc : aMinus ħ m ω (aPlus ħ m ω ψ)
      = fun y => ((E : ℂ) / ((ħ : ℂ) * ω) + 1 / 2) * ψ y := by
    funext y
    rw [aMinus_aPlus_eq_53 hħ hm hω hψ y, h y]
    ring
  intro x
  rw [hamiltonian_eq_57 hħ hm hω hφ x, hc, aPlus_const_mul]
  push_cast
  field_simp
  ring

/-- Griffiths boxed claim after Eq. (2.58), the lowering case ("by the same token"):
if `ψ` solves the Schrödinger equation with energy `E`, then `â₋ψ` solves it with energy
`E − ħω`. -/
theorem lower_TISE {ħ m ω E : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (h : Quantum.TISE ħ m (harmV m ω) ψ E) :
    Quantum.TISE ħ m (harmV m ω) (aMinus ħ m ω ψ) (E - ħ * ω) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hφ := aMinus_contDiff ħ m ω hψ
  have hc : aPlus ħ m ω (aMinus ħ m ω ψ)
      = fun y => ((E : ℂ) / ((ħ : ℂ) * ω) - 1 / 2) * ψ y := by
    funext y
    rw [aPlus_aMinus_eq_55 hħ hm hω hψ y, h y]
    ring
  intro x
  rw [hamiltonian_eq_54 hħ hm hω hφ x, hc, aMinus_const_mul]
  push_cast
  field_simp
  ring

/-! ## The ground state and the excited states (Eqs. 2.59–2.62) -/

/-- The real profile `√√(mω/πħ) · e^{−mωx²/2ħ}` of the ground state (Griffiths Eq. 2.60);
the fourth root is written `√√(·)` (see `psi0R_eq_rpow`). -/
def psi0R (ħ m ω : ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ))) * Real.exp (-(m * ω) / (2 * ħ) * x ^ 2)

/-- The ground state `ψ₀(x) = (mω/πħ)^{1/4} e^{−mωx²/2ħ}` (Griffiths Eq. 2.60). -/
def psi0 (ħ m ω : ℝ) : ℝ → ℂ := fun x => ((psi0R ħ m ω x : ℝ) : ℂ)

/-- The fourth root in Eq. (2.60) is the exponent `1/4`: `√√a = a^{1/4}` for `a ≥ 0`. -/
theorem psi0R_eq_rpow {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (x : ℝ) :
    psi0R ħ m ω x = (m * ω / (Real.pi * ħ)) ^ ((1 : ℝ) / 4)
      * Real.exp (-(m * ω) / (2 * ħ) * x ^ 2) := by
  have h0 : 0 ≤ m * ω / (Real.pi * ħ) := by positivity
  unfold psi0R
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h0]
  norm_num

/-- Smoothness of `ψ₀`. -/
theorem psi0_contDiff (ħ m ω : ℝ) : ContDiff ℝ ∞ (psi0 ħ m ω) := by
  have hr : ContDiff ℝ ∞ (psi0R ħ m ω) := by
    unfold psi0R
    fun_prop
  exact Complex.ofRealCLM.contDiff.comp hr

/-- Derivative of the real profile of `ψ₀`. -/
theorem psi0R_hasDerivAt {ħ m ω : ℝ} (hħ : ħ ≠ 0) (x : ℝ) :
    HasDerivAt (psi0R ħ m ω) (psi0R ħ m ω x * (-(m * ω / ħ) * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(m * ω) / (2 * ħ) * y ^ 2)
      (-(m * ω) / (2 * ħ) * (2 * x)) x := by
    have := (hasDerivAt_pow 2 x).const_mul (-(m * ω) / (2 * ħ))
    convert this using 1
    norm_num
  have h2 := (h1.exp).const_mul (Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ))))
  unfold psi0R
  convert h2 using 1
  ring

/-- `ψ₀'(x) = −(mω/ħ) x ψ₀(x)` (used in Eq. 2.59). -/
theorem deriv_psi0 {ħ m ω : ℝ} (hħ : ħ ≠ 0) (x : ℝ) :
    deriv (psi0 ħ m ω) x = ((-(m * ω / ħ) * x : ℝ) : ℂ) * psi0 ħ m ω x := by
  have h := (psi0R_hasDerivAt (m := m) (ω := ω) hħ x).ofReal_comp
  have hf : psi0 ħ m ω = fun y : ℝ => ((psi0R ħ m ω y : ℝ) : ℂ) := rfl
  rw [hf, h.deriv]
  dsimp only [psi0]
  push_cast
  ring

/-- Griffiths Eq. (2.59): `â₋ψ₀ = 0`. -/
theorem aMinus_psi0 {ħ m ω : ℝ} (hħ : 0 < ħ) : aMinus ħ m ω (psi0 ħ m ω) = fun _ => 0 := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  funext x
  rw [aMinus_eq, deriv_psi0 hħ.ne' x]
  push_cast
  field_simp
  try ring

/-- `â₊` annihilates the zero function. -/
theorem aPlus_zero (ħ m ω : ℝ) (x : ℝ) : aPlus ħ m ω (fun _ => (0 : ℂ)) x = 0 := by
  simp [aPlus, Quantum.pOp]

/-- Griffiths Eq. (2.61): `E₀ = ħω/2`, i.e. `Ĥψ₀ = (ħω/2) ψ₀`. -/
theorem tise_psi0 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.TISE ħ m (harmV m ω) (psi0 ħ m ω) (ħ * ω / 2) := by
  intro x
  rw [hamiltonian_eq_57 hħ hm hω (psi0_contDiff ħ m ω) x, aMinus_psi0 hħ, aPlus_zero]
  push_cast
  ring

/-- The `n`-th unnormalised state `(â₊)ⁿ ψ₀` (the bracket of Griffiths Eq. 2.62, before
the normalisation `Aₙ`). -/
def psiN (ħ m ω : ℝ) (n : ℕ) : ℝ → ℂ := (aPlus ħ m ω)^[n] (psi0 ħ m ω)

theorem psiN_succ (ħ m ω : ℝ) (n : ℕ) : psiN ħ m ω (n + 1) = aPlus ħ m ω (psiN ħ m ω n) :=
  Function.iterate_succ_apply' _ _ _

theorem psiN_zero (ħ m ω : ℝ) : psiN ħ m ω 0 = psi0 ħ m ω := rfl

theorem psiN_contDiff (ħ m ω : ℝ) (n : ℕ) : ContDiff ℝ ∞ (psiN ħ m ω n) := by
  induction n with
  | zero => exact psi0_contDiff ħ m ω
  | succ k ih => rw [psiN_succ]; exact aPlus_contDiff ħ m ω ih

/-- Griffiths Eq. (2.62): `(â₊)ⁿ ψ₀` solves the Schrödinger equation with
`Eₙ = (n + ½) ħω`. The normalisation constant `Aₙ` is a nonzero constant factor, which
does not affect the equation (`psiN_eigen_const`). -/
theorem psiN_eigen {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.TISE ħ m (harmV m ω) (psiN ħ m ω n) (((n : ℝ) + 1 / 2) * ħ * ω) := by
  induction n with
  | zero =>
    have hE : (((0 : ℕ) : ℝ) + 1 / 2) * ħ * ω = ħ * ω / 2 := by push_cast; ring
    rw [hE, psiN_zero]
    exact tise_psi0 hħ hm hω
  | succ k ih =>
    have hE : (((k + 1 : ℕ) : ℝ) + 1 / 2) * ħ * ω = ((k : ℝ) + 1 / 2) * ħ * ω + ħ * ω := by
      push_cast; ring
    rw [hE, psiN_succ]
    exact raise_TISE hħ hm hω (psiN_contDiff ħ m ω k) ih

/-! ## Example 2.4: the first excited state (Eq. 2.63) -/

/-- The first excited state (Griffiths Eq. 2.63, with `A₁ = 1`):
`ψ₁(x) = (mω/πħ)^{1/4} √(2mω/ħ) x e^{−mωx²/2ħ}`. -/
def psi1 (ħ m ω : ℝ) : ℝ → ℂ :=
  fun x => ((psi0R ħ m ω x * (Real.sqrt (2 * m * ω / ħ) * x) : ℝ) : ℂ)

/-- Real identity: `√(2mω/ħ) = (√(2ħmω))⁻¹ · 2mω`. -/
theorem sqrt_identity_real {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Real.sqrt (2 * m * ω / ħ) = (Real.sqrt (2 * ħ * m * ω))⁻¹ * (2 * m * ω) := by
  have hpos : 0 < 2 * ħ * m * ω := by positivity
  have hs : Real.sqrt (2 * ħ * m * ω) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have h1 : Real.sqrt (2 * m * ω / ħ) * Real.sqrt (2 * ħ * m * ω) = 2 * m * ω := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show 2 * m * ω / ħ * (2 * ħ * m * ω) = (2 * m * ω) ^ 2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  have h2 : (Real.sqrt (2 * ħ * m * ω))⁻¹ * (2 * m * ω)
      = (Real.sqrt (2 * ħ * m * ω))⁻¹ * (Real.sqrt (2 * m * ω / ħ) * Real.sqrt (2 * ħ * m * ω)) := by
    rw [h1]
  rw [h2]
  field_simp

/-- The ladder constant identity `ladderC · 2mω = √(2mω/ħ)` as complex numbers. -/
theorem ladderC_mul_two_m_omega {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    ladderC ħ m ω * (2 * (m : ℂ) * ω) = ((Real.sqrt (2 * m * ω / ħ) : ℝ) : ℂ) := by
  have hr := sqrt_identity_real hħ hm hω
  unfold ladderC
  rw [hr]
  push_cast
  ring

/-- Griffiths Eq. (2.63) (Example 2.4): `â₊ψ₀ = ψ₁` (with `A₁ = 1`). -/
theorem aPlus_psi0_eq_psi1 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    aPlus ħ m ω (psi0 ħ m ω) = psi1 ħ m ω := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hL := ladderC_mul_two_m_omega hħ hm hω
  have hk2 : (ħ : ℂ) * ((m : ℂ) * ω / ħ) = m * ω := by field_simp
  funext x
  rw [aPlus_eq, deriv_psi0 hħ.ne' x]
  unfold psi1 psi0
  push_cast
  linear_combination (((psi0R ħ m ω x : ℝ) : ℂ) * (x : ℂ)) * hL
    + (ladderC ħ m ω * ((psi0R ħ m ω x : ℝ) : ℂ) * (x : ℂ)) * hk2

/-! ## Gaussian-polynomial functions

The integrals in Eqs. (2.60)–(2.69) and Example 2.5 are over states of the form
`P(x) e^{−c x²}` with `P` a real polynomial and `c = mω/2ħ`. The class `GaussPoly` collects
them; it is closed under differentiation and under the ladder operators, and its members
are integrable against polynomials (the "integrals exist" side condition of Griffiths,
footnote 29). -/

/-- A real-valued function `x ↦ P(x) e^{−c x²}` (with `P` a real polynomial). -/
def GaussPoly (c : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ P : Polynomial ℝ, ∀ x : ℝ, f x = ((P.eval x * Real.exp (-c * x ^ 2) : ℝ) : ℂ)

/-- `xⁿ e^{−b x²}` is integrable on `ℝ` for `b > 0`. -/
theorem integrable_pow_gauss {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ))
    (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  simpa only [Real.rpow_natCast] using h

/-- For `b > 0` and a real polynomial `P`, `P(x) e^{−b x²}` is integrable. -/
theorem integrable_poly_gauss {b : ℝ} (hb : 0 < b) (P : Polynomial ℝ) :
    Integrable (fun x : ℝ => P.eval x * Real.exp (-b * x ^ 2)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, add_mul]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    have h := (integrable_pow_gauss hb n).const_mul a
    simpa only [mul_assoc] using h

/-- Products of two Gaussian-polynomial functions with a polynomial weight are integrable:
`A(x) P(x) e^{−c x²} · Q(x) e^{−c x²}` (the integrand of `⟨f|A g⟩`). -/
theorem integrable_gauss_prod {c : ℝ} (hc : 0 < c) (A P Q : Polynomial ℝ) :
    Integrable (fun x : ℝ => A.eval x * (P.eval x * Real.exp (-c * x ^ 2))
      * (Q.eval x * Real.exp (-c * x ^ 2))) := by
  have h := integrable_poly_gauss (b := 2 * c) (by linarith) (A * P * Q)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Polynomial.eval_mul]
  rw [show -(2 * c) * x ^ 2 = -c * x ^ 2 + -c * x ^ 2 by ring, Real.exp_add]
  ring

/-- Derivative of `P(x) e^{−c x²}`. -/
theorem gaussPoly_hasDerivAt (c : ℝ) (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => P.eval y * Real.exp (-c * y ^ 2))
      ((Polynomial.derivative P).eval x * Real.exp (-c * x ^ 2)
        + P.eval x * (Real.exp (-c * x ^ 2) * (-c * (2 * x)))) x := by
  have h1 : HasDerivAt (fun y : ℝ => P.eval y) ((Polynomial.derivative P).eval x) x :=
    P.hasDerivAt x
  have h3 : HasDerivAt (fun y : ℝ => -c * y ^ 2) (-c * (2 * x)) x := by
    have := (hasDerivAt_pow 2 x).const_mul (-c)
    convert this using 1
    push_cast
    ring
  exact h1.mul h3.exp

/-- The derivative of a Gaussian-polynomial function is Gaussian-polynomial:
`(P e^{−cx²})' = (P' − 2c x P) e^{−cx²}`. -/
theorem gaussPoly_deriv {c : ℝ} {f : ℝ → ℂ} (hf : GaussPoly c f) : GaussPoly c (deriv f) := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨Polynomial.derivative P - Polynomial.C (2 * c) * Polynomial.X * P, fun x => ?_⟩
  have hf' : (fun y : ℝ => ((P.eval y * Real.exp (-c * y ^ 2) : ℝ) : ℂ)) = _ := rfl
  have hd : HasDerivAt (fun y : ℝ => ((P.eval y * Real.exp (-c * y ^ 2) : ℝ) : ℂ))
      (((((Polynomial.derivative P).eval x * Real.exp (-c * x ^ 2)
        + P.eval x * (Real.exp (-c * x ^ 2) * (-c * (2 * x)))) : ℝ)) : ℂ) x :=
    (gaussPoly_hasDerivAt c P x).ofReal_comp
  have hfun : f = fun y : ℝ => ((P.eval y * Real.exp (-c * y ^ 2) : ℝ) : ℂ) := funext hP
  rw [hfun, hd.deriv]
  congr 1
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Real ladder constant `1/√(2ħmω)` (the real number behind `ladderC`). -/
theorem ladderC_eq_ofReal (ħ m ω : ℝ) :
    ladderC ħ m ω = ((Real.sqrt (2 * ħ * m * ω))⁻¹ : ℝ) := rfl

/-- The raising operator preserves the Gaussian-polynomial class, with the same `c = mω/2ħ`:
`â₊(P e^{−cx²}) = L (−ħP' + 2mω x P) e^{−cx²}`, `L = 1/√(2ħmω)`. -/
theorem gaussPoly_aPlus {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) {f : ℝ → ℂ}
    (hf : GaussPoly (m * ω / (2 * ħ)) f) : GaussPoly (m * ω / (2 * ħ)) (aPlus ħ m ω f) := by
  obtain ⟨P, hP⟩ := hf
  set c := m * ω / (2 * ħ) with hc
  refine ⟨Polynomial.C ((Real.sqrt (2 * ħ * m * ω))⁻¹) *
    (Polynomial.C (-ħ) * Polynomial.derivative P + Polynomial.C (2 * m * ω) * Polynomial.X * P),
    fun x => ?_⟩
  have hfun : f = fun y : ℝ => ((P.eval y * Real.exp (-c * y ^ 2) : ℝ) : ℂ) := funext hP
  have hd : deriv f x = ((((Polynomial.derivative P).eval x * Real.exp (-c * x ^ 2)
        + P.eval x * (Real.exp (-c * x ^ 2) * (-c * (2 * x)))) : ℝ) : ℂ) := by
    rw [hfun]
    exact (gaussPoly_hasDerivAt c P x).ofReal_comp.deriv
  rw [aPlus_eq, hd, hP x]
  have hpos : 0 < 2 * ħ * m * ω := by positivity
  have key : (Real.sqrt (2 * ħ * m * ω))⁻¹ * (-ħ * ((Polynomial.derivative P).eval x * Real.exp (-c * x ^ 2)
        + P.eval x * (Real.exp (-c * x ^ 2) * (-c * (2 * x))))
        + m * ω * x * (P.eval x * Real.exp (-c * x ^ 2)))
      = (Polynomial.C ((Real.sqrt (2 * ħ * m * ω))⁻¹) *
    (Polynomial.C (-ħ) * Polynomial.derivative P + Polynomial.C (2 * m * ω) * Polynomial.X * P)).eval x
        * Real.exp (-c * x ^ 2) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    rw [hc]
    field_simp
    ring
  have hL : ladderC ħ m ω * (-(ħ : ℂ) * ((((Polynomial.derivative P).eval x * Real.exp (-c * x ^ 2)
        + P.eval x * (Real.exp (-c * x ^ 2) * (-c * (2 * x)))) : ℝ) : ℂ)
        + ((m * ω * x : ℝ) : ℂ) * ((P.eval x * Real.exp (-c * x ^ 2) : ℝ) : ℂ))
      = (((Real.sqrt (2 * ħ * m * ω))⁻¹ * (-ħ * ((Polynomial.derivative P).eval x * Real.exp (-c * x ^ 2)
        + P.eval x * (Real.exp (-c * x ^ 2) * (-c * (2 * x))))
        + m * ω * x * (P.eval x * Real.exp (-c * x ^ 2))) : ℝ) : ℂ) := by
    rw [ladderC_eq_ofReal]
    push_cast
    ring
  rw [hL, key]

/-- The lowering operator preserves the Gaussian-polynomial class:
`â₋(P e^{−cx²}) = L ħ P' e^{−cx²}` (the `−2c x P` and `mω x P` terms cancel). -/
theorem gaussPoly_aMinus {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) {f : ℝ → ℂ}
    (hf : GaussPoly (m * ω / (2 * ħ)) f) : GaussPoly (m * ω / (2 * ħ)) (aMinus ħ m ω f) := by
  obtain ⟨P, hP⟩ := hf
  set c := m * ω / (2 * ħ) with hc
  refine ⟨Polynomial.C ((Real.sqrt (2 * ħ * m * ω))⁻¹ * ħ) * Polynomial.derivative P, fun x => ?_⟩
  have hfun : f = fun y : ℝ => ((P.eval y * Real.exp (-c * y ^ 2) : ℝ) : ℂ) := funext hP
  have hd : deriv f x = ((((Polynomial.derivative P).eval x * Real.exp (-c * x ^ 2)
        + P.eval x * (Real.exp (-c * x ^ 2) * (-c * (2 * x)))) : ℝ) : ℂ) := by
    rw [hfun]
    exact (gaussPoly_hasDerivAt c P x).ofReal_comp.deriv
  rw [aMinus_eq, hd, hP x]
  have hħ' : (ħ : ℝ) ≠ 0 := hħ.ne'
  have key : (Real.sqrt (2 * ħ * m * ω))⁻¹ * (ħ * ((Polynomial.derivative P).eval x * Real.exp (-c * x ^ 2)
        + P.eval x * (Real.exp (-c * x ^ 2) * (-c * (2 * x))))
        + m * ω * x * (P.eval x * Real.exp (-c * x ^ 2)))
      = ((Polynomial.C ((Real.sqrt (2 * ħ * m * ω))⁻¹ * ħ) * Polynomial.derivative P).eval x)
        * Real.exp (-c * x ^ 2) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [hc]
    field_simp
    ring
  have hL : ladderC ħ m ω * ((ħ : ℂ) * ((((Polynomial.derivative P).eval x * Real.exp (-c * x ^ 2)
        + P.eval x * (Real.exp (-c * x ^ 2) * (-c * (2 * x)))) : ℝ) : ℂ)
        + ((m * ω * x : ℝ) : ℂ) * ((P.eval x * Real.exp (-c * x ^ 2) : ℝ) : ℂ))
      = (((Real.sqrt (2 * ħ * m * ω))⁻¹ * (ħ * ((Polynomial.derivative P).eval x * Real.exp (-c * x ^ 2)
        + P.eval x * (Real.exp (-c * x ^ 2) * (-c * (2 * x))))
        + m * ω * x * (P.eval x * Real.exp (-c * x ^ 2))) : ℝ) : ℂ) := by
    rw [ladderC_eq_ofReal]
    push_cast
    ring
  rw [hL, key]

/-- `ψ₀` (Griffiths Eq. 2.60) is Gaussian-polynomial with constant polynomial prefactor. -/
theorem psi0_gaussPoly (ħ m ω : ℝ) : GaussPoly (m * ω / (2 * ħ)) (psi0 ħ m ω) := by
  refine ⟨Polynomial.C (Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ)))), fun x => ?_⟩
  simp only [psi0, psi0R, Polynomial.eval_C]
  congr 2
  ring_nf

/-- Every `ψₙ` (unnormalised, `(â₊)ⁿψ₀`) is Gaussian-polynomial. -/
theorem psiN_gaussPoly {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    GaussPoly (m * ω / (2 * ħ)) (psiN ħ m ω n) := by
  induction n with
  | zero => rw [psiN_zero]; exact psi0_gaussPoly ħ m ω
  | succ k ih => rw [psiN_succ]; exact gaussPoly_aPlus hħ hm hω ih

/-! ## The adjoint relations (Eqs. 2.64–2.65) -/

theorem ladderC_conj (ħ m ω : ℝ) : (starRingEnd ℂ) (ladderC ħ m ω) = ladderC ħ m ω := by
  rw [ladderC_eq_ofReal]
  exact Complex.conj_ofReal _

/-- Linearity of the integral for two integrable summands. -/
theorem integral_lin {A B : ℝ → ℂ} (hA : Integrable A) (hB : Integrable B) (α β : ℂ) :
    ∫ x, (α * A x + β * B x) = α * (∫ x, A x) + β * (∫ x, B x) := by
  rw [integral_add (hA.const_mul α) (hB.const_mul β), integral_const_mul α A,
    integral_const_mul β B]

/-- Griffiths Eq. (2.65) for `â₊` (the adjoint identity, with the integrals assumed to exist as
in footnote 29): `∫ f* (â₊g) dx = ∫ (â₋f)* g dx`. The hypotheses are the existence of the
integrals appearing in the integration by parts. -/
theorem adjoint_aPlus {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h1 : Integrable (fun x => (starRingEnd ℂ) (f x) * deriv g x))
    (h2 : Integrable (fun x => (starRingEnd ℂ) (deriv f x) * g x))
    (h3 : Integrable (fun x => ((x : ℝ) : ℂ) * ((starRingEnd ℂ) (f x) * g x)))
    (h4 : Integrable (fun x => (starRingEnd ℂ) (f x) * g x)) :
    ∫ x, (starRingEnd ℂ) (f x) * aPlus ħ m ω g x
      = ∫ x, (starRingEnd ℂ) (aMinus ħ m ω f x) * g x := by
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hu : ∀ x ∈ tsupport g, HasDerivAt (fun y => (starRingEnd ℂ) (f y))
      ((starRingEnd ℂ) (deriv f x)) x := fun x _ => (hfd x).hasDerivAt.star
  have hv : ∀ x ∈ tsupport (fun y => (starRingEnd ℂ) (f y)), HasDerivAt g (deriv g x) x :=
    fun x _ => (hgd x).hasDerivAt
  have IBP : ∫ x, (starRingEnd ℂ) (f x) * deriv g x
      = -∫ x, (starRingEnd ℂ) (deriv f x) * g x :=
    integral_mul_deriv_eq_deriv_mul_of_integrable hu hv h1 h2 h4
  have hL := ladderC_conj ħ m ω
  have e1 : ∫ x, (starRingEnd ℂ) (f x) * aPlus ħ m ω g x
      = ∫ x, ((ladderC ħ m ω * (-(ħ : ℂ))) * ((starRingEnd ℂ) (f x) * deriv g x)
          + (ladderC ħ m ω * ((m * ω : ℝ) : ℂ)) * (((x : ℝ) : ℂ) * ((starRingEnd ℂ) (f x) * g x))) := by
    congr 1
    funext x
    rw [aPlus_eq]
    push_cast
    ring
  have e2 : ∫ x, (starRingEnd ℂ) (aMinus ħ m ω f x) * g x
      = ∫ x, ((ladderC ħ m ω * (ħ : ℂ)) * ((starRingEnd ℂ) (deriv f x) * g x)
          + (ladderC ħ m ω * ((m * ω : ℝ) : ℂ)) * (((x : ℝ) : ℂ) * ((starRingEnd ℂ) (f x) * g x))) := by
    congr 1
    funext x
    rw [aMinus_eq]
    simp only [map_mul, map_add, hL, Complex.conj_ofReal]
    push_cast
    ring
  rw [e1, e2, integral_lin h1 h3, integral_lin h2 h3]
  linear_combination (-(ladderC ħ m ω * (ħ : ℂ))) * IBP

/-- Griffiths Eq. (2.65) for `â₋`: `∫ f* (â₋g) dx = ∫ (â₊f)* g dx` (same integrability
hypotheses as `adjoint_aPlus`). -/
theorem adjoint_aMinus {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h1 : Integrable (fun x => (starRingEnd ℂ) (f x) * deriv g x))
    (h2 : Integrable (fun x => (starRingEnd ℂ) (deriv f x) * g x))
    (h3 : Integrable (fun x => ((x : ℝ) : ℂ) * ((starRingEnd ℂ) (f x) * g x)))
    (h4 : Integrable (fun x => (starRingEnd ℂ) (f x) * g x)) :
    ∫ x, (starRingEnd ℂ) (f x) * aMinus ħ m ω g x
      = ∫ x, (starRingEnd ℂ) (aPlus ħ m ω f x) * g x := by
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hu : ∀ x ∈ tsupport g, HasDerivAt (fun y => (starRingEnd ℂ) (f y))
      ((starRingEnd ℂ) (deriv f x)) x := fun x _ => (hfd x).hasDerivAt.star
  have hv : ∀ x ∈ tsupport (fun y => (starRingEnd ℂ) (f y)), HasDerivAt g (deriv g x) x :=
    fun x _ => (hgd x).hasDerivAt
  have IBP : ∫ x, (starRingEnd ℂ) (f x) * deriv g x
      = -∫ x, (starRingEnd ℂ) (deriv f x) * g x :=
    integral_mul_deriv_eq_deriv_mul_of_integrable hu hv h1 h2 h4
  have hL := ladderC_conj ħ m ω
  have e1 : ∫ x, (starRingEnd ℂ) (f x) * aMinus ħ m ω g x
      = ∫ x, ((ladderC ħ m ω * (ħ : ℂ)) * ((starRingEnd ℂ) (f x) * deriv g x)
          + (ladderC ħ m ω * ((m * ω : ℝ) : ℂ)) * (((x : ℝ) : ℂ) * ((starRingEnd ℂ) (f x) * g x))) := by
    congr 1
    funext x
    rw [aMinus_eq]
    push_cast
    ring
  have e2 : ∫ x, (starRingEnd ℂ) (aPlus ħ m ω f x) * g x
      = ∫ x, ((ladderC ħ m ω * (-(ħ : ℂ))) * ((starRingEnd ℂ) (deriv f x) * g x)
          + (ladderC ħ m ω * ((m * ω : ℝ) : ℂ)) * (((x : ℝ) : ℂ) * ((starRingEnd ℂ) (f x) * g x))) := by
    congr 1
    funext x
    rw [aPlus_eq]
    simp only [map_mul, map_add, map_neg, hL, Complex.conj_ofReal]
    push_cast
    ring
  rw [e1, e2, integral_lin h1 h3, integral_lin h2 h3]
  linear_combination (ladderC ħ m ω * (ħ : ℂ)) * IBP

/-- Griffiths footnote 29 regularity: a Gaussian-polynomial function is smooth. -/
theorem polyEval_contDiff (P : Polynomial ℝ) : ContDiff ℝ ∞ (fun x : ℝ => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact contDiff_const.mul (contDiff_id.pow n)

theorem gaussPoly_contDiff {c : ℝ} {f : ℝ → ℂ} (hf : GaussPoly c f) : ContDiff ℝ ∞ f := by
  obtain ⟨P, hP⟩ := hf
  have hfun : f = fun x : ℝ => ((P.eval x * Real.exp (-c * x ^ 2) : ℝ) : ℂ) := funext hP
  rw [hfun]
  have he : ContDiff ℝ ∞ (fun x : ℝ => Real.exp (-c * x ^ 2)) := by fun_prop
  exact Complex.ofRealCLM.contDiff.comp ((polyEval_contDiff P).mul he)

/-- Integrability of `A(x) · f*(x) g(x)` for Gaussian-polynomial `f, g` and a polynomial
weight `A`. -/
theorem integrable_gauss_pair {c : ℝ} (hc : 0 < c) {F G : ℝ → ℂ} (hF : GaussPoly c F)
    (hG : GaussPoly c G) (A : Polynomial ℝ) :
    Integrable (fun x => ((A.eval x : ℝ) : ℂ) * ((starRingEnd ℂ) (F x) * G x)) := by
  obtain ⟨P, hP⟩ := hF
  obtain ⟨Q, hQ⟩ := hG
  have h : Integrable (fun x : ℝ => (((A.eval x * (P.eval x * Real.exp (-c * x ^ 2)))
      * (Q.eval x * Real.exp (-c * x ^ 2)) : ℝ) : ℂ)) :=
    (integrable_gauss_prod hc A P Q).ofReal
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [hP, hQ, Complex.conj_ofReal]
  push_cast
  ring

/-- Griffiths Eq. (2.65) for `â₊`, for Gaussian-polynomial states (where all the integrals
exist): `∫ f* (â₊g) = ∫ (â₋f)* g`. -/
theorem adjoint_aPlus_gauss {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {f g : ℝ → ℂ} (hF : GaussPoly (m * ω / (2 * ħ)) f) (hG : GaussPoly (m * ω / (2 * ħ)) g) :
    ∫ x, (starRingEnd ℂ) (f x) * aPlus ħ m ω g x
      = ∫ x, (starRingEnd ℂ) (aMinus ħ m ω f x) * g x := by
  have hc : 0 < m * ω / (2 * ħ) := by positivity
  have hdg := gaussPoly_deriv hG
  have hdf := gaussPoly_deriv hF
  exact adjoint_aPlus hħ hm hω (gaussPoly_contDiff hF) (gaussPoly_contDiff hG)
    (by simpa using integrable_gauss_pair hc hF hdg (1 : Polynomial ℝ))
    (by simpa using integrable_gauss_pair hc hdf hG (1 : Polynomial ℝ))
    (by simpa using integrable_gauss_pair hc hF hG (Polynomial.X : Polynomial ℝ))
    (by simpa using integrable_gauss_pair hc hF hG (1 : Polynomial ℝ))

/-- Griffiths Eq. (2.65) for `â₋`, for Gaussian-polynomial states:
`∫ f* (â₋g) = ∫ (â₊f)* g`. -/
theorem adjoint_aMinus_gauss {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {f g : ℝ → ℂ} (hF : GaussPoly (m * ω / (2 * ħ)) f) (hG : GaussPoly (m * ω / (2 * ħ)) g) :
    ∫ x, (starRingEnd ℂ) (f x) * aMinus ħ m ω g x
      = ∫ x, (starRingEnd ℂ) (aPlus ħ m ω f x) * g x := by
  have hc : 0 < m * ω / (2 * ħ) := by positivity
  have hdg := gaussPoly_deriv hG
  have hdf := gaussPoly_deriv hF
  exact adjoint_aMinus hħ hm hω (gaussPoly_contDiff hF) (gaussPoly_contDiff hG)
    (by simpa using integrable_gauss_pair hc hF hdg (1 : Polynomial ℝ))
    (by simpa using integrable_gauss_pair hc hdf hG (1 : Polynomial ℝ))
    (by simpa using integrable_gauss_pair hc hF hG (Polynomial.X : Polynomial ℝ))
    (by simpa using integrable_gauss_pair hc hF hG (1 : Polynomial ℝ))

/-! ## Normalisation and the ladder of states (Eqs. 2.60, 2.62–2.69) -/

/-- The Gaussian normalisation of Griffiths Eq. (2.60): `∫ |ψ₀|² dx = 1`. -/
theorem psi0_norm {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.l2inner (psi0 ħ m ω) (psi0 ħ m ω) = 1 := by
  have hpt : ∀ x : ℝ, (starRingEnd ℂ) (psi0 ħ m ω x) * psi0 ħ m ω x
      = ((Real.sqrt (m * ω / (Real.pi * ħ)) * Real.exp (-(m * ω / ħ) * x ^ 2) : ℝ) : ℂ) := by
    intro x
    have hK : Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ))) ^ 2
        = Real.sqrt (m * ω / (Real.pi * ħ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have he : Real.exp (-(m * ω) / (2 * ħ) * x ^ 2) * Real.exp (-(m * ω) / (2 * ħ) * x ^ 2)
        = Real.exp (-(m * ω / ħ) * x ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [psi0, psi0R, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul]
    congr 1
    calc _ = Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ))) ^ 2
          * (Real.exp (-(m * ω) / (2 * ħ) * x ^ 2) * Real.exp (-(m * ω) / (2 * ħ) * x ^ 2)) := by ring
      _ = _ := by rw [hK, he]
  unfold Quantum.l2inner
  simp_rw [hpt]
  rw [integral_complex_ofReal, integral_const_mul, integral_gaussian]
  have hb : 0 < m * ω / ħ := by positivity
  rw [← Real.sqrt_mul (by positivity)]
  rw [show m * ω / (Real.pi * ħ) * (Real.pi / (m * ω / ħ)) = 1 by field_simp]
  simp

/-- The commutator `â₋â₊ − â₊â₋ = 1` (Eq. 2.56) in the form used for the states `ψₙ`:
`â₋(â₊φ) = â₊(â₋φ) + φ` for smooth `φ`. -/
theorem aMinus_aPlus_comm {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    aMinus ħ m ω (aPlus ħ m ω φ) = fun x => aPlus ħ m ω (aMinus ħ m ω φ) x + φ x := by
  funext x
  have h : aMinus ħ m ω (aPlus ħ m ω φ) x - aPlus ħ m ω (aMinus ħ m ω φ) x = φ x :=
    commutator_ladder_56 hħ hm hω hφ x
  linear_combination h

/-- Griffiths Eq. (2.66) ingredient: `â₋ (ψₙ₊₁) = (n+1) ψₙ` for the unnormalised states
`ψₙ = (â₊)ⁿψ₀`, i.e. `â₋ (â₊)^{n+1} ψ₀ = (n+1) (â₊)ⁿ ψ₀`. -/
theorem aMinus_psiN_succ {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (k : ℕ) :
    aMinus ħ m ω (psiN ħ m ω (k + 1)) = fun x => ((k + 1 : ℕ) : ℂ) * psiN ħ m ω k x := by
  induction k with
  | zero =>
    rw [psiN_succ ħ m ω 0, aMinus_aPlus_comm hħ hm hω (psiN_contDiff ħ m ω 0), psiN_zero,
      aMinus_psi0 hħ]
    funext x
    simp [aPlus_zero, psiN_zero]
  | succ k ih =>
    rw [psiN_succ ħ m ω (k + 1), aMinus_aPlus_comm hħ hm hω (psiN_contDiff ħ m ω (k + 1)), ih,
      aPlus_const_mul]
    funext x
    have hs : psiN ħ m ω (k + 1) = aPlus ħ m ω (psiN ħ m ω k) := psiN_succ ħ m ω k
    rw [← hs]
    push_cast
    ring

/-- `â₋ ψₙ` for the unnormalised states, valid for all `n` (`â₋ψ₀ = 0`). -/
theorem aMinus_psiN {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    aMinus ħ m ω (psiN ħ m ω (n + 1)) = fun x => ((n + 1 : ℕ) : ℂ) * psiN ħ m ω n x :=
  aMinus_psiN_succ hħ hm hω n

/-- Griffiths Eq. (2.66), first part: `â₊â₋ ψₙ = n ψₙ` for the unnormalised states. -/
theorem aPlus_aMinus_psiN {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    aPlus ħ m ω (aMinus ħ m ω (psiN ħ m ω n)) = fun x => (n : ℂ) * psiN ħ m ω n x := by
  cases n with
  | zero =>
    rw [psiN_zero, aMinus_psi0 hħ]
    funext x
    simp [aPlus_zero]
  | succ k =>
    rw [aMinus_psiN hħ hm hω k, aPlus_const_mul, psiN_succ ħ m ω k]

/-- Griffiths Eq. (2.66), second part: `â₋â₊ ψₙ = (n+1) ψₙ` for the unnormalised states. -/
theorem aMinus_aPlus_psiN {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    aMinus ħ m ω (aPlus ħ m ω (psiN ħ m ω n)) = fun x => ((n : ℂ) + 1) * psiN ħ m ω n x := by
  rw [aMinus_aPlus_comm hħ hm hω (psiN_contDiff ħ m ω n), aPlus_aMinus_psiN hħ hm hω n]
  funext x
  simp only
  ring

/-- Griffiths Eq. (2.66) for `â₊ψₙ`: the raised state is `ψₙ₊₁` (unnormalised). -/
theorem aPlus_psiN {ħ m ω : ℝ} (n : ℕ) :
    aPlus ħ m ω (psiN ħ m ω n) = psiN ħ m ω (n + 1) :=
  (psiN_succ ħ m ω n).symm

/-! ## Orthonormality of the states (Eqs. 2.67–2.69) -/

theorem l2inner_const_mul_right (f g : ℝ → ℂ) (c : ℂ) :
    Quantum.l2inner f (fun x => c * g x) = c * Quantum.l2inner f g := by
  unfold Quantum.l2inner
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

theorem l2inner_const_mul_left (f g : ℝ → ℂ) (c : ℂ) :
    Quantum.l2inner (fun x => c * f x) g = (starRingEnd ℂ) c * Quantum.l2inner f g := by
  unfold Quantum.l2inner
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [map_mul]
  ring

/-- Griffiths Eq. (2.65) in inner-product form: `⟨f|â₊g⟩ = ⟨â₋f|g⟩` (Gaussian-polynomial
states). -/
theorem l2inner_aPlus_right {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {f g : ℝ → ℂ} (hF : GaussPoly (m * ω / (2 * ħ)) f) (hG : GaussPoly (m * ω / (2 * ħ)) g) :
    Quantum.l2inner f (aPlus ħ m ω g) = Quantum.l2inner (aMinus ħ m ω f) g :=
  adjoint_aPlus_gauss hħ hm hω hF hG

/-- Griffiths Eq. (2.65) in inner-product form: `⟨f|â₋g⟩ = ⟨â₊f|g⟩` (Gaussian-polynomial
states). -/
theorem l2inner_aMinus_right {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {f g : ℝ → ℂ} (hF : GaussPoly (m * ω / (2 * ħ)) f) (hG : GaussPoly (m * ω / (2 * ħ)) g) :
    Quantum.l2inner f (aMinus ħ m ω g) = Quantum.l2inner (aPlus ħ m ω f) g :=
  adjoint_aMinus_gauss hħ hm hω hF hG

/-- Orthogonality of the unnormalised states, `∫ (ψᵢ)* ψⱼ dx = δᵢⱼ · j! · ∫|ψ₀|²`
(Griffiths Eq. 2.69 before normalisation; the proof is the ladder argument of the book). -/
theorem psiN_orth {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    ∀ i j : ℕ, Quantum.l2inner (psiN ħ m ω i) (psiN ħ m ω j)
      = if i = j then (j.factorial : ℂ) * Quantum.l2inner (psi0 ħ m ω) (psi0 ħ m ω) else 0 := by
  intro i
  induction i with
  | zero =>
    intro j
    cases j with
    | zero => simp [psiN_zero]
    | succ k =>
      rw [psiN_zero, psiN_succ ħ m ω k, l2inner_aPlus_right hħ hm hω (psi0_gaussPoly ħ m ω)
        (psiN_gaussPoly hħ hm hω k), aMinus_psi0 hħ]
      simp [Quantum.l2inner]
  | succ i ih =>
    intro j
    cases j with
    | zero =>
      rw [psiN_zero, psiN_succ ħ m ω i, ← l2inner_aMinus_right hħ hm hω
        (psiN_gaussPoly hħ hm hω i) (psi0_gaussPoly ħ m ω), aMinus_psi0 hħ]
      simp [Quantum.l2inner]
    | succ k =>
      rw [psiN_succ ħ m ω i, ← l2inner_aMinus_right hħ hm hω (psiN_gaussPoly hħ hm hω i)
        (psiN_gaussPoly hħ hm hω (k + 1)), aMinus_psiN hħ hm hω k, l2inner_const_mul_right, ih k]
      by_cases h : i = k
      · subst h
        simp [Nat.factorial_succ]
        ring
      · simp [h]

/-- The normalised states of Griffiths Eq. (2.68): `ψₙ = (1/√n!) (â₊)ⁿ ψ₀`. -/
def stdState (ħ m ω : ℝ) (n : ℕ) : ℝ → ℂ :=
  fun x => ((1 / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) * psiN ħ m ω n x

/-- Griffiths Eq. (2.68): the normalisation factor `Aₙ = 1/√n!`, i.e. `ψₙ = (1/√n!)(â₊)ⁿψ₀`
is the normalised state; `∫ |ψₙ|² dx = 1` (with `∫|ψ₀|² = 1`, Eq. 2.60). -/
theorem stdState_norm {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.l2inner (stdState ħ m ω n) (stdState ħ m ω n) = 1 := by
  have hN := psi0_norm hħ hm hω
  have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hr : (1 / Real.sqrt (n.factorial : ℝ)) ^ 2 * (n.factorial : ℝ) = 1 := by
    rw [div_pow, Real.sq_sqrt hpos.le]
    field_simp
  unfold stdState
  rw [l2inner_const_mul_left, l2inner_const_mul_right]
  have h2 := psiN_orth hħ hm hω n n
  rw [if_pos rfl, hN, mul_one] at h2
  rw [h2]
  simp only [map_div₀, map_one, Complex.conj_ofReal]
  have hr' : (1 / Real.sqrt (n.factorial : ℝ)) * ((1 / Real.sqrt (n.factorial : ℝ))
      * (n.factorial : ℝ)) = 1 := by
    linear_combination hr
  have hr'' : ((1 / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) * (((1 / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)
      * ((n.factorial : ℕ) : ℂ)) = 1 := by
    exact_mod_cast hr'
  exact hr''

/-- Griffiths Eq. (2.69): the normalised states are orthonormal, `∫ ψₘ* ψₙ dx = δₘₙ`. -/
theorem stdState_orth {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n k : ℕ) :
    Quantum.l2inner (stdState ħ m ω n) (stdState ħ m ω k) = if n = k then 1 else 0 := by
  by_cases h : n = k
  · subst h
    rw [if_pos rfl]
    exact stdState_norm hħ hm hω n
  · unfold stdState
    rw [l2inner_const_mul_left, l2inner_const_mul_right, psiN_orth hħ hm hω n k, if_neg h,
      if_neg h]
    simp

/-- The factorial identity behind the ladder coefficients:
`1/√n! = √(n+1) · 1/√((n+1)!)`. -/
theorem fact_coeff_up (n : ℕ) :
    (1 / Real.sqrt (n.factorial : ℝ))
      = Real.sqrt ((n : ℝ) + 1) * (1 / Real.sqrt (((n + 1).factorial : ℕ) : ℝ)) := by
  have h1 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hf : (((n + 1).factorial : ℕ) : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hf, Real.sqrt_mul h2.le]
  have hs1 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 h2
  have hs2 : 0 < Real.sqrt (n.factorial : ℝ) := Real.sqrt_pos.2 h1
  field_simp

/-- Griffiths Eq. (2.67), first part: `â₊ψₙ = √(n+1) ψₙ₊₁` for the normalised states. -/
theorem stdState_aPlus {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    aPlus ħ m ω (stdState ħ m ω n)
      = fun x => ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * stdState ħ m ω (n + 1) x := by
  unfold stdState
  rw [aPlus_const_mul, aPlus_psiN]
  funext x
  rw [fact_coeff_up n]
  push_cast
  ring

/-- Griffiths Eq. (2.67), second part: `â₋ψₙ₊₁ = √(n+1) ψₙ` for the normalised states. -/
theorem stdState_aMinus {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    aMinus ħ m ω (stdState ħ m ω (n + 1))
      = fun x => ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * stdState ħ m ω n x := by
  unfold stdState
  rw [aMinus_const_mul, aMinus_psiN hħ hm hω n]
  funext x
  have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
    Real.mul_self_sqrt h2.le
  have key := fact_coeff_up n
  have k2 : (1 / Real.sqrt (((n + 1).factorial : ℕ) : ℝ)) * ((n : ℝ) + 1)
      = Real.sqrt ((n : ℝ) + 1) * (1 / Real.sqrt (n.factorial : ℝ)) := by
    linear_combination (-(Real.sqrt ((n : ℝ) + 1))) * key
      + (-(1 / Real.sqrt (((n + 1).factorial : ℕ) : ℝ))) * hsq
  have k2c : ((1 / Real.sqrt (((n + 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) * ((n : ℂ) + 1)
      = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * ((1 / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast k2
  have hc : (((n + 1 : ℕ) : ℂ)) = (n : ℂ) + 1 := by push_cast; ring
  rw [hc]
  linear_combination (psiN ħ m ω n x) * k2c

/-! ## Eigen-equation and the operator identities (Eqs. 2.62, 2.66, 2.70) -/

theorem stdState_contDiff (ħ m ω : ℝ) (n : ℕ) : ContDiff ℝ ∞ (stdState ħ m ω n) := by
  unfold stdState
  exact contDiff_const.mul (psiN_contDiff ħ m ω n)

/-- Griffiths Eq. (2.66) for the normalised states: `â₊â₋ ψₙ = n ψₙ`. -/
theorem stdState_aPlus_aMinus {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    aPlus ħ m ω (aMinus ħ m ω (stdState ħ m ω n)) = fun x => (n : ℂ) * stdState ħ m ω n x := by
  unfold stdState
  rw [aMinus_const_mul, aPlus_const_mul, aPlus_aMinus_psiN hħ hm hω n]
  funext x
  ring

/-- Griffiths Eq. (2.66) for the normalised states: `â₋â₊ ψₙ = (n+1) ψₙ`. -/
theorem stdState_aMinus_aPlus {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    aMinus ħ m ω (aPlus ħ m ω (stdState ħ m ω n)) = fun x => ((n : ℂ) + 1) * stdState ħ m ω n x := by
  unfold stdState
  rw [aPlus_const_mul, aMinus_const_mul, aMinus_aPlus_psiN hħ hm hω n]
  funext x
  ring

/-- Griffiths Eq. (2.62) for the normalised states: `ψₙ` solves the Schrödinger equation
with `Eₙ = (n + ½) ħω`. -/
theorem stdState_eigen {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.TISE ħ m (harmV m ω) (stdState ħ m ω n) (((n : ℝ) + 1 / 2) * ħ * ω) := by
  rw [eq_58_upper hħ hm hω (stdState_contDiff ħ m ω n)]
  intro x
  rw [stdState_aPlus_aMinus hħ hm hω n]
  simp only
  push_cast
  ring

/-- Griffiths Eq. (2.64), in the explicit form: `â₊ψₙ` is proportional to `ψₙ₊₁`
(with the coefficient `√(n+1)` of Eq. 2.67). -/
theorem stdState_aPlus_proportional {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    (n : ℕ) : ∃ c : ℂ, aPlus ħ m ω (stdState ħ m ω n) = fun x => c * stdState ħ m ω (n + 1) x :=
  ⟨((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ), stdState_aPlus hħ hm hω n⟩

/-- Griffiths Eq. (2.64), lowering case: `â₋ψₙ₊₁` is proportional to `ψₙ`. -/
theorem stdState_aMinus_proportional {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    (n : ℕ) : ∃ d : ℂ, aMinus ħ m ω (stdState ħ m ω (n + 1)) = fun x => d * stdState ħ m ω n x :=
  ⟨((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ), stdState_aMinus hħ hm hω n⟩

/-- Linearity of the raising operator on sums of smooth functions. -/
theorem aPlus_add {ħ m ω : ℝ} {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    aPlus ħ m ω (fun x => f x + g x) = fun x => aPlus ħ m ω f x + aPlus ħ m ω g x := by
  funext x
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  rw [aPlus_eq, aPlus_eq, aPlus_eq]
  have hd : deriv (fun y => f y + g y) x = deriv f x + deriv g x :=
    deriv_add (hfd x) (hgd x)
  rw [hd]
  ring

/-- Linearity of the lowering operator on sums of smooth functions. -/
theorem aMinus_add {ħ m ω : ℝ} {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    aMinus ħ m ω (fun x => f x + g x) = fun x => aMinus ħ m ω f x + aMinus ħ m ω g x := by
  funext x
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  rw [aMinus_eq, aMinus_eq, aMinus_eq]
  have hd : deriv (fun y => f y + g y) x = deriv f x + deriv g x :=
    deriv_add (hfd x) (hgd x)
  rw [hd]
  ring

/-- Griffiths Eq. (2.70), position: `x = √(ħ/2mω) (â₊ + â₋)`, pointwise on smooth `ψ`. -/
theorem position_ladder {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {ψ : ℝ → ℂ} (x : ℝ) :
    ((x : ℝ) : ℂ) * ψ x
      = ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) * (aPlus ħ m ω ψ x + aMinus ħ m ω ψ x) := by
  have hpos : 0 < 2 * ħ * m * ω := by positivity
  have hS : Real.sqrt (ħ / (2 * m * ω)) * Real.sqrt (2 * ħ * m * ω) = ħ := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show ħ / (2 * m * ω) * (2 * ħ * m * ω) = ħ ^ 2 by field_simp]
    exact Real.sqrt_sq hħ.le
  have hTT : Real.sqrt (2 * ħ * m * ω) * Real.sqrt (2 * ħ * m * ω) = 2 * ħ * m * ω :=
    Real.mul_self_sqrt hpos.le
  have hT : Real.sqrt (2 * ħ * m * ω) * (Real.sqrt (2 * ħ * m * ω))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne'
  have hr : Real.sqrt (ħ / (2 * m * ω)) * (Real.sqrt (2 * ħ * m * ω))⁻¹ * (2 * m * ω) = 1 := by
    linear_combination (-(2 * m * ω) * (Real.sqrt (2 * ħ * m * ω))⁻¹
        * Real.sqrt (ħ / (2 * m * ω)) + (Real.sqrt (2 * ħ * m * ω) * (Real.sqrt (2 * ħ * m * ω))⁻¹ + 1))
      * hT + (2 * m * ω * (Real.sqrt (2 * ħ * m * ω))⁻¹ * (Real.sqrt (2 * ħ * m * ω))⁻¹) * hS
      + (-((Real.sqrt (2 * ħ * m * ω))⁻¹ * (Real.sqrt (2 * ħ * m * ω))⁻¹)) * hTT
  have hk : (Real.sqrt (ħ / (2 * m * ω)) : ℂ) * ((Real.sqrt (2 * ħ * m * ω))⁻¹ : ℝ)
      * (2 * (m : ℂ) * ω) = 1 := by
    exact_mod_cast hr
  rw [aPlus_eq, aMinus_eq]
  unfold ladderC
  push_cast at hk ⊢
  linear_combination (-((x : ℂ) * ψ x)) * hk

/-- Griffiths Eq. (2.70), momentum: `p̂ = i √(ħmω/2) (â₊ − â₋)`, pointwise on smooth `ψ`. -/
theorem momentum_ladder {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    (ψ : ℝ → ℂ) (x : ℝ) :
    Quantum.pOp ħ ψ x
      = I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ) * (aPlus ħ m ω ψ x - aMinus ħ m ω ψ x) := by
  have hpos : 0 < 2 * ħ * m * ω := by positivity
  have h2 : Real.sqrt (2 * ħ * m * ω) = 2 * Real.sqrt (ħ * m * ω / 2) := by
    rw [show 2 * ħ * m * ω = 2 ^ 2 * (ħ * m * ω / 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hT : Real.sqrt (2 * ħ * m * ω) * (Real.sqrt (2 * ħ * m * ω))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne'
  have hr : Real.sqrt (ħ * m * ω / 2) * (Real.sqrt (2 * ħ * m * ω))⁻¹ * 2 = 1 := by
    linear_combination (-(Real.sqrt (2 * ħ * m * ω))⁻¹) * h2 + hT
  have hk : (Real.sqrt (ħ * m * ω / 2) : ℂ) * ((Real.sqrt (2 * ħ * m * ω))⁻¹ : ℝ) * 2 = 1 := by
    exact_mod_cast hr
  rw [aPlus_eq, aMinus_eq]
  unfold ladderC Quantum.pOp
  push_cast at hk ⊢
  linear_combination (I * (ħ : ℂ) * deriv ψ x) * hk

/-! ## Expectation values in the stationary states (Example 2.5, Problems 2.11–2.12) -/

theorem gaussPoly_add {c : ℝ} {f g : ℝ → ℂ} (hf : GaussPoly c f) (hg : GaussPoly c g) :
    GaussPoly c (fun x => f x + g x) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  refine ⟨P + Q, fun x => ?_⟩
  show f x + g x = _
  rw [hP x, hQ x]
  simp only [Polynomial.eval_add, add_mul, Complex.ofReal_add]

theorem gaussPoly_const_mul {c : ℝ} {f : ℝ → ℂ} (hf : GaussPoly c f) (a : ℝ) :
    GaussPoly c (fun x => ((a : ℝ) : ℂ) * f x) := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨Polynomial.C a * P, fun x => ?_⟩
  show ((a : ℝ) : ℂ) * f x = _
  rw [hP x]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_mul]
  ring

/-- Additivity of the inner product in the second slot for Gaussian-polynomial states. -/
theorem l2inner_add_right' {c : ℝ} (hc : 0 < c) {f g h : ℝ → ℂ} (hf : GaussPoly c f)
    (hg : GaussPoly c g) (hh : GaussPoly c h) :
    Quantum.l2inner f (fun x => g x + h x) = Quantum.l2inner f g + Quantum.l2inner f h := by
  unfold Quantum.l2inner
  have i1 := integrable_gauss_pair hc hf hg (1 : Polynomial ℝ)
  have i2 := integrable_gauss_pair hc hf hh (1 : Polynomial ℝ)
  simp only [Polynomial.eval_one, Complex.ofReal_one, one_mul] at i1 i2
  rw [← integral_add i1 i2]
  congr 1
  funext x
  ring

/-- Pointwise identity `x² ψ = (ħ/2mω)(â₊² + â₊â₋ + â₋â₊ + â₋²) ψ` (Example 2.5, from Eq. 2.70). -/
theorem x_sq_ladder {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (x : ℝ) :
    ((x : ℝ) : ℂ) ^ 2 * ψ x
      = ((ħ / (2 * m * ω) : ℝ) : ℂ) * (aPlus ħ m ω (aPlus ħ m ω ψ) x
          + aPlus ħ m ω (aMinus ħ m ω ψ) x + aMinus ħ m ω (aPlus ħ m ω ψ) x
          + aMinus ħ m ω (aMinus ħ m ω ψ) x) := by
  have hA := aPlus_contDiff ħ m ω hψ
  have hB := aMinus_contDiff ħ m ω hψ
  have e1 : ∀ y, aPlus ħ m ω (fun z => aPlus ħ m ω ψ z + aMinus ħ m ω ψ z) y
      = aPlus ħ m ω (aPlus ħ m ω ψ) y + aPlus ħ m ω (aMinus ħ m ω ψ) y := fun y => by
    rw [aPlus_add hA hB]
  have e2 : ∀ y, aMinus ħ m ω (fun z => aPlus ħ m ω ψ z + aMinus ħ m ω ψ z) y
      = aMinus ħ m ω (aPlus ħ m ω ψ) y + aMinus ħ m ω (aMinus ħ m ω ψ) y := fun y => by
    rw [aMinus_add hA hB]
  have h1 := position_ladder hħ hm hω (ψ := ψ) x
  have h2 := position_ladder hħ hm hω (ψ := fun z => aPlus ħ m ω ψ z + aMinus ħ m ω ψ z) x
  rw [e1 x, e2 x] at h2
  have hSS : ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) * ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ)
      = ((ħ / (2 * m * ω) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  linear_combination ((x : ℂ)) * h1 + ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) * h2
    + (aPlus ħ m ω (aPlus ħ m ω ψ) x + aPlus ħ m ω (aMinus ħ m ω ψ) x
          + aMinus ħ m ω (aPlus ħ m ω ψ) x + aMinus ħ m ω (aMinus ħ m ω ψ) x) * hSS

theorem stdState_gauss {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    GaussPoly (m * ω / (2 * ħ)) (stdState ħ m ω n) := by
  unfold stdState
  exact gaussPoly_const_mul (psiN_gaussPoly hħ hm hω n) _

theorem l2inner_stdState_self {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.l2inner (stdState ħ m ω n) (stdState ħ m ω n) = 1 := by
  rw [stdState_orth hħ hm hω n n, if_pos rfl]

theorem aMinus_zero_fun (ħ m ω : ℝ) : aMinus ħ m ω (fun _ => (0 : ℂ)) = fun _ => 0 := by
  funext x
  simp [aMinus, Quantum.pOp]

/-- `⟨ψₙ| â₊ ψₙ⟩ = 0`. -/
theorem ov_aPlus {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.l2inner (stdState ħ m ω n) (aPlus ħ m ω (stdState ħ m ω n)) = 0 := by
  rw [stdState_aPlus hħ hm hω n, l2inner_const_mul_right, stdState_orth hħ hm hω n (n + 1),
    if_neg (by omega), mul_zero]

theorem aMinus_stdState_zero {ħ m ω : ℝ} (hħ : 0 < ħ) :
    aMinus ħ m ω (stdState ħ m ω 0) = fun _ => 0 := by
  unfold stdState
  rw [aMinus_const_mul, psiN_zero, aMinus_psi0 hħ]
  funext x
  simp

/-- `⟨ψₙ| â₋ ψₙ⟩ = 0`. -/
theorem ov_aMinus {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.l2inner (stdState ħ m ω n) (aMinus ħ m ω (stdState ħ m ω n)) = 0 := by
  cases n with
  | zero =>
    rw [aMinus_stdState_zero hħ]
    simp [Quantum.l2inner]
  | succ k =>
    rw [stdState_aMinus hħ hm hω k, l2inner_const_mul_right, stdState_orth hħ hm hω (k + 1) k,
      if_neg (by omega), mul_zero]

/-- `⟨ψₙ| â₊â₊ ψₙ⟩ = 0`. -/
theorem ov_aPlus_aPlus {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.l2inner (stdState ħ m ω n) (aPlus ħ m ω (aPlus ħ m ω (stdState ħ m ω n))) = 0 := by
  have h : aPlus ħ m ω (aPlus ħ m ω (stdState ħ m ω n))
      = fun x => ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * ((Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ)
          * stdState ħ m ω (n + 1 + 1) x := by
    rw [stdState_aPlus hħ hm hω n, aPlus_const_mul, stdState_aPlus hħ hm hω (n + 1)]
    funext x
    dsimp only
    ring
  rw [h, l2inner_const_mul_right, stdState_orth hħ hm hω n (n + 1 + 1), if_neg (by omega),
    mul_zero]

/-- `⟨ψₙ| â₋â₋ ψₙ⟩ = 0`. -/
theorem ov_aMinus_aMinus {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.l2inner (stdState ħ m ω n) (aMinus ħ m ω (aMinus ħ m ω (stdState ħ m ω n))) = 0 := by
  cases n with
  | zero =>
    rw [aMinus_stdState_zero hħ, aMinus_zero_fun]
    simp [Quantum.l2inner]
  | succ k =>
    cases k with
    | zero =>
      rw [stdState_aMinus hħ hm hω 0, aMinus_const_mul, aMinus_stdState_zero hħ]
      simp [Quantum.l2inner]
    | succ j =>
      rw [stdState_aMinus hħ hm hω (j + 1), aMinus_const_mul, stdState_aMinus hħ hm hω j,
        l2inner_const_mul_right, l2inner_const_mul_right, stdState_orth hħ hm hω (j + 1 + 1) j,
        if_neg (by omega), mul_zero, mul_zero]

/-- Four-term additivity of the inner product for Gaussian-polynomial states. -/
theorem l2inner_sum4 {c : ℝ} (hc : 0 < c) {f g1 g2 g3 g4 : ℝ → ℂ} (hf : GaussPoly c f)
    (h1 : GaussPoly c g1) (h2 : GaussPoly c g2) (h3 : GaussPoly c g3) (h4 : GaussPoly c g4) :
    Quantum.l2inner f (fun x => g1 x + g2 x + g3 x + g4 x)
      = Quantum.l2inner f g1 + Quantum.l2inner f g2 + Quantum.l2inner f g3
        + Quantum.l2inner f g4 := by
  have hs2 : GaussPoly c (fun x => g1 x + g2 x) := gaussPoly_add h1 h2
  have hs3 : GaussPoly c (fun x => g1 x + g2 x + g3 x) := gaussPoly_add hs2 h3
  rw [l2inner_add_right' hc hf hs3 h4, l2inner_add_right' hc hf hs2 h3,
    l2inner_add_right' hc hf h1 h2]

/-- Griffiths Eq. (2.70) applied to `ψₙ`: `⟨ψₙ|x̂ψₙ⟩ = 0`, i.e. `⟨x⟩ = 0` in the stationary
states (Problems 2.11(a), 2.12). -/
theorem stdState_expect_x {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.l2inner (stdState ħ m ω n) (fun x => ((x : ℝ) : ℂ) * stdState ħ m ω n x) = 0 := by
  have hc : 0 < m * ω / (2 * ħ) := by positivity
  have hg := stdState_gauss hħ hm hω n
  have hpt : (fun x => ((x : ℝ) : ℂ) * stdState ħ m ω n x)
      = fun x => ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) * (aPlus ħ m ω (stdState ħ m ω n) x
          + aMinus ħ m ω (stdState ħ m ω n) x) := by
    funext x
    exact position_ladder hħ hm hω x
  rw [hpt, l2inner_const_mul_right, l2inner_add_right' hc hg (gaussPoly_aPlus hħ hm hω hg)
    (gaussPoly_aMinus hħ hm hω hg)]
  have h1 := ov_aPlus hħ hm hω n
  have h2 := ov_aMinus hħ hm hω n
  rw [h1, h2]
  ring

/-- Griffiths Example 2.5 (general `n`): `⟨x²⟩ = (ħ/2mω)(2n+1)` in the stationary states. -/
theorem stdState_expect_x2 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.l2inner (stdState ħ m ω n) (fun x => ((x : ℝ) : ℂ) ^ 2 * stdState ħ m ω n x)
      = ((ħ / (2 * m * ω) : ℝ) : ℂ) * (2 * (n : ℂ) + 1) := by
  have hc : 0 < m * ω / (2 * ħ) := by positivity
  have hg := stdState_gauss hħ hm hω n
  have hpt : (fun x => ((x : ℝ) : ℂ) ^ 2 * stdState ħ m ω n x)
      = fun x => ((ħ / (2 * m * ω) : ℝ) : ℂ) * (aPlus ħ m ω (aPlus ħ m ω (stdState ħ m ω n)) x
          + aPlus ħ m ω (aMinus ħ m ω (stdState ħ m ω n)) x
          + aMinus ħ m ω (aPlus ħ m ω (stdState ħ m ω n)) x
          + aMinus ħ m ω (aMinus ħ m ω (stdState ħ m ω n)) x) := by
    funext x
    exact x_sq_ladder hħ hm hω (stdState_contDiff ħ m ω n) x
  have g1 := gaussPoly_aPlus hħ hm hω (gaussPoly_aPlus hħ hm hω hg)
  have g2 := gaussPoly_aPlus hħ hm hω (gaussPoly_aMinus hħ hm hω hg)
  have g3 := gaussPoly_aMinus hħ hm hω (gaussPoly_aPlus hħ hm hω hg)
  have g4 := gaussPoly_aMinus hħ hm hω (gaussPoly_aMinus hħ hm hω hg)
  have e2 : Quantum.l2inner (stdState ħ m ω n) (aPlus ħ m ω (aMinus ħ m ω (stdState ħ m ω n)))
      = n := by
    rw [stdState_aPlus_aMinus hħ hm hω n, l2inner_const_mul_right, l2inner_stdState_self hħ hm hω n,
      mul_one]
  have e3 : Quantum.l2inner (stdState ħ m ω n) (aMinus ħ m ω (aPlus ħ m ω (stdState ħ m ω n)))
      = (n : ℂ) + 1 := by
    rw [stdState_aMinus_aPlus hħ hm hω n, l2inner_const_mul_right, l2inner_stdState_self hħ hm hω n,
      mul_one]
  rw [hpt, l2inner_const_mul_right, l2inner_sum4 hc hg g1 g2 g3 g4, ov_aPlus_aPlus hħ hm hω n,
    e2, e3, ov_aMinus_aMinus hħ hm hω n]
  ring

/-- Griffiths Eq. (2.70) applied to `ψₙ`: `⟨ψₙ|p̂ψₙ⟩ = 0`, i.e. `⟨p⟩ = 0`. -/
theorem stdState_expect_p {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.l2inner (stdState ħ m ω n) (fun x => Quantum.pOp ħ (stdState ħ m ω n) x) = 0 := by
  have hc : 0 < m * ω / (2 * ħ) := by positivity
  have hg := stdState_gauss hħ hm hω n
  have hpt : (fun x => Quantum.pOp ħ (stdState ħ m ω n) x)
      = fun x => (I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ)) * (aPlus ħ m ω (stdState ħ m ω n) x
          + ((-1 : ℝ) : ℂ) * aMinus ħ m ω (stdState ħ m ω n) x) := by
    funext x
    rw [momentum_ladder hħ hm hω]
    push_cast
    ring
  rw [hpt, l2inner_const_mul_right, l2inner_add_right' hc hg (gaussPoly_aPlus hħ hm hω hg)
    (gaussPoly_const_mul (gaussPoly_aMinus hħ hm hω hg) (-1)), l2inner_const_mul_right,
    ov_aPlus hħ hm hω n, ov_aMinus hħ hm hω n]
  ring

theorem pOp_const_mul (ħ : ℝ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    Quantum.pOp ħ (fun y => c * f y) x = c * Quantum.pOp ħ f x := by
  have h := congrFun (deriv_const_mul_field' (u := c) (v := f)) x
  simp only [Quantum.pOp]
  rw [h]
  ring

/-- Pointwise `p̂²ψ = −(ħmω/2)(â₊² − â₊â₋ − â₋â₊ + â₋²)ψ` (from Eq. 2.70 applied twice). -/
theorem p_sq_ladder {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (x : ℝ) :
    Quantum.pOp ħ (Quantum.pOp ħ ψ) x
      = -((ħ * m * ω / 2 : ℝ) : ℂ) * (aPlus ħ m ω (aPlus ħ m ω ψ) x
          + ((-1 : ℝ) : ℂ) * aPlus ħ m ω (aMinus ħ m ω ψ) x
          + ((-1 : ℝ) : ℂ) * aMinus ħ m ω (aPlus ħ m ω ψ) x
          + aMinus ħ m ω (aMinus ħ m ω ψ) x) := by
  have hA := aPlus_contDiff ħ m ω hψ
  have hB := aMinus_contDiff ħ m ω hψ
  have hC : ContDiff ℝ ∞ (fun y => ((-1 : ℝ) : ℂ) * aMinus ħ m ω ψ y) :=
    contDiff_const.mul hB
  have hφ : ContDiff ℝ ∞ (fun y => aPlus ħ m ω ψ y + ((-1 : ℝ) : ℂ) * aMinus ħ m ω ψ y) :=
    hA.add hC
  have e1 : aPlus ħ m ω (fun y => aPlus ħ m ω ψ y + ((-1 : ℝ) : ℂ) * aMinus ħ m ω ψ y)
      = fun x => aPlus ħ m ω (aPlus ħ m ω ψ) x + ((-1 : ℝ) : ℂ) * aPlus ħ m ω (aMinus ħ m ω ψ) x := by
    rw [aPlus_add hA hC, aPlus_const_mul]
  have e2 : aMinus ħ m ω (fun y => aPlus ħ m ω ψ y + ((-1 : ℝ) : ℂ) * aMinus ħ m ω ψ y)
      = fun x => aMinus ħ m ω (aPlus ħ m ω ψ) x + ((-1 : ℝ) : ℂ) * aMinus ħ m ω (aMinus ħ m ω ψ) x := by
    rw [aMinus_add hA hC, aMinus_const_mul]
  have hpsi : Quantum.pOp ħ ψ = fun y => (I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ))
      * (aPlus ħ m ω ψ y + ((-1 : ℝ) : ℂ) * aMinus ħ m ω ψ y) := by
    funext y
    rw [momentum_ladder hħ hm hω]
    push_cast
    ring
  have hpp : Quantum.pOp ħ (Quantum.pOp ħ ψ) x
      = (I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ)) * Quantum.pOp ħ
          (fun y => aPlus ħ m ω ψ y + ((-1 : ℝ) : ℂ) * aMinus ħ m ω ψ y) x := by
    rw [hpsi, pOp_const_mul]
  rw [hpp, momentum_ladder hħ hm hω, e1, e2]
  have hR2 : ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ) * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ)
      = ((ħ * m * ω / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast at hR2 ⊢
  linear_combination ((Real.sqrt (ħ * m * ω / 2) : ℂ) ^ 2 * (aPlus ħ m ω (aPlus ħ m ω ψ) x
      - aPlus ħ m ω (aMinus ħ m ω ψ) x - aMinus ħ m ω (aPlus ħ m ω ψ) x
      + aMinus ħ m ω (aMinus ħ m ω ψ) x)) * Complex.I_sq
    - (aPlus ħ m ω (aPlus ħ m ω ψ) x - aPlus ħ m ω (aMinus ħ m ω ψ) x
      - aMinus ħ m ω (aPlus ħ m ω ψ) x + aMinus ħ m ω (aMinus ħ m ω ψ) x) * hR2

/-- `⟨ψₙ| â₊â₋ ψₙ⟩ = n`. -/
theorem ov_aPlus_aMinus {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.l2inner (stdState ħ m ω n) (aPlus ħ m ω (aMinus ħ m ω (stdState ħ m ω n)))
      = (n : ℂ) := by
  rw [stdState_aPlus_aMinus hħ hm hω n, l2inner_const_mul_right, l2inner_stdState_self hħ hm hω n,
    mul_one]

/-- `⟨ψₙ| â₋â₊ ψₙ⟩ = n + 1`. -/
theorem ov_aMinus_aPlus {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.l2inner (stdState ħ m ω n) (aMinus ħ m ω (aPlus ħ m ω (stdState ħ m ω n)))
      = (n : ℂ) + 1 := by
  rw [stdState_aMinus_aPlus hħ hm hω n, l2inner_const_mul_right, l2inner_stdState_self hħ hm hω n,
    mul_one]

/-- Griffiths Problem 2.12 (`⟨p²⟩`) and Example 2.5 ingredient: `⟨p²⟩ = (ħmω/2)(2n+1)`. -/
theorem stdState_expect_p2 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.l2inner (stdState ħ m ω n)
      (fun x => Quantum.pOp ħ (Quantum.pOp ħ (stdState ħ m ω n)) x)
      = ((ħ * m * ω / 2 : ℝ) : ℂ) * (2 * (n : ℂ) + 1) := by
  have hc : 0 < m * ω / (2 * ħ) := by positivity
  have hg := stdState_gauss hħ hm hω n
  have hpt : (fun x => Quantum.pOp ħ (Quantum.pOp ħ (stdState ħ m ω n)) x)
      = fun x => (-((ħ * m * ω / 2 : ℝ) : ℂ)) * (aPlus ħ m ω (aPlus ħ m ω (stdState ħ m ω n)) x
          + ((-1 : ℝ) : ℂ) * aPlus ħ m ω (aMinus ħ m ω (stdState ħ m ω n)) x
          + ((-1 : ℝ) : ℂ) * aMinus ħ m ω (aPlus ħ m ω (stdState ħ m ω n)) x
          + aMinus ħ m ω (aMinus ħ m ω (stdState ħ m ω n)) x) := by
    funext x
    exact p_sq_ladder hħ hm hω (stdState_contDiff ħ m ω n) x
  have g1 := gaussPoly_aPlus hħ hm hω (gaussPoly_aPlus hħ hm hω hg)
  have g2 := gaussPoly_const_mul (gaussPoly_aPlus hħ hm hω (gaussPoly_aMinus hħ hm hω hg)) (-1)
  have g3 := gaussPoly_const_mul (gaussPoly_aMinus hħ hm hω (gaussPoly_aPlus hħ hm hω hg)) (-1)
  have g4 := gaussPoly_aMinus hħ hm hω (gaussPoly_aMinus hħ hm hω hg)
  rw [hpt, l2inner_const_mul_right, l2inner_sum4 (by positivity) hg g1 g2 g3 g4,
    ov_aPlus_aPlus hħ hm hω n, l2inner_const_mul_right, l2inner_const_mul_right,
    ov_aPlus_aMinus hħ hm hω n, ov_aMinus_aPlus hħ hm hω n, ov_aMinus_aMinus hħ hm hω n]
  push_cast
  ring

/-- Griffiths Example 2.5: `⟨V⟩ = (ħω/4)(2n+1) = ½ħω(n + ½)` in the `n`-th stationary state,
with `V = ½mω²x²`. -/
theorem example_2_5 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.l2inner (stdState ħ m ω n) (fun x => ((harmV m ω x : ℝ) : ℂ) * stdState ħ m ω n x)
      = ((ħ * ω / 4 : ℝ) : ℂ) * (2 * (n : ℂ) + 1) := by
  have hpt : (fun x => ((harmV m ω x : ℝ) : ℂ) * stdState ħ m ω n x)
      = fun x => ((1 / 2 * m * ω ^ 2 : ℝ) : ℂ) * (((x : ℝ) : ℂ) ^ 2 * stdState ħ m ω n x) := by
    funext x
    unfold harmV
    push_cast
    ring
  have hk : (1 / 2 * m * ω ^ 2) * (ħ / (2 * m * ω)) = ħ * ω / 4 := by
    field_simp
    ring
  rw [hpt, l2inner_const_mul_right, stdState_expect_x2 hħ hm hω n, ← mul_assoc,
    ← Complex.ofReal_mul, hk]

/-- Griffiths Problem 2.11(c): the kinetic energy `⟨T⟩ = ⟨p²⟩/2m = (ħω/4)(2n+1)`. -/
theorem stdState_expect_T {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.l2inner (stdState ħ m ω n)
      (fun x => ((1 / (2 * m) : ℝ) : ℂ) * Quantum.pOp ħ (Quantum.pOp ħ (stdState ħ m ω n)) x)
      = ((ħ * ω / 4 : ℝ) : ℂ) * (2 * (n : ℂ) + 1) := by
  rw [l2inner_const_mul_right, stdState_expect_p2 hħ hm hω n, ← mul_assoc,
    ← Complex.ofReal_mul]
  have hk : (1 / (2 * m)) * (ħ * m * ω / 2) = ħ * ω / 4 := by
    field_simp
    ring
  rw [hk]

/-! ## Problems 2.10–2.13 (Griffiths, pp. 47–48) -/

/-- The explicit polynomial of `â₊(P e^{−cx²})` with `c = mω/2ħ`:
`L (−ħ P' + 2mω x P)`, `L = 1/√(2ħmω)`. -/
def aPlusPoly (ħ m ω : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C ((Real.sqrt (2 * ħ * m * ω))⁻¹) *
    (Polynomial.C (-ħ) * Polynomial.derivative P + Polynomial.C (2 * m * ω) * Polynomial.X * P)

/-- Explicit form of `â₊` on Gaussian-polynomial functions: if `f = P e^{−cx²}` then
`â₊ f = (aPlusPoly P) e^{−cx²}`. -/
theorem aPlus_gauss_eval {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) {f : ℝ → ℂ}
    (P : Polynomial ℝ) (hP : ∀ x, f x = ((P.eval x * Real.exp (-(m * ω / (2 * ħ)) * x ^ 2) : ℝ) : ℂ))
    (x : ℝ) :
    aPlus ħ m ω f x = ((((aPlusPoly ħ m ω P).eval x) * Real.exp (-(m * ω / (2 * ħ)) * x ^ 2) : ℝ) : ℂ) := by
  set c := m * ω / (2 * ħ) with hc
  have hfun : f = fun y : ℝ => ((P.eval y * Real.exp (-c * y ^ 2) : ℝ) : ℂ) := funext hP
  have hd : deriv f x = ((((Polynomial.derivative P).eval x * Real.exp (-c * x ^ 2)
        + P.eval x * (Real.exp (-c * x ^ 2) * (-c * (2 * x)))) : ℝ) : ℂ) := by
    rw [hfun]
    exact (gaussPoly_hasDerivAt c P x).ofReal_comp.deriv
  rw [aPlus_eq, hd, hP x]
  have key : (Real.sqrt (2 * ħ * m * ω))⁻¹ * (-ħ * ((Polynomial.derivative P).eval x * Real.exp (-c * x ^ 2)
        + P.eval x * (Real.exp (-c * x ^ 2) * (-c * (2 * x))))
        + m * ω * x * (P.eval x * Real.exp (-c * x ^ 2)))
      = (aPlusPoly ħ m ω P).eval x * Real.exp (-c * x ^ 2) := by
    unfold aPlusPoly
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    rw [hc]
    field_simp
    ring
  have hL : ladderC ħ m ω * (-(ħ : ℂ) * ((((Polynomial.derivative P).eval x * Real.exp (-c * x ^ 2)
        + P.eval x * (Real.exp (-c * x ^ 2) * (-c * (2 * x)))) : ℝ) : ℂ)
        + ((m * ω * x : ℝ) : ℂ) * ((P.eval x * Real.exp (-c * x ^ 2) : ℝ) : ℂ))
      = (((Real.sqrt (2 * ħ * m * ω))⁻¹ * (-ħ * ((Polynomial.derivative P).eval x * Real.exp (-c * x ^ 2)
        + P.eval x * (Real.exp (-c * x ^ 2) * (-c * (2 * x))))
        + m * ω * x * (P.eval x * Real.exp (-c * x ^ 2))) : ℝ) : ℂ) := by
    rw [ladderC_eq_ofReal]
    push_cast
    ring
  rw [hL, key]

theorem psi0R_eq_gauss {ħ m ω : ℝ} (x : ℝ) :
    psi0R ħ m ω x = Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ)))
      * Real.exp (-(m * ω / (2 * ħ)) * x ^ 2) := by
  unfold psi0R
  rw [neg_div]

theorem psi1_gauss_form {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (x : ℝ) :
    psi1 ħ m ω x = ((((Polynomial.C (Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ)))
        * Real.sqrt (2 * m * ω / ħ)) * Polynomial.X).eval x
        * Real.exp (-(m * ω / (2 * ħ)) * x ^ 2)) : ℝ) : ℂ) := by
  unfold psi1
  rw [psi0R_eq_gauss]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring_nf

/-- `√(2mω/ħ) · (1/√(2ħmω)) = 1/ħ`. -/
theorem sqrt_ladder_identity {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Real.sqrt (2 * m * ω / ħ) * (Real.sqrt (2 * ħ * m * ω))⁻¹ = 1 / ħ := by
  have hpos : 0 < 2 * ħ * m * ω := by positivity
  have hTT : Real.sqrt (2 * ħ * m * ω) * Real.sqrt (2 * ħ * m * ω) = 2 * ħ * m * ω :=
    Real.mul_self_sqrt hpos.le
  have hT0 : Real.sqrt (2 * ħ * m * ω) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [sqrt_identity_real hħ hm hω]
  have h3 : (Real.sqrt (2 * ħ * m * ω))⁻¹ * (2 * m * ω) * (Real.sqrt (2 * ħ * m * ω))⁻¹
      = 2 * m * ω / (Real.sqrt (2 * ħ * m * ω) * Real.sqrt (2 * ħ * m * ω)) := by
    field_simp
  rw [h3, hTT]
  field_simp

/-- Griffiths Problem 2.10(a): `ψ₂(x) = (1/√2)(2mω x²/ħ − 1) ψ₀(x)` (from `ψ₂ = (1/√2)(â₊)²ψ₀`). -/
theorem stdState_two {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (x : ℝ) :
    stdState ħ m ω 2 x
      = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((2 * m * ω / ħ * x ^ 2 - 1 : ℝ) : ℂ)
        * ((psi0R ħ m ω x : ℝ) : ℂ) := by
  have h1 : psiN ħ m ω 1 = psi1 ħ m ω := by
    rw [psiN_succ ħ m ω 0, psiN_zero, aPlus_psi0_eq_psi1 hħ hm hω]
  have h2 : psiN ħ m ω 2 = aPlus ħ m ω (psi1 ħ m ω) := by
    show psiN ħ m ω (1 + 1) = _
    rw [psiN_succ, h1]
  have hfact : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  have hsc : stdState ħ m ω 2 x = ((1 / Real.sqrt 2 : ℝ) : ℂ) * psiN ħ m ω 2 x := by
    unfold stdState
    rw [hfact]
  have hLs := sqrt_ladder_identity hħ hm hω
  have hval : (Polynomial.eval x (aPlusPoly ħ m ω (Polynomial.C (Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ)))
        * Real.sqrt (2 * m * ω / ħ)) * Polynomial.X)) * Real.exp (-(m * ω / (2 * ħ)) * x ^ 2))
      = (2 * m * ω / ħ * x ^ 2 - 1) * (Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ)))
        * Real.exp (-(m * ω / (2 * ħ)) * x ^ 2)) := by
    unfold aPlusPoly
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, zero_mul,
      zero_add, mul_one]
    have hħinv : ħ * ħ⁻¹ = 1 := mul_inv_cancel₀ hħ.ne'
    linear_combination (Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ)))
        * Real.exp (-(m * ω / (2 * ħ)) * x ^ 2) * (2 * m * ω * x ^ 2 - ħ)) * hLs
      + (-(Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ)))
        * Real.exp (-(m * ω / (2 * ħ)) * x ^ 2))) * hħinv
  rw [hsc, h2, aPlus_gauss_eval hħ hm hω _ (fun y => psi1_gauss_form hħ hm hω y) x, hval,
    psi0R_eq_gauss]
  push_cast
  ring

theorem stdState_zero_eq (ħ m ω : ℝ) : stdState ħ m ω 0 = psi0 ħ m ω := by
  funext x
  simp [stdState, psiN_zero]

theorem psi1_eq_psiN (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    psiN ħ m ω 1 = psi1 ħ m ω := by
  rw [psiN_succ ħ m ω 0, psiN_zero, aPlus_psi0_eq_psi1 hħ hm hω]

theorem stdState_one_eq {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    stdState ħ m ω 1 = psi1 ħ m ω := by
  funext x
  unfold stdState
  rw [← psi1_eq_psiN ħ m ω hħ hm hω]
  simp

/-- Additivity of the inner product in the first slot (Gaussian-polynomial states). -/
theorem l2inner_add_left' {c : ℝ} (hc : 0 < c) {f g h : ℝ → ℂ} (hf : GaussPoly c f)
    (hg : GaussPoly c g) (hh : GaussPoly c h) :
    Quantum.l2inner (fun x => f x + g x) h = Quantum.l2inner f h + Quantum.l2inner g h := by
  unfold Quantum.l2inner
  have i1 := integrable_gauss_pair hc hf hh (1 : Polynomial ℝ)
  have i2 := integrable_gauss_pair hc hg hh (1 : Polynomial ℝ)
  simp only [Polynomial.eval_one, Complex.ofReal_one, one_mul] at i1 i2
  rw [← integral_add i1 i2]
  congr 1
  funext x
  simp only [map_add, add_mul]

/-- Bilinear expansion of `⟨a f + b g | c h + d k⟩` for real constants. -/
theorem l2inner_lin2 {c : ℝ} (hc : 0 < c) {f g h k : ℝ → ℂ} (hf : GaussPoly c f)
    (hg : GaussPoly c g) (hh : GaussPoly c h) (hk : GaussPoly c k) (a b e d : ℝ) :
    Quantum.l2inner (fun x => ((a : ℝ) : ℂ) * f x + ((b : ℝ) : ℂ) * g x)
        (fun x => ((e : ℝ) : ℂ) * h x + ((d : ℝ) : ℂ) * k x)
      = ((a * e : ℝ) : ℂ) * Quantum.l2inner f h + ((a * d : ℝ) : ℂ) * Quantum.l2inner f k
        + ((b * e : ℝ) : ℂ) * Quantum.l2inner g h + ((b * d : ℝ) : ℂ) * Quantum.l2inner g k := by
  have hfa := gaussPoly_const_mul hf a
  have hgb := gaussPoly_const_mul hg b
  have hhe := gaussPoly_const_mul hh e
  have hkd := gaussPoly_const_mul hk d
  rw [l2inner_add_left' hc hfa hgb (gaussPoly_add hhe hkd),
    l2inner_add_right' hc hfa hhe hkd, l2inner_add_right' hc hgb hhe hkd]
  simp only [l2inner_const_mul_left, l2inner_const_mul_right, Complex.conj_ofReal]
  push_cast
  ring

/-- The two-state superposition `Ψ(x,0) = A[3ψ₀(x) + 4ψ₁(x)]` with `A = 1/5` (Problem 2.13). -/
def superpos0 (ħ m ω : ℝ) (x : ℝ) : ℂ :=
  ((1 / 5 : ℝ) : ℂ) * (((3 : ℝ) : ℂ) * psi0 ħ m ω x + ((4 : ℝ) : ℂ) * psi1 ħ m ω x)

/-- Orthonormality table of `ψ₀, ψ₁` in the explicit form. -/
theorem psi01_orth {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.l2inner (psi0 ħ m ω) (psi0 ħ m ω) = 1 ∧
    Quantum.l2inner (psi1 ħ m ω) (psi1 ħ m ω) = 1 ∧
    Quantum.l2inner (psi0 ħ m ω) (psi1 ħ m ω) = 0 ∧
    Quantum.l2inner (psi1 ħ m ω) (psi0 ħ m ω) = 0 := by
  rw [← stdState_zero_eq ħ m ω, ← stdState_one_eq hħ hm hω]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact l2inner_stdState_self hħ hm hω 0
  · exact l2inner_stdState_self hħ hm hω 1
  · rw [stdState_orth hħ hm hω 0 1, if_neg (by norm_num)]
  · rw [stdState_orth hħ hm hω 1 0, if_neg (by norm_num)]

/-- Griffiths Problem 2.13(a): `∫|Ψ(x,0)|² dx = 1` for `A = 1/5`. -/
theorem problem2_13_norm {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.l2inner (superpos0 ħ m ω) (superpos0 ħ m ω) = 1 := by
  have hc : 0 < m * ω / (2 * ħ) := by positivity
  have h0 := stdState_gauss hħ hm hω 0
  have g0 : GaussPoly (m * ω / (2 * ħ)) (psi0 ħ m ω) := psi0_gaussPoly ħ m ω
  have g1 : GaussPoly (m * ω / (2 * ħ)) (psi1 ħ m ω) := by
    rw [← stdState_one_eq hħ hm hω]
    exact stdState_gauss hħ hm hω 1
  obtain ⟨o00, o11, o01, o10⟩ := psi01_orth hħ hm hω
  unfold superpos0
  rw [l2inner_const_mul_left, l2inner_const_mul_right, l2inner_lin2 hc g0 g1 g0 g1,
    o00, o11, o01, o10]
  simp only [Complex.conj_ofReal]
  push_cast
  ring

/-- Griffiths Problem 2.13(d): the expansion coefficients of `Ψ(x,0)` in the stationary
states are `3/5` (energy `ħω/2`) and `4/5` (energy `3ħω/2`), so the probabilities are
`9/25` and `16/25`. -/
theorem problem2_13_coeffs {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.l2inner (psi0 ħ m ω) (superpos0 ħ m ω) = ((3 / 5 : ℝ) : ℂ)
    ∧ Quantum.l2inner (psi1 ħ m ω) (superpos0 ħ m ω) = ((4 / 5 : ℝ) : ℂ) := by
  have hc : 0 < m * ω / (2 * ħ) := by positivity
  have g0 : GaussPoly (m * ω / (2 * ħ)) (psi0 ħ m ω) := psi0_gaussPoly ħ m ω
  have g1 : GaussPoly (m * ω / (2 * ħ)) (psi1 ħ m ω) := by
    rw [← stdState_one_eq hħ hm hω]
    exact stdState_gauss hħ hm hω 1
  obtain ⟨o00, o11, o01, o10⟩ := psi01_orth hħ hm hω
  unfold superpos0
  rw [l2inner_const_mul_right, l2inner_add_right' hc g0 (gaussPoly_const_mul g0 3)
    (gaussPoly_const_mul g1 4), l2inner_const_mul_right, l2inner_const_mul_right, o00, o01]
  rw [l2inner_const_mul_right, l2inner_add_right' hc g1 (gaussPoly_const_mul g0 3)
    (gaussPoly_const_mul g1 4), l2inner_const_mul_right, l2inner_const_mul_right, o10, o11]
  constructor
  · push_cast
    ring
  · push_cast
    ring

/-! ## Problems 2.10–2.13 (book pp. 47–48) -/

/-- Griffiths Problem 2.10(c) (orthogonality; part (a) is `stdState_two`). The book suggests
explicit integration; the claims `∫ψₘ*ψₙ dx = 0` (`m ≠ n`) are obtained from the general
ladder result `stdState_orth`. -/
theorem problem2_10c {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.l2inner (stdState ħ m ω 0) (stdState ħ m ω 2) = 0 ∧
    Quantum.l2inner (stdState ħ m ω 1) (stdState ħ m ω 2) = 0 ∧
    Quantum.l2inner (stdState ħ m ω 0) (stdState ħ m ω 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [stdState_orth hħ hm hω] <;> norm_num

/-- The Gaussian prefactor `ψ₀(x)/e^{−mωx²/2ħ}` is positive (used in Problem 2.10(b)). -/
theorem psi0R_pos {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (x : ℝ) :
    0 < psi0R ħ m ω x := by
  unfold psi0R
  apply mul_pos
  · apply Real.sqrt_pos.mpr
    positivity
  · exact Real.exp_pos _

/-- Griffiths Problem 2.10(b) (the sketches, formalised by their qualitative content; PARTIAL,
the drawings themselves are not formalised): (i) `ψ₀ > 0` everywhere; (ii) `ψ₁` is odd;
(iii) `ψ₂` vanishes exactly at the two nodes `x² = ħ/2mω`. -/
theorem problem2_10b {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    (∀ x : ℝ, 0 < psi0R ħ m ω x) ∧
    (∀ x : ℝ, psi1 ħ m ω (-x) = -psi1 ħ m ω x) ∧
    (∀ x : ℝ, stdState ħ m ω 2 x = 0 ↔ x ^ 2 = ħ / (2 * m * ω)) := by
  refine ⟨fun x => psi0R_pos hħ hm hω x, ?_, ?_⟩
  · intro x
    simp [psi1, psi0R, neg_sq, mul_neg]
  · intro x
    rw [stdState_two hħ hm hω x]
    have hp : ((psi0R ħ m ω x : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (psi0R_pos hħ hm hω x).ne'
    have hc : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      have : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    have hħ' : ħ ≠ 0 := hħ.ne'
    have hm' : m ≠ 0 := hm.ne'
    have hω' : ω ≠ 0 := hω.ne'
    have key : ħ / (2 * m * ω) * (2 * m * ω / ħ) = 1 := by field_simp
    constructor
    · intro h
      have h2 : ((2 * m * ω / ħ * x ^ 2 - 1 : ℝ) : ℂ) = 0 := by
        rcases mul_eq_zero.mp h with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · exact absurd h'' hc
          · exact h''
        · exact absurd h' hp
      have h3 : 2 * m * ω / ħ * x ^ 2 - 1 = 0 := by exact_mod_cast h2
      have hx : 2 * m * ω / ħ * x ^ 2 = 1 := by linarith
      calc x ^ 2 = ħ / (2 * m * ω) * (2 * m * ω / ħ * x ^ 2) := by rw [← mul_assoc, key, one_mul]
        _ = ħ / (2 * m * ω) := by rw [hx, mul_one]
    · intro h
      have h3 : 2 * m * ω / ħ * x ^ 2 - 1 = 0 := by
        rw [h]
        linarith
      have h4 : ((2 * m * ω / ħ * x ^ 2 - 1 : ℝ) : ℂ) = 0 := by exact_mod_cast h3
      rw [h4]
      simp

/-- Griffiths Problem 2.11(a) (and the `ψ₀, ψ₁` values for Problem 2.12): the expectation values
in `ψ₀` and `ψ₁`: `⟨x⟩ = ⟨p⟩ = 0`, `⟨x²⟩ = ħ/2mω`, `⟨p²⟩ = ħmω/2` for `ψ₀` and
`⟨x²⟩ = 3ħ/2mω`, `⟨p²⟩ = 3ħmω/2` for `ψ₁`. -/
theorem problem2_11a {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.l2inner (psi0 ħ m ω) (fun x => ((x : ℝ) : ℂ) * psi0 ħ m ω x) = 0 ∧
    Quantum.l2inner (psi0 ħ m ω) (fun x => ((x : ℝ) : ℂ) ^ 2 * psi0 ħ m ω x)
      = ((ħ / (2 * m * ω) : ℝ) : ℂ) ∧
    Quantum.l2inner (psi0 ħ m ω) (fun x => Quantum.pOp ħ (psi0 ħ m ω) x) = 0 ∧
    Quantum.l2inner (psi0 ħ m ω) (fun x => Quantum.pOp ħ (Quantum.pOp ħ (psi0 ħ m ω)) x)
      = ((ħ * m * ω / 2 : ℝ) : ℂ) ∧
    Quantum.l2inner (psi1 ħ m ω) (fun x => ((x : ℝ) : ℂ) * psi1 ħ m ω x) = 0 ∧
    Quantum.l2inner (psi1 ħ m ω) (fun x => ((x : ℝ) : ℂ) ^ 2 * psi1 ħ m ω x)
      = ((3 * ħ / (2 * m * ω) : ℝ) : ℂ) ∧
    Quantum.l2inner (psi1 ħ m ω) (fun x => Quantum.pOp ħ (psi1 ħ m ω) x) = 0 ∧
    Quantum.l2inner (psi1 ħ m ω) (fun x => Quantum.pOp ħ (Quantum.pOp ħ (psi1 ħ m ω)) x)
      = ((3 * (ħ * m * ω / 2) : ℝ) : ℂ) := by
  rw [← stdState_zero_eq ħ m ω, ← stdState_one_eq hħ hm hω]
  refine ⟨stdState_expect_x hħ hm hω 0, ?_, stdState_expect_p hħ hm hω 0, ?_,
    stdState_expect_x hħ hm hω 1, ?_, stdState_expect_p hħ hm hω 1, ?_⟩
  · rw [stdState_expect_x2 hħ hm hω 0]; norm_num
  · rw [stdState_expect_p2 hħ hm hω 0]; norm_num
  · rw [stdState_expect_x2 hħ hm hω 1]; push_cast; ring
  · rw [stdState_expect_p2 hħ hm hω 1]; push_cast; ring

/-- Standard deviation of position in the `n`-th stationary state, `σₓ = √(⟨x²⟩ − ⟨x⟩²)`
(real parts of the expectation values). -/
def stdDevX (ħ m ω : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((Quantum.l2inner (stdState ħ m ω n)
      (fun x => ((x : ℝ) : ℂ) ^ 2 * stdState ħ m ω n x)).re
    - ((Quantum.l2inner (stdState ħ m ω n) (fun x => ((x : ℝ) : ℂ) * stdState ħ m ω n x)).re) ^ 2)

/-- Standard deviation of momentum in the `n`-th stationary state, `σₚ = √(⟨p²⟩ − ⟨p⟩²)`. -/
def stdDevP (ħ m ω : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((Quantum.l2inner (stdState ħ m ω n)
      (fun x => Quantum.pOp ħ (Quantum.pOp ħ (stdState ħ m ω n)) x)).re
    - ((Quantum.l2inner (stdState ħ m ω n) (fun x => Quantum.pOp ħ (stdState ħ m ω n) x)).re) ^ 2)

/-- Griffiths Problems 2.11(b) and 2.12 (uncertainty check): in the `n`-th stationary state
`σₓ σₚ = (n + ½)ħ ≥ ħ/2`. -/
theorem problem2_12_uncertainty {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    stdDevX ħ m ω n * stdDevP ħ m ω n = ((n : ℝ) + 1 / 2) * ħ ∧
    ħ / 2 ≤ stdDevX ħ m ω n * stdDevP ħ m ω n := by
  have hre1 : (((ħ / (2 * m * ω) : ℝ) : ℂ) * (2 * (n : ℂ) + 1)).re
      = ħ / (2 * m * ω) * (2 * n + 1) := by
    rw [show (2 * (n : ℂ) + 1) = (((2 * n + 1 : ℝ)) : ℂ) by push_cast; ring,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hre2 : (((ħ * m * ω / 2 : ℝ) : ℂ) * (2 * (n : ℂ) + 1)).re
      = ħ * m * ω / 2 * (2 * n + 1) := by
    rw [show (2 * (n : ℂ) + 1) = (((2 * n + 1 : ℝ)) : ℂ) by push_cast; ring,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hX : stdDevX ħ m ω n = Real.sqrt (ħ / (2 * m * ω) * (2 * n + 1)) := by
    unfold stdDevX
    rw [stdState_expect_x2 hħ hm hω n, stdState_expect_x hħ hm hω n, hre1, Complex.zero_re] <;>
      norm_num
  have hP : stdDevP ħ m ω n = Real.sqrt (ħ * m * ω / 2 * (2 * n + 1)) := by
    unfold stdDevP
    rw [stdState_expect_p2 hħ hm hω n, stdState_expect_p hħ hm hω n, hre2, Complex.zero_re] <;>
      norm_num
  have hprod : ħ / (2 * m * ω) * (2 * n + 1) * (ħ * m * ω / 2 * (2 * n + 1))
      = (((n : ℝ) + 1 / 2) * ħ) ^ 2 := by
    field_simp
  have key : stdDevX ħ m ω n * stdDevP ħ m ω n = ((n : ℝ) + 1 / 2) * ħ := by
    rw [hX, hP, ← Real.sqrt_mul (by positivity), hprod, Real.sqrt_sq (by positivity)]
  refine ⟨key, ?_⟩
  rw [key]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- Griffiths Problem 2.11(c): `⟨T⟩ + ⟨V⟩ = (n + ½)ħω = Eₙ` in the `n`-th stationary state
(Eq. 2.62); for `ψ₀, ψ₁` this gives `ħω/2` and `3ħω/2`. -/
theorem problem2_11c {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Quantum.l2inner (stdState ħ m ω n)
        (fun x => ((1 / (2 * m) : ℝ) : ℂ) * Quantum.pOp ħ (Quantum.pOp ħ (stdState ħ m ω n)) x)
      + Quantum.l2inner (stdState ħ m ω n) (fun x => ((harmV m ω x : ℝ) : ℂ) * stdState ħ m ω n x)
    = (((((n : ℝ) + 1 / 2) * ħ * ω) : ℝ) : ℂ) := by
  rw [stdState_expect_T hħ hm hω n, example_2_5 hħ hm hω n]
  push_cast
  ring

/-- Griffiths Problem 2.10(b)/(c) and Problem 2.13 use the superposition `Ψ(x,0) = A[3ψ₀ + 4ψ₁]`.
For real `A` its norm is `25A²` (Problem 2.13(a)). -/
def superposA (ħ m ω A : ℝ) (x : ℝ) : ℂ :=
  ((A : ℝ) : ℂ) * (((3 : ℝ) : ℂ) * psi0 ħ m ω x + ((4 : ℝ) : ℂ) * psi1 ħ m ω x)

/-- Griffiths Problem 2.13(a): `∫|Ψ(x,0)|² dx = 25A²` for `Ψ(x,0) = A[3ψ₀ + 4ψ₁]`. -/
theorem problem2_13_norm_A {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (A : ℝ) :
    Quantum.l2inner (superposA ħ m ω A) (superposA ħ m ω A) = ((25 * A ^ 2 : ℝ) : ℂ) := by
  have hc : 0 < m * ω / (2 * ħ) := by positivity
  have g0 : GaussPoly (m * ω / (2 * ħ)) (psi0 ħ m ω) := psi0_gaussPoly ħ m ω
  have g1 : GaussPoly (m * ω / (2 * ħ)) (psi1 ħ m ω) := by
    rw [← stdState_one_eq hħ hm hω]
    exact stdState_gauss hħ hm hω 1
  obtain ⟨o00, o11, o01, o10⟩ := psi01_orth hħ hm hω
  unfold superposA
  rw [l2inner_const_mul_left, l2inner_const_mul_right, l2inner_lin2 hc g0 g1 g0 g1,
    o00, o11, o01, o10]
  simp only [Complex.conj_ofReal]
  push_cast
  ring

/-- Griffiths Problem 2.13(a): with `A > 0`, `Ψ(x,0) = A[3ψ₀ + 4ψ₁]` is normalised iff `A = 1/5`. -/
theorem problem2_13_normalised_iff {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {A : ℝ} (hA : 0 < A) :
    Quantum.l2inner (superposA ħ m ω A) (superposA ħ m ω A) = 1 ↔ A = 1 / 5 := by
  rw [problem2_13_norm_A hħ hm hω A]
  constructor
  · intro h
    have h' : 25 * A ^ 2 = 1 := by exact_mod_cast h
    have h2 : (5 * A - 1) * (5 * A + 1) = 0 := by linear_combination h'
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  · intro h
    subst h
    norm_num

/-- Griffiths Problem 2.13(d): the probabilities of energies `ħω/2` and `3ħω/2` are `9/25` and
`16/25` (the coefficients are `3/5` and `4/5`, and the energies are `E₀ = ħω/2`, `E₁ = 3ħω/2`
by Eq. 2.62). -/
theorem problem2_13_probabilities {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Complex.normSq (Quantum.l2inner (psi0 ħ m ω) (superpos0 ħ m ω)) = 9 / 25 ∧
    Complex.normSq (Quantum.l2inner (psi1 ħ m ω) (superpos0 ħ m ω)) = 16 / 25 := by
  obtain ⟨h0, h1⟩ := problem2_13_coeffs hħ hm hω
  rw [h0, h1, Complex.normSq_ofReal, Complex.normSq_ofReal]
  norm_num

/-- Griffiths §2.3.1, the parabolic approximation (Figure 2.4 and the Taylor-series paragraph):
STATEMENT ONLY. Near a minimum `x₀` with `V'(x₀) = 0`, the Taylor remainder of
`V(x) − V(x₀) − ½V''(x₀)(x − x₀)²` is `o((x − x₀)²)`, which is the exact content of the
claim `V(x) ≈ ½V''(x₀)(x − x₀)²`. Proof left open (Taylor remainder for `C²` functions). -/
def parabolicApprox_statement : Prop :=
  ∀ (V : ℝ → ℝ) (x0 : ℝ), ContDiff ℝ 2 V → deriv V x0 = 0 →
    Filter.Tendsto
      (fun x => (V x - V x0 - (1 / 2) * deriv (deriv V) x0 * (x - x0) ^ 2) / (x - x0) ^ 2)
      (nhds x0) (nhds 0)

/-! ### Time dependence of the Problem 2.13 superposition -/

/-- The phase factor `e^{−iEt/ħ}` of a stationary state of energy `E` (Griffiths Eq. 2.16). -/
def energyPhase (E ħ t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (E : ℂ) * (t : ℂ)) / (ħ : ℂ))

theorem energyPhase_conj_self (E ħ t : ℝ) :
    (starRingEnd ℂ) (energyPhase E ħ t) * energyPhase E ħ t = 1 := by
  unfold energyPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h0 : (starRingEnd ℂ) (-(Complex.I * (E : ℂ) * (t : ℂ)) / (ħ : ℂ))
      + -(Complex.I * (E : ℂ) * (t : ℂ)) / (ħ : ℂ) = 0 := by
    simp only [map_div₀, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h0, Complex.exp_zero]

theorem energyPhase_conj_mul (E E' ħ t : ℝ) :
    (starRingEnd ℂ) (energyPhase E ħ t) * energyPhase E' ħ t
      = Complex.exp (-(Complex.I * ((E' - E : ℝ) : ℂ) * (t : ℂ)) / (ħ : ℂ)) := by
  unfold energyPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_div₀, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- `e^{−i(E₁−E₀)t/ħ}`-type phase with `E₁ − E₀ = ħω`: `e^{−iE₀t/ħ}* e^{−iE₁t/ħ}`-conjugate. -/
theorem energyPhase_omega_A {ħ : ℝ} (hħ : 0 < ħ) (ω t : ℝ) :
    (starRingEnd ℂ) (energyPhase (ħ * ω / 2) ħ t) * energyPhase (3 * ħ * ω / 2) ħ t
      = Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ))) := by
  rw [energyPhase_conj_mul]
  congr 1
  have hne : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hd : ((3 * ħ * ω / 2 - ħ * ω / 2 : ℝ) : ℂ) = (ħ : ℂ) * (ω : ℂ) := by
    push_cast
    ring
  rw [hd, div_eq_iff hne]
  ring

theorem energyPhase_omega_B {ħ : ℝ} (hħ : 0 < ħ) (ω t : ℝ) :
    (starRingEnd ℂ) (energyPhase (3 * ħ * ω / 2) ħ t) * energyPhase (ħ * ω / 2) ħ t
      = Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
  rw [energyPhase_conj_mul]
  congr 1
  have hne : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hd : ((ħ * ω / 2 - 3 * ħ * ω / 2 : ℝ) : ℂ) = -((ħ : ℂ) * (ω : ℂ)) := by
    push_cast
    ring
  rw [hd, div_eq_iff hne]
  ring

theorem exp_sum_cos_real (ω t : ℝ) :
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) + Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)))
      = 2 * ((Real.cos (ω * t) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.ofReal_mul, Complex.two_cos]
  congr 1 <;> congr 1 <;> ring

theorem exp_sub_eq_sin (ω t : ℝ) :
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)))
      = 2 * Complex.I * Complex.sin ((ω : ℂ) * (t : ℂ)) := by
  have h2 : -(Complex.I * (ω : ℂ) * (t : ℂ)) = -((ω : ℂ) * (t : ℂ)) * Complex.I := by ring
  have h1 : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω : ℂ) * (t : ℂ)) * Complex.I := by ring
  rw [h2, h1, Complex.sin]
  linear_combination (Complex.exp (((ω : ℂ) * (t : ℂ)) * Complex.I)
    - Complex.exp (-((ω : ℂ) * (t : ℂ)) * Complex.I)) * Complex.I_sq

theorem exp_sub_eq_sin_real (ω t : ℝ) :
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)))
      = 2 * Complex.I * ((Real.sin (ω * t) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sin, Complex.ofReal_mul]
  exact exp_sub_eq_sin ω t

/-- The `x`-dependent factor `ψ₁(x) = ψ₀(x)·√(2mω/ħ)·x` (Eq. 2.63) as a real function. -/
def psi1R (ħ m ω x : ℝ) : ℝ := psi0R ħ m ω x * (Real.sqrt (2 * m * ω / ħ) * x)

theorem psi1_eq_psi1R (ħ m ω x : ℝ) : psi1 ħ m ω x = ((psi1R ħ m ω x : ℝ) : ℂ) := rfl

theorem psi0_eq_psi0R (ħ m ω x : ℝ) : psi0 ħ m ω x = ((psi0R ħ m ω x : ℝ) : ℂ) := rfl

/-- Griffiths Problem 2.13(b), with `A = 1/5`: `Ψ(x,t) = (1/5)[3ψ₀(x)e^{−iE₀t/ħ} + 4ψ₁(x)e^{−iE₁t/ħ}]`,
`E₀ = ħω/2`, `E₁ = 3ħω/2` (the superposition of Eq. 2.16). -/
def Psi2 (ħ m ω x t : ℝ) : ℂ :=
  ((1 / 5 : ℝ) : ℂ) * (((3 : ℝ) : ℂ) * psi0 ħ m ω x * energyPhase (ħ * ω / 2) ħ t
    + ((4 : ℝ) : ℂ) * psi1 ħ m ω x * energyPhase (3 * ħ * ω / 2) ħ t)

/-- Griffiths Problem 2.13(b): `|Ψ(x,t)|² = (1/25)[9ψ₀² + 16ψ₁² + 24 cos(ωt) ψ₀ψ₁]`; the
probability density oscillates at the classical frequency `ω`. -/
theorem problem2_13_density {ħ m ω : ℝ} (hħ : 0 < ħ) (x t : ℝ) :
    Complex.normSq (Psi2 ħ m ω x t) = 1 / 25 * (9 * psi0R ħ m ω x ^ 2
      + 16 * psi1R ħ m ω x ^ 2 + 24 * Real.cos (ω * t) * psi0R ħ m ω x * psi1R ħ m ω x) := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj]
  simp only [Psi2, psi0_eq_psi0R, psi1_eq_psi1R, map_mul, map_add, Complex.conj_ofReal,
    map_div₀, map_one, map_ofNat, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]
  have h00 := energyPhase_conj_self (ħ * ω / 2) ħ t
  have h11 := energyPhase_conj_self (3 * ħ * ω / 2) ħ t
  have h01 := energyPhase_omega_A hħ ω t
  have h10 := energyPhase_omega_B hħ ω t
  have hc := exp_sum_cos_real ω t
  linear_combination (9 / 25 * ((psi0R ħ m ω x : ℝ) : ℂ) ^ 2) * h00
    + (16 / 25 * ((psi1R ħ m ω x : ℝ) : ℂ) ^ 2) * h11
    + (12 / 25 * ((psi0R ħ m ω x : ℝ) : ℂ) * ((psi1R ħ m ω x : ℝ) : ℂ)) * (h01 + h10 + hc)

/-- Griffiths Problem 2.13(b),(c): the coefficient `ampA` of `ψ₀` in `Ψ(x,t)`. -/
def ampA (ħ ω t : ℝ) : ℂ := ((1 / 5 : ℝ) : ℂ) * ((3 : ℝ) : ℂ) * energyPhase (ħ * ω / 2) ħ t

/-- Griffiths Problem 2.13(b),(c): the coefficient `ampB` of `ψ₁` in `Ψ(x,t)`. -/
def ampB (ħ ω t : ℝ) : ℂ := ((1 / 5 : ℝ) : ℂ) * ((4 : ℝ) : ℂ) * energyPhase (3 * ħ * ω / 2) ħ t

theorem psi2_eq {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (x t : ℝ) :
    Psi2 ħ m ω x t = ampA ħ ω t * stdState ħ m ω 0 x + ampB ħ ω t * stdState ħ m ω 1 x := by
  unfold Psi2 ampA ampB
  rw [← stdState_zero_eq ħ m ω, ← stdState_one_eq hħ hm hω]
  ring

/-- Griffiths Eq. (2.16)-type bilinear identity: `⟨Ψ|Ψ⟩`-type expansion with complex coefficients
(integrability of the four cross terms is supplied). -/
theorem l2inner_bilin {f g h k : ℝ → ℂ} (a b e d : ℂ)
    (i1 : MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (f x) * h x))
    (i2 : MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (f x) * k x))
    (i3 : MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (g x) * h x))
    (i4 : MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (g x) * k x)) :
    Quantum.l2inner (fun x => a * f x + b * g x) (fun x => e * h x + d * k x)
      = (starRingEnd ℂ) a * e * Quantum.l2inner f h + (starRingEnd ℂ) a * d * Quantum.l2inner f k
        + (starRingEnd ℂ) b * e * Quantum.l2inner g h + (starRingEnd ℂ) b * d * Quantum.l2inner g k := by
  unfold Quantum.l2inner
  have key : ∀ x, (starRingEnd ℂ) (a * f x + b * g x) * (e * h x + d * k x)
      = (starRingEnd ℂ) a * e * ((starRingEnd ℂ) (f x) * h x)
        + (starRingEnd ℂ) a * d * ((starRingEnd ℂ) (f x) * k x)
        + (starRingEnd ℂ) b * e * ((starRingEnd ℂ) (g x) * h x)
        + (starRingEnd ℂ) b * d * ((starRingEnd ℂ) (g x) * k x) := by
    intro x
    simp only [map_add, map_mul]
    ring
  simp_rw [key]
  have j1 : MeasureTheory.Integrable
      (fun x => (starRingEnd ℂ) a * e * ((starRingEnd ℂ) (f x) * h x)) :=
    i1.const_mul _
  have j2 : MeasureTheory.Integrable
      (fun x => (starRingEnd ℂ) a * d * ((starRingEnd ℂ) (f x) * k x)) :=
    i2.const_mul _
  have j3 : MeasureTheory.Integrable
      (fun x => (starRingEnd ℂ) b * e * ((starRingEnd ℂ) (g x) * h x)) :=
    i3.const_mul _
  have j4 : MeasureTheory.Integrable
      (fun x => (starRingEnd ℂ) b * d * ((starRingEnd ℂ) (g x) * k x)) :=
    i4.const_mul _
  have j12 : MeasureTheory.Integrable (fun x => (starRingEnd ℂ) a * e * ((starRingEnd ℂ) (f x) * h x)
      + (starRingEnd ℂ) a * d * ((starRingEnd ℂ) (f x) * k x)) := j1.add j2
  have j123 : MeasureTheory.Integrable (fun x => (starRingEnd ℂ) a * e * ((starRingEnd ℂ) (f x) * h x)
      + (starRingEnd ℂ) a * d * ((starRingEnd ℂ) (f x) * k x)
      + (starRingEnd ℂ) b * e * ((starRingEnd ℂ) (g x) * h x)) := j12.add j3
  rw [MeasureTheory.integral_add j123 j4,
    MeasureTheory.integral_add j12 j3, MeasureTheory.integral_add j1 j2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- Integrability of `conj(f) g` for Gaussian-polynomial `f, g`. -/
theorem integrable_conj_mul {c : ℝ} (hc : 0 < c) {f g : ℝ → ℂ} (hf : GaussPoly c f)
    (hg : GaussPoly c g) :
    MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (f x) * g x) := by
  have h := integrable_gauss_pair hc hf hg (1 : Polynomial ℝ)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  show ((Polynomial.eval x (1 : Polynomial ℝ) : ℝ) : ℂ) * ((starRingEnd ℂ) (f x) * g x)
    = (starRingEnd ℂ) (f x) * g x
  rw [Polynomial.eval_one]
  simp

/-- Integrability of `conj(f) · (x g)` for Gaussian-polynomial `f, g`. -/
theorem integrable_conj_mul_X {c : ℝ} (hc : 0 < c) {f g : ℝ → ℂ} (hf : GaussPoly c f)
    (hg : GaussPoly c g) :
    MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (f x) * (((x : ℝ) : ℂ) * g x)) := by
  have h := integrable_gauss_pair hc hf hg (Polynomial.X : Polynomial ℝ)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  show ((Polynomial.eval x (Polynomial.X : Polynomial ℝ) : ℝ) : ℂ) * ((starRingEnd ℂ) (f x) * g x)
    = (starRingEnd ℂ) (f x) * (((x : ℝ) : ℂ) * g x)
  rw [Polynomial.eval_X]
  ring

/-- Integrability of `conj(f) · (κ g)` for a complex constant `κ`. -/
theorem integrable_conj_mul_const {c : ℝ} (hc : 0 < c) {f g : ℝ → ℂ} (hf : GaussPoly c f)
    (hg : GaussPoly c g) (κ : ℂ) :
    MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (f x) * (κ * g x)) := by
  have h := (integrable_conj_mul hc hf hg).const_mul κ
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  show κ * ((starRingEnd ℂ) (f x) * g x) = (starRingEnd ℂ) (f x) * (κ * g x)
  ring

/-- Integrability of `conj(f) · (α g + β k)` for complex constants `α, β`. -/
theorem integrable_conj_mul_lin {c : ℝ} (hc : 0 < c) {f g k : ℝ → ℂ} (hf : GaussPoly c f)
    (hg : GaussPoly c g) (hk : GaussPoly c k) (α β : ℂ) :
    MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (f x) * (α * g x + β * k x)) := by
  have h := ((integrable_conj_mul hc hf hg).const_mul α).add
    ((integrable_conj_mul hc hf hk).const_mul β)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  show α * ((starRingEnd ℂ) (f x) * g x) + β * ((starRingEnd ℂ) (f x) * k x)
    = (starRingEnd ℂ) (f x) * (α * g x + β * k x)
  ring

/-- Right-linearity of the inner product for Gaussian-polynomial functions with complex
coefficients: `⟨f| α g + β h⟩ = α⟨f|g⟩ + β⟨f|h⟩`. -/
theorem l2inner_lin_right {c : ℝ} (hc : 0 < c) {f g h : ℝ → ℂ} (hf : GaussPoly c f)
    (hg : GaussPoly c g) (hh : GaussPoly c h) (α β : ℂ) :
    Quantum.l2inner f (fun x => α * g x + β * h x)
      = α * Quantum.l2inner f g + β * Quantum.l2inner f h := by
  unfold Quantum.l2inner
  have j1 : MeasureTheory.Integrable (fun x => α * ((starRingEnd ℂ) (f x) * g x)) :=
    (integrable_conj_mul hc hf hg).const_mul α
  have j2 : MeasureTheory.Integrable (fun x => β * ((starRingEnd ℂ) (f x) * h x)) :=
    (integrable_conj_mul hc hf hh).const_mul β
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add j1 j2]
  congr 1
  funext x
  ring

theorem aPlus_stdState_zero' {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    aPlus ħ m ω (stdState ħ m ω 0) = stdState ħ m ω 1 := by
  rw [stdState_aPlus hħ hm hω 0]
  funext x
  simp

theorem aPlus_stdState_one' {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    aPlus ħ m ω (stdState ħ m ω 1) = fun x => ((Real.sqrt 2 : ℝ) : ℂ) * stdState ħ m ω 2 x := by
  rw [stdState_aPlus hħ hm hω 1]
  funext x
  norm_num

theorem aMinus_stdState_one' {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    aMinus ħ m ω (stdState ħ m ω 1) = stdState ħ m ω 0 := by
  have h := stdState_aMinus hħ hm hω 0
  funext x
  have hx := congrFun h x
  simp only [zero_add, Nat.cast_zero, Real.sqrt_one, Complex.ofReal_one, one_mul] at hx
  exact hx

/-- Position matrix elements between stationary states (Eq. 2.70 applied to `ψₖ`). -/
theorem l2inner_x_stdState {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (j k : ℕ) :
    Quantum.l2inner (stdState ħ m ω j) (fun x => ((x : ℝ) : ℂ) * stdState ħ m ω k x)
      = ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) *
        (Quantum.l2inner (stdState ħ m ω j) (aPlus ħ m ω (stdState ħ m ω k))
          + Quantum.l2inner (stdState ħ m ω j) (aMinus ħ m ω (stdState ħ m ω k))) := by
  have hc : 0 < m * ω / (2 * ħ) := by positivity
  have hfun : (fun x => ((x : ℝ) : ℂ) * stdState ħ m ω k x)
      = fun x => ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) *
          (aPlus ħ m ω (stdState ħ m ω k) x + aMinus ħ m ω (stdState ħ m ω k) x) :=
    funext fun x => position_ladder hħ hm hω (ψ := stdState ħ m ω k) x
  rw [hfun, l2inner_const_mul_right]
  congr 1
  exact l2inner_add_right' hc (stdState_gauss hħ hm hω j)
    (gaussPoly_aPlus hħ hm hω (stdState_gauss hħ hm hω k))
    (gaussPoly_aMinus hħ hm hω (stdState_gauss hħ hm hω k))

theorem me_x00 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.l2inner (stdState ħ m ω 0) (fun x => ((x : ℝ) : ℂ) * stdState ħ m ω 0 x) = 0 := by
  have hz : Quantum.l2inner (stdState ħ m ω 0) (fun _ => (0 : ℂ)) = 0 := by
    simp [Quantum.l2inner]
  rw [l2inner_x_stdState hħ hm hω 0 0, aPlus_stdState_zero' hħ hm hω, aMinus_stdState_zero hħ, hz,
    stdState_orth hħ hm hω 0 1]
  norm_num

theorem me_x01 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.l2inner (stdState ħ m ω 0) (fun x => ((x : ℝ) : ℂ) * stdState ħ m ω 1 x)
      = ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) := by
  rw [l2inner_x_stdState hħ hm hω 0 1, aPlus_stdState_one' hħ hm hω, aMinus_stdState_one' hħ hm hω,
    l2inner_const_mul_right, stdState_orth hħ hm hω 0 2, stdState_orth hħ hm hω 0 0]
  norm_num

theorem me_x10 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.l2inner (stdState ħ m ω 1) (fun x => ((x : ℝ) : ℂ) * stdState ħ m ω 0 x)
      = ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) := by
  have hz : Quantum.l2inner (stdState ħ m ω 1) (fun _ => (0 : ℂ)) = 0 := by
    simp [Quantum.l2inner]
  rw [l2inner_x_stdState hħ hm hω 1 0, aPlus_stdState_zero' hħ hm hω, aMinus_stdState_zero hħ, hz,
    stdState_orth hħ hm hω 1 1]
  norm_num

theorem me_x11 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.l2inner (stdState ħ m ω 1) (fun x => ((x : ℝ) : ℂ) * stdState ħ m ω 1 x) = 0 := by
  rw [l2inner_x_stdState hħ hm hω 1 1, aPlus_stdState_one' hħ hm hω, aMinus_stdState_one' hħ hm hω,
    l2inner_const_mul_right, stdState_orth hħ hm hω 1 2, stdState_orth hħ hm hω 1 0]
  norm_num

/-- `p̂` is linear: `p̂(a f + b g) = a p̂f + b p̂g` for differentiable `f, g`. -/
theorem pOp_lin {ħ : ℝ} {f g : ℝ → ℂ} (a b : ℂ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) :
    Quantum.pOp ħ (fun x => a * f x + b * g x)
      = fun x => a * Quantum.pOp ħ f x + b * Quantum.pOp ħ g x := by
  funext x
  unfold Quantum.pOp
  have h1 : DifferentiableAt ℝ (fun y => a * f y) x := (hf x).const_mul a
  have h2 : DifferentiableAt ℝ (fun y => b * g y) x := (hg x).const_mul b
  have hsum : deriv (fun y => a * f y + b * g y) x
      = deriv (fun y => a * f y) x + deriv (fun y => b * g y) x := deriv_add h1 h2
  rw [hsum, deriv_const_mul _ (hf x), deriv_const_mul _ (hg x)]
  ring

theorem pOp_stdState_zero {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.pOp ħ (stdState ħ m ω 0)
      = fun x => (Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ)) * stdState ħ m ω 1 x := by
  funext x
  rw [momentum_ladder hħ hm hω]
  simp only [aPlus_stdState_zero' hħ hm hω, aMinus_stdState_zero hħ]
  ring

theorem pOp_stdState_one {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.pOp ħ (stdState ħ m ω 1)
      = fun x => (Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))
          * stdState ħ m ω 2 x
        + (-(Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ))) * stdState ħ m ω 0 x := by
  funext x
  rw [momentum_ladder hħ hm hω]
  simp only [aPlus_stdState_one' hħ hm hω, aMinus_stdState_one' hħ hm hω]
  ring

theorem me_p00 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.l2inner (stdState ħ m ω 0)
      (fun x => (Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ)) * stdState ħ m ω 1 x) = 0 := by
  rw [l2inner_const_mul_right, stdState_orth hħ hm hω 0 1]
  norm_num

theorem me_p10 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.l2inner (stdState ħ m ω 1)
      (fun x => (Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ)) * stdState ħ m ω 1 x)
      = Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ) := by
  rw [l2inner_const_mul_right, stdState_orth hħ hm hω 1 1]
  norm_num

theorem me_p01 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.l2inner (stdState ħ m ω 0)
      (fun x => (Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))
          * stdState ħ m ω 2 x
        + (-(Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ))) * stdState ħ m ω 0 x)
      = -(Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ)) := by
  have hc : 0 < m * ω / (2 * ħ) := by positivity
  rw [l2inner_lin_right hc (stdState_gauss hħ hm hω 0) (stdState_gauss hħ hm hω 2)
    (stdState_gauss hħ hm hω 0), stdState_orth hħ hm hω 0 2, stdState_orth hħ hm hω 0 0]
  norm_num

theorem me_p11 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Quantum.l2inner (stdState ħ m ω 1)
      (fun x => (Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))
          * stdState ħ m ω 2 x
        + (-(Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ))) * stdState ħ m ω 0 x) = 0 := by
  have hc : 0 < m * ω / (2 * ħ) := by positivity
  rw [l2inner_lin_right hc (stdState_gauss hħ hm hω 1) (stdState_gauss hħ hm hω 2)
    (stdState_gauss hħ hm hω 0), stdState_orth hħ hm hω 1 2, stdState_orth hħ hm hω 1 0]
  norm_num

/-- Griffiths Problem 2.13(b),(c): the cross term `e^{∓iωt}` combination for position. -/
theorem cross_x {ħ : ℝ} (hħ : 0 < ħ) (ω t : ℝ) :
    (starRingEnd ℂ) (ampA ħ ω t) * ampB ħ ω t + (starRingEnd ℂ) (ampB ħ ω t) * ampA ħ ω t
      = 24 / 25 * ((Real.cos (ω * t) : ℝ) : ℂ) := by
  have hA := energyPhase_omega_A hħ ω t
  have hB := energyPhase_omega_B hħ ω t
  have hC := exp_sum_cos_real ω t
  simp only [ampA, ampB, map_mul, Complex.conj_ofReal, map_div₀, map_one, map_ofNat,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination (12 / 25 : ℂ) * (hA + hB + hC)

/-- Griffiths Problem 2.13(b),(c): the cross term for momentum. -/
theorem cross_p {ħ : ℝ} (hħ : 0 < ħ) (ω t : ℝ) :
    (starRingEnd ℂ) (ampB ħ ω t) * ampA ħ ω t - (starRingEnd ℂ) (ampA ħ ω t) * ampB ħ ω t
      = 24 / 25 * Complex.I * ((Real.sin (ω * t) : ℝ) : ℂ) := by
  have hA := energyPhase_omega_A hħ ω t
  have hB := energyPhase_omega_B hħ ω t
  have hS := exp_sub_eq_sin_real ω t
  simp only [ampA, ampB, map_mul, Complex.conj_ofReal, map_div₀, map_one, map_ofNat,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination (12 / 25 : ℂ) * (hB - hA) + (12 / 25 : ℂ) * hS

/-- The position expectation value `⟨x⟩_t` of Problem 2.13(c), as the explicit function
`(24/25)√(ħ/2mω) cos ωt`. -/
def xExpect (ħ m ω t : ℝ) : ℝ := 24 / 25 * Real.sqrt (ħ / (2 * m * ω)) * Real.cos (ω * t)

/-- The momentum expectation value `⟨p⟩_t` of Problem 2.13(c): `−(24/25)√(ħmω/2) sin ωt`. -/
def pExpect (ħ m ω t : ℝ) : ℝ := -(24 / 25) * Real.sqrt (ħ * m * ω / 2) * Real.sin (ω * t)

/-- Griffiths Problem 2.13(c): `⟨x⟩` in the superposition at time `t`. -/
theorem problem2_13_expect_x {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (t : ℝ) :
    Quantum.l2inner (fun x => Psi2 ħ m ω x t) (fun x => ((x : ℝ) : ℂ) * Psi2 ħ m ω x t)
      = ((xExpect ħ m ω t : ℝ) : ℂ) := by
  have hc : 0 < m * ω / (2 * ħ) := by positivity
  have s0 := stdState_gauss hħ hm hω 0
  have s1 := stdState_gauss hħ hm hω 1
  have hfun1 : (fun x => Psi2 ħ m ω x t)
      = fun x => ampA ħ ω t * stdState ħ m ω 0 x + ampB ħ ω t * stdState ħ m ω 1 x :=
    funext fun x => psi2_eq hħ hm hω x t
  have hfun2 : (fun x => ((x : ℝ) : ℂ) * Psi2 ħ m ω x t)
      = fun x => ampA ħ ω t * (((x : ℝ) : ℂ) * stdState ħ m ω 0 x)
        + ampB ħ ω t * (((x : ℝ) : ℂ) * stdState ħ m ω 1 x) :=
    funext fun x => by
      rw [psi2_eq hħ hm hω x t]
      ring
  rw [hfun1, hfun2, l2inner_bilin _ _ _ _ (integrable_conj_mul_X hc s0 s0)
    (integrable_conj_mul_X hc s0 s1) (integrable_conj_mul_X hc s1 s0)
    (integrable_conj_mul_X hc s1 s1), me_x00 hħ hm hω, me_x01 hħ hm hω, me_x10 hħ hm hω,
    me_x11 hħ hm hω]
  unfold xExpect
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
  linear_combination ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) * cross_x hħ ω t

/-- Griffiths Problem 2.13(c): `⟨p⟩` in the superposition at time `t`. -/
theorem problem2_13_expect_p {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (t : ℝ) :
    Quantum.l2inner (fun x => Psi2 ħ m ω x t)
        (fun x => Quantum.pOp ħ (fun y => Psi2 ħ m ω y t) x)
      = ((pExpect ħ m ω t : ℝ) : ℂ) := by
  have hc : 0 < m * ω / (2 * ħ) := by positivity
  have s0 := stdState_gauss hħ hm hω 0
  have s1 := stdState_gauss hħ hm hω 1
  have s2 := stdState_gauss hħ hm hω 2
  have diff0 : Differentiable ℝ (stdState ħ m ω 0) :=
    (stdState_contDiff ħ m ω 0).differentiable (by simp)
  have diff1 : Differentiable ℝ (stdState ħ m ω 1) :=
    (stdState_contDiff ħ m ω 1).differentiable (by simp)
  have hfun1 : (fun x => Psi2 ħ m ω x t)
      = fun x => ampA ħ ω t * stdState ħ m ω 0 x + ampB ħ ω t * stdState ħ m ω 1 x :=
    funext fun x => psi2_eq hħ hm hω x t
  have hP : (fun x => Quantum.pOp ħ (fun y => Psi2 ħ m ω y t) x)
      = fun x => ampA ħ ω t * ((Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ))
            * stdState ħ m ω 1 x)
        + ampB ħ ω t * ((Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ)
            * ((Real.sqrt 2 : ℝ) : ℂ)) * stdState ħ m ω 2 x
          + (-(Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ))) * stdState ħ m ω 0 x) := by
    rw [hfun1, pOp_lin _ _ diff0 diff1, pOp_stdState_zero hħ hm hω, pOp_stdState_one hħ hm hω]
  have i1 := integrable_conj_mul_const hc s0 s1 (Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ))
  have i2 := integrable_conj_mul_lin hc s0 s2 s0 (Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ)
    * ((Real.sqrt 2 : ℝ) : ℂ)) (-(Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ)))
  have i3 := integrable_conj_mul_const hc s1 s1 (Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ))
  have i4 := integrable_conj_mul_lin hc s1 s2 s0 (Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ)
    * ((Real.sqrt 2 : ℝ) : ℂ)) (-(Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ)))
  rw [hP, hfun1, l2inner_bilin _ _ _ _ i1 i2 i3 i4, me_p00 hħ hm hω, me_p01 hħ hm hω,
    me_p10 hħ hm hω, me_p11 hħ hm hω]
  unfold pExpect
  simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  linear_combination (Complex.I * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ)) * cross_p hħ ω t
    + (24 / 25 * ((Real.sqrt (ħ * m * ω / 2) : ℝ) : ℂ) * ((Real.sin (ω * t) : ℝ) : ℂ))
      * Complex.I_sq

theorem sqrt_momentum_eq {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Real.sqrt (ħ * m * ω / 2) = m * ω * Real.sqrt (ħ / (2 * m * ω)) := by
  have h : ħ * m * ω / 2 = (m * ω) ^ 2 * (ħ / (2 * m * ω)) := by
    field_simp
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Griffiths Problem 2.13(c): Ehrenfest's theorem (Eq. 1.38) for the superposition: with
`⟨x⟩_t = xExpect` and `⟨p⟩_t = pExpect`, `d⟨x⟩/dt = ⟨p⟩/m` and `d⟨p⟩/dt = −mω²⟨x⟩`. -/
theorem problem2_13_ehrenfest {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (t : ℝ) :
    HasDerivAt (fun s => xExpect ħ m ω s) (pExpect ħ m ω t / m) t ∧
    HasDerivAt (fun s => pExpect ħ m ω s) (-(m * ω ^ 2) * xExpect ħ m ω t) t := by
  have hsq := sqrt_momentum_eq hħ hm hω
  have hm' : m ≠ 0 := hm.ne'
  constructor
  · have h := (((hasDerivAt_id' t).const_mul ω).cos).const_mul
      (24 / 25 * Real.sqrt (ħ / (2 * m * ω)))
    unfold xExpect pExpect
    refine h.congr_deriv ?_
    rw [hsq]
    field_simp
  · have h := (((hasDerivAt_id' t).const_mul ω).sin).const_mul
      (-(24 / 25) * Real.sqrt (ħ * m * ω / 2))
    unfold xExpect pExpect
    refine h.congr_deriv ?_
    rw [hsq]
    ring

end Griffiths.Ch2
