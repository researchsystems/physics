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

end Griffiths.Ch2
