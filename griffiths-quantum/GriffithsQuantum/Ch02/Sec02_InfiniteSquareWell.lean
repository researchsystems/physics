import Mathlib
import GriffithsQuantum.Core.Basic

/-!
# Griffiths §2.2 — The infinite square well

Formalisation of Griffiths & Schroeter, *Introduction to Quantum Mechanics*
(3rd ed.), §2.2 (pp. 31–39 of the book; PDF pp. 39–47), together with
Problems 2.3–2.9.

Summary of the section:

* The infinite square well potential (Eq. 2.22) is `0` on `[0,a]` and `∞`
  elsewhere; outside the well `ψ = 0`.
* Inside the well the time-independent Schrödinger equation becomes the simple
  harmonic oscillator equation `ψ'' = −k²ψ` with `k = √(2mE)/ħ` (Eqs. 2.23–2.24),
  whose general solution is `A sin kx + B cos kx` (Eq. 2.25).
* Boundary conditions `ψ(0) = ψ(a) = 0` force `B = 0` and `k a = nπ`
  (Eqs. 2.26–2.29), so the allowed energies are `Eₙ = n²π²ħ²/2ma²` (Eq. 2.30)
  and the normalized stationary states are `ψₙ(x) = √(2/a) sin(nπx/a)` (Eq. 2.31).
* The states are even/odd alternately, have `n−1` interior nodes, and are
  orthonormal (Eqs. 2.32–2.34); they are complete (Eq. 2.35, stated only,
  Dirichlet's theorem), and the expansion coefficients are given by Fourier's
  trick (Eqs. 2.36–2.37, 2.40).
* The stationary states `Ψₙ(x,t) = ψₙ(x) e^{−iEₙt/ħ}` (Eq. 2.38) solve the
  time-dependent Schrödinger equation; the general solution is Eq. 2.39.
* Examples 2.2 (a specific initial wave function `A x(a−x)`) and 2.3
  (energy distribution and expectation value for that state).
* Problems 2.3–2.9.

Conventions: `ħ`, `m`, `a` are real parameters with positivity hypotheses; wave
functions are `ℝ → ℂ`; the well is `Set.Icc 0 a`, and `ψ` is taken to be `0`
outside the well in the statements that need it.
-/

noncomputable section

open Complex Real Set MeasureTheory intervalIntegral
open scoped ComplexConjugate

namespace Griffiths.Ch2

/-! ## The potential and the wave number (Eqs. 2.22–2.24) -/

/-- Griffiths Eq. (2.22): the infinite square well potential, `V = 0` for
`0 ≤ x ≤ a` and `V = ∞` otherwise (modelled with `EReal`, `⊤ = ∞`). -/
def infWellV (a : ℝ) (x : ℝ) : EReal := if 0 ≤ x ∧ x ≤ a then 0 else ⊤

/-- Griffiths Eq. (2.22): the potential is finite exactly on the well. -/
theorem infWellV_eq_zero_iff (a x : ℝ) : infWellV a x = 0 ↔ 0 ≤ x ∧ x ≤ a := by
  unfold infWellV
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The wave number `k = √(2mE)/ħ` of Griffiths Eq. (2.24). -/
def waveNumber (ħ m E : ℝ) : ℝ := Real.sqrt (2 * m * E) / ħ

/-- Griffiths Eq. (2.24): `k² = 2mE/ħ²` for `E ≥ 0`, `m ≥ 0`. -/
theorem waveNumber_sq {ħ m E : ℝ} (hm : 0 ≤ m) (hE : 0 ≤ E) :
    waveNumber ħ m E ^ 2 = 2 * m * E / ħ ^ 2 := by
  unfold waveNumber
  rw [div_pow, Real.sq_sqrt (by positivity)]

/-- The time-independent Schrödinger equation inside the well, i.e. Griffiths
Eq. (2.23): `V = 0` on the open well `(0,a)`, written with the Core Hamiltonian. -/
def InsideTISE (ħ m : ℝ) (a E : ℝ) (ψ : ℝ → ℂ) : Prop :=
  ∀ x ∈ Ioo 0 a, Quantum.hamiltonian ħ m (fun _ => 0) ψ x = (E : ℂ) * ψ x

/-- Griffiths Eq. (2.23) ⇔ Eq. (2.24): for `E ≥ 0` the equation inside the well is
`ψ'' = −k² ψ` with `k = √(2mE)/ħ`. -/
theorem insideTISE_iff_waveNumber {ħ m a E : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m) (hE : 0 ≤ E)
    (ψ : ℝ → ℂ) :
    InsideTISE ħ m a E ψ ↔
      ∀ x ∈ Ioo 0 a, deriv (deriv ψ) x = -((waveNumber ħ m E : ℝ) : ℂ) ^ 2 * ψ x := by
  have hk : ((waveNumber ħ m E : ℝ) : ℂ) ^ 2 = 2 * m * E / ħ ^ 2 := by
    exact_mod_cast waveNumber_sq hm.le hE
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [hk]
  unfold InsideTISE
  refine forall₂_congr fun x _ => ?_
  simp only [Quantum.hamiltonian, Complex.ofReal_zero, zero_mul, add_zero]
  constructor
  · intro h
    field_simp at h ⊢
    linear_combination (-1 : ℂ) * h
  · intro h
    field_simp at h ⊢
    linear_combination (-1 : ℂ) * h

/-! ## General solution of `ψ'' = −k²ψ` (Eq. 2.25) -/

/-- Auxiliary: a complex function with `h' = c h` equals `h(0) e^{cx}`. -/
theorem exp_ode_solution (c : ℂ) (h : ℝ → ℂ) (hd : ∀ x, HasDerivAt h (c * h x) x) :
    ∀ x, h x = h 0 * exp (c * x) := by
  set g : ℝ → ℂ := fun y => exp (-c * (y : ℂ)) * h y with hgdef
  have hg : ∀ x, HasDerivAt g 0 x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => exp (-c * (y : ℂ)))
        (exp (-c * (x : ℂ)) * (-c * 1)) x :=
      (((hasDerivAt_id x).ofReal_comp).const_mul (-c)).cexp
    have h2 := h1.mul (hd x)
    convert h2 using 1
    ring
  have hconst : ∀ x, g x = g 0 := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hg y).differentiableAt)
      (fun y => (hg y).deriv) x 0
  intro x
  have hx := hconst x
  simp only [hgdef, ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hx
  have hcancel : c * (x : ℂ) + -c * (x : ℂ) = 0 := by ring
  calc h x = exp (c * x) * (exp (-c * (x : ℂ)) * h x) := by
        rw [← mul_assoc, ← Complex.exp_add, hcancel, Complex.exp_zero, one_mul]
    _ = exp (c * x) * h 0 := by rw [hx]
    _ = h 0 * exp (c * x) := mul_comm _ _

/-- Griffiths Eq. (2.25), converse direction: every `A sin kx + B cos kx` solves
`ψ'' = −k²ψ`. -/
theorem sinCos_solves (k : ℝ) (A B : ℂ) (x : ℝ) :
    deriv (deriv (fun y : ℝ => A * ((Real.sin (k * y) : ℝ) : ℂ) + B * ((Real.cos (k * y) : ℝ) : ℂ))) x
      = -((k : ℂ)) ^ 2 * (A * ((Real.sin (k * x) : ℝ) : ℂ) + B * ((Real.cos (k * x) : ℝ) : ℂ)) := by
  have hs0 : ∀ y : ℝ, HasDerivAt (fun z : ℝ => ((Real.sin (k * z) : ℝ) : ℂ))
      (((k * Real.cos (k * y)) : ℝ) : ℂ) y := by
    intro y
    have h := ((Real.hasDerivAt_sin (k * y)).comp y ((hasDerivAt_id y).const_mul k)).ofReal_comp
    exact h.congr_deriv (by congr 1; ring)
  have hc0 : ∀ y : ℝ, HasDerivAt (fun z : ℝ => ((Real.cos (k * z) : ℝ) : ℂ))
      (((-k) * Real.sin (k * y) : ℝ) : ℂ) y := by
    intro y
    have h := ((Real.hasDerivAt_cos (k * y)).comp y ((hasDerivAt_id y).const_mul k)).ofReal_comp
    exact h.congr_deriv (by congr 1; ring)
  have hcosC : ∀ c y : ℝ, HasDerivAt (fun z : ℝ => ((c * Real.cos (k * z) : ℝ) : ℂ))
      (((c * (-(k * Real.sin (k * y)))) : ℝ) : ℂ) y := by
    intro c y
    have h := (((Real.hasDerivAt_cos (k * y)).comp y ((hasDerivAt_id y).const_mul k)).const_mul c).ofReal_comp
    exact h.congr_deriv (by congr 1; ring)
  have hsinC : ∀ c y : ℝ, HasDerivAt (fun z : ℝ => ((c * Real.sin (k * z) : ℝ) : ℂ))
      (((c * (k * Real.cos (k * y))) : ℝ) : ℂ) y := by
    intro c y
    have h := (((Real.hasDerivAt_sin (k * y)).comp y ((hasDerivAt_id y).const_mul k)).const_mul c).ofReal_comp
    exact h.congr_deriv (by congr 1; ring)
  have hD : deriv (fun y : ℝ => A * ((Real.sin (k * y) : ℝ) : ℂ) + B * ((Real.cos (k * y) : ℝ) : ℂ))
      = fun y => A * (((k * Real.cos (k * y)) : ℝ) : ℂ) + B * (((-k) * Real.sin (k * y) : ℝ) : ℂ) := by
    funext y
    exact (((hs0 y).const_mul A).add ((hc0 y).const_mul B)).deriv
  rw [hD]
  have h2 : HasDerivAt (fun y : ℝ => A * (((k * Real.cos (k * y)) : ℝ) : ℂ)
      + B * (((-k) * Real.sin (k * y) : ℝ) : ℂ))
      (A * (((k * (-(k * Real.sin (k * x)))) : ℝ) : ℂ)
        + B * ((((-k) * (k * Real.cos (k * x))) : ℝ) : ℂ)) x :=
    ((hcosC k x).const_mul A).add ((hsinC (-k) x).const_mul B)
  rw [h2.deriv]
  push_cast
  ring

/-- Griffiths Eq. (2.25), direction "every solution": any (twice differentiable)
solution of `ψ'' = −k²ψ` with `k ≠ 0` is `ψ(x) = ψ(0) cos kx + (ψ'(0)/k) sin kx`,
i.e. `A sin kx + B cos kx` with `A = ψ'(0)/k`, `B = ψ(0)`. -/
theorem general_solution (k : ℝ) (hk : k ≠ 0) (ψ : ℝ → ℂ) (hψ : Differentiable ℝ ψ)
    (hψ' : Differentiable ℝ (deriv ψ))
    (hode : ∀ x, deriv (deriv ψ) x = -((k : ℂ)) ^ 2 * ψ x) (x : ℝ) :
    ψ x = ψ 0 * ((Real.cos (k * x) : ℝ) : ℂ)
      + (deriv ψ 0 / (k : ℂ)) * ((Real.sin (k * x) : ℝ) : ℂ) := by
  set p := deriv ψ with hpdef
  have hp : ∀ y, HasDerivAt ψ (p y) y := fun y => (hψ y).hasDerivAt
  have hq : ∀ y, HasDerivAt p (deriv p y) y := fun y => (hψ' y).hasDerivAt
  have hplus : ∀ y, HasDerivAt (fun z => p z + I * k * ψ z) (I * k * (p y + I * k * ψ y)) y := by
    intro y
    have h := (hq y).add ((hp y).const_mul (I * (k : ℂ)))
    convert h using 1
    rw [hode y]
    linear_combination ((k : ℂ) ^ 2 * ψ y) * I_sq
  have hminus : ∀ y, HasDerivAt (fun z => p z - I * k * ψ z) ((-I * k) * (p y - I * k * ψ y)) y := by
    intro y
    have h := (hq y).sub ((hp y).const_mul (I * (k : ℂ)))
    convert h using 1
    rw [hode y]
    linear_combination ((k : ℂ) ^ 2 * ψ y) * I_sq
  have ePlus := exp_ode_solution (I * k) (fun z => p z + I * k * ψ z) hplus
  have eMinus := exp_ode_solution (-I * k) (fun z => p z - I * k * ψ z) hminus
  have a1 : exp (I * k * x) = exp (((k * x : ℝ) : ℂ) * I) := by congr 1; push_cast; ring
  have a2 : exp (-I * k * x) = exp (-((k * x : ℝ) : ℂ) * I) := by congr 1; push_cast; ring
  have hcos : ((Real.cos (k * x) : ℝ) : ℂ) = (exp (I * k * x) + exp (-I * k * x)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, a1, a2]
  have hsin : ((Real.sin (k * x) : ℝ) : ℂ) = (exp (-I * k * x) - exp (I * k * x)) * I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin, a1, a2]
  have eP := ePlus x
  have eM := eMinus x
  rw [hcos, hsin]
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have key : 2 * I * k * ψ x = (p 0 + I * k * ψ 0) * exp (I * k * x)
      - (p 0 - I * k * ψ 0) * exp (-I * k * x) := by
    linear_combination eP - eM
  have hk1 : (k : ℂ)⁻¹ * k = 1 := inv_mul_cancel₀ hk0
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hk0)
  linear_combination key - (p 0 * (exp (-I * k * x) - exp (I * k * x)) * I ^ 2) * hk1
    - (p 0 * (exp (-I * k * x) - exp (I * k * x))) * I_sq

/-! ## Boundary conditions and quantization (Eqs. 2.26–2.30) -/

/-- Griffiths Eqs. (2.26)–(2.29): if `ψ = A sin kx + B cos kx` (with `A ≠ 0`, `k > 0`)
vanishes at `x = 0` and `x = a`, then `B = 0` and `k = nπ/a` for some integer `n ≥ 1`. -/
theorem boundary_quantization {a k : ℝ} (ha : 0 < a) (hk : 0 < k) {A B : ℂ} (hA : A ≠ 0)
    (h0 : A * ((Real.sin (k * 0) : ℝ) : ℂ) + B * ((Real.cos (k * 0) : ℝ) : ℂ) = 0)
    (ha0 : A * ((Real.sin (k * a) : ℝ) : ℂ) + B * ((Real.cos (k * a) : ℝ) : ℂ) = 0) :
    B = 0 ∧ ∃ n : ℕ, 0 < n ∧ k = n * π / a := by
  have hB : B = 0 := by
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, Complex.ofReal_zero, Complex.ofReal_one,
      mul_one, zero_add] at h0
    exact h0
  refine ⟨hB, ?_⟩
  subst hB
  have hs : ((Real.sin (k * a) : ℝ) : ℂ) = 0 := by
    simp only [zero_mul, add_zero] at ha0
    exact (mul_eq_zero.mp ha0).resolve_left hA
  have hs' : Real.sin (k * a) = 0 := by exact_mod_cast hs
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs'
  have hpos : 0 < k * a := mul_pos hk ha
  have hnpos : (0 : ℝ) < n * π := by rw [hn]; exact hpos
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := by
      by_contra hcon
      push Not at hcon
      nlinarith [Real.pi_pos]
    exact_mod_cast this
  lift n to ℕ using hn0.le
  refine ⟨n, by exact_mod_cast hn0, ?_⟩
  field_simp
  have : (n : ℝ) * π = k * a := hn
  linarith

/-- Griffiths Eq. (2.30): the energy levels of the infinite square well,
`Eₙ = n²π²ħ²/(2ma²)`. -/
def energyLevel (ħ m a : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ 2 * π ^ 2 * ħ ^ 2 / (2 * m * a ^ 2)

/-- Griffiths Eq. (2.30): `E = ħ²k²/2m`, so if `k = nπ/a` then `E = Eₙ`. -/
theorem energy_eq_levelOfWaveNumber {ħ m a E : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m) (ha : 0 < a)
    (hE : 0 ≤ E) {n : ℕ} (hk : waveNumber ħ m E = n * π / a) : E = energyLevel ħ m a n := by
  have hsq := waveNumber_sq (ħ := ħ) hm.le hE
  rw [hk] at hsq
  have ha0 : a ≠ 0 := ha.ne'
  have e : ((n : ℝ) * π / a) ^ 2 * a ^ 2 = (n : ℝ) ^ 2 * π ^ 2 := by
    field_simp
  have e2 : 2 * m * E / ħ ^ 2 * ħ ^ 2 = 2 * m * E := div_mul_cancel₀ _ (pow_ne_zero 2 hħ)
  have h2 : 2 * m * E * a ^ 2 = (n : ℝ) ^ 2 * π ^ 2 * ħ ^ 2 := by
    calc 2 * m * E * a ^ 2 = (2 * m * E / ħ ^ 2 * ħ ^ 2) * a ^ 2 := by rw [e2]
      _ = (((n : ℝ) * π / a) ^ 2 * ħ ^ 2) * a ^ 2 := by rw [← hsq]
      _ = (n : ℝ) ^ 2 * π ^ 2 * ħ ^ 2 := by linear_combination ħ ^ 2 * e
  unfold energyLevel
  rw [eq_div_iff (by positivity)]
  linear_combination h2

/-! ## Stationary states, orthonormality and completeness (Eqs. 2.31–2.37) -/

/-- Griffiths Eq. (2.31): the normalized stationary states of the infinite square well,
`ψₙ(x) = √(2/a) sin(nπx/a)` (inside the well). -/
def wellState (a : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt (2 / a) : ℝ) : ℂ) * ((Real.sin (n * π * x / a) : ℝ) : ℂ)

/-- Product-to-sum identity `sin θ sin φ = [cos(θ−φ) − cos(θ+φ)]/2`. -/
theorem sin_mul_sin_eq_cos (θ φ : ℝ) :
    Real.sin θ * Real.sin φ = (Real.cos (θ - φ) - Real.cos (θ + φ)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]
  ring

/-- The integral of `cos(jπx/a)` over `[0,a]` vanishes for a nonzero integer `j`. -/
theorem integral_cos_mode {a : ℝ} (ha : a ≠ 0) {j : ℤ} (hj : j ≠ 0) :
    ∫ x in (0 : ℝ)..a, Real.cos (j * π * x / a) = 0 := by
  have hc : (j : ℝ) * π / a ≠ 0 :=
    div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hj) Real.pi_ne_zero) ha
  have hf : (fun x : ℝ => Real.cos (j * π * x / a)) = fun x => Real.cos ((j * π / a) * x) :=
    funext fun x => by congr 1; ring
  rw [hf, intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
  have hsin : Real.sin ((j * π / a) * a) = 0 := by
    have : (j * π / a) * a = (j : ℝ) * π := by field_simp
    rw [this, Real.sin_int_mul_pi]
  simp [hsin]

/-- Griffiths Eq. (2.32)–(2.33) in real form: `∫₀ᵃ sin(mπx/a) sin(nπx/a) dx = (a/2) δₘₙ`
for `m, n ≥ 1`. -/
theorem integral_sin_mul_sin_mode {a : ℝ} (ha : 0 < a) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..a, Real.sin (m * π * x / a) * Real.sin (n * π * x / a)
      = if m = n then a / 2 else 0 := by
  have hf : (fun x : ℝ => Real.sin (m * π * x / a) * Real.sin (n * π * x / a)) =
      fun x => (Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * π * x / a)
        - Real.cos (((m : ℤ) + (n : ℤ) : ℤ) * π * x / a)) / 2 := by
    funext x
    have e1 : (m : ℝ) * π * x / a - (n : ℝ) * π * x / a
        = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * π * x / a := by push_cast; ring
    have e2 : (m : ℝ) * π * x / a + (n : ℝ) * π * x / a
        = (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * π * x / a := by push_cast; ring
    rw [sin_mul_sin_eq_cos, e1, e2]
  rw [hf, intervalIntegral.integral_div]
  have hcont1 : Continuous (fun x : ℝ => Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * π * x / a)) := by
    fun_prop
  have hcont2 : Continuous (fun x : ℝ => Real.cos (((m : ℤ) + (n : ℤ) : ℤ) * π * x / a)) := by
    fun_prop
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  have hmpos : ((m : ℤ) + (n : ℤ) : ℤ) ≠ 0 := by omega
  rw [integral_cos_mode ha.ne' hmpos]
  by_cases hmn : m = n
  · subst hmn
    simp
  · have hne : ((m : ℤ) - (n : ℤ) : ℤ) ≠ 0 := by omega
    rw [integral_cos_mode ha.ne' hne]
    simp [hmn]

/-- Griffiths Eq. (2.34): the Kronecker delta. -/
def kroneckerDelta (m n : ℕ) : ℂ := if m = n then 1 else 0

/-- Griffiths Eq. (2.33): the stationary states are orthonormal,
`∫₀ᵃ ψₘ(x)* ψₙ(x) dx = δₘₙ` for `m, n ≥ 1`. -/
theorem wellState_orthonormal {a : ℝ} (ha : 0 < a) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..a, conj (wellState a m x) * wellState a n x = kroneckerDelta m n := by
  have hr : Real.sqrt (2 / a) * Real.sqrt (2 / a) = 2 / a := Real.mul_self_sqrt (by positivity)
  have hfun : (fun x : ℝ => conj (wellState a m x) * wellState a n x) =
      fun x => (((2 / a) * (Real.sin (m * π * x / a) * Real.sin (n * π * x / a)) : ℝ) : ℂ) := by
    funext x
    have hr' : ((Real.sqrt (2 / a) : ℝ) : ℂ) * ((Real.sqrt (2 / a) : ℝ) : ℂ) = ((2 / a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hr]
    unfold wellState
    rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    simp only [Complex.ofReal_mul]
    linear_combination (((Real.sin (m * π * x / a) : ℝ) : ℂ) * ((Real.sin (n * π * x / a) : ℝ) : ℂ)) * hr'
  rw [hfun, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    integral_sin_mul_sin_mode ha hm hn]
  unfold kroneckerDelta
  split_ifs with hmn
  · have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    push_cast
    field_simp
  · simp

/-- Griffiths Eq. (2.36)–(2.37) (Fourier's trick), for a finite expansion
`f(x) = ∑_{n=1}^{N} cₙ ψₙ(x)` on the well: `∫₀ᵃ ψₘ* f dx = cₘ` for `1 ≤ m ≤ N`. -/
theorem fourier_trick_finite {a : ℝ} (ha : 0 < a) (N : ℕ) (c : ℕ → ℂ) (f : ℝ → ℂ)
    (hf : ∀ x ∈ Icc (0 : ℝ) a, f x = ∑ n ∈ Finset.Icc 1 N, c n * wellState a n x)
    {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    ∫ x in (0 : ℝ)..a, conj (wellState a m x) * f x = c m := by
  have hcongr : ∫ x in (0 : ℝ)..a, conj (wellState a m x) * f x
      = ∫ x in (0 : ℝ)..a, ∑ n ∈ Finset.Icc 1 N, c n * (conj (wellState a m x) * wellState a n x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le ha.le] at hx
    simp only
    rw [hf x hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hcongr]
  have hint : ∀ n ∈ Finset.Icc 1 N, IntervalIntegrable
      (fun x => c n * (conj (wellState a m x) * wellState a n x)) volume 0 a := by
    intro n _
    apply Continuous.intervalIntegrable
    unfold wellState
    fun_prop
  rw [intervalIntegral.integral_finsetSum hint]
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ∫ x in (0 : ℝ)..a, c n * (conj (wellState a m x) * wellState a n x)
        = c n * kroneckerDelta m n := by
    intro n hn
    rw [intervalIntegral.integral_const_mul]
    rw [wellState_orthonormal ha (by omega) (by simp at hn; omega)]
  rw [Finset.sum_congr rfl hterm]
  unfold kroneckerDelta
  have hmem : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm, hmN⟩
  simp only [mul_ite, mul_one, mul_zero, eq_comm (a := m)]
  rw [Finset.sum_ite_eq' (Finset.Icc 1 N) m, if_pos hmem]

/-- Griffiths Eq. (2.35) (completeness), stated in the precise mean-square sense:
every `f` that is square integrable on `[0,a]` is approximated in `L²(0,a)` by its partial
sums `∑_{n ≤ N} cₙ ψₙ` with `cₙ = ∫ ψₙ* f`. Statement only: the proof is Dirichlet's
theorem / completeness of the sine basis, which is not in Mathlib. -/
def wellCompleteness_statement (a : ℝ) : Prop :=
  ∀ f : ℝ → ℂ, IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume 0 a →
    Filter.Tendsto
      (fun N : ℕ => ∫ x in (0 : ℝ)..a,
        ‖f x - ∑ n ∈ Finset.Icc 1 N,
            (∫ y in (0 : ℝ)..a, conj (wellState a n y) * f y) * wellState a n x‖ ^ 2)
      Filter.atTop (nhds 0)

/-! ## Time dependence (Eqs. 2.38–2.39) -/

/-- Griffiths Eq. (2.30)–(2.31): `ψₙ` satisfies the time-independent Schrödinger
equation with `V = 0` and energy `Eₙ` on the whole real line (the sine function is
used on all of ℝ; the well boundary conditions are separate). -/
theorem wellState_TISE {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : a ≠ 0) (n : ℕ) :
    Quantum.TISE ħ m (fun _ => 0) (wellState a n) (energyLevel ħ m a n) := by
  intro x
  have hfun : wellState a n = fun y : ℝ =>
      ((Real.sqrt (2 / a) : ℝ) : ℂ) * ((Real.sin ((n * π / a) * y) : ℝ) : ℂ)
        + 0 * ((Real.cos ((n * π / a) * y) : ℝ) : ℂ) := by
    funext y
    simp only [wellState, zero_mul, add_zero, show ∀ z : ℝ, (n : ℝ) * π * z / a = (n * π / a) * z
      from fun z => by ring]
  have hdd : deriv (deriv (wellState a n)) x = -((n * π / a : ℝ) : ℂ) ^ 2 * wellState a n x := by
    rw [hfun, sinCos_solves]
  unfold Quantum.hamiltonian
  rw [hdd]
  have hEc : ((energyLevel ħ m a n : ℝ) : ℂ)
      = (ħ : ℂ) ^ 2 * ((n * π / a : ℝ) : ℂ) ^ 2 / (2 * m) := by
    unfold energyLevel
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    push_cast
    field_simp
  rw [hEc]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  field_simp

/-- Griffiths Eq. (2.38): the stationary states `Ψₙ(x,t) = ψₙ(x) e^{−iEₙt/ħ}` of the
infinite square well solve the time-dependent Schrödinger equation (with `V = 0`
on the well). -/
theorem wellStationary_solves {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : a ≠ 0) (n : ℕ) :
    Quantum.SchrodingerEq ħ m (fun _ _ => 0)
      (Quantum.stationaryState ħ (energyLevel ħ m a n) (wellState a n)) := by
  have hcd : ContDiff ℝ 2 (wellState a n) := by
    have hsin : ContDiff ℝ 2 (fun x : ℝ => Real.sin (n * π * x / a)) := by fun_prop
    have hc : ContDiff ℝ 2 (fun x : ℝ => ((Real.sin (n * π * x / a) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hsin
    exact contDiff_const.mul hc
  exact Quantum.stationaryState_solves hħ hcd (wellState_TISE hħ hm ha n)

/-! ## Example 2.2: the initial state `Ψ(x,0) = A x(a−x)` -/

/-- Integral `∫₀ᵃ x(a−x) sin(kx) dx` for `k ≠ 0` (a by-parts evaluation). -/
theorem integral_parab_sin {a k : ℝ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..a, x * (a - x) * Real.sin (k * x)
      = 2 * (1 - Real.cos (k * a)) / k ^ 3 - a * Real.sin (k * a) / k ^ 2 := by
  set F : ℝ → ℝ := fun y => -((a * y - y ^ 2) * Real.cos (k * y)) / k
      + ((a - 2 * y) * Real.sin (k * y)) / k ^ 2 - 2 * Real.cos (k * y) / k ^ 3 with hF
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt F (x * (a - x) * Real.sin (k * x)) x := by
    intro x _
    have hc : HasDerivAt (fun y => Real.cos (k * y)) (-Real.sin (k * x) * k) x := by
      have h := (Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id x).const_mul k)
      exact h.congr_deriv (by ring)
    have hs : HasDerivAt (fun y => Real.sin (k * y)) (Real.cos (k * x) * k) x := by
      have h := (Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id x).const_mul k)
      exact h.congr_deriv (by ring)
    have hp : HasDerivAt (fun y : ℝ => a * y - y ^ 2) (a - 2 * x) x := by
      have h1 := ((hasDerivAt_id' x).const_mul a).sub (hasDerivAt_pow 2 x)
      convert h1 using 1
      norm_num
    have hq : HasDerivAt (fun y : ℝ => a - 2 * y) (-2) x := by
      have h2 := (hasDerivAt_const x a).sub ((hasDerivAt_id' x).const_mul 2)
      convert h2 using 1
      ring
    have T1 := ((hp.mul hc).neg).div_const k
    have T2 := ((hq.mul hs)).div_const (k ^ 2)
    have T3 := (hc.const_mul 2).div_const (k ^ 3)
    have T := (T1.add T2).sub T3
    convert T using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun x : ℝ => x * (a - x) * Real.sin (k * x)) volume 0 a := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [hF]
  ring_nf
  simp

/-- The initial wave function of Example 2.2 inside the well, `Ψ(x,0) = A x(a−x)` with
`A = √(30/a⁵)` (the normalization constant found in the example). -/
def ex22Psi0 (a : ℝ) (x : ℝ) : ℂ := ((Real.sqrt (30 / a ^ 5) : ℝ) : ℂ) * ((x * (a - x) : ℝ) : ℂ)

/-- The integral `∫₀ᵃ (x(a−x))² dx = a⁵/30` used in Example 2.2 to normalize `A`. -/
theorem integral_parab_sq {a : ℝ} :
    ∫ x in (0 : ℝ)..a, (x * (a - x)) ^ 2 = a ^ 5 / 30 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun y : ℝ => a ^ 2 * y ^ 3 / 3 - a * y ^ 4 / 2 + y ^ 5 / 5)
        ((x * (a - x)) ^ 2) x := by
    intro x _
    have h := ((((hasDerivAt_pow 3 x).const_mul (a ^ 2)).div_const 3).sub
      (((hasDerivAt_pow 4 x).const_mul a).div_const 2)).add
      ((hasDerivAt_pow 5 x).div_const 5)
    exact h.congr_deriv (by push_cast; ring)
  have hint : IntervalIntegrable (fun x : ℝ => (x * (a - x)) ^ 2) volume 0 a := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Griffiths Example 2.2: the normalization `∫₀ᵃ |Ψ(x,0)|² dx = 1` with `A = √(30/a⁵)`. -/
theorem ex22_normalized {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, Complex.normSq (ex22Psi0 a x) = 1 := by
  have hfun : ∀ x : ℝ, Complex.normSq (ex22Psi0 a x) = (30 / a ^ 5) * (x * (a - x)) ^ 2 := by
    intro x
    unfold ex22Psi0
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by positivity)]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hfun x)]
  rw [intervalIntegral.integral_const_mul, integral_parab_sq]
  have ha5 : a ^ 5 ≠ 0 := pow_ne_zero 5 ha.ne'
  field_simp

/-- Griffiths Example 2.2 (Eq. 2.40 applied to `Ψ(x,0)`): the expansion coefficients
`cₙ = ∫ ψₙ* Ψ(x,0) dx = 4√15 (1 − (−1)ⁿ)/(nπ)³` for `n ≥ 1`. -/
theorem ex22_coefficient {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    ∫ x in (0 : ℝ)..a, conj (wellState a n x) * ex22Psi0 a x
      = ((4 * Real.sqrt 15 * (1 - (-1) ^ n) / (n * π) ^ 3 : ℝ) : ℂ) := by
  have hsq : Real.sqrt (2 / a) * Real.sqrt (30 / a ^ 5) = 2 * Real.sqrt 15 / a ^ 3 := by
    have h1 : Real.sqrt (2 / a) ^ 2 = 2 / a := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (30 / a ^ 5) ^ 2 = 30 / a ^ 5 := Real.sq_sqrt (by positivity)
    have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, h1, h2, div_pow, mul_pow, h15]
    field_simp
    ring
  have hfun : (fun x : ℝ => conj (wellState a n x) * ex22Psi0 a x) =
      fun x => (((Real.sqrt (2 / a) * Real.sqrt (30 / a ^ 5)) *
        (Real.sin ((n : ℝ) * π / a * x) * (x * (a - x))) : ℝ) : ℂ) := by
    funext x
    unfold wellState ex22Psi0
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, show ∀ z : ℝ, (n : ℝ) * π * z / a = (n * π / a) * z
      from fun z => by ring]
    ring
  rw [hfun, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  congr 1
  have hk : (n : ℝ) * π / a ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_ne_zero (mul_ne_zero this.ne' Real.pi_ne_zero) ha.ne'
  have hI := integral_parab_sin (a := a) hk
  have hmul : ∀ x : ℝ, Real.sin ((n : ℝ) * π / a * x) * (x * (a - x))
      = x * (a - x) * Real.sin ((n : ℝ) * π / a * x) := fun x => by ring
  simp only [hmul]
  rw [hI]
  have hka : (n : ℝ) * π / a * a = n * π := by field_simp
  rw [hka, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  rw [hsq]
  have hpow : ((n : ℝ) * π / a) ^ 3 = (n * π) ^ 3 / a ^ 3 := by rw [div_pow]
  rw [hpow]
  have hpow2 : ((n : ℝ) * π / a) ^ 2 = (n * π) ^ 2 / a ^ 2 := by rw [div_pow]
  rw [hpow2]
  have hnp : (n * π : ℝ) ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') Real.pi_ne_zero
  field_simp
  ring

/-! ## Example 2.3: energy distribution of the state of Example 2.2 -/

/-- The sum over odd integers: `∑_{j≥0} 1/(2j+1)^p = (1 − 2^{−p}) ∑_{n≥1} 1/n^p` for `p ≥ 2`. -/
theorem tsum_odd_inv_pow {p : ℕ} (hp : 2 ≤ p) :
    ∑' j : ℕ, 1 / (((2 * j + 1 : ℕ)) : ℝ) ^ p = (1 - 1 / 2 ^ p) * ∑' n : ℕ, 1 / (n : ℝ) ^ p := by
  set f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ p with hfdef
  have hS : Summable f := Real.summable_one_div_nat_pow.mpr (by omega)
  have he : ∀ j : ℕ, f (2 * j) = (1 / 2 ^ p) * f j := by
    intro j
    simp only [hfdef]
    push_cast
    rw [mul_pow]
    ring
  have hE : Summable (fun k => f (2 * k)) := by
    simp_rw [he]
    exact hS.mul_left _
  have hO : Summable (fun k => f (2 * k + 1)) :=
    hS.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun a b h => by simp only at h; omega)
  have hsum := tsum_even_add_odd hE hO
  have hEsum : ∑' k, f (2 * k) = (1 / 2 ^ p) * ∑' k, f k := by
    simp_rw [he]
    exact tsum_mul_left
  have hOdd : ∑' k, f (2 * k + 1) = ∑' j : ℕ, 1 / (((2 * j + 1 : ℕ)) : ℝ) ^ p := by
    rfl
  rw [← hOdd]
  rw [hEsum] at hsum
  linarith

/-- The value `∑_{n≥1} 1/n⁶ = π⁶/945` (from Mathlib's `hasSum_zeta_nat` with `B₆ = 1/42`). -/
theorem tsum_inv_pow_six : ∑' n : ℕ, 1 / (n : ℝ) ^ 6 = π ^ 6 / 945 := by
  have hb5 : bernoulli' 5 = 0 := by
    rw [bernoulli'_def]
    simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
      bernoulli'_four, Nat.choose]
    norm_num
  have hb6 : bernoulli' 6 = 1 / 42 := by
    rw [bernoulli'_def]
    simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
      bernoulli'_four, hb5, Nat.choose]
    norm_num
  have h := hasSum_zeta_nat (k := 3) (by norm_num)
  rw [h.tsum_eq]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num : (2 * 3 : ℕ) ≠ 1), hb6]
  norm_num
  ring

/-- The expansion coefficient `cₙ` of Example 2.2 as a real number (`cₙ = 4√15(1−(−1)ⁿ)/(nπ)³`). -/
def ex22CoeffR (n : ℕ) : ℝ := 4 * Real.sqrt 15 * (1 - (-1) ^ n) / (n * π) ^ 3

/-- For odd `n = 2j+1`: `|cₙ|² = (960/π⁶) · 1/n⁶` (since `(8√15)² = 960`). -/
theorem ex22CoeffR_sq_odd (j : ℕ) :
    (ex22CoeffR (2 * j + 1)) ^ 2 = (960 / π ^ 6) * (1 / (((2 * j + 1 : ℕ)) : ℝ) ^ 6) := by
  have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hneg : ((-1 : ℝ)) ^ (2 * j + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  unfold ex22CoeffR
  rw [hneg]
  push_cast
  field_simp
  rw [show (Real.sqrt 15) ^ 2 = 15 from h15]
  ring

/-- Griffiths Example 2.3, normalization check (Eq. 2.20): `∑_n |cₙ|² = 1` over the odd `n`
(the even coefficients vanish). -/
theorem ex23_normalization : ∑' j : ℕ, (ex22CoeffR (2 * j + 1)) ^ 2 = 1 := by
  simp_rw [ex22CoeffR_sq_odd]
  rw [tsum_mul_left, tsum_odd_inv_pow (p := 6) (by norm_num), tsum_inv_pow_six]
  have hpi : π ^ 6 ≠ 0 := pow_ne_zero 6 Real.pi_ne_zero
  field_simp
  norm_num

/-- Griffiths Example 2.3: the expectation value of the energy `⟨H⟩ = ∑ |cₙ|² Eₙ = 5ħ²/(ma²)`
(Eq. 2.21). -/
theorem ex23_expectation_energy {ħ m a : ℝ} (hm : m ≠ 0) (ha : a ≠ 0) :
    ∑' j : ℕ, (ex22CoeffR (2 * j + 1)) ^ 2 * energyLevel ħ m a (2 * j + 1) = 5 * ħ ^ 2 / (m * a ^ 2) := by
  have hterm : ∀ j : ℕ, (ex22CoeffR (2 * j + 1)) ^ 2 * energyLevel ħ m a (2 * j + 1)
      = (480 * ħ ^ 2 / (π ^ 4 * m * a ^ 2)) * (1 / (((2 * j + 1 : ℕ)) : ℝ) ^ 4) := by
    intro j
    rw [ex22CoeffR_sq_odd]
    unfold energyLevel
    have hpi : π ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_odd_inv_pow (p := 4) (by norm_num), hasSum_zeta_four.tsum_eq]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num
  ring

/-- Griffiths Example 2.3: `|c₁|² = (8√15/π³)² = 960/π⁶ ≈ 0.998555`. -/
theorem ex23_c1_sq : (ex22CoeffR 1) ^ 2 = 960 / π ^ 6 := by
  have h := ex22CoeffR_sq_odd 0
  simp only [Nat.mul_zero, zero_add, Nat.cast_one, one_pow, div_one] at h
  rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, h]
  norm_num

/-- Griffiths Example 2.3, numerical value: `0.998555 < |c₁|² < 0.998556`. -/
theorem ex23_c1_sq_bounds : (0.998555 : ℝ) < (ex22CoeffR 1) ^ 2 ∧ (ex22CoeffR 1) ^ 2 < 0.998556 := by
  rw [ex23_c1_sq]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    have hu := pow_le_pow_left₀ (le_of_lt Real.pi_pos) h2.le 6
    norm_num at hu
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by positivity) h1.le 6]

/-! ## Problem 2.3: no acceptable solution for `E ≤ 0` -/

/-- Auxiliary (Sturm-type) lemma: a real solution of `u'' = c u` with `c ≥ 0` on `(0,a)`
vanishing at both ends vanishes on `[0,a]`. (Proof: with `G = u²`, `F = u u'` one has
`G' = 2F` and `F' = u'² + c u² ≥ 0`; Rolle gives `ξ` with `F ξ = 0`, and monotonicity of `G`
on each side of `ξ` gives `G ≤ 0`.) -/
theorem sturm_real_zero {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (u : ℝ → ℝ)
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hode : ∀ x ∈ Ioo 0 a, deriv (deriv u) x = c * u x) (h0 : u 0 = 0) (ha0 : u a = 0) :
    ∀ x ∈ Icc (0 : ℝ) a, u x = 0 := by
  set G : ℝ → ℝ := fun x => u x * u x with hGdef
  set F : ℝ → ℝ := fun x => u x * deriv u x with hFdef
  have hGd : ∀ x, HasDerivAt G (2 * F x) x := by
    intro x
    have h := (hu x).hasDerivAt.mul (hu x).hasDerivAt
    exact h.congr_deriv (by simp only [hFdef]; ring)
  have hGdiff : Differentiable ℝ G := fun x => (hGd x).differentiableAt
  have hFdiff : Differentiable ℝ F := hu.mul hu'
  have hFd : ∀ x ∈ Ioo 0 a, HasDerivAt F (deriv u x ^ 2 + u x * (c * u x)) x := by
    intro x hx
    have h := (hu x).hasDerivAt.mul (hu' x).hasDerivAt
    exact h.congr_deriv (by rw [hode x hx]; ring)
  have hFnonneg : ∀ x ∈ Ioo 0 a, 0 ≤ deriv F x := by
    intro x hx
    rw [(hFd x hx).deriv]
    have := mul_nonneg hc (mul_self_nonneg (u x))
    nlinarith [sq_nonneg (deriv u x)]
  have hFmono : MonotoneOn F (Icc 0 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 a) hFdiff.continuous.continuousOn
      hFdiff.differentiableOn
    intro x hx
    rw [interior_Icc] at hx
    exact hFnonneg x hx
  have hG0 : G 0 = G a := by simp [hGdef, h0, ha0]
  obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero ha hGdiff.continuous.continuousOn hG0
    (fun x _ => hGd x)
  have hFξ : F ξ = 0 := by
    have : 2 * F ξ = 0 := hξ0
    linarith
  have hξI : ξ ∈ Icc (0 : ℝ) a := ⟨hξ.1.le, hξ.2.le⟩
  -- on [0, ξ], G is antitone and G 0 = 0, so G ≤ 0
  have hleft : ∀ x ∈ Icc (0 : ℝ) ξ, G x ≤ 0 := by
    have hanti : AntitoneOn G (Icc 0 ξ) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 ξ) hGdiff.continuous.continuousOn
        hGdiff.differentiableOn
      intro y hy
      rw [interior_Icc] at hy
      rw [(hGd y).deriv]
      have hyF : F y ≤ F ξ := hFmono ⟨hy.1.le, hy.2.le.trans hξ.2.le⟩ hξI hy.2.le
      linarith
    intro x hx
    have := hanti ⟨le_refl 0, hξ.1.le⟩ hx hx.1
    simp only [hGdef, h0, mul_zero] at this
    simpa [hGdef, h0] using this
  -- on [ξ, a], G is monotone and G a = 0, so G ≤ 0
  have hright : ∀ x ∈ Icc ξ a, G x ≤ 0 := by
    have hmono : MonotoneOn G (Icc ξ a) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ξ a) hGdiff.continuous.continuousOn
        hGdiff.differentiableOn
      intro y hy
      rw [interior_Icc] at hy
      rw [(hGd y).deriv]
      have hyF : F ξ ≤ F y := hFmono hξI ⟨hy.1.le.trans' hξ.1.le, hy.2.le⟩ hy.1.le
      linarith
    intro x hx
    have := hmono hx ⟨hξI.2, le_refl a⟩ hx.2
    simpa [hGdef, ha0] using this
  intro x hx
  have hGx : G x ≤ 0 := by
    by_cases hxξ : x ≤ ξ
    · exact hleft x ⟨hx.1, hxξ⟩
    · exact hright x ⟨(le_of_lt (not_le.mp hxξ)), hx.2⟩
  have hsq : u x * u x = 0 := le_antisymm hGx (mul_self_nonneg (u x))
  exact mul_self_eq_zero.mp hsq

/-- Real part of a complex derivative (for a function `ℝ → ℂ`). -/
theorem hasDerivAt_re_of {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y).re) f'.re x := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

/-- Imaginary part of a complex derivative (for a function `ℝ → ℂ`). -/
theorem hasDerivAt_im_of {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y).im) f'.im x := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

/-- Griffiths Problem 2.3: there is no acceptable (normalizable, i.e. vanishing at the walls)
solution of the time-independent Schrödinger equation inside the infinite well with
`E ≤ 0`: any `ψ` satisfying `InsideTISE` with `ψ(0) = ψ(a) = 0` is identically zero on
`[0,a]`. -/
theorem problem2_3 {ħ m a E : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m) (ha : 0 < a) (hE : E ≤ 0)
    (ψ : ℝ → ℂ) (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ))
    (hTISE : InsideTISE ħ m a E ψ) (h0 : ψ 0 = 0) (ha0 : ψ a = 0) :
    ∀ x ∈ Icc (0 : ℝ) a, ψ x = 0 := by
  set c : ℝ := -(2 * m * E / ħ ^ 2) with hcdef
  have hc : 0 ≤ c := by
    have : 2 * m * E / ħ ^ 2 ≤ 0 := by
      have hpos : 0 ≤ 2 * m := by linarith
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpos hE) (sq_nonneg ħ)
    linarith
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hode : ∀ x ∈ Ioo 0 a, deriv (deriv ψ) x = (c : ℂ) * ψ x := by
    intro x hx
    have h := hTISE x hx
    unfold Quantum.hamiltonian at h
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
    have hD : deriv (deriv ψ) x = (-(2 * (m : ℂ)) / (ħ : ℂ) ^ 2) *
        (-((ħ : ℂ) ^ 2 / (2 * m)) * deriv (deriv ψ) x) := by
      field_simp
    rw [hD, h, hcdef]
    push_cast
    field_simp
  have hu : Differentiable ℝ (fun y => (ψ y).re) := fun y =>
    (hasDerivAt_re_of (hψ y).hasDerivAt).differentiableAt
  have hv : Differentiable ℝ (fun y => (ψ y).im) := fun y =>
    (hasDerivAt_im_of (hψ y).hasDerivAt).differentiableAt
  have hdu : deriv (fun y => (ψ y).re) = fun y => (deriv ψ y).re := by
    funext y
    exact (hasDerivAt_re_of (hψ y).hasDerivAt).deriv
  have hdv : deriv (fun y => (ψ y).im) = fun y => (deriv ψ y).im := by
    funext y
    exact (hasDerivAt_im_of (hψ y).hasDerivAt).deriv
  have hu' : Differentiable ℝ (deriv (fun y => (ψ y).re)) := by
    rw [hdu]
    exact fun y => (hasDerivAt_re_of (hψ' y).hasDerivAt).differentiableAt
  have hv' : Differentiable ℝ (deriv (fun y => (ψ y).im)) := by
    rw [hdv]
    exact fun y => (hasDerivAt_im_of (hψ' y).hasDerivAt).differentiableAt
  have hodeu : ∀ x ∈ Ioo 0 a, deriv (deriv (fun y => (ψ y).re)) x = c * (fun y => (ψ y).re) x := by
    intro x hx
    rw [hdu, (hasDerivAt_re_of (hψ' x).hasDerivAt).deriv]
    have := congrArg Complex.re (hode x hx)
    simpa [Complex.re_ofReal_mul] using this
  have hodev : ∀ x ∈ Ioo 0 a, deriv (deriv (fun y => (ψ y).im)) x = c * (fun y => (ψ y).im) x := by
    intro x hx
    rw [hdv, (hasDerivAt_im_of (hψ' x).hasDerivAt).deriv]
    have := congrArg Complex.im (hode x hx)
    simpa [Complex.im_ofReal_mul] using this
  have hre := sturm_real_zero hc ha (fun y => (ψ y).re) hu hu' hodeu
    (by simp [h0]) (by simp [ha0])
  have him := sturm_real_zero hc ha (fun y => (ψ y).im) hv hv' hodev
    (by simp [h0]) (by simp [ha0])
  intro x hx
  apply Complex.ext
  · simpa using hre x hx
  · simpa using him x hx

/-! ## Problem 2.4: expectation values in the stationary states -/

/-- `|ψₙ(x)|² = (2/a) sin²(nπx/a)` (inside the well). -/
theorem normSq_wellState (a : ℝ) (ha : 0 < a) (n : ℕ) (x : ℝ) :
    Complex.normSq (wellState a n x) = (2 / a) * Real.sin (n * π * x / a) ^ 2 := by
  unfold wellState
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by positivity)]
  ring

/-- `∫₀ᵃ x sin²(kx) dx = a²/4` when `k a = nπ` (Problem 2.4 input). -/
theorem integral_x_sin_sq {a k : ℝ} (hk : k ≠ 0) {n : ℕ} (hka : k * a = n * π) :
    ∫ x in (0 : ℝ)..a, x * Real.sin (k * x) ^ 2 = a ^ 2 / 4 := by
  have hk1 : k * k⁻¹ = 1 := mul_inv_cancel₀ hk
  set F : ℝ → ℝ := fun y => y ^ 2 / 4 - y * Real.sin (2 * k * y) * (4 * k)⁻¹
    - Real.cos (2 * k * y) * (8 * k ^ 2)⁻¹ with hF
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt F (x * Real.sin (k * x) ^ 2) x := by
    intro x _
    have hs1 : HasDerivAt (fun y : ℝ => Real.sin (2 * k * y)) (Real.cos (2 * k * x) * (2 * k)) x := by
      have h := (Real.hasDerivAt_sin (2 * k * x)).comp x ((hasDerivAt_id' x).const_mul (2 * k))
      exact h.congr_deriv (by ring)
    have hc1 : HasDerivAt (fun y : ℝ => Real.cos (2 * k * y)) (-Real.sin (2 * k * x) * (2 * k)) x := by
      have h := (Real.hasDerivAt_cos (2 * k * x)).comp x ((hasDerivAt_id' x).const_mul (2 * k))
      exact h.congr_deriv (by ring)
    have hp : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (x / 2) x := by
      have h := (hasDerivAt_pow 2 x).div_const 4
      exact h.congr_deriv (by push_cast; ring)
    have hq : HasDerivAt (fun y : ℝ => y * Real.sin (2 * k * y) * (4 * k)⁻¹)
        ((1 * Real.sin (2 * k * x) + x * (Real.cos (2 * k * x) * (2 * k))) * (4 * k)⁻¹) x :=
      (((hasDerivAt_id' x).mul hs1)).mul_const _
    have hr : HasDerivAt (fun y : ℝ => Real.cos (2 * k * y) * (8 * k ^ 2)⁻¹)
        (-Real.sin (2 * k * x) * (2 * k) * (8 * k ^ 2)⁻¹) x :=
      hc1.mul_const _
    have T := (hp.sub hq).sub hr
    refine T.congr_deriv ?_
    have hc2 : Real.cos (2 * k * x) = 2 * Real.cos (k * x) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    have hsin := Real.sin_sq (k * x)
    linear_combination (-(x * Real.cos (2 * k * x)) / 2 + Real.sin (2 * k * x) * k⁻¹ / 4) * hk1
      + (-(x / 2)) * hc2 + (-x) * hsin
  have hint : IntervalIntegrable (fun x : ℝ => x * Real.sin (k * x) ^ 2) volume 0 a := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h2ka : 2 * k * a = ((2 * n : ℕ) : ℝ) * π := by
    push_cast
    linear_combination 2 * hka
  have hsA : Real.sin (2 * k * a) = 0 := by
    rw [h2ka, Real.sin_nat_mul_pi]
  have hcA : Real.cos (2 * k * a) = 1 := by
    rw [h2ka, Real.cos_nat_mul_pi, pow_mul]
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [hF]
  rw [hsA, hcA]
  simp

/-- `∫₀ᵃ x² sin²(kx) dx = a³/6 − a/(4k²)` when `k a = nπ`. -/
theorem integral_x2_sin_sq {a k : ℝ} (hk : k ≠ 0) {n : ℕ} (hka : k * a = n * π) :
    ∫ x in (0 : ℝ)..a, x ^ 2 * Real.sin (k * x) ^ 2 = a ^ 3 / 6 - a / (4 * k ^ 2) := by
  have hk1 : k * k⁻¹ = 1 := mul_inv_cancel₀ hk
  set H : ℝ → ℝ := fun y => y ^ 3 / 6 - y ^ 2 * Real.sin (2 * k * y) * (4 * k)⁻¹
    - y * Real.cos (2 * k * y) * (4 * k ^ 2)⁻¹ + Real.sin (2 * k * y) * (8 * k ^ 3)⁻¹ with hH
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt H (x ^ 2 * Real.sin (k * x) ^ 2) x := by
    intro x _
    have hs1 : HasDerivAt (fun y : ℝ => Real.sin (2 * k * y)) (Real.cos (2 * k * x) * (2 * k)) x := by
      have h := (Real.hasDerivAt_sin (2 * k * x)).comp x ((hasDerivAt_id' x).const_mul (2 * k))
      exact h.congr_deriv (by ring)
    have hc1 : HasDerivAt (fun y : ℝ => Real.cos (2 * k * y)) (-Real.sin (2 * k * x) * (2 * k)) x := by
      have h := (Real.hasDerivAt_cos (2 * k * x)).comp x ((hasDerivAt_id' x).const_mul (2 * k))
      exact h.congr_deriv (by ring)
    have hp : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x := by
      have h := (hasDerivAt_pow 3 x).div_const 6
      exact h.congr_deriv (by push_cast; ring)
    have hq : HasDerivAt (fun y : ℝ => y ^ 2 * Real.sin (2 * k * y) * (4 * k)⁻¹)
        ((2 * x * Real.sin (2 * k * x) + x ^ 2 * (Real.cos (2 * k * x) * (2 * k))) * (4 * k)⁻¹) x := by
      have h := (((hasDerivAt_pow 2 x).mul hs1)).mul_const (4 * k)⁻¹
      exact h.congr_deriv (by push_cast; ring)
    have hr : HasDerivAt (fun y : ℝ => y * Real.cos (2 * k * y) * (4 * k ^ 2)⁻¹)
        ((1 * Real.cos (2 * k * x) + x * (-Real.sin (2 * k * x) * (2 * k))) * (4 * k ^ 2)⁻¹) x := by
      have h := (((hasDerivAt_id' x).mul hc1)).mul_const (4 * k ^ 2)⁻¹
      exact h.congr_deriv (by ring)
    have ht : HasDerivAt (fun y : ℝ => Real.sin (2 * k * y) * (8 * k ^ 3)⁻¹)
        (Real.cos (2 * k * x) * (2 * k) * (8 * k ^ 3)⁻¹) x := hs1.mul_const _
    have T := ((hp.sub hq).sub hr).add ht
    refine T.congr_deriv ?_
    have hc2 : Real.cos (2 * k * x) = 2 * Real.cos (k * x) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    have hsin := Real.sin_sq (k * x)
    linear_combination (-(x ^ 2) * Real.cos (2 * k * x) / 2 + x * Real.sin (2 * k * x) * k⁻¹ / 2
      + Real.cos (2 * k * x) * k⁻¹ ^ 2 / 4) * hk1
      + (-(x ^ 2 / 2)) * hc2 + (-(x ^ 2)) * hsin
  have hint : IntervalIntegrable (fun x : ℝ => x ^ 2 * Real.sin (k * x) ^ 2) volume 0 a := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h2ka : 2 * k * a = ((2 * n : ℕ) : ℝ) * π := by
    push_cast
    linear_combination 2 * hka
  have hsA : Real.sin (2 * k * a) = 0 := by
    rw [h2ka, Real.sin_nat_mul_pi]
  have hcA : Real.cos (2 * k * a) = 1 := by
    rw [h2ka, Real.cos_nat_mul_pi, pow_mul]
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [hH]
  rw [hsA, hcA]
  simp
  ring

/-- `∫₀ᵃ sin(kx) cos(kx) dx = 0` when `k a = nπ`. -/
theorem integral_sin_mul_cos {a k : ℝ} (hk : k ≠ 0) {n : ℕ} (hka : k * a = n * π) :
    ∫ x in (0 : ℝ)..a, Real.sin (k * x) * Real.cos (k * x) = 0 := by
  have hk1 : k * k⁻¹ = 1 := mul_inv_cancel₀ hk
  set K : ℝ → ℝ := fun y => Real.sin (k * y) ^ 2 * (2 * k)⁻¹ with hK
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt K (Real.sin (k * x) * Real.cos (k * x)) x := by
    intro x _
    have hs : HasDerivAt (fun y : ℝ => Real.sin (k * y)) (Real.cos (k * x) * k) x := by
      have h := (Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id' x).const_mul k)
      exact h.congr_deriv (by ring)
    have h := (hs.pow 2).mul_const (2 * k)⁻¹
    refine h.congr_deriv ?_
    push_cast
    linear_combination (Real.sin (k * x) * Real.cos (k * x)) * hk1
  have hint : IntervalIntegrable (fun x : ℝ => Real.sin (k * x) * Real.cos (k * x)) volume 0 a := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hsA : Real.sin (k * a) = 0 := by
    rw [hka, Real.sin_nat_mul_pi]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [hK]
  rw [hsA]
  simp

theorem sin_arg_eq (a : ℝ) (n : ℕ) (x : ℝ) : (n : ℝ) * π * x / a = (n * π / a) * x := by ring

/-- Griffiths Problem 2.4: `⟨x⟩ = a/2` in the `n`th stationary state. -/
theorem problem2_4_meanX {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    ∫ x in (0 : ℝ)..a, x * Complex.normSq (wellState a n x) = a / 2 := by
  have hk : (n : ℝ) * π / a ≠ 0 :=
    div_ne_zero (mul_ne_zero (by exact_mod_cast hn.ne') Real.pi_ne_zero) ha.ne'
  have hka : (n : ℝ) * π / a * a = n * π := by field_simp
  have hfun : ∀ x : ℝ, x * Complex.normSq (wellState a n x)
      = (2 / a) * (x * Real.sin ((n : ℝ) * π / a * x) ^ 2) := by
    intro x
    rw [normSq_wellState a ha n x, sin_arg_eq]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hfun x), intervalIntegral.integral_const_mul,
    integral_x_sin_sq hk hka]
  field_simp
  norm_num

/-- Griffiths Problem 2.4: `⟨x²⟩ = a²/3 − a²/(2n²π²)` in the `n`th stationary state. -/
theorem problem2_4_meanX2 {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    ∫ x in (0 : ℝ)..a, x ^ 2 * Complex.normSq (wellState a n x)
      = a ^ 2 / 3 - a ^ 2 / (2 * n ^ 2 * π ^ 2) := by
  have hk : (n : ℝ) * π / a ≠ 0 :=
    div_ne_zero (mul_ne_zero (by exact_mod_cast hn.ne') Real.pi_ne_zero) ha.ne'
  have hka : (n : ℝ) * π / a * a = n * π := by field_simp
  have hfun : ∀ x : ℝ, x ^ 2 * Complex.normSq (wellState a n x)
      = (2 / a) * (x ^ 2 * Real.sin ((n : ℝ) * π / a * x) ^ 2) := by
    intro x
    rw [normSq_wellState a ha n x, sin_arg_eq]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hfun x), intervalIntegral.integral_const_mul,
    integral_x2_sin_sq hk hka]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

/-- The derivative of the stationary state: `ψₙ'(x) = √(2/a) (nπ/a) cos(nπx/a)`. -/
theorem wellState_hasDerivAt (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (wellState a n)
      (((Real.sqrt (2 / a) : ℝ) : ℂ) * (((n * π / a) * Real.cos ((n * π / a) * x) : ℝ) : ℂ)) x := by
  have hs : HasDerivAt (fun y : ℝ => ((Real.sin ((n * π / a) * y) : ℝ) : ℂ))
      ((((n * π / a) * Real.cos ((n * π / a) * x)) : ℝ) : ℂ) x := by
    have h := ((Real.hasDerivAt_sin ((n * π / a) * x)).comp x
      ((hasDerivAt_id' x).const_mul (n * π / a))).ofReal_comp
    exact h.congr_deriv (by congr 1; ring)
  have hfun : wellState a n = fun y : ℝ =>
      ((Real.sqrt (2 / a) : ℝ) : ℂ) * ((Real.sin ((n * π / a) * y) : ℝ) : ℂ) := by
    funext y
    unfold wellState
    rw [sin_arg_eq]
  rw [hfun]
  exact hs.const_mul _

/-- The momentum operator on a stationary state: `p̂ ψₙ = −iħ ψₙ'`. -/
theorem pOp_wellState (ħ a : ℝ) (n : ℕ) (x : ℝ) :
    Quantum.pOp ħ (wellState a n) x
      = (-I * ħ) * (((Real.sqrt (2 / a) : ℝ) : ℂ) * (((n * π / a) * Real.cos ((n * π / a) * x) : ℝ) : ℂ)) := by
  unfold Quantum.pOp
  rw [(wellState_hasDerivAt a n x).deriv]

/-- Griffiths Problem 2.4: `⟨p⟩ = 0` in the `n`th stationary state. -/
theorem problem2_4_meanP {ħ a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    ∫ x in (0 : ℝ)..a, conj (wellState a n x) * Quantum.pOp ħ (wellState a n) x = 0 := by
  have hk : (n : ℝ) * π / a ≠ 0 :=
    div_ne_zero (mul_ne_zero (by exact_mod_cast hn.ne') Real.pi_ne_zero) ha.ne'
  have hr : Real.sqrt (2 / a) * Real.sqrt (2 / a) = 2 / a := Real.mul_self_sqrt (by positivity)
  have hfun : ∀ x : ℝ, conj (wellState a n x) * Quantum.pOp ħ (wellState a n) x
      = (-I * ħ) * ((((2 / a) * ((n * π / a)) * (Real.sin ((n * π / a) * x) * Real.cos ((n * π / a) * x))) : ℝ) : ℂ) := by
    intro x
    rw [pOp_wellState]
    unfold wellState
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, sin_arg_eq]
    have hr' : ((Real.sqrt (2 / a) : ℝ) : ℂ) * ((Real.sqrt (2 / a) : ℝ) : ℂ) = ((2 / a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hr]
    linear_combination ((-I * ħ) * ((Real.sin ((n * π / a) * x) : ℂ) * ((n * π / a : ℝ) : ℂ) * (Real.cos ((n * π / a) * x) : ℂ))) * hr'
  have hka : (n : ℝ) * π / a * a = n * π := by field_simp
  rw [intervalIntegral.integral_congr (fun x _ => hfun x), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    integral_sin_mul_cos hk hka]
  simp

/-- `p̂² ψₙ = ħ²(nπ/a)² ψₙ` (since `ψₙ'' = −(nπ/a)² ψₙ`). -/
theorem pOp_pOp_wellState (ħ a : ℝ) (n : ℕ) (x : ℝ) :
    Quantum.pOp ħ (Quantum.pOp ħ (wellState a n)) x
      = (ħ : ℂ) ^ 2 * ((n * π / a : ℝ) : ℂ) ^ 2 * wellState a n x := by
  have hfun : Quantum.pOp ħ (wellState a n)
      = fun y => (-I * ħ) * (((Real.sqrt (2 / a) : ℝ) : ℂ)
          * (((n * π / a) * Real.cos ((n * π / a) * y) : ℝ) : ℂ)) := by
    funext y
    exact pOp_wellState ħ a n y
  have hc : HasDerivAt (fun y : ℝ => (((n * π / a) * Real.cos ((n * π / a) * y) : ℝ) : ℂ))
      ((((n * π / a) * (-((n * π / a) * Real.sin ((n * π / a) * x)))) : ℝ) : ℂ) x := by
    have h := (((Real.hasDerivAt_cos ((n * π / a) * x)).comp x
      ((hasDerivAt_id' x).const_mul (n * π / a)))).const_mul (n * π / a) |>.ofReal_comp
    exact h.congr_deriv (by congr 1; ring)
  have hd : HasDerivAt (Quantum.pOp ħ (wellState a n))
      ((-I * ħ) * (((Real.sqrt (2 / a) : ℝ) : ℂ)
        * ((((n * π / a) * (-((n * π / a) * Real.sin ((n * π / a) * x)))) : ℝ) : ℂ))) x := by
    rw [hfun]
    exact (hc.const_mul (((Real.sqrt (2 / a) : ℝ) : ℂ))).const_mul (-I * ħ)
  show -I * (ħ : ℂ) * deriv (Quantum.pOp ħ (wellState a n)) x = _
  rw [hd.deriv]
  have hsin : wellState a n x = ((Real.sqrt (2 / a) : ℝ) : ℂ) * ((Real.sin ((n * π / a) * x) : ℝ) : ℂ) := by
    unfold wellState
    rw [sin_arg_eq]
  rw [hsin]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg]
  linear_combination (-(((Real.sqrt (2 / a) : ℝ) : ℂ) * ((Real.sin ((n * π / a) * x) : ℝ) : ℂ))
    * (ħ : ℂ) ^ 2 * ((n * π / a : ℝ) : ℂ) ^ 2) * I_sq

/-- Griffiths Problem 2.4: `⟨p²⟩ = n²π²ħ²/a²` in the `n`th stationary state. -/
theorem problem2_4_meanP2 {ħ a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    ∫ x in (0 : ℝ)..a, conj (wellState a n x) * Quantum.pOp ħ (Quantum.pOp ħ (wellState a n)) x
      = ((ħ * (n * π / a)) ^ 2 : ℝ) := by
  have hfun : ∀ x : ℝ, conj (wellState a n x) * Quantum.pOp ħ (Quantum.pOp ħ (wellState a n)) x
      = ((ħ : ℂ) ^ 2 * ((n * π / a : ℝ) : ℂ) ^ 2) * (conj (wellState a n x) * wellState a n x) := by
    intro x
    rw [pOp_pOp_wellState]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hfun x), intervalIntegral.integral_const_mul,
    wellState_orthonormal ha hn hn]
  unfold kroneckerDelta
  simp only [if_true, mul_one]
  push_cast
  ring

/-- Standard deviation `σₓ` in the `n`th stationary state (Problem 2.4). -/
noncomputable def sigmaX (a : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((∫ x in (0 : ℝ)..a, x ^ 2 * Complex.normSq (wellState a n x))
    - (∫ x in (0 : ℝ)..a, x * Complex.normSq (wellState a n x)) ^ 2)

/-- Standard deviation `σₚ` in the `n`th stationary state (Problem 2.4). -/
noncomputable def sigmaP (ħ a : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((∫ x in (0 : ℝ)..a, conj (wellState a n x) * Quantum.pOp ħ (Quantum.pOp ħ (wellState a n)) x).re
    - (∫ x in (0 : ℝ)..a, conj (wellState a n x) * Quantum.pOp ħ (wellState a n) x).re ^ 2)

/-- Griffiths Problem 2.4: `σₓ² = a²(1/12 − 1/(2n²π²))` in the `n`th stationary state. -/
theorem problem2_4_sigmaX_sq {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    sigmaX a n ^ 2 = a ^ 2 * (1 / 12 - 1 / (2 * (n ^ 2 * π ^ 2))) := by
  have ht : (9 : ℝ) ≤ (n : ℝ) ^ 2 * π ^ 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpi := Real.pi_gt_three
    nlinarith [sq_nonneg ((n : ℝ) - 1), mul_le_mul hn1 hn1 zero_le_one (by linarith)]
  have hv : 0 ≤ a ^ 2 * (1 / 12 - 1 / (2 * (n ^ 2 * π ^ 2))) := by
    have h1 : 1 / (2 * (n ^ 2 * π ^ 2)) ≤ 1 / 12 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    exact mul_nonneg (sq_nonneg a) (by linarith)
  unfold sigmaX
  rw [problem2_4_meanX2 ha hn, problem2_4_meanX ha hn]
  rw [show a ^ 2 / 3 - a ^ 2 / (2 * (n : ℝ) ^ 2 * π ^ 2) - (a / 2) ^ 2
      = a ^ 2 * (1 / 12 - 1 / (2 * ((n : ℝ) ^ 2 * π ^ 2))) by ring]
  exact Real.sq_sqrt hv

/-- Griffiths Problem 2.4: `σₚ = nπħ/a` in the `n`th stationary state. -/
theorem problem2_4_sigmaP {ħ a : ℝ} (hħ : 0 < ħ) (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    sigmaP ħ a n = n * π * ħ / a := by
  unfold sigmaP
  rw [problem2_4_meanP2 ha hn, problem2_4_meanP ha hn]
  have hnn : 0 ≤ (n : ℝ) * π * ħ / a := by positivity
  have hsq : ((ħ * (n * π / a) : ℝ) : ℂ).re ^ 2 = (ħ * (n * π / a)) ^ 2 := by simp
  simp only [Complex.ofReal_re, zero_re]
  rw [show (ħ * ((n : ℝ) * π / a)) ^ 2 - (0 : ℝ) ^ 2 = (n * π * ħ / a) ^ 2 by ring,
    Real.sqrt_sq hnn]

/-- Griffiths Problem 2.4: `(σₓ σₚ)² = ħ²(n²π²/12 − 1/2)`. -/
theorem problem2_4_uncertainty_sq {ħ a : ℝ} (hħ : 0 < ħ) (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    (sigmaX a n * sigmaP ħ a n) ^ 2 = ħ ^ 2 * ((n : ℝ) ^ 2 * π ^ 2 / 12 - 1 / 2) := by
  rw [mul_pow, problem2_4_sigmaX_sq ha hn, problem2_4_sigmaP hħ ha hn]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha0 : a ≠ 0 := ha.ne'
  field_simp

/-- Griffiths Problem 2.4: the uncertainty principle `σₓ σₚ ≥ ħ/2` holds in every
stationary state. -/
theorem problem2_4_uncertainty {ħ a : ℝ} (hħ : 0 < ħ) (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    ħ / 2 ≤ sigmaX a n * sigmaP ħ a n := by
  have hnn : 0 ≤ sigmaX a n * sigmaP ħ a n := by
    unfold sigmaX sigmaP
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq := problem2_4_uncertainty_sq hħ ha hn
  have hpi := Real.pi_gt_three
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h2 : (9 : ℝ) ≤ π ^ 2 := by nlinarith
  have hn2 : (9 : ℝ) ≤ (n : ℝ) ^ 2 * π ^ 2 := by
    nlinarith [mul_le_mul h1 h2 (by norm_num) (by positivity)]
  rw [← pow_le_pow_iff_left₀ (by positivity) hnn (two_ne_zero)]
  rw [hsq]
  have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * π ^ 2 / 12 - 1 / 2 - 1 / 4 := by linarith
  have h4 : (ħ / 2) ^ 2 = ħ ^ 2 * (1 / 4) := by ring
  rw [h4]
  nlinarith [mul_nonneg (sq_nonneg ħ) h3]

/-- Griffiths Problem 2.4: the state that comes closest to the uncertainty limit is `n = 1`:
`σₓσₚ` increases with `n`. -/
theorem problem2_4_closest_state {ħ a : ℝ} (hħ : 0 < ħ) (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    sigmaX a 1 * sigmaP ħ a 1 ≤ sigmaX a n * sigmaP ħ a n := by
  have hnn1 : 0 ≤ sigmaX a 1 * sigmaP ħ a 1 := by
    unfold sigmaX sigmaP
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hnnn : 0 ≤ sigmaX a n * sigmaP ħ a n := by
    unfold sigmaX sigmaP
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← pow_le_pow_iff_left₀ hnn1 hnnn two_ne_zero]
  rw [problem2_4_uncertainty_sq hħ ha (by norm_num : 0 < 1),
    problem2_4_uncertainty_sq hħ ha hn]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have h3 : (1 : ℝ) * π ^ 2 ≤ (n : ℝ) ^ 2 * π ^ 2 := by
    rw [one_mul]
    exact le_mul_of_one_le_left (sq_nonneg π) hn1
  have hħ2 : 0 ≤ ħ ^ 2 := sq_nonneg ħ
  have h4 := mul_le_mul_of_nonneg_left (show (1 : ℝ) * π ^ 2 / 12 - 1 / 2
      ≤ (n : ℝ) ^ 2 * π ^ 2 / 12 - 1 / 2 by linarith) hħ2
  have h5 : ((1 : ℕ) : ℝ) ^ 2 * π ^ 2 / 12 - 1 / 2 = (1 : ℝ) * π ^ 2 / 12 - 1 / 2 := by
    norm_num
  rw [h5]
  linarith

/-! ## Problems 2.8 and 2.9 -/

/-- The derivative of the Example 2.2 initial state: `Ψ(x,0)' = A(a − 2x)`. -/
theorem ex22Psi0_hasDerivAt (a y : ℝ) :
    HasDerivAt (ex22Psi0 a) (((Real.sqrt (30 / a ^ 5) : ℝ) : ℂ) * ((a - 2 * y : ℝ) : ℂ)) y := by
  have hp : HasDerivAt (fun z : ℝ => z * (a - z)) (a - 2 * y) y := by
    have h := (hasDerivAt_id' y).mul ((hasDerivAt_const y a).sub (hasDerivAt_id' y))
    exact h.congr_deriv (by simp only [Pi.sub_apply, Pi.mul_apply]; ring)
  have h := (hp.ofReal_comp).const_mul ((Real.sqrt (30 / a ^ 5) : ℝ) : ℂ)
  exact h

/-- `d²/dx²` of the Example 2.2 initial state is `−2A` (with `A = √(30/a⁵)`). -/
theorem ex22Psi0_deriv_deriv (a x : ℝ) :
    deriv (deriv (ex22Psi0 a)) x = -2 * ((Real.sqrt (30 / a ^ 5) : ℝ) : ℂ) := by
  have hfun : deriv (ex22Psi0 a) = fun y => ((Real.sqrt (30 / a ^ 5) : ℝ) : ℂ) * ((a - 2 * y : ℝ) : ℂ) := by
    funext y
    exact (ex22Psi0_hasDerivAt a y).deriv
  rw [hfun]
  have hq : HasDerivAt (fun y : ℝ => ((a - 2 * y : ℝ) : ℂ)) ((-2 : ℝ) : ℂ) x := by
    have h := ((hasDerivAt_const x a).sub ((hasDerivAt_id' x).const_mul 2)).ofReal_comp
    exact h.congr_deriv (by ring)
  rw [(hq.const_mul ((Real.sqrt (30 / a ^ 5) : ℝ) : ℂ)).deriv]
  push_cast
  ring

/-- `∫₀ᵃ x(a−x) dx = a³/6`. -/
theorem integral_parab_one {a : ℝ} : ∫ x in (0 : ℝ)..a, x * (a - x) = a ^ 3 / 6 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun y : ℝ => a * y ^ 2 / 2 - y ^ 3 / 3) (x * (a - x)) x := by
    intro x _
    have h := ((hasDerivAt_pow 2 x).const_mul a).div_const 2 |>.sub
      ((hasDerivAt_pow 3 x).div_const 3)
    exact h.congr_deriv (by push_cast; ring)
  have hint : IntervalIntegrable (fun x : ℝ => x * (a - x)) volume 0 a := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Griffiths Problem 2.9: the expectation value of `H` in the initial state of Example 2.2,
computed directly as `∫ Ψ* Ĥ Ψ dx` at `t = 0`, equals `5ħ²/(ma²)` (cf. Example 2.3). -/
theorem problem2_9 {ħ m a : ℝ} (ha : 0 < a) (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..a, conj (ex22Psi0 a x) * Quantum.hamiltonian ħ m (fun _ => 0) (ex22Psi0 a) x
      = ((5 * ħ ^ 2 / (m * a ^ 2) : ℝ) : ℂ) := by
  have hA : (Real.sqrt (30 / a ^ 5)) * (Real.sqrt (30 / a ^ 5)) = 30 / a ^ 5 :=
    Real.mul_self_sqrt (by positivity)
  have hfun : ∀ x : ℝ, conj (ex22Psi0 a x) * Quantum.hamiltonian ħ m (fun _ => 0) (ex22Psi0 a) x
      = ((ħ ^ 2 / m) * (30 / a ^ 5) * (x * (a - x)) : ℝ) := by
    intro x
    unfold Quantum.hamiltonian
    rw [ex22Psi0_deriv_deriv]
    unfold ex22Psi0
    have hA' : ((Real.sqrt (30 / a ^ 5) : ℝ) : ℂ) * ((Real.sqrt (30 / a ^ 5) : ℝ) : ℂ)
        = ((30 / a ^ 5 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hA]
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_zero, zero_mul, add_zero]
    push_cast at hA' ⊢
    linear_combination ((ħ : ℂ) ^ 2 / (m : ℂ) * ((x : ℂ) * ((a : ℂ) - (x : ℂ)))) * hA'

  rw [intervalIntegral.integral_congr (fun x _ => hfun x), intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, integral_parab_one]
  have ha5 : a ^ 5 ≠ 0 := pow_ne_zero 5 ha.ne'
  field_simp
  ring

/-- The integral of a function that is `f` on the left half `[0,a/2]` and `0` on the right
half, over the whole well. -/
theorem integral_ite_half {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in (0 : ℝ)..a, (if x ≤ a / 2 then f x else 0) = ∫ x in (0 : ℝ)..a / 2, f x := by
  have hind : (fun x : ℝ => if x ≤ a / 2 then f x else 0) = (Iic (a / 2)).indicator f := by
    funext x
    by_cases h : x ≤ a / 2 <;> simp [h, Set.indicator]
  have hset : Ioc 0 a ∩ Iic (a / 2) = Ioc 0 (a / 2) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by linarith⟩, h3⟩
  rw [hind, intervalIntegral.integral_of_le ha, MeasureTheory.setIntegral_indicator measurableSet_Iic,
    hset, intervalIntegral.integral_of_le (by linarith)]

/-- `∫₀^b sin(cx) dx = (1 − cos(cb))/c` for `c ≠ 0`. -/
theorem integral_sin_scaled {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    ∫ x in (0 : ℝ)..b, Real.sin (c * x) = (1 - Real.cos (c * b)) / c := by
  rw [intervalIntegral.integral_comp_mul_left Real.sin hc, integral_sin]
  simp only [mul_zero, Real.cos_zero, smul_eq_mul]
  ring

/-- Griffiths Problem 2.8: the initial state `Ψ(x,0) = A` on `[0,a/2]`, `0` on `[a/2,a]`
(with `A = √(2/a)`, which normalizes it). -/
def prob28Psi0 (a x : ℝ) : ℂ := if x ≤ a / 2 then ((Real.sqrt (2 / a) : ℝ) : ℂ) else 0

/-- Problem 2.8: the initial state of Problem 2.8 is normalized when `A = √(2/a)`. -/
theorem problem2_8_normalized {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, Complex.normSq (prob28Psi0 a x) = 1 := by
  have hfun : ∀ x : ℝ, Complex.normSq (prob28Psi0 a x)
      = (if x ≤ a / 2 then (2 / a : ℝ) else 0) := by
    intro x
    unfold prob28Psi0
    split_ifs
    · rw [Complex.normSq_ofReal, Real.mul_self_sqrt (div_nonneg (by norm_num) ha.le)]
    · simp
  have ha' : a ≠ 0 := ha.ne'
  rw [intervalIntegral.integral_congr (fun x _ => hfun x), integral_ite_half ha.le,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]
  field_simp

/-- Griffiths Problem 2.8: the coefficient `c₁ = ∫ ψ₁* Ψ(x,0) dx = 2/π`. -/
theorem problem2_8_c1 {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, conj (wellState a 1 x) * prob28Psi0 a x = ((2 / π : ℝ) : ℂ) := by
  have ha' : a ≠ 0 := ha.ne'
  have hfun : ∀ x : ℝ, conj (wellState a 1 x) * prob28Psi0 a x
      = ((if x ≤ a / 2 then (2 / a) * Real.sin (π * x / a) else 0 : ℝ) : ℂ) := by
    intro x
    have hc : ((2 / a : ℝ) : ℂ)
        = ((Real.sqrt (2 / a) : ℝ) : ℂ) * ((Real.sqrt (2 / a) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (by norm_num) ha.le)]
    unfold wellState prob28Psi0
    try simp only [Nat.cast_one, one_mul]
    split_ifs with h
    · simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, hc]
      ring
    · simp
  rw [intervalIntegral.integral_congr (fun x _ => hfun x), intervalIntegral.integral_ofReal,
    integral_ite_half ha.le]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hc0 : π / a ≠ 0 := div_ne_zero hπ ha'
  have hsin : ∫ x in (0 : ℝ)..a / 2, (2 / a) * Real.sin (π * x / a)
      = (2 / a) * ∫ x in (0 : ℝ)..a / 2, Real.sin ((π / a) * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    show (2 / a) * Real.sin (π * x / a) = (2 / a) * Real.sin ((π / a) * x)
    rw [show π * x / a = π / a * x by ring]
  rw [hsin, integral_sin_scaled hc0]
  have hcos : Real.cos ((π / a) * (a / 2)) = 0 := by
    have h2 : (π / a) * (a / 2) = π / 2 := by field_simp
    rw [h2, Real.cos_pi_div_two]
  rw [hcos, sub_zero]
  congr 1
  field_simp

/-- Griffiths Problem 2.8: the probability of measuring `E₁` is `|c₁|² = 4/π²`. -/
theorem problem2_8_probability : Complex.normSq ((2 / π : ℝ) : ℂ) = 4 / π ^ 2 := by
  rw [Complex.normSq_ofReal]
  ring


/-! ## General finite expansions in the well states (Eqs. 2.20, 2.21, 2.41) -/

/-- The well states `ψₙ` are of class `C²` on `ℝ`. -/
theorem wellState_contDiff (a : ℝ) (n : ℕ) : ContDiff ℝ 2 (wellState a n) := by
  have hsin : ContDiff ℝ 2 (fun x : ℝ => Real.sin (n * π * x / a)) := by fun_prop
  have hc : ContDiff ℝ 2 (fun x : ℝ => ((Real.sin (n * π * x / a) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hsin
  exact contDiff_const.mul hc

/-- The second derivative of a finite linear combination of `C²` functions, taken termwise. -/
theorem deriv_deriv_finset_sum (S : Finset ℕ) (c : ℕ → ℂ) (ψ : ℕ → ℝ → ℂ)
    (hψ : ∀ n, ContDiff ℝ 2 (ψ n)) :
    deriv (deriv (fun y => ∑ n ∈ S, c n * ψ n y))
      = fun x => ∑ n ∈ S, c n * deriv (deriv (ψ n)) x := by
  have h1 : deriv (fun y => ∑ n ∈ S, c n * ψ n y) = fun y => ∑ n ∈ S, c n * deriv (ψ n) y := by
    funext y
    have hA : ∀ n ∈ S, HasDerivAt (fun z => c n * ψ n z) (c n * deriv (ψ n) y) y := by
      intro n _
      exact (((hψ n).differentiable (by norm_num) y).hasDerivAt).const_mul (c n)
    exact (HasDerivAt.fun_sum hA).deriv
  rw [h1]
  funext x
  have hB : ∀ n ∈ S, HasDerivAt (fun z => c n * deriv (ψ n) z)
      (c n * deriv (deriv (ψ n)) x) x := by
    intro n _
    have hd : ContDiff ℝ 1 (deriv (ψ n)) := (hψ n : ContDiff ℝ (1 + 1) (ψ n)).deriv'
    exact (((hd.differentiable (by norm_num) x).hasDerivAt)).const_mul (c n)
  exact (HasDerivAt.fun_sum hB).deriv

/-- Griffiths Eq. (2.41) for linear combinations: `Ĥ(∑ cₙψₙ) = ∑ cₙ Ĥψₙ` (with `V = 0`). -/
theorem hamiltonian_wellState_linear (ħ m : ℝ) (S : Finset ℕ) (c : ℕ → ℂ) (ψ : ℕ → ℝ → ℂ)
    (hψ : ∀ n, ContDiff ℝ 2 (ψ n)) (x : ℝ) :
    Quantum.hamiltonian ħ m (fun _ => 0) (fun y => ∑ n ∈ S, c n * ψ n y) x
      = ∑ n ∈ S, c n * Quantum.hamiltonian ħ m (fun _ => 0) (ψ n) x := by
  simp only [Quantum.hamiltonian]
  rw [deriv_deriv_finset_sum S c ψ hψ, Finset.mul_sum]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- Griffiths Eq. (2.41) for a finite combination of well states (pointwise):
`Ĥ(∑ cₙψₙ)(x) = ∑ cₙ Eₙ ψₙ(x)`. -/
theorem hamiltonian_wellState_sum {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : a ≠ 0)
    (S : Finset ℕ) (c : ℕ → ℂ) (x : ℝ) :
    Quantum.hamiltonian ħ m (fun _ => 0) (fun y => ∑ n ∈ S, c n * wellState a n y) x
      = ∑ n ∈ S, (c n * (energyLevel ħ m a n : ℂ)) * wellState a n x := by
  refine (hamiltonian_wellState_linear ħ m S c (fun n => wellState a n)
    (fun n => wellState_contDiff a n) x).trans ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : Quantum.hamiltonian ħ m (fun _ => 0) (wellState a n) x
      = (energyLevel ħ m a n : ℂ) * wellState a n x := wellState_TISE hħ hm ha n x
  rw [h]
  ring

/-- Orthogonality on finite sums: `∫₀ᵃ (∑ₘ cₘψₘ)* (∑ₙ dₙψₙ) dx = ∑ₘ cₘ* dₘ`
(Eq. 2.33 used termwise; this is the computation behind Eqs. 2.20 and 2.21). -/
theorem integral_conj_finset_sum {a : ℝ} (ha : 0 < a) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n)
    (c d : ℕ → ℂ) :
    ∫ x in (0 : ℝ)..a, conj (∑ m ∈ S, c m * wellState a m x) * (∑ n ∈ S, d n * wellState a n x)
      = ∑ m ∈ S, conj (c m) * d m := by
  have hpt : ∀ x : ℝ, conj (∑ m ∈ S, c m * wellState a m x) * (∑ n ∈ S, d n * wellState a n x)
      = ∑ m ∈ S, ∑ n ∈ S, (conj (c m) * d n) * (conj (wellState a m x) * wellState a n x) := by
    intro x
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul]
    ring
  have hcont : ∀ m n : ℕ, Continuous (fun x : ℝ => conj (wellState a m x) * wellState a n x) := by
    intro m n
    unfold wellState
    fun_prop
  have hterm_cont : ∀ m n : ℕ, Continuous (fun x : ℝ =>
      (conj (c m) * d n) * (conj (wellState a m x) * wellState a n x)) :=
    fun m n => continuous_const.mul (hcont m n)
  have hsum_cont : ∀ m : ℕ, Continuous (fun x : ℝ =>
      ∑ n ∈ S, (conj (c m) * d n) * (conj (wellState a m x) * wellState a n x)) :=
    fun m => continuous_finsetSum S fun n _ => hterm_cont m n
  simp only [hpt]
  rw [intervalIntegral.integral_finsetSum (fun m _ => (hsum_cont m).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [intervalIntegral.integral_finsetSum
    (fun n _ => (hterm_cont m n).intervalIntegrable _ _)]
  have hterm : ∀ n ∈ S, ∫ x in (0 : ℝ)..a,
      (conj (c m) * d n) * (conj (wellState a m x) * wellState a n x)
        = conj (c m) * d n * kroneckerDelta m n := by
    intro n hn
    rw [intervalIntegral.integral_const_mul, wellState_orthonormal ha (hS m hm) (hS n hn)]
  rw [Finset.sum_congr rfl hterm]
  simp [kroneckerDelta, hm]

/-- Griffiths Eq. (2.20) for a finite expansion `f = ∑ₙ cₙψₙ`: `∫₀ᵃ |f|² dx = ∑ₙ |cₙ|²`. -/
theorem parseval_finset {a : ℝ} (ha : 0 < a) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n)
    (c : ℕ → ℂ) :
    ∫ x in (0 : ℝ)..a, conj (∑ n ∈ S, c n * wellState a n x) * (∑ n ∈ S, c n * wellState a n x)
      = ∑ n ∈ S, ((Complex.normSq (c n) : ℝ) : ℂ) := by
  rw [integral_conj_finset_sum ha S hS c c]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]

/-- Griffiths Eq. (2.21) for a finite expansion `Ψ = ∑ₙ cₙψₙ`:
`⟨H⟩ = ∫ Ψ* Ĥ Ψ dx = ∑ₙ |cₙ|² Eₙ`. -/
theorem expectation_energy_finset {ħ m a : ℝ} (ha : 0 < a) (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (ha0 : a ≠ 0) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    ∫ x in (0 : ℝ)..a, conj (∑ n ∈ S, c n * wellState a n x)
        * Quantum.hamiltonian ħ m (fun _ => 0) (fun y => ∑ n ∈ S, c n * wellState a n y) x
      = ∑ n ∈ S, ((Complex.normSq (c n) : ℝ) : ℂ) * (energyLevel ħ m a n : ℂ) := by
  have hpt : ∀ x : ℝ, conj (∑ n ∈ S, c n * wellState a n x)
        * Quantum.hamiltonian ħ m (fun _ => 0) (fun y => ∑ n ∈ S, c n * wellState a n y) x
      = conj (∑ n ∈ S, c n * wellState a n x)
        * ∑ n ∈ S, (c n * (energyLevel ħ m a n : ℂ)) * wellState a n x := by
    intro x
    rw [hamiltonian_wellState_sum hħ hm ha0 S c x]
  simp only [hpt]
  calc _ = ∑ n ∈ S, conj (c n) * (c n * (energyLevel ħ m a n : ℂ)) :=
        integral_conj_finset_sum ha S hS c (fun n => c n * (energyLevel ħ m a n : ℂ))
    _ = _ := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.normSq_eq_conj_mul_self]
      ring

/-! ## Properties of the stationary states (§2.2, properties 1 and 2) -/

/-- Griffiths §2.2, property 1: `ψₙ(a − x) = (−1)ⁿ⁺¹ ψₙ(x)`. So `ψₙ` is even about the centre
of the well for odd `n` and odd for even `n`. -/
theorem wellState_parity {a : ℝ} (ha : a ≠ 0) (n : ℕ) (x : ℝ) :
    wellState a n (a - x) = (((-1 : ℝ) ^ (n + 1) : ℝ) : ℂ) * wellState a n x := by
  have hs : Real.sin (n * π * (a - x) / a) = (-1 : ℝ) ^ (n + 1) * Real.sin (n * π * x / a) := by
    have h : (n : ℝ) * π * (a - x) / a = n * π - n * π * x / a := by
      field_simp
    rw [h, Real.sin_nat_mul_pi_sub, pow_succ]
    ring
  unfold wellState
  rw [hs]
  push_cast
  ring

/-- Griffiths §2.2, property 2: for `0 < x < a`, `ψₙ(x) = 0` exactly at the points `x = k a/n`
with `1 ≤ k ≤ n − 1`. Thus `ψₙ` has `n − 1` interior nodes (the walls do not count). -/
theorem wellState_zero_iff {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx0 : 0 < x) (hxa : x < a) :
    wellState a n x = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ x = k * a / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha0 : a ≠ 0 := ha.ne'
  have hsq : ((Real.sqrt (2 / a) : ℝ) : ℂ) ≠ 0 := by
    have : Real.sqrt (2 / a) ≠ 0 := by positivity
    exact_mod_cast this
  constructor
  · intro h
    have hsin : Real.sin (n * π * x / a) = 0 := by
      unfold wellState at h
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 hsq
      · exact_mod_cast h1
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have h2 : (k : ℝ) * π * a = n * π * x := by
      rw [hk]
      field_simp
    have h3 : (k : ℝ) * a = n * x := mul_right_cancel₀ Real.pi_ne_zero (by linear_combination h2)
    have hk0 : (0 : ℝ) < k := by
      nlinarith [mul_pos (Nat.cast_pos.mpr hn) hx0]
    have hkn : (k : ℝ) < n := by
      nlinarith [mul_lt_mul_of_pos_left hxa (Nat.cast_pos.mpr hn)]
    have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
    have hkn' : k < (n : ℤ) := by exact_mod_cast hkn
    lift k to ℕ using hk0'.le with j
    push_cast at h3 hkn
    refine ⟨j, by omega, by omega, ?_⟩
    have hxj : x = (j : ℝ) * a / n := by
      rw [eq_div_iff hn']
      linear_combination -h3
    exact hxj
  · rintro ⟨k, _, _, hkx⟩
    have harg : (n : ℝ) * π * x / a = (k : ℝ) * π := by
      rw [hkx]
      field_simp
    unfold wellState
    rw [harg, Real.sin_nat_mul_pi]
    simp

/-! ## Time evolution and the coefficient series (Eqs. 2.39–2.40, 2.36) -/

/-- Griffiths Eq. (2.39) (statement only). For coefficients with `∑ₙ |cₙ|(1+n²) < ∞`, the series
`Ψ(x,t) = ∑ₙ cₙ ψₙ(x) e^{−iEₙt/ħ}` solves the time-dependent Schrödinger equation on the well
(`V = 0`). Termwise differentiation under the summability bound is not formalised here. -/
def eq239_statement (ħ m a : ℝ) : Prop :=
  ∀ c : ℕ → ℂ, Summable (fun n : ℕ => ‖c n‖ * (1 + (n : ℝ) ^ 2)) →
    Quantum.SchrodingerEq ħ m (fun _ _ => 0)
      (fun x t => ∑' n : ℕ, Quantum.stationaryState ħ (energyLevel ħ m a n)
        (fun y => c n * wellState a n y) x t)

/-- Griffiths Eqs. (2.36)–(2.37) for infinite expansions (statement only). If `∑ₙ |cₙ| < ∞`, then
`f = ∑ₙ cₙψₙ` converges uniformly on `[0,a]` and `∫₀ᵃ ψₘ* f dx = cₘ` for every `m ≥ 1`
(orthonormality, Eq. 2.33, applied termwise). Not formalised: the interchange of sum and integral. -/
def fourierTrick_infinite_statement (a : ℝ) : Prop :=
  ∀ c : ℕ → ℂ, Summable (fun n : ℕ => ‖c n‖) → ∀ m : ℕ, 0 < m →
    ∫ x in (0 : ℝ)..a, conj (wellState a m x) * (∑' n : ℕ, c n * wellState a n x) = c m

/-- Splitting a time-dependent series over `n` into odd terms: if `cₙ = 0` for every even `n`,
the sum over all `n` equals the sum over `n = 2j+1`. -/
theorem tsum_odd_reindex {ħ m a : ℝ} (c : ℕ → ℂ) (hc : ∀ j : ℕ, c (2 * j) = 0) (x t : ℝ) :
    ∑' n : ℕ, Quantum.stationaryState ħ (energyLevel ħ m a n) (fun y => c n * wellState a n y) x t
      = ∑' j : ℕ, Quantum.stationaryState ħ (energyLevel ħ m a (2 * j + 1))
          (fun y => c (2 * j + 1) * wellState a (2 * j + 1) y) x t := by
  have hinj : Function.Injective (fun j : ℕ => 2 * j + 1) := by
    intro i j hij
    simp only at hij
    omega
  have hsupp : Function.support (fun n : ℕ => Quantum.stationaryState ħ (energyLevel ħ m a n)
      (fun y => c n * wellState a n y) x t) ⊆ Set.range (fun j : ℕ => 2 * j + 1) := by
    intro n hn
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp [Quantum.stationaryState, hc k] at hn
    · exact ⟨k, rfl⟩
  exact (Function.Injective.tsum_eq hinj hsupp).symm

/-- The coefficients of Example 2.2 vanish for even `n`. -/
theorem ex22CoeffR_even (j : ℕ) : ex22CoeffR (2 * j) = 0 := by
  unfold ex22CoeffR
  rw [pow_mul]
  norm_num

/-- Griffiths Example 2.2 (Eq. 2.39 with the coefficients `cₙ` of Example 2.2): the time-dependent
wave function `Ψ(x,t) = ∑ₙ cₙ ψₙ(x) e^{−iEₙt/ħ}`, with `cₙ = ex22CoeffR n`. -/
def ex22Psi (ħ m a : ℝ) (x t : ℝ) : ℂ :=
  ∑' n : ℕ, Quantum.stationaryState ħ (energyLevel ħ m a n)
    (fun y => ((ex22CoeffR n : ℝ) : ℂ) * wellState a n y) x t

/-- Griffiths Example 2.2, displayed result (after Eq. 2.39):
`Ψ(x,t) = √(30/a) (2/π)³ ∑_{n = 1,3,5,…} (1/n³) sin(nπx/a) e^{−iEₙt/ħ}`, written with `n = 2j+1`. -/
def ex22Closed (ħ m a : ℝ) (x t : ℝ) : ℂ :=
  ∑' j : ℕ, Quantum.stationaryState ħ (energyLevel ħ m a (2 * j + 1))
    (fun y => ((Real.sqrt (30 / a) * (2 / π) ^ 3 * (1 / ((2 * j + 1 : ℕ) : ℝ) ^ 3) : ℝ) : ℂ)
      * ((Real.sin (((2 * j + 1 : ℕ) : ℝ) * π * y / a) : ℝ) : ℂ)) x t

/-- Griffiths Example 2.2: the wave function obtained from Eq. 2.39 equals the displayed odd-`n`
result. -/
theorem ex22Psi_eq_closed (x t : ℝ) {ħ m a : ℝ} :
    ex22Psi ħ m a x t = ex22Closed ħ m a x t := by
  refine (tsum_odd_reindex (ħ := ħ) (m := m) (a := a)
    (fun n => ((ex22CoeffR n : ℝ) : ℂ)) (fun j => by simp [ex22CoeffR_even j]) x t).trans
    (tsum_congr ?_)
  intro j
  have hreal : ∀ y : ℝ, ex22CoeffR (2 * j + 1)
      * (Real.sqrt (2 / a) * Real.sin (((2 * j + 1 : ℕ) : ℝ) * π * y / a))
      = Real.sqrt (30 / a) * (2 / π) ^ 3 * (1 / ((2 * j + 1 : ℕ) : ℝ) ^ 3)
        * Real.sin (((2 * j + 1 : ℕ) : ℝ) * π * y / a) := by
    intro y
    have h15 : Real.sqrt 15 * Real.sqrt (2 / a) = Real.sqrt (30 / a) := by
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1
      ring
    have hneg : ((-1 : ℝ)) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    have hn : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hπ : π ≠ 0 := Real.pi_ne_zero
    rw [← h15]
    unfold ex22CoeffR
    rw [hneg]
    field_simp
    ring
  have hψ : ∀ y : ℝ, ((ex22CoeffR (2 * j + 1) : ℝ) : ℂ) * wellState a (2 * j + 1) y
      = (((Real.sqrt (30 / a) * (2 / π) ^ 3 * (1 / ((2 * j + 1 : ℕ) : ℝ) ^ 3) : ℝ) : ℂ))
        * ((Real.sin (((2 * j + 1 : ℕ) : ℝ) * π * y / a) : ℝ) : ℂ) := by
    intro y
    unfold wellState
    have := hreal y
    exact_mod_cast this
  simp only [Quantum.stationaryState, hψ]

/-! ## Example 2.3: the dominant term and the energy expectation value -/

/-- Griffiths Example 2.3: the most probable energy is `E₁`: `|cₙ|² < |c₁|²` for every odd `n ≥ 3`. -/
theorem ex23_c1_dominant (j : ℕ) (hj : 1 ≤ j) :
    (ex22CoeffR (2 * j + 1)) ^ 2 < (ex22CoeffR 1) ^ 2 := by
  have h1 : (ex22CoeffR 1) ^ 2 = 960 / π ^ 6 := ex23_c1_sq
  rw [h1, ex22CoeffR_sq_odd]
  have h3 : (1 : ℝ) < (((2 * j + 1 : ℕ)) : ℝ) := by
    have h3' : (3 : ℝ) ≤ (((2 * j + 1 : ℕ)) : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ 2 * j + 1)
    linarith
  have hn : (1 : ℝ) < (((2 * j + 1 : ℕ)) : ℝ) ^ 6 := one_lt_pow₀ h3 (by norm_num)
  have hk : 1 / (((2 * j + 1 : ℕ)) : ℝ) ^ 6 < 1 := by
    rw [div_lt_one (by positivity)]
    exact hn
  have hpos : 0 < 960 / π ^ 6 := by positivity
  exact mul_lt_of_lt_one_right hpos hk

/-- Griffiths Example 2.3: `E₁ = π²ħ²/(2ma²) < 5ħ²/(ma²) = ⟨H⟩`, so the expectation value lies
slightly above `E₁` (the book's `5` in place of `π²/2 ≈ 4.935`). -/
theorem ex23_E1_lt_expect {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m) (ha : a ≠ 0) :
    energyLevel ħ m a 1 < 5 * ħ ^ 2 / (m * a ^ 2) := by
  have hq : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hħ2 : 0 < ħ ^ 2 := lt_of_le_of_ne (sq_nonneg ħ) (Ne.symm (pow_ne_zero 2 hħ))
  have ha2 : 0 < a ^ 2 := lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 ha))
  have hpos : 0 < ħ ^ 2 * (m * a ^ 2) := mul_pos hħ2 (mul_pos hm ha2)
  unfold energyLevel
  rw [Nat.cast_one, one_pow, one_mul,
    div_lt_div_iff₀ (mul_pos (mul_pos two_pos hm) ha2) (mul_pos hm ha2)]
  nlinarith [mul_lt_mul_of_pos_right hq hpos]

end Griffiths.Ch2
