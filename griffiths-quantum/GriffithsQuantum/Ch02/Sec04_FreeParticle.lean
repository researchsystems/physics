import Mathlib
import GriffithsQuantum.Core.Basic

/-!
# Griffiths §2.4 — The free particle

Formalisation of Griffiths & Schroeter, *Introduction to Quantum Mechanics*
(3rd ed.), §2.4 (book pp. 55–61; PDF pp. 63–69), together with
Problems 2.17–2.21.

Summary of the section:

* For `V = 0` the time-independent Schrödinger equation is `ψ'' = −k²ψ` with
  `k = √(2mE)/ħ` (Eqs. 2.91–2.92). Its general solution is
  `A e^{ikx} + B e^{−ikx}` (Eq. 2.93); with the time dependence
  `e^{−iEt/ħ}` these are the travelling waves of Eqs. 2.94–2.96, carrying
  momentum `p = ħk` (Eq. 2.97), with speed `ħ|k|/2m = √(E/2m)` (Eq. 2.98),
  which is half the classical speed `√(2E/m)` (Eq. 2.99).
* The separable solutions are not normalizable (Eq. 2.100). The general
  solution is a superposition `∫ φ(k) e^{i(kx−ħk²t/2m)} dk` (Eq. 2.101) with
  Fourier pair Eqs. 2.102–2.104 (Plancherel, Problem 2.19).
* Example 2.6: the free particle released from a box `|x| < a`.
* Group velocity (Eqs. 2.106–2.110): the linearised wave packet depends on
  `x − ω'(k₀) t` only through its envelope.
* Problems 2.17 (exponential vs. trigonometric form), 2.18 (probability
  current), 2.19 (Fourier series → Plancherel), 2.20 (`e^{−a|x|}` packet),
  2.21 (Gaussian wave packet).

Conventions: `ħ`, `m` are real with `0 < ħ`, `0 < m` where positivity is
needed; wave functions are `ℝ → ℂ` (time independent) or `ℝ → ℝ → ℂ`
(`Ψ x t`), as in `Quantum.*`.
-/

noncomputable section

open Complex MeasureTheory Set Real
open scoped ComplexConjugate
open Quantum

namespace Griffiths.Ch2

/-! ## Auxiliary calculus -/

/-- Derivative of `y ↦ exp(c y)` for a complex constant `c` and a real variable `y`. -/
theorem hasDerivAt_cexp_mul_real (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => exp (c * (y : ℂ))) (c * exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have h := (hlin.const_mul c).cexp
  convert h using 1
  ring

/-- If `f' = c f` on `ℝ` then `f x = f 0 · e^{c x}`. -/
theorem ode_exp_unique (c : ℂ) (f : ℝ → ℂ) (hf : ∀ x, HasDerivAt f (c * f x) x) (x : ℝ) :
    f x = f 0 * exp (c * (x : ℂ)) := by
  have key : ∀ y, HasDerivAt (fun s : ℝ => f s * exp (-(c * (s : ℂ)))) 0 y := by
    intro y
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 y := by
      simpa using (hasDerivAt_id y).ofReal_comp
    have h := (hf y).mul ((hlin.const_mul c).neg.cexp)
    convert h using 1
    ring
  have hdiff : Differentiable ℝ (fun s : ℝ => f s * exp (-(c * (s : ℂ)))) :=
    fun y => (key y).differentiableAt
  have hc := is_const_of_deriv_eq_zero hdiff (fun y => (key y).deriv) x 0
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hc
  calc f x = f x * exp (-(c * (x : ℂ))) * exp (c * (x : ℂ)) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = f 0 * exp (c * (x : ℂ)) := by rw [hc]

/-- `(e^{ix})` has modulus one for real `x`, in the form used below. -/
theorem normSq_exp_I_mul (r : ℝ) : normSq (exp (I * (r : ℂ))) = 1 := by
  rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-! ## The free-particle energy and wave number (Eqs. 2.91–2.92) -/

/-- Wave number `k = √(2mE)/ħ` of a free particle of energy `E` (Griffiths Eq. 2.92). -/
def freeK (ħ m E : ℝ) : ℝ := Real.sqrt (2 * m * E) / ħ

/-- Energy of a free-particle wave of wave number `k`: `E = ħ²k²/2m` (Griffiths Eqs. 2.96–2.98). -/
def freeE (ħ m k : ℝ) : ℝ := ħ ^ 2 * k ^ 2 / (2 * m)

/-- Griffiths Eq. (2.92): `k² = 2mE/ħ²` for `E ≥ 0`. -/
theorem freeK_sq {ħ m E : ℝ} (hm : 0 < m) (hE : 0 ≤ E) :
    freeK ħ m E ^ 2 = 2 * m * E / ħ ^ 2 := by
  unfold freeK
  rw [div_pow, Real.sq_sqrt (mul_nonneg (by linarith) hE)]

/-- Griffiths Eq. (2.91)–(2.92): for `V = 0` the time-independent Schrödinger equation
`−(ħ²/2m) ψ'' = E ψ` is equivalent to `ψ'' = −k² ψ` with `k² = 2mE/ħ²`. -/
theorem free_TISE_iff {ħ m E : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ψ : ℝ → ℂ) :
    TISE ħ m (fun _ => 0) ψ E ↔
      ∀ x, deriv (deriv ψ) x = -(((2 * m * E / ħ ^ 2 : ℝ)) : ℂ) * ψ x := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hq : -((ħ : ℂ) ^ 2 / (2 * m)) ≠ 0 := by
    apply neg_ne_zero.mpr
    exact div_ne_zero (pow_ne_zero 2 hħc) (mul_ne_zero two_ne_zero hmc)
  have hK : (((2 * m * E / ħ ^ 2 : ℝ)) : ℂ) * ((ħ : ℂ) ^ 2 / (2 * m)) = E := by
    push_cast
    field_simp
  unfold TISE hamiltonian
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  constructor
  · intro h x
    have hx := h x
    apply mul_left_cancel₀ hq
    linear_combination hx - ψ x * hK
  · intro h x
    rw [h x]
    linear_combination ψ x * hK

/-! ## Spatial solutions (Eqs. 2.93, 2.96) -/

/-- The spatial wave `ψ(x) = A e^{ikx} + B e^{−ikx}` (Griffiths Eq. 2.93). -/
def freeSpatial (k : ℝ) (A B : ℂ) : ℝ → ℂ :=
  fun x => A * exp (I * (k : ℂ) * (x : ℂ)) + B * exp (-(I * (k : ℂ)) * (x : ℂ))

/-- First derivative of `freeSpatial`. -/
theorem deriv_freeSpatial (k : ℝ) (A B : ℂ) (x : ℝ) :
    deriv (freeSpatial k A B) x =
      A * (I * k * exp (I * k * x)) + B * (-(I * k) * exp (-(I * k) * x)) := by
  have h := ((hasDerivAt_cexp_mul_real (I * k) x).const_mul A).add
    ((hasDerivAt_cexp_mul_real (-(I * k)) x).const_mul B)
  exact h.deriv

/-- Griffiths Eq. (2.93): `A e^{ikx} + B e^{−ikx}` satisfies `ψ'' = −k²ψ`, for any real `k`. -/
theorem deriv2_freeSpatial (k : ℝ) (A B : ℂ) (x : ℝ) :
    deriv (deriv (freeSpatial k A B)) x = -((k : ℂ) ^ 2) * freeSpatial k A B x := by
  have hd : deriv (freeSpatial k A B) =
      fun y : ℝ => A * (I * k * exp (I * k * y)) + B * (-(I * k) * exp (-(I * k) * y)) :=
    funext (deriv_freeSpatial k A B)
  rw [hd]
  have h1 := (((hasDerivAt_cexp_mul_real (I * k) x).const_mul (I * k)).const_mul A)
  have h2 := (((hasDerivAt_cexp_mul_real (-(I * k)) x).const_mul (-(I * k))).const_mul B)
  have h : HasDerivAt (fun y : ℝ => A * (I * k * exp (I * k * y)) + B * (-(I * k) * exp (-(I * k) * y)))
      (A * (I * k * (I * k * exp (I * k * x))) + B * (-(I * k) * (-(I * k) * exp (-(I * k) * x)))) x :=
    h1.add h2
  rw [h.deriv]
  simp only [freeSpatial]
  linear_combination ((k : ℂ) ^ 2 * (A * exp (I * k * x) + B * exp (-(I * k) * x))) * I_sq

/-- Single exponential `A e^{ikx}` (the `B = 0` case used for stationary states). -/
theorem deriv2_single (k : ℝ) (A : ℂ) (x : ℝ) :
    deriv (deriv (fun y : ℝ => A * exp (I * k * y))) x = -((k : ℂ) ^ 2) * (A * exp (I * k * x)) := by
  have hd : deriv (fun y : ℝ => A * exp (I * k * y)) =
      fun y : ℝ => A * (I * k * exp (I * k * y)) :=
    funext fun y => ((hasDerivAt_cexp_mul_real (I * k) y).const_mul A).deriv
  rw [hd]
  have h := (((hasDerivAt_cexp_mul_real (I * k) x).const_mul (I * k)).const_mul A)
  rw [h.deriv]
  linear_combination ((k : ℂ) ^ 2 * (A * exp (I * k * x))) * I_sq

/-- Griffiths Eq. (2.93) (converse, `k ≠ 0`): every solution of `ψ'' = −k²ψ` is of the form
`A e^{ikx} + B e^{−ikx}`. -/
theorem free_general_solution {k : ℝ} (hk : k ≠ 0) (ψ : ℝ → ℂ) (hψ : ContDiff ℝ 2 ψ)
    (h : ∀ x, deriv (deriv ψ) x = -((k : ℂ) ^ 2) * ψ x) :
    ∃ A B : ℂ, ∀ x, ψ x = freeSpatial k A B x := by
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv ψ) := (hψ.deriv' (n := 1)).differentiable (by norm_num)
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hIk : (2 * I * k : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hkc
  have hv : ∀ x, HasDerivAt (fun y => deriv ψ y - I * k * ψ y)
      (-(I * k) * (deriv ψ x - I * k * ψ x)) x := by
    intro x
    have h1 := (hd2 x).hasDerivAt.sub ((hd1 x).hasDerivAt.const_mul (I * k))
    convert h1 using 1
    rw [h x]
    linear_combination ((k : ℂ) ^ 2 * ψ x) * I_sq
  have hw : ∀ x, HasDerivAt (fun y => deriv ψ y + I * k * ψ y)
      (I * k * (deriv ψ x + I * k * ψ x)) x := by
    intro x
    have h1 := (hd2 x).hasDerivAt.add ((hd1 x).hasDerivAt.const_mul (I * k))
    convert h1 using 1
    rw [h x]
    linear_combination ((k : ℂ) ^ 2 * ψ x) * I_sq
  have hvx := ode_exp_unique (-(I * k)) (fun y => deriv ψ y - I * k * ψ y) hv
  have hwx := ode_exp_unique (I * k) (fun y => deriv ψ y + I * k * ψ y) hw
  refine ⟨(deriv ψ 0 + I * k * ψ 0) / (2 * I * k),
    -(deriv ψ 0 - I * k * ψ 0) / (2 * I * k), fun x => ?_⟩
  have hsum : ψ x * (2 * I * k) = (deriv ψ 0 + I * k * ψ 0) * exp (I * k * x)
      - (deriv ψ 0 - I * k * ψ 0) * exp (-(I * k) * x) := by
    linear_combination hwx x - hvx x
  rw [eq_div_of_mul_eq hIk hsum]
  simp only [freeSpatial]
  ring

/-! ## Time dependence (Eqs. 2.94–2.95) -/

/-- Griffiths Eq. (2.95): the travelling wave `Ψ_k(x,t) = A e^{i(kx − ħk²t/2m)}`. -/
def freeWave (ħ m k : ℝ) (A : ℂ) (x t : ℝ) : ℂ :=
  A * exp (I * ((k * x - ħ * k ^ 2 * t / (2 * m) : ℝ) : ℂ))

/-- Factorisation `Ψ_k(y,t) = [A e^{−iħk²t/2m}] e^{iky}`, used to differentiate in `x`. -/
theorem freeWave_factor (ħ m k : ℝ) (A : ℂ) (t y : ℝ) :
    freeWave ħ m k A y t = (A * exp (-(I * ((ħ * k ^ 2 * t / (2 * m) : ℝ) : ℂ))))
      * exp (I * (k : ℂ) * (y : ℂ)) := by
  unfold freeWave
  rw [show I * ((k * y - ħ * k ^ 2 * t / (2 * m) : ℝ) : ℂ)
      = I * (k : ℂ) * (y : ℂ) + -(I * ((ħ * k ^ 2 * t / (2 * m) : ℝ) : ℂ)) by
    push_cast; ring]
  rw [Complex.exp_add]
  ring

/-- Griffiths Eq. (2.94)–(2.95) solve the time-dependent Schrödinger equation (`V = 0`),
with energy `E = ħ²k²/2m`. -/
theorem freeWave_solves {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (k : ℝ) (A : ℂ) :
    SchrodingerEq ħ m (fun _ _ => 0) (freeWave ħ m k A) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hψ : ContDiff ℝ 2 (fun y : ℝ => A * exp (I * k * y)) := by
    have h1 : ContDiff ℝ 2 (fun y : ℝ => (y : ℂ)) := Complex.ofRealCLM.contDiff
    exact contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul h1))
  have hKk : 2 * m * freeE ħ m k / ħ ^ 2 = k ^ 2 := by
    unfold freeE
    field_simp
  have hT : TISE ħ m (fun _ => 0) (fun y : ℝ => A * exp (I * k * y)) (freeE ħ m k) := by
    rw [free_TISE_iff hħ hm]
    intro x
    rw [deriv2_single, hKk]
    push_cast
    ring
  have heq : freeWave ħ m k A = stationaryState ħ (freeE ħ m k) (fun y => A * exp (I * k * y)) := by
    funext x t
    have hexp : I * ((k * x - ħ * k ^ 2 * t / (2 * m) : ℝ) : ℂ)
        = I * (k : ℂ) * (x : ℂ) + (-I * ((freeE ħ m k : ℝ) : ℂ) * (t : ℂ) / (ħ : ℂ)) := by
      unfold freeE
      push_cast
      field_simp
      ring
    simp only [freeWave, stationaryState]
    rw [hexp, Complex.exp_add]
    ring
  rw [heq]
  exact stationaryState_solves hħ hψ hT

/-! ## Momentum, speed and energy (Eqs. 2.97–2.99) -/

/-- Griffiths Eq. (2.97): `p̂ e^{ikx} = ħk e^{ikx}`. -/
theorem pOp_single (ħ k : ℝ) (A : ℂ) (x : ℝ) :
    pOp ħ (fun y : ℝ => A * exp (I * k * y)) x = (ħ * k : ℂ) * (A * exp (I * k * x)) := by
  unfold pOp
  have h := ((hasDerivAt_cexp_mul_real (I * k) x).const_mul A)
  rw [h.deriv]
  linear_combination (-(ħ : ℂ) * k * (A * exp (I * k * x))) * I_sq

/-- Griffiths Eq. (2.98): the wave speed `ħ|k|/2m` equals `√(E/2m)`, with `E = ħ²k²/2m`. -/
theorem vQuantum_eq_sqrt {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (k : ℝ) :
    Real.sqrt (freeE ħ m k / (2 * m)) = ħ * |k| / (2 * m) := by
  have h : freeE ħ m k / (2 * m) = (ħ * |k| / (2 * m)) ^ 2 := by
    unfold freeE
    rw [div_pow, mul_pow, sq_abs]
    ring
  rw [h, Real.sqrt_sq (div_nonneg (mul_nonneg hħ.le (abs_nonneg k)) (by linarith))]

/-- Griffiths Eq. (2.99): the classical speed `√(2E/m)` is twice the quantum speed
`ħ|k|/2m`. -/
theorem vClassical_eq_two_vQuantum {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (k : ℝ) :
    Real.sqrt (2 * freeE ħ m k / m) = 2 * (ħ * |k| / (2 * m)) := by
  have h : 2 * freeE ħ m k / m = (ħ * |k| / m) ^ 2 := by
    unfold freeE
    rw [div_pow, mul_pow, sq_abs]
    ring
  rw [h, Real.sqrt_sq (div_nonneg (mul_nonneg hħ.le (abs_nonneg k)) hm.le)]
  ring

/-- Griffiths Eq. (2.100): for `A ≠ 0` the separable solution is not normalizable:
`|ψ_k|² = |A|²` is not integrable on `ℝ`. -/
theorem freeWave_not_normalizable {ħ m : ℝ} (k : ℝ) {A : ℂ} (hA : A ≠ 0) (t : ℝ) :
    ¬ Integrable (fun x => probDensity (freeWave ħ m k A) x t) := by
  have hfun : (fun x => probDensity (freeWave ħ m k A) x t) = fun _ => normSq A := by
    funext x
    unfold probDensity freeWave
    rw [Complex.normSq_mul, normSq_exp_I_mul, mul_one]
  rw [hfun]
  intro h
  rcases integrable_const_iff.mp h with h0 | hfin
  · exact hA (by simpa using h0)
  · have := IsFiniteMeasure.measure_univ_lt_top (μ := (volume : Measure ℝ))
    simp at this

/-! ## Problem 2.17: exponential and trigonometric forms -/

/-- Problem 2.17: `A e^{ikx} + B e^{−ikx} = (A+B) cos kx + i(A−B) sin kx`. -/
theorem problem2_17_exp_to_trig (A B : ℂ) (k x : ℝ) :
    A * exp (I * k * x) + B * exp (-(I * k) * x)
      = (A + B) * Complex.cos (k * x) + I * (A - B) * Complex.sin (k * x) := by
  have e1 : exp (I * k * x) = Complex.cos (k * x) + Complex.sin (k * x) * I := by
    rw [← Complex.exp_mul_I]
    congr 1
    ring
  have e2 : exp (-(I * k) * x) = Complex.cos (k * x) - Complex.sin (k * x) * I := by
    rw [show -(I * k) * x = (-(k * x)) * I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    ring
  rw [e1, e2]
  ring

/-- Problem 2.17 (converse): `C cos kx + D sin kx = A e^{ikx} + B e^{−ikx}` with
`A = (C − iD)/2`, `B = (C + iD)/2`. -/
theorem problem2_17_trig_to_exp (C D : ℂ) (k x : ℝ) :
    C * Complex.cos (k * x) + D * Complex.sin (k * x)
      = (C - I * D) / 2 * exp (I * k * x) + (C + I * D) / 2 * exp (-(I * k) * x) := by
  have e1 : exp (I * k * x) = Complex.cos (k * x) + Complex.sin (k * x) * I := by
    rw [← Complex.exp_mul_I]
    congr 1
    ring
  have e2 : exp (-(I * k) * x) = Complex.cos (k * x) - Complex.sin (k * x) * I := by
    rw [show -(I * k) * x = (-(k * x)) * I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    ring
  rw [e1, e2]
  linear_combination (D * Complex.sin (k * x)) * I_sq

/-! ## Problem 2.18: probability current -/

theorem freeWave_normSq (ħ m k : ℝ) (A : ℂ) (x t : ℝ) :
    normSq (freeWave ħ m k A x t) = normSq A := by
  unfold freeWave
  rw [Complex.normSq_mul, normSq_exp_I_mul, mul_one]

theorem pdx_freeWave (ħ m k : ℝ) (A : ℂ) (x t : ℝ) :
    pdx (freeWave ħ m k A) x t = I * k * freeWave ħ m k A x t := by
  unfold pdx
  have hfun : (fun y : ℝ => freeWave ħ m k A y t)
      = fun y : ℝ => (A * exp (-(I * ((ħ * k ^ 2 * t / (2 * m) : ℝ) : ℂ))))
          * exp (I * (k : ℂ) * (y : ℂ)) :=
    funext fun y => freeWave_factor ħ m k A t y
  rw [hfun]
  have h := ((hasDerivAt_cexp_mul_real (I * k) x).const_mul
    (A * exp (-(I * ((ħ * k ^ 2 * t / (2 * m) : ℝ) : ℂ)))))
  rw [h.deriv, freeWave_factor]
  ring

/-- Griffiths Problem 2.18: the probability current of Eq. (2.95) is
`J = (ħk/m)|A|²` (Problem 1.14 definition, `Quantum.probCurrent`). -/
theorem probCurrent_freeWave {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (k : ℝ) (A : ℂ) (x t : ℝ) :
    probCurrent ħ m (freeWave ħ m k A) x t = ħ * k / m * normSq A := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hΨ : freeWave ħ m k A x t * conj (freeWave ħ m k A x t) = (normSq A : ℂ) := by
    rw [Complex.mul_conj, freeWave_normSq]
  unfold probCurrent
  rw [pdx_freeWave]
  have key : (I * (ħ : ℂ) / (2 * (m : ℂ))) * (freeWave ħ m k A x t
        * conj (I * (k : ℂ) * freeWave ħ m k A x t)
      - conj (freeWave ħ m k A x t) * (I * (k : ℂ) * freeWave ħ m k A x t))
      = (((ħ * k / m) * normSq A : ℝ) : ℂ) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    linear_combination ((ħ : ℂ) * k / m) * hΨ
      + (-((ħ : ℂ) * k / m) * (freeWave ħ m k A x t * conj (freeWave ħ m k A x t))) * I_sq
  rw [key, Complex.ofReal_re]

/-! ## Example 2.6: the free particle released from a box -/

/-- The initial wave function of Example 2.6: `Ψ(x,0) = A` for `−a < x < a`, `0` otherwise. -/
def ex26Psi0 (a : ℝ) (A : ℂ) (x : ℝ) : ℂ := if -a < x ∧ x < a then A else 0

/-- Example 2.6, normalization integral `∫|Ψ(x,0)|² dx = 2a|A|²`. -/
theorem ex26_norm (a : ℝ) (ha : 0 < a) (A : ℂ) :
    ∫ x, normSq (ex26Psi0 a A x) = 2 * a * normSq A := by
  have hfun : (fun x => normSq (ex26Psi0 a A x))
      = indicator (Ioo (-a) a) (fun _ => normSq A) := by
    funext x
    by_cases h : -a < x ∧ x < a <;> simp [ex26Psi0, indicator_apply, h]
  have hv : volume.real (Ioo (-a) a) = 2 * a := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hfun, integral_indicator measurableSet_Ioo, setIntegral_const, hv, smul_eq_mul]

/-- Example 2.6: with `A = 1/√(2a)` the wave function is normalized. -/
theorem ex26_normalized (a : ℝ) (ha : 0 < a) :
    ∫ x, normSq (ex26Psi0 a (((1 / √(2 * a) : ℝ)) : ℂ) x) = 1 := by
  rw [ex26_norm a ha, Complex.normSq_ofReal]
  have hs : √(2 * a) * √(2 * a) = 2 * a := Real.mul_self_sqrt (by linarith)
  have hpos : 0 < √(2 * a) := Real.sqrt_pos.mpr (by linarith)
  field_simp
  linarith [hs]

/-- Interval form of the Fourier integral (Eq. 2.104) for the box wave function. -/
theorem ex26_integral_interval (a k : ℝ) (A : ℂ) (ha : 0 < a) :
    ∫ x, ex26Psi0 a A x * exp (-(I * (k : ℂ)) * (x : ℂ))
      = ∫ x in (-a)..a, A * exp (-(I * (k : ℂ)) * (x : ℂ)) := by
  have h1 : (fun x => ex26Psi0 a A x * exp (-(I * (k : ℂ)) * (x : ℂ)))
      = indicator (Ioo (-a) a) (fun x => A * exp (-(I * (k : ℂ)) * (x : ℂ))) := by
    funext x
    by_cases h : -a < x ∧ x < a <;> simp [ex26Psi0, indicator_apply, h]
  rw [h1, integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo]

/-- Griffiths Eq. (2.104) applied to the box of Example 2.6:
`φ(k) = (1/√2π) ∫ Ψ(x,0) e^{−ikx} dx`. -/
def ex26Phi (a k : ℝ) : ℂ :=
  ((1 / √(2 * π) : ℝ) : ℂ) * ∫ x, ex26Psi0 a (((1 / √(2 * a) : ℝ)) : ℂ) x
    * exp (-(I * (k : ℂ)) * (x : ℂ))

/-- Griffiths Example 2.6: `φ(k) = sin(ka)/(k√(πa))` for `k ≠ 0`. -/
theorem ex26_phi_formula (a k : ℝ) (ha : 0 < a) (hk : k ≠ 0) :
    ex26Phi a k = ((Real.sin (k * a) / (k * √(π * a)) : ℝ) : ℂ) := by
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hIk : -(I * (k : ℂ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero I_ne_zero hkc)
  have e1 : exp (-(I * (k : ℂ)) * (a : ℂ)) = Complex.cos ((k : ℂ) * a) - Complex.sin ((k : ℂ) * a) * I := by
    rw [show -(I * (k : ℂ)) * (a : ℂ) = (-((k : ℂ) * a)) * I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  have e2 : exp (-(I * (k : ℂ)) * ((-a : ℝ) : ℂ)) = Complex.cos ((k : ℂ) * a) + Complex.sin ((k : ℂ) * a) * I := by
    rw [show -(I * (k : ℂ)) * ((-a : ℝ) : ℂ) = ((k : ℂ) * a) * I by push_cast; ring, Complex.exp_mul_I]
  have hsq : √(2 * π) * √(2 * a) = 2 * √(π * a) := by
    rw [← Real.sqrt_mul (by positivity), show 2 * π * (2 * a) = 2 ^ 2 * (π * a) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hpos : 0 < √(π * a) := Real.sqrt_pos.mpr (by positivity)
  have hR : (1 / √(2 * π)) * (1 / √(2 * a)) * 2 = 1 / √(π * a) := by
    have h2 : (0:ℝ) < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
    have h3 : (0:ℝ) < √(2 * a) := Real.sqrt_pos.mpr (by linarith)
    rw [div_mul_div_comm, one_mul, hsq]
    field_simp
  have hRc := congrArg (fun r : ℝ => (r : ℂ)) hR
  push_cast at hRc
  unfold ex26Phi
  rw [ex26_integral_interval a k _ ha, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex hIk, e1, e2]
  have hcomp : (Complex.cos ((k : ℂ) * a) - Complex.sin ((k : ℂ) * a) * I
      - (Complex.cos ((k : ℂ) * a) + Complex.sin ((k : ℂ) * a) * I)) / (-(I * (k : ℂ)))
      = 2 * Complex.sin ((k : ℂ) * a) / k := by
    field_simp
    ring
  rw [hcomp]
  push_cast
  linear_combination (Complex.sin ((k : ℂ) * a) / (k : ℂ)) * hRc

/-! ## Wave packets and group velocity (Eqs. 2.106–2.110) -/

/-- Dispersion relation of the free particle `ω(k) = ħk²/2m` (Griffiths Eqs. 2.106, 2.109). -/
def freqOmega (ħ m k : ℝ) : ℝ := ħ * k ^ 2 / (2 * m)

/-- The linearised packet of Eq. (2.107): the dispersion relation inside the integral of
Eq. (2.106) is replaced by its tangent line `ω(k) ≈ ω₀ + ω₀'(k − k₀)` at `k₀`. -/
def linWavePacket (φ : ℝ → ℂ) (k0 ω0 dω0 : ℝ) (x t : ℝ) : ℂ :=
  ((1 / √(2 * π) : ℝ) : ℂ) * ∫ k : ℝ,
    φ k * exp (I * ((k * x - (ω0 + dω0 * (k - k0)) * t : ℝ) : ℂ))

/-- Griffiths Eq. (2.107): after `k = k₀ + s`, the linearised packet is a ripple
`e^{i(k₀x − ω₀t)}` times an envelope `∫ φ(k₀+s) e^{is(x − ω₀' t)} ds` which depends on
`x` and `t` only through `x − ω₀' t`. (An exact identity for the linearised integrand.) -/
theorem linWavePacket_eq (φ : ℝ → ℂ) (k0 ω0 dω0 x t : ℝ) :
    linWavePacket φ k0 ω0 dω0 x t
      = ((1 / √(2 * π) : ℝ) : ℂ) * (exp (I * ((k0 * x - ω0 * t : ℝ) : ℂ))
        * ∫ s : ℝ, φ (s + k0) * exp (I * ((s * (x - dω0 * t) : ℝ) : ℂ))) := by
  unfold linWavePacket
  have hsub : ∫ k : ℝ, φ k * exp (I * ((k * x - (ω0 + dω0 * (k - k0)) * t : ℝ) : ℂ))
      = ∫ s : ℝ, φ (s + k0)
          * exp (I * (((s + k0) * x - (ω0 + dω0 * ((s + k0) - k0)) * t : ℝ) : ℂ)) :=
    (integral_add_right_eq_self
      (fun k : ℝ => φ k * exp (I * ((k * x - (ω0 + dω0 * (k - k0)) * t : ℝ) : ℂ))) k0).symm
  rw [hsub]
  have hpt : ∀ s : ℝ, φ (s + k0)
      * exp (I * (((s + k0) * x - (ω0 + dω0 * ((s + k0) - k0)) * t : ℝ) : ℂ))
      = exp (I * ((k0 * x - ω0 * t : ℝ) : ℂ))
        * (φ (s + k0) * exp (I * ((s * (x - dω0 * t) : ℝ) : ℂ))) := by
    intro s
    have harg : I * (((s + k0) * x - (ω0 + dω0 * ((s + k0) - k0)) * t : ℝ) : ℂ)
        = I * ((k0 * x - ω0 * t : ℝ) : ℂ) + I * ((s * (x - dω0 * t) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.exp_add]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]

/-- Griffiths Eq. (2.109): the group velocity `dω/dk = ħk/m` for `ω = ħk²/2m`. -/
theorem vGroup_free (ħ m k : ℝ) : deriv (fun κ : ℝ => freqOmega ħ m κ) k = ħ * k / m := by
  have h : HasDerivAt (fun κ : ℝ => ħ * κ ^ 2 / (2 * m)) (ħ * (2 * k) / (2 * m)) k := by
    have := ((hasDerivAt_pow 2 k).const_mul ħ).div_const (2 * m)
    convert this using 1
    norm_num
  show deriv (fun κ : ℝ => ħ * κ ^ 2 / (2 * m)) k = ħ * k / m
  rw [h.deriv]
  ring

/-- Griffiths Eq. (2.108): the phase velocity `ω/k = ħk/2m` (for `k ≠ 0`). -/
theorem vPhase_free {ħ m k : ℝ} (hk : k ≠ 0) (hm : m ≠ 0) :
    freqOmega ħ m k / k = ħ * k / (2 * m) := by
  unfold freqOmega
  field_simp

/-- Griffiths Eqs. (2.109)–(2.110): for `k > 0` the group velocity equals the classical speed
`√(2E/m)` and is twice the phase velocity. -/
theorem group_velocity_eq_classical {ħ m k : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hk : 0 < k) :
    Real.sqrt (2 * freeE ħ m k / m) = deriv (fun κ : ℝ => freqOmega ħ m κ) k ∧
      deriv (fun κ : ℝ => freqOmega ħ m κ) k = 2 * (freqOmega ħ m k / k) := by
  constructor
  · rw [vClassical_eq_two_vQuantum hħ hm, vGroup_free, abs_of_pos hk]
    ring
  · rw [vGroup_free, vPhase_free hk.ne' hm.ne']
    ring

/-! ## Problem 2.19: Fourier series and Plancherel (finite truncations) -/

/-- The exponential basis `e^{inπx/a}` (Griffiths Problem 2.19(a)). -/
def expBasis (a : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  exp (I * ((((n : ℝ) * π * x / a) : ℝ) : ℂ))

/-- Problem 2.19(a): the exponential coefficients `cₙ` (`n ∈ ℤ`) of
`f(x) = Σ_{n≥0} [aₙ sin(nπx/a) + bₙ cos(nπx/a)]` (here `sA = a`, `cA = b`):
`c₀ = b₀`, `cₙ = (bₙ − i aₙ)/2`, `c₋ₙ = (bₙ + i aₙ)/2` for `n > 0`. -/
def fourierCoef (sA cA : ℕ → ℂ) (n : ℤ) : ℂ :=
  if n = 0 then cA 0
  else if 0 < n then (cA n.toNat - I * sA n.toNat) / 2
  else (cA (-n).toNat + I * sA (-n).toNat) / 2

/-- Problem 2.19(a), one pair of terms: `cₙ e^{inπx/a} + c₋ₙ e^{−inπx/a} = aₙ sin(nπx/a) + bₙ cos(nπx/a)`
for `n ≥ 1`. -/
theorem fourier_term_identity (sA cA : ℕ → ℂ) (a x : ℝ) (n : ℕ) (hn : 0 < n) :
    fourierCoef sA cA (n : ℤ) * expBasis a (n : ℤ) x
      + fourierCoef sA cA (-(n : ℤ)) * expBasis a (-(n : ℤ)) x
      = sA n * Complex.sin ((((n : ℝ) * π * x / a) : ℝ) : ℂ)
        + cA n * Complex.cos ((((n : ℝ) * π * x / a) : ℝ) : ℂ) := by
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hpos : 0 < (n : ℤ) := by exact_mod_cast hn
  have hneg0 : -(n : ℤ) ≠ 0 := by omega
  have hneg : ¬ (0 < -(n : ℤ)) := by omega
  have hton1 : ((n : ℤ)).toNat = n := by simp
  have hton2 : (-(-(n : ℤ))).toNat = n := by simp
  have h1 : expBasis a (n : ℤ) x = Complex.cos ((((n : ℝ) * π * x / a) : ℝ) : ℂ)
      + Complex.sin ((((n : ℝ) * π * x / a) : ℝ) : ℂ) * I := by
    unfold expBasis
    rw [← Complex.exp_mul_I]
    congr 1
    push_cast
    ring
  have h2 : expBasis a (-(n : ℤ)) x = Complex.cos ((((n : ℝ) * π * x / a) : ℝ) : ℂ)
      - Complex.sin ((((n : ℝ) * π * x / a) : ℝ) : ℂ) * I := by
    unfold expBasis
    rw [show I * ((((-(n : ℤ) : ℤ) : ℝ) * π * x / a : ℝ) : ℂ)
        = (-((((n : ℝ) * π * x / a) : ℝ) : ℂ)) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  unfold fourierCoef
  rw [if_neg hn0, if_pos hpos, if_neg hneg0, if_neg hneg, hton1, hton2, h1, h2]
  linear_combination (-sA n * Complex.sin ((((n : ℝ) * π * x / a) : ℝ) : ℂ)) * I_sq

/-- The partial sum `Σ_{n=0}^{N} [aₙ sin(nπx/a) + bₙ cos(nπx/a)]` of Problem 2.19(a). -/
def fourierPartial (sA cA : ℕ → ℂ) (a x : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), (sA n * Complex.sin ((((n : ℝ) * π * x / a) : ℝ) : ℂ)
    + cA n * Complex.cos ((((n : ℝ) * π * x / a) : ℝ) : ℂ))

theorem fourierPartial_succ (sA cA : ℕ → ℂ) (a x : ℝ) (N : ℕ) :
    fourierPartial sA cA a x (N + 1) = fourierPartial sA cA a x N
      + (sA (N + 1) * Complex.sin ((((((N + 1 : ℕ) : ℝ)) * π * x / a) : ℝ) : ℂ)
        + cA (N + 1) * Complex.cos ((((((N + 1 : ℕ) : ℝ)) * π * x / a) : ℝ) : ℂ)) := by
  unfold fourierPartial
  rw [Finset.sum_range_succ]

/-- Problem 2.19(a), finite truncation: the sine–cosine partial sum equals the symmetric
exponential partial sum `Σ_{n=−N}^{N} cₙ e^{inπx/a}`. (Convergence of the infinite series is
not formalised.) -/
theorem fourierPartial_eq_exp (sA cA : ℕ → ℂ) (a x : ℝ) (N : ℕ) :
    fourierPartial sA cA a x N = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      fourierCoef sA cA n * expBasis a n x := by
  induction N with
  | zero => simp [fourierPartial, fourierCoef, expBasis]
  | succ N ih =>
    have hI : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)
        = insert (-((N : ℤ) + 1)) (insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have hn1 : -((N : ℤ) + 1) ∉ insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, not_or]
      omega
    have hn2 : ((N : ℤ) + 1) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc, not_and, not_le]
      omega
    have term := fourier_term_identity sA cA a x (N + 1) (Nat.succ_pos N)
    rw [fourierPartial_succ, hI, Finset.sum_insert hn1, Finset.sum_insert hn2, ← ih]
    push_cast at term ⊢
    linear_combination -term

/-- Problem 2.19(a)/(b): orthogonality `∫_{−a}^{a} e^{inπx/a} dx = 2a δ_{n0}`. -/
theorem expBasis_integral (a : ℝ) (ha : 0 < a) (n : ℤ) :
    ∫ x in (-a)..a, expBasis a n x = if n = 0 then 2 * (a : ℂ) else 0 := by
  have hfun : (fun x : ℝ => expBasis a n x)
      = fun x : ℝ => exp ((I * (((n : ℝ) * π / a : ℝ) : ℂ)) * (x : ℂ)) := by
    funext x
    unfold expBasis
    congr 1
    push_cast
    ring
  rw [hfun]
  split_ifs with hn
  · subst hn
    simp
    ring
  · have hne : (n : ℝ) * π / a ≠ 0 :=
      div_ne_zero (mul_ne_zero (by exact_mod_cast hn) Real.pi_ne_zero) ha.ne'
    have hc : I * (((n : ℝ) * π / a : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hne)
    rw [integral_exp_mul_complex hc]
    have hexp : exp (I * (((n : ℝ) * π / a : ℝ) : ℂ) * (a : ℂ))
        = exp (I * (((n : ℝ) * π / a : ℝ) : ℂ) * ((-a : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨n, ?_⟩
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      push_cast
      field_simp
      ring
    rw [hexp, sub_self, zero_div]

/-- Products of basis functions: `e^{inπx/a} e^{imπx/a} = e^{i(n+m)πx/a}`. -/
theorem expBasis_mul (a : ℝ) (n m : ℤ) (x : ℝ) :
    expBasis a n x * expBasis a m x = expBasis a (n + m) x := by
  unfold expBasis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Problem 2.19(b): for a finite exponential series `f(x) = Σ_{|n|≤N} cₙ e^{inπx/a}`, the
coefficient formula `cₘ = (1/2a) ∫_{−a}^{a} f(x) e^{−imπx/a} dx` holds for `|m| ≤ N`. -/
theorem fourierCoef_extract (a : ℝ) (ha : 0 < a) (c : ℤ → ℂ) (N : ℕ) (m : ℤ)
    (hm : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    (1 / (2 * (a : ℂ))) * ∫ x in (-a)..a,
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * expBasis a n x) * expBasis a (-m) x = c m := by
  have hcont : ∀ n : ℤ, Continuous (fun x : ℝ => expBasis a n x) := fun n => by
    unfold expBasis
    fun_prop
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hpt : ∀ n : ℤ, ∀ x : ℝ, c n * expBasis a n x * expBasis a (-m) x
      = c n * expBasis a (n + -m) x := fun n x => by
    rw [mul_assoc, expBasis_mul]
  simp_rw [Finset.sum_mul, hpt]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro n _
    exact ((hcont (n + -m)).const_mul (c n)).intervalIntegrable _ _
  simp_rw [intervalIntegral.integral_const_mul, expBasis_integral a ha]
  rw [Finset.sum_eq_single m]
  · have hm0 : m + -m = 0 := by ring
    simp only [hm0, if_true]
    field_simp
  · intro b _ hb
    have hne : b + -m ≠ 0 := by
      intro h
      apply hb
      omega
    simp [hne]
  · intro h
    exact absurd hm h

/-- Scalar identity behind Problem 2.19(c): `(1/√2π) · √(2/π) · π = 1`. -/
theorem fourier_scalar_one : (1 / √(2 * π)) * √(2 / π) * π = 1 := by
  have h1 : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
  have h2 : √(2 / π) = √2 / √π := Real.sqrt_div (by norm_num) π
  have hpi : √π * √π = π := Real.mul_self_sqrt pi_pos.le
  have hp : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have h2p : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  rw [h1, h2, show (1 / (√2 * √π)) * (√2 / √π) * π = (√2 / √2) * (π / (√π * √π)) by ring,
    hpi, div_self h2p.ne', div_self pi_pos.ne', one_mul]

/-- Scalar identity behind Problem 2.19(c): `(1/√2π) · 2 = √(2/π)`. -/
theorem fourier_scalar_two : (1 / √(2 * π)) * 2 = √(2 / π) := by
  have h1 : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
  have h2 : √(2 / π) = √2 / √π := Real.sqrt_div (by norm_num) π
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have h2p : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  rw [h1, h2, div_mul_eq_mul_div, one_mul, div_eq_div_iff (mul_pos h2p hp).ne' hp.ne', ← mul_assoc, hs2]

/-- Problem 2.19(c), finite form: with `kₙ = nπ/a`, `Δk = π/a` and `F(kₙ) = √(2/π) a cₙ`,
`(1/√2π) Σ_n F(kₙ) e^{ikₙx} Δk = Σ_n cₙ e^{inπx/a}`. -/
theorem problem2_19c_sum (a : ℝ) (ha : 0 < a) (c : ℤ → ℂ) (S : Finset ℤ) (x : ℝ) :
    ((1 / √(2 * π) : ℝ) : ℂ) * ∑ n ∈ S,
        ((√(2 / π) : ℝ) : ℂ) * (a : ℂ) * c n * expBasis a n x * ((π : ℂ) / (a : ℂ))
      = ∑ n ∈ S, c n * expBasis a n x := by
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hK : (a : ℂ) * ((π : ℂ) / (a : ℂ)) = π := by field_simp
  have hsC : ((1 / √(2 * π) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ) * (π : ℂ) = 1 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) fourier_scalar_one
    push_cast at this ⊢
    linear_combination this
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  push_cast at hsC ⊢
  linear_combination (c n * expBasis a n x * (1 / ((√(2 * π) : ℝ) : ℂ))
      * ((√(2 / π) : ℝ) : ℂ)) * hK + (c n * expBasis a n x) * hsC

/-- Problem 2.19(c), finite form: `F(kₘ) = (1/√2π) ∫_{−a}^{a} f(x) e^{−ikₘx} dx`, with
`F(kₘ) = √(2/π) a cₘ`, for `f = Σ_{|n|≤N} cₙ e^{inπx/a}`. -/
theorem problem2_19c_transform (a : ℝ) (ha : 0 < a) (c : ℤ → ℂ) (N : ℕ) (m : ℤ)
    (hm : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    ((1 / √(2 * π) : ℝ) : ℂ) * ∫ x in (-a)..a,
        (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * expBasis a n x) * expBasis a (-m) x
      = ((√(2 / π) : ℝ) : ℂ) * (a : ℂ) * c m := by
  have hext := fourierCoef_extract a ha c N m hm
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hsC : ((1 / √(2 * π) : ℝ) : ℂ) * 2 = ((√(2 / π) : ℝ) : ℂ) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) fourier_scalar_two
    push_cast at this ⊢
    linear_combination this
  have hI : ∫ x in (-a)..a,
        (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * expBasis a n x) * expBasis a (-m) x
      = 2 * (a : ℂ) * c m := by
    rw [← hext]
    field_simp
  rw [hI]
  push_cast at hsC ⊢
  linear_combination ((a : ℂ) * c m) * hsC

/-- Problem 2.19(d): Plancherel's theorem in the form `∫|F|² dk = ∫|f|² dx` for the transform
`F(k) = (1/√2π) ∫ f(x) e^{−ikx} dx`, for `f` integrable and square integrable.
STATEMENT ONLY: obtaining it as the limit `a → ∞` of the finite-interval identities needs a
Riemann-sum convergence argument not formalised here (Mathlib's L² Plancherel uses a different
normalisation of the Fourier transform). -/
def plancherel_statement : Prop :=
  ∀ f : ℝ → ℂ, Integrable f → Integrable (fun x => normSq (f x)) →
    ∫ k : ℝ, normSq (((1 / √(2 * π) : ℝ) : ℂ) * ∫ x : ℝ, f x * exp (-(I * (k : ℂ)) * (x : ℂ)))
      = ∫ x : ℝ, normSq (f x)

/-! ## The general solution and Eq. (2.105) -/

/-- Griffiths Eq. (2.101): the general solution `Ψ(x,t) = (1/√2π) ∫ φ(k) e^{i(kx − ħk²t/2m)} dk`
(a definition; the integral is the Lebesgue integral over `k ∈ ℝ`). -/
def generalSolution (ħ m : ℝ) (φ : ℝ → ℂ) (x t : ℝ) : ℂ :=
  ((1 / √(2 * π) : ℝ) : ℂ) * ∫ k : ℝ, φ k * exp (I * ((k * x - ħ * k ^ 2 * t / (2 * m) : ℝ) : ℂ))

/-- Scalar identity behind Eq. (2.105): `(1/√2π)(1/√(πa)) = 1/(π√(2a))`. -/
theorem scalar_two_pi_pi_a {a : ℝ} (ha : 0 < a) :
    (1 / √(2 * π)) * (1 / √(π * a)) = 1 / (π * √(2 * a)) := by
  have hm : √(2 * π) * √(π * a) = π * √(2 * a) := by
    rw [← Real.sqrt_mul (by positivity), show 2 * π * (π * a) = (π * √(2 * a)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring, Real.sqrt_sq (by positivity)]
  rw [div_mul_div_comm, one_mul, hm]

/-- Griffiths Eq. (2.105): for the box of Example 2.6 (with `A = 1/√2a`), the general solution
is `Ψ(x,t) = (1/π√2a) ∫ [sin(ka)/k] e^{i(kx − ħk²t/2m)} dk`. The integrand is written as
`sin(ka)/k` for every `k` (at `k = 0` it is a null set, so the value is irrelevant). -/
theorem ex26_eq_2_105 {ħ m a : ℝ} (ha : 0 < a) (x t : ℝ) :
    generalSolution ħ m (ex26Phi a) x t
      = ((1 / (π * √(2 * a)) : ℝ) : ℂ) * ∫ k : ℝ,
          ((Real.sin (k * a) / k : ℝ) : ℂ) * exp (I * ((k * x - ħ * k ^ 2 * t / (2 * m) : ℝ) : ℂ)) := by
  have hae : ∀ᵐ k ∂(volume : Measure ℝ), k ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  unfold generalSolution
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hae] with k hk
  rw [ex26_phi_formula a k ha hk]
  have hreal : (1 / √(2 * π)) * (Real.sin (k * a) / (k * √(π * a)))
      = (1 / (π * √(2 * a))) * (Real.sin (k * a) / k) := by
    rw [← scalar_two_pi_pi_a ha]
    ring
  have hr : ((1 / √(2 * π) : ℝ) : ℂ) * ((Real.sin (k * a) / (k * √(π * a)) : ℝ) : ℂ)
      = ((1 / (π * √(2 * a)) : ℝ) : ℂ) * ((Real.sin (k * a) / k : ℝ) : ℂ) := by
    exact_mod_cast hreal
  linear_combination (exp (I * ((k * x - ħ * k ^ 2 * t / (2 * m) : ℝ) : ℂ))) * hr

/-! ## Problem 2.21: the Gaussian wave packet (ħ = 1, as in Eq. 2.111) -/

/-- The fourth root `(2a/π)^{1/4}` written as `√(√(2a/π))`. -/
def quarterRoot (c : ℝ) : ℝ := √(√c)

/-- Gaussian initial wave function `Ψ(x,0) = A e^{−ax²}` (Griffiths Problem 2.21). -/
def gaussInit (a : ℝ) (A : ℂ) (x : ℝ) : ℂ := A * ((Real.exp (-a * x ^ 2) : ℝ) : ℂ)

/-- Griffiths Problem 2.21(a), integral: `∫|A e^{−ax²}|² dx = |A|² √(π/2a)`. -/
theorem problem2_21a_integral {a : ℝ} (ha : 0 < a) (A : ℂ) :
    ∫ x : ℝ, normSq (gaussInit a A x) = normSq A * √(π / (2 * a)) := by
  have h : ∀ x : ℝ, normSq (gaussInit a A x) = normSq A * Real.exp (-(2 * a) * x ^ 2) := by
    intro x
    unfold gaussInit
    rw [Complex.normSq_mul, Complex.normSq_ofReal, ← Real.exp_add,
      show -a * x ^ 2 + -a * x ^ 2 = -(2 * a) * x ^ 2 by ring]
  simp only [h]
  rw [integral_const_mul, integral_gaussian]

/-- Griffiths Problem 2.21(a): with `A = (2a/π)^{1/4}` the packet is normalized. -/
theorem problem2_21a_normalized {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, normSq (gaussInit a ((quarterRoot (2 * a / π) : ℝ) : ℂ) x) = 1 := by
  rw [problem2_21a_integral ha, Complex.normSq_ofReal]
  have hq : quarterRoot (2 * a / π) * quarterRoot (2 * a / π) = √(2 * a / π) :=
    Real.mul_self_sqrt (Real.sqrt_nonneg _)
  rw [hq, ← Real.sqrt_mul (by positivity), show 2 * a / π * (π / (2 * a)) = 1 by
    field_simp, Real.sqrt_one]

/-- Griffiths Eq. (2.111): `γ = √(1 + 2iat/m)` (principal branch, `ħ = 1`). -/
def gammaPacket (a m t : ℝ) : ℂ := (1 + I * ((2 * a * t / m : ℝ) : ℂ)) ^ (1 / 2 : ℂ)

/-- Griffiths Eq. (2.111): `Ψ(x,t) = (2a/π)^{1/4} (1/γ) e^{−ax²/γ²}` (`ħ = 1`). -/
def gaussPacket (a m : ℝ) (x t : ℝ) : ℂ :=
  ((quarterRoot (2 * a / π) : ℝ) : ℂ) * (gammaPacket a m t)⁻¹
    * exp (-(a : ℂ) * (x : ℂ) ^ 2 * ((gammaPacket a m t) ^ 2)⁻¹)

/-- `γ² = 1 + 2iat/m` (Griffiths Eq. 2.111). -/
theorem gammaPacket_sq (a m t : ℝ) :
    gammaPacket a m t ^ 2 = 1 + I * ((2 * a * t / m : ℝ) : ℂ) := by
  unfold gammaPacket
  have h2 : (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ := by norm_num
  rw [h2, Complex.cpow_nat_inv_pow _ (by norm_num)]

/-- `γ ≠ 0`, since `Re(γ²) = 1`. -/
theorem gammaPacket_ne_zero (a m t : ℝ) : gammaPacket a m t ≠ 0 := by
  intro h
  have h2 := gammaPacket_sq a m t
  rw [h] at h2
  have hre := congrArg Complex.re h2
  simp at hre

set_option maxHeartbeats 400000 in
/-- The derivative `dγ/dt = ia/(mγ)`, from `γ² = 1 + 2iat/m` (Griffiths Eq. 2.111). -/
theorem gammaPacket_hasDerivAt (a m t : ℝ) :
    HasDerivAt (fun s : ℝ => gammaPacket a m s) (I * a / (m * gammaPacket a m t)) t := by
  have hu : HasDerivAt (fun s : ℝ => 1 + I * ((2 * a * s / m : ℝ) : ℂ)) (I * ((2 * a / m : ℝ) : ℂ)) t := by
    have h1 : HasDerivAt (fun s : ℝ => (2 * a * s / m : ℝ)) (2 * a / m) t :=
      (((hasDerivAt_id t).const_mul (2 * a)).div_const m).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ => ((2 * a * s / m : ℝ) : ℂ)) ((2 * a / m : ℝ) : ℂ) t :=
      h1.ofReal_comp
    exact ((h2.const_mul I).const_add 1)
  have hslit : (1 + I * ((2 * a * t / m : ℝ) : ℂ)) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simp
  have hd := (Complex.hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ)) hslit).hasDerivAt.comp t hu
  have hγ0 := gammaPacket_ne_zero a m t
  have hsq := gammaPacket_sq a m t
  have hgam : (1 + I * ((2 * a * t / m : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = gammaPacket a m t := rfl
  have hu0 : (1 + I * ((2 * a * t / m : ℝ) : ℂ)) ≠ 0 := by
    rw [← hsq]
    exact pow_ne_zero 2 hγ0
  have hfun : (fun s : ℝ => gammaPacket a m s)
      = (fun z : ℂ => z ^ (1 / 2 : ℂ)) ∘ (fun s : ℝ => 1 + I * ((2 * a * s / m : ℝ) : ℂ)) := rfl
  rw [hfun]
  refine hd.congr_deriv ?_
  try dsimp only
  rw [Complex.cpow_sub _ _ hu0, Complex.cpow_one, hgam, ← hsq]
  push_cast
  field_simp

/-- Derivative of `z ↦ e^{−a z² q}` (`q ∈ ℂ` constant), used for Problem 2.21(b). -/
theorem gauss_exp_hasDerivAt (a : ℝ) (q : ℂ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => exp (-(a : ℂ) * (z : ℂ) ^ 2 * q))
      (exp (-(a : ℂ) * (x : ℂ) ^ 2 * q) * (-(a : ℂ) * (2 * (x : ℂ)) * q)) x := by
  have hy : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hp : HasDerivAt (fun z : ℝ => (z : ℂ) ^ 2) (2 * (x : ℂ)) x := by
    convert hy.pow 2 using 1
    norm_num
  exact ((hp.const_mul (-(a : ℂ))).mul_const q).cexp

/-- First `x`-derivative of `K e^{−a y² q}`. -/
theorem gauss_x_hasDerivAt (a : ℝ) (K q : ℂ) (y : ℝ) :
    HasDerivAt (fun z : ℝ => K * exp (-(a : ℂ) * (z : ℂ) ^ 2 * q))
      (K * (exp (-(a : ℂ) * (y : ℂ) ^ 2 * q) * (-(a : ℂ) * (2 * (y : ℂ)) * q))) y :=
  (gauss_exp_hasDerivAt a q y).const_mul K

/-- Second `x`-derivative of `K e^{−a y² q}`. -/
theorem gauss_xx_hasDerivAt (a : ℝ) (K q : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => K * (exp (-(a : ℂ) * (y : ℂ) ^ 2 * q) * (-(a : ℂ) * (2 * (y : ℂ)) * q)))
      (K * (exp (-(a : ℂ) * (x : ℂ) ^ 2 * q)
        * ((-(a : ℂ) * (2 * (x : ℂ)) * q) * (-(a : ℂ) * (2 * (x : ℂ)) * q)
          + (-(a : ℂ) * 2 * q)))) x := by
  have hy : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hP : HasDerivAt (fun z : ℝ => -(a : ℂ) * (2 * (z : ℂ)) * q) (-(a : ℂ) * 2 * q) x := by
    have := ((hy.const_mul 2).const_mul (-(a : ℂ))).mul_const q
    convert this using 1
    ring
  convert (((gauss_exp_hasDerivAt a q x).mul hP).const_mul K) using 1
  ring

/-- If `Ψ(·,t)` has `x`-derivative `Dx` and `Dx` has derivative `Dxx`, then `pdx2 Ψ x t = Dxx`. -/
theorem pdx2_of_hasDerivAt (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) (Dx : ℝ → ℂ) (Dxx : ℂ)
    (hx : ∀ y, HasDerivAt (fun z => Ψ z t) (Dx y) y) (hxx : HasDerivAt Dx Dxx x) :
    pdx2 Ψ x t = Dxx := by
  unfold pdx2 pdx
  have hfun : (fun y => deriv (fun z => Ψ z t) y) = Dx := funext fun y => (hx y).deriv
  rw [hfun]
  exact hxx.deriv

/-- If `Ψ(x,·)` has `t`-derivative `D`, then `pdt Ψ x t = D`. -/
theorem pdt_of_hasDerivAt (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) (D : ℂ)
    (h : HasDerivAt (fun s => Ψ x s) D t) : pdt Ψ x t = D :=
  h.deriv

set_option maxHeartbeats 1000000 in
/-- Griffiths Problem 2.21(b): the Gaussian packet of Eq. (2.111) solves the time-dependent
Schrödinger equation for `V = 0` (with `ħ = 1`, as in Eq. 2.111), for any `m ≠ 0`. -/
theorem gaussPacket_solves {a m : ℝ} (hm : m ≠ 0) :
    SchrodingerEq 1 m (fun _ _ => 0) (gaussPacket a m) := by
  intro x t
  have hγ0 := gammaPacket_ne_zero a m t
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hg := gammaPacket_hasDerivAt a m t
  have hT := ((((hg.inv hγ0).const_mul ((quarterRoot (2 * a / π) : ℝ) : ℂ)).mul
    ((((hg.pow 2).inv (pow_ne_zero 2 hγ0)).const_mul (-(a : ℂ) * (x : ℂ) ^ 2)).cexp)))
  have hx := fun y => gauss_x_hasDerivAt a (((quarterRoot (2 * a / π) : ℝ) : ℂ) * (gammaPacket a m t)⁻¹)
    ((gammaPacket a m t) ^ 2)⁻¹ y
  have hxx := gauss_xx_hasDerivAt a (((quarterRoot (2 * a / π) : ℝ) : ℂ) * (gammaPacket a m t)⁻¹)
    ((gammaPacket a m t) ^ 2)⁻¹ x
  rw [pdt_of_hasDerivAt (gaussPacket a m) x t _ hT, pdx2_of_hasDerivAt (gaussPacket a m) x t _ _ hx hxx]
  simp only [ofReal_zero, zero_mul, add_zero]
  norm_num
  field_simp
  simp only [I_sq]
  ring

/-- `|e^z|² = e^{2 Re z}`. -/
theorem normSq_exp_eq (z : ℂ) : normSq (exp z) = Real.exp (2 * z.re) := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, sq, ← Real.exp_add]
  ring_nf

/-- Griffiths Eq. (2.111) at `t = 0`: the packet reduces to the initial wave function
`(2a/π)^{1/4} e^{−ax²}` of Problem 2.21 (since `γ(0) = 1`). -/
theorem gaussPacket_initial (a m x : ℝ) :
    gaussPacket a m x 0 = gaussInit a ((quarterRoot (2 * a / π) : ℝ) : ℂ) x := by
  have h1 : gammaPacket a m 0 = 1 := by
    unfold gammaPacket
    simp
  unfold gaussPacket gaussInit
  rw [h1]
  simp [Complex.ofReal_exp]


/-- Griffiths Problem 2.21(c): `|Ψ(x,t)|² = √(2w/π) e^{−2wx²}` with
`w = a/(1 + (2at/m)²)` (proved below, with this `w`).

ERRATUM CANDIDATE: the book prints `w ≡ √(a/[1 + (2at/m)²])`, with a square root over the whole
fraction. That printed `w` does not satisfy the formula: the modulus squared is
`√(2a/π)(1+(2at/m)²)^{-1/2} e^{−2ax²/(1+(2at/m)²)}`, which equals `√(2w/π) e^{−2wx²}` only for
`w = a/(1+(2at/m)²)` (no square root). With the printed `w` the packet would spread like `√t`
at large `t`, whereas the free-particle packet spreads linearly in `t`. -/
theorem problem2_21c_normSq (a m : ℝ) (ha : 0 < a) (hm : 0 < m) (x t : ℝ) :
    normSq (gaussPacket a m x t)
      = √(2 * (a / (1 + (2 * a * t / m) ^ 2)) / π)
        * Real.exp (-2 * (a / (1 + (2 * a * t / m) ^ 2)) * x ^ 2) := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 2 * a * t / m := ⟨_, rfl⟩
  rw [← hβ]
  have hsq := gammaPacket_sq a m t
  rw [← hβ] at hsq
  have hβ1 : 0 < 1 + β ^ 2 := by positivity
  have hN : normSq (1 + I * (β : ℂ)) = 1 + β ^ 2 := by
    simp [Complex.normSq_apply, sq]
  have h2 : normSq (gammaPacket a m t) ^ 2 = 1 + β ^ 2 := by
    rw [← hN, ← hsq, map_pow]
  have hγN : normSq (gammaPacket a m t) = √(1 + β ^ 2) := by
    rw [← h2, Real.sqrt_sq (Complex.normSq_nonneg _)]
  have hinvre : ((gammaPacket a m t) ^ 2)⁻¹.re = 1 / (1 + β ^ 2) := by
    rw [hsq, Complex.inv_re, hN]
    simp
  have hE : (-(a : ℂ) * (x : ℂ) ^ 2 * ((gammaPacket a m t) ^ 2)⁻¹).re
      = -(a * x ^ 2) * (1 / (1 + β ^ 2)) := by
    rw [show -(a : ℂ) * (x : ℂ) ^ 2 * ((gammaPacket a m t) ^ 2)⁻¹
        = ((-(a * x ^ 2) : ℝ) : ℂ) * ((gammaPacket a m t) ^ 2)⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul, hinvre]
  have hq : quarterRoot (2 * a / π) * quarterRoot (2 * a / π) = √(2 * a / π) :=
    Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hs : 0 < √(1 + β ^ 2) := Real.sqrt_pos.mpr hβ1
  have hsq2 : √(2 * (a / (1 + β ^ 2)) / π) = √(2 * a / π) / √(1 + β ^ 2) := by
    rw [show 2 * (a / (1 + β ^ 2)) / π = (2 * a / π) / (√(1 + β ^ 2)) ^ 2 by
      rw [Real.sq_sqrt hβ1.le]; field_simp]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]
  unfold gaussPacket
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal,
    hγN, normSq_exp_eq, hE, hq, hsq2,
    show -2 * (a / (1 + β ^ 2)) * x ^ 2 = 2 * (-(a * x ^ 2) * (1 / (1 + β ^ 2))) by ring]
  ring

/-! ## Problem 2.20: the packet `e^{−a|x|}` -/

/-- The initial wave function of Griffiths Problem 2.20: `Ψ(x,0) = A e^{−a|x|}`. -/
def expAbsInit (a : ℝ) (A : ℂ) (x : ℝ) : ℂ := A * ((Real.exp (-a * |x|) : ℝ) : ℂ)

/-- Griffiths Problem 2.20(a), integral: `∫|A e^{−a|x|}|² dx = |A|²/a`. -/
theorem problem2_20a_integral {a : ℝ} (ha : 0 < a) (A : ℂ) :
    ∫ x : ℝ, normSq (expAbsInit a A x) = normSq A / a := by
  have h : ∀ x : ℝ, normSq (expAbsInit a A x) = normSq A * Real.exp (-(2 * a) * |x|) := by
    intro x
    unfold expAbsInit
    rw [Complex.normSq_mul, Complex.normSq_ofReal, ← Real.exp_add,
      show -a * |x| + -a * |x| = -(2 * a) * |x| by ring]
  simp only [h]
  have hc := integral_comp_abs (f := fun y : ℝ => Real.exp (-(2 * a) * y))
  have hI := integral_exp_mul_Ioi (a := -(2 * a)) (by linarith) 0
  simp only [mul_zero, Real.exp_zero] at hI
  rw [integral_const_mul, hc, hI]
  field_simp

/-! ## Statements not proved here (Eq. 2.103, Problems 2.20(b)–(d), 2.21(d)–(e)) -/

/-- Griffiths Eq. (2.102)–(2.104): the Fourier transform `F(k) = (1/√2π) ∫ f(x) e^{−ikx} dx`. -/
def fourierTransform (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  ((1 / √(2 * π) : ℝ) : ℂ) * ∫ x : ℝ, f x * exp (-(I * (k : ℂ)) * (x : ℂ))

/-- Griffiths Eq. (2.103): the inverse transform `f(x) = (1/√2π) ∫ F(k) e^{ikx} dk`. -/
def inverseFourierTransform (F : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1 / √(2 * π) : ℝ) : ℂ) * ∫ k : ℝ, F k * exp (I * (k : ℂ) * (x : ℂ))

/-- Griffiths Eq. (2.103) (statement only): for continuous `f` with `f` and its transform
integrable, `f` is recovered from its transform by the inverse transform, pointwise.
The book states this as a pair of equivalent formulas; the Fourier-inversion theorem in Mathlib
is not used here. -/
def fourierInversion_statement : Prop :=
  ∀ f : ℝ → ℂ, Continuous f → Integrable f → Integrable (fourierTransform f) →
    ∀ x : ℝ, inverseFourierTransform (fourierTransform f) x = f x

/-- Griffiths Problem 2.20(b)–(c) (statement only): `φ(k) = √(2/π) a^{3/2}/(a² + k²)` for
`Ψ(x,0) = √a e^{−a|x|}` (normalization from Problem 2.20(a)), and the solution is
`Ψ(x,t) = (1/√2π) ∫ φ(k) e^{i(kx − ħk²t/2m)} dk`. The closed form of the Fourier integral is not
formalised here. -/
def problem2_20bc_statement : Prop :=
  ∀ a : ℝ, 0 < a → ∀ k : ℝ,
    fourierTransform (expAbsInit a (√a : ℂ)) k
      = ((√(2 / π) * a ^ (3 / 2 : ℝ) / (a ^ 2 + k ^ 2) : ℝ) : ℂ)

/-- An odd real function has zero integral over `ℝ`. -/
theorem integral_eq_zero_of_odd (g : ℝ → ℝ) (hodd : ∀ x, g (-x) = -g x) : ∫ x : ℝ, g x = 0 := by
  have h1 := integral_neg_eq_self g (volume : Measure ℝ)
  simp only [hodd, integral_neg] at h1
  linarith

/-- Griffiths Problem 2.21(d), first part: `⟨x⟩ = ∫ x |Ψ(x,t)|² dx = 0` for every `t`
(the density of Eq. (2.111) is even in `x`, as proved in `problem2_21c_normSq`). -/
theorem problem2_21d_expect_x {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (t : ℝ) :
    ∫ x : ℝ, x * normSq (gaussPacket a m x t) = 0 := by
  apply integral_eq_zero_of_odd
  intro x
  rw [problem2_21c_normSq a m ha hm, problem2_21c_normSq a m ha hm]
  have hsq : (-x) ^ 2 = x ^ 2 := by ring
  rw [hsq]
  ring

/-- Griffiths Problem 2.21(d) (statement only): with `ħ = 1`, `⟨x⟩ = 0`, `⟨x²⟩ = (1+(2at/m)²)/(4a)`
and `⟨p²⟩ = a` for every `t` (`p̂ = −i ∂/∂x`, so `⟨p²⟩ = ∫|∂Ψ/∂x|² dx`, by parts). -/
def problem2_21d_statement : Prop :=
  ∀ a m : ℝ, 0 < a → 0 < m → ∀ t : ℝ,
    expectX (gaussPacket a m) t = 0 ∧
    ∫ x : ℝ, x ^ 2 * probDensity (gaussPacket a m) x t = (1 + (2 * a * t / m) ^ 2) / (4 * a) ∧
    ∫ x : ℝ, normSq (pdx (gaussPacket a m) x t) = a

/-- Griffiths Problem 2.21(e) (statement only): the uncertainty product
`σ_x σ_p = √(1+(2at/m)²)/2` is at least `1/2`, with equality at `t = 0`. -/
def problem2_21e_statement : Prop :=
  ∀ a m : ℝ, 0 < a → 0 < m → ∀ t : ℝ,
    √((1 + (2 * a * t / m) ^ 2) / (4 * a)) * √a ≥ 1 / 2

end Griffiths.Ch2
