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

end Griffiths.Ch2
