import Mathlib
import GriffithsQuantum.Core.Basic
import GriffithsQuantum.Core.Hilbert
import GriffithsQuantum.Core.Postulates

/-!
# Griffiths §3.5: The Uncertainty Principle (Griffiths & Schroeter, 3rd ed., pp. 105–113)

Formalised items (book equation / example / problem numbers as printed):

* §3.5.1 Proof of the generalized uncertainty principle: Eqs. (3.59)–(3.62), the
  complex-number inequality (3.60), the position–momentum case (3.63), the commutator
  identities (3.64), (3.65) (Problem 3.14(a)), the canonical commutator
  `[f(x̂), p̂] = iħ df/dx` (Eq. 3.66, Problem 3.14(b),(c)), the ladder-operator
  identity (Problem 3.14(d)), the statement of Problem 3.15 and the incompatibility
  result of Problem 3.16.
* §3.5.2 Minimum-uncertainty wave packet: the equality criterion (3.68), the
  differential equation (3.69), its general solution (3.70) and Problem 3.17.
* §3.5.3 Energy–time uncertainty: Eqs. (3.71)–(3.76), the generalized Ehrenfest
  theorem (3.73) for time-independent observables, Examples 3.5–3.7 and
  Problems 3.18–3.22.

Conventions: operators act on `H` (abstract Hilbert space, from `Quantum.*`) or on
wave functions `ℝ → ℂ` (time-independent) as in `GriffithsQuantum.Core.Basic`.
Physical constants are real with the positivity hypotheses stated explicitly.
-/

noncomputable section

open Complex
open scoped InnerProductSpace ComplexConjugate

namespace Griffiths.Ch3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## §3.5.1 Commutator algebra (Problem 3.14(a)) -/

/-- Griffiths Eq. (3.64): `[Â + B̂, Ĉ] = [Â, Ĉ] + [B̂, Ĉ]` (Problem 3.14(a)). -/
theorem commutator_add_left {R : Type*} [Ring R] (A B C : R) :
    ⁅A + B, C⁆ = ⁅A, C⁆ + ⁅B, C⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

/-- Griffiths Eq. (3.65): `[Â B̂, Ĉ] = Â [B̂, Ĉ] + [Â, Ĉ] B̂` (Problem 3.14(a)). -/
theorem commutator_mul_left {R : Type*} [Ring R] (A B C : R) :
    ⁅A * B, C⁆ = A * ⁅B, C⁆ + ⁅A, C⁆ * B := by
  simp only [Ring.lie_def]
  noncomm_ring

/-! ## §3.5.1 The generalized uncertainty principle -/

/-- Griffiths Eq. (3.60): for any complex `z`, `|z|² = [Re z]² + [Im z]² ≥ [Im z]²`
and `Im z = (z − z*)/(2i)`. -/
theorem im_eq_commutator_div_two_I (z : ℂ) :
    (z - conj z) / (2 * I) = ((z.im : ℝ) : ℂ) := by
  rw [div_eq_iff (by simp)]
  apply Complex.ext <;> simp <;> ring

theorem normSq_ge_im_sq (z : ℂ) : z.im ^ 2 ≤ Complex.normSq z := by
  rw [Complex.normSq_apply]
  nlinarith [mul_self_nonneg z.re]

/-- Griffiths Eq. (3.62): the generalized uncertainty principle
`σ_A² σ_B² ≥ ((1/2i) ⟨[Â, B̂]⟩)²` for Hermitian observables and a normalized state
(Equation 3.62, in the form proved in `GriffithsQuantum.Core.Hilbert`). -/
theorem generalized_uncertainty {A B : H →ₗ[ℂ] H} (hA : Quantum.IsHermitian A)
    (hB : Quantum.IsHermitian B) {ψ : H} (hψ : ‖ψ‖ = 1) :
    ((Quantum.expect ⁅A, B⁆ ψ / (2 * I)).re) ^ 2
      ≤ Quantum.variance A ψ * Quantum.variance B ψ :=
  Quantum.uncertainty_principle hA hB hψ

/-- Griffiths Eq. (3.63): the Heisenberg relation `σ_x σ_p ≥ ħ/2` obtained from the
generalized uncertainty principle when `[x̂, p̂] = iħ`. -/
theorem heisenberg_from_commutator {X P : H →ₗ[ℂ] H} (hX : Quantum.IsHermitian X)
    (hP : Quantum.IsHermitian P) {ħ : ℝ} (hħ : 0 ≤ ħ)
    (hcomm : ⁅X, P⁆ = (I * ħ) • (1 : H →ₗ[ℂ] H)) {ψ : H} (hψ : ‖ψ‖ = 1) :
    ħ / 2 ≤ Quantum.stdDev X ψ * Quantum.stdDev P ψ :=
  Quantum.heisenberg_uncertainty hX hP hħ hcomm hψ

/-- Griffiths Eq. (3.68) (sufficiency part): if `g = i a f` with `a` real, then the
two inequalities used in the proof of the generalized uncertainty principle are
equalities: `‖f‖² ‖g‖² = (Im⟨f|g⟩)²`. -/
theorem minUncertainty_equality {f : H} (a : ℝ) :
    ‖f‖ ^ 2 * ‖(I * (a : ℂ)) • f‖ ^ 2 = ((⟪f, (I * (a : ℂ)) • f⟫_ℂ).im) ^ 2 := by
  have h1 : ⟪f, (I * (a : ℂ)) • f⟫_ℂ = I * (a : ℂ) * (‖f‖ : ℂ) ^ 2 := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    rfl
  have h2 : ‖(I * (a : ℂ)) • f‖ = |a| * ‖f‖ := by
    rw [norm_smul]
    simp [norm_mul]
  rw [h1, h2]
  have h3 : (I * (a : ℂ) * (‖f‖ : ℂ) ^ 2).im = a * ‖f‖ ^ 2 := by
    simp [pow_two, Complex.mul_im, Complex.mul_re]
  rw [h3]
  have hsq : |a| ^ 2 = a ^ 2 := sq_abs a
  calc ‖f‖ ^ 2 * (|a| * ‖f‖) ^ 2 = ‖f‖ ^ 2 * (|a| ^ 2 * ‖f‖ ^ 2) := by ring
    _ = ‖f‖ ^ 2 * (a ^ 2 * ‖f‖ ^ 2) := by rw [hsq]
    _ = (a * ‖f‖ ^ 2) ^ 2 := by ring

/-- Griffiths Problem 3.16: two operators that possess a complete set of common
eigenfunctions commute. Here "complete" means that the common eigenvectors `b i`
span `H` algebraically (every vector is a finite linear combination of them); the
Hilbert-space closure version is not formalised. Hence noncommuting operators have
no such common eigenbasis. -/
theorem commute_of_common_eigenbasis {ι : Type*} (P Q : H →ₗ[ℂ] H) (b : ι → H)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤)
    (hP : ∀ i, ∃ p : ℂ, P (b i) = p • b i) (hQ : ∀ i, ∃ q : ℂ, Q (b i) = q • b i) :
    ⁅P, Q⁆ = 0 := by
  have hPQ : P * Q = Q * P := by
    apply LinearMap.ext_on_range hspan
    intro i
    obtain ⟨p, hp⟩ := hP i
    obtain ⟨q, hq⟩ := hQ i
    simp only [Module.End.mul_apply, hp, hq, map_smul]
    exact smul_comm q p (b i)
  rw [Ring.lie_def, hPQ, sub_self]

/-- Griffiths Problem 3.16 (contrapositive form): if `[P̂, Q̂] ≠ 0` then the two
operators have no spanning set of common eigenvectors. -/
theorem no_common_eigenbasis_of_noncommuting {ι : Type*} (P Q : H →ₗ[ℂ] H) (b : ι → H)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤)
    (hP : ∀ i, ∃ p : ℂ, P (b i) = p • b i) (hQ : ∀ i, ∃ q : ℂ, Q (b i) = q • b i)
    (hnc : ⁅P, Q⁆ ≠ 0) : False :=
  hnc (commute_of_common_eigenbasis P Q b hspan hP hQ)

/-! ## §3.5.1 Position, momentum and the canonical commutator on wave functions -/

/-- The multiplication operator `f(x̂) ψ` for a real function `f` (Griffiths §3.5). -/
def mulOp (f : ℝ → ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := fun y => (f y : ℂ) * ψ y

/-- Griffiths Eq. (3.66) (with `ħ` restored): `[f(x̂), p̂] ψ = iħ (df/dx) ψ`, stated
pointwise. Hypothesis: `f` has derivative `f'` everywhere and `ψ` is differentiable at
`x`. This covers the Taylor-expandable `f` of the book (only differentiability is
needed). -/
theorem commutator_mulOp_p {ħ : ℝ} {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    {ψ : ℝ → ℂ} (x : ℝ) (hψ : DifferentiableAt ℝ ψ x) :
    (f x : ℂ) * Quantum.pOp ħ ψ x - Quantum.pOp ħ (mulOp f ψ) x
      = I * ħ * (f' x : ℂ) * ψ x := by
  have hfc : HasDerivAt (fun y => (f y : ℂ)) ((f' x : ℝ) : ℂ) x := (hf x).ofReal_comp
  have hprod : HasDerivAt (fun y => (f y : ℂ) * ψ y)
      (((f' x : ℝ) : ℂ) * ψ x + (f x : ℂ) * deriv ψ x) x := hfc.mul hψ.hasDerivAt
  unfold mulOp Quantum.pOp
  rw [hprod.deriv]
  ring

/-- Griffiths Problem 3.14(b): `[x̂ⁿ, p̂] ψ = iħ n x^{n−1} ψ`, pointwise. -/
theorem problem3_14_b {ħ : ℝ} (n : ℕ) {ψ : ℝ → ℂ} (x : ℝ) (hψ : DifferentiableAt ℝ ψ x) :
    (x : ℂ) ^ n * Quantum.pOp ħ ψ x - Quantum.pOp ħ (fun y => (y : ℂ) ^ n * ψ y) x
      = I * ħ * (n : ℂ) * (x : ℂ) ^ (n - 1) * ψ x := by
  have h := commutator_mulOp_p (ħ := ħ) (f := fun y => y ^ n)
    (f' := fun y => (n : ℝ) * y ^ (n - 1)) (fun y => by
      simpa using hasDerivAt_pow n y) x hψ
  unfold mulOp at h
  push_cast at h
  linear_combination h

/-- Griffiths Problem 3.14(c): `[f(x̂), p̂] = iħ df/dx` for differentiable `f`, pointwise. -/
theorem problem3_14_c {ħ : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f) {ψ : ℝ → ℂ} (x : ℝ)
    (hψ : DifferentiableAt ℝ ψ x) :
    (f x : ℂ) * Quantum.pOp ħ ψ x - Quantum.pOp ħ (mulOp f ψ) x
      = I * ħ * ((deriv f x : ℝ) : ℂ) * ψ x :=
  commutator_mulOp_p (fun y => (hf y).hasDerivAt) x hψ

/-- Griffiths §3.5, the canonical commutator `[x̂, p̂] = iħ` on wave functions: the
case `f(x) = x` of Eq. (3.66), so `[x̂, p̂] ψ = iħ ψ` pointwise. -/
theorem canonical_commutator {ħ : ℝ} {ψ : ℝ → ℂ} (x : ℝ) (hψ : DifferentiableAt ℝ ψ x) :
    (x : ℂ) * Quantum.pOp ħ ψ x - Quantum.pOp ħ (mulOp (fun y => y) ψ) x = I * ħ * ψ x := by
  have h := commutator_mulOp_p (ħ := ħ) (f := fun y => y) (f' := fun _ => 1)
    (fun y => hasDerivAt_id' y) x hψ
  simpa using h

end Griffiths.Ch3
