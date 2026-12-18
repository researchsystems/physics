import Mathlib
import GriffithsQuantum.Core.Basic
import GriffithsQuantum.Core.Hilbert
import GriffithsQuantum.Core.Postulates

/-!
# Griffiths §3.5: The Uncertainty Principle (Griffiths & Schroeter, 3rd ed., pp. 105–121)

Formalised items (book equation / example / problem numbers as printed):

* §3.5.1 Generalized uncertainty principle: Eqs. (3.59)–(3.62) (the Core theorem
  `Quantum.uncertainty_principle`, with the complex inequality (3.60) as
  `normSq_ge_im_sq`), the position–momentum case (3.63), the commutator identities
  (3.64), (3.65) (Problem 3.14(a)), the canonical commutator and `[f(x̂), p̂] = iħ f'`
  (Eq. 3.66, Problem 3.14(b),(c)), the ladder-operator commutators `[Ĥ, â±] = ±ħω â±`
  (Eq. 3.67, Problem 3.14(d)), Problem 3.15 ("your name" uncertainty principle), Problem
  3.16 (noncommuting operators have no common eigenbasis; algebraic-span version).
* §3.5.2 Minimum-uncertainty packet: the equality criterion (3.68, both directions for
  `f ≠ 0`: `minUncertainty_iff`, `norm_sq_eq_im_sq_iff`), the differential equation (3.69) for
  the packet (3.70), and Problem 3.17.
* §3.5.3 Energy–time uncertainty: Eq. (3.71) (cross-reference to `heisenberg_from_commutator`),
  Eq. (3.72) (`energyTime_statement`), the generalized Ehrenfest theorem (3.73, with and
  without a time-dependent observable), the energy–time bounds (3.74) and (3.76) with the
  definitions (3.75) (`timeSpread`), Examples 3.5, 3.6, 3.7, Problems 3.18(a)–(d), 3.19(a)–(b)
  (abstract and wave-packet forms), 3.20 (closed forms as a statement; closed-form algebra
  proved), 3.22.
* Not formalised: Problem 3.21 (exact energy–time test for the Gaussian packet of Problem 2.42;
  the Problem 2.42 closed form is not in the Ch02 files yet).

Caveat on the abstract results: the abstract operator statements (`heisenberg_from_commutator`,
`problem3_15`, `problem3_18_*`, `energy_time_uncertainty`, …) take `Quantum.IsHermitian`
operators defined on all of `H`. If `H` were complete such operators with `[X,P] = iħ` for
`ħ ≠ 0` cannot exist (Wintner / Hellinger–Toeplitz), so these results are non-vacuous only on
non-complete `H`, such as a dense subspace of `L²(ℝ)`. The concrete `ℝ → ℂ` results
(`commutator_mulOp_p`, `problem3_14_c`, `canonical_commutator`, `wavePacket_solves_3_69`) do
not carry this caveat.

Conventions: operators act on an abstract Hilbert space `H` (`Quantum.*`), or on
wave functions `ℝ → ℂ` (time-independent) as in `GriffithsQuantum.Core.Basic`. Physical
constants are real with the positivity hypotheses stated explicitly. Time evolution is
encoded by a curve `ψ : ℝ → H` with `ψ'(t) = −(i/ħ) Ĥ ψ(t)`; differentiability of `Q̂ψ(s)`
is a stated regularity hypothesis. Operator algebra uses `Ring.lie_def` (the Lie-algebra
lemmas for `Module.End` are not used because of instance mismatches).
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

/-- Griffiths Eq. (3.60), first step: `|z|² = [Re z]² + [Im z]²`. -/
theorem normSq_eq_re_sq_add_im_sq (z : ℂ) : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.normSq_apply]
  ring

/-- Griffiths Eq. (3.60), identity used in (3.61): `Im z = (z − z*)/(2i)`. -/
theorem im_eq_sub_conj_div_two_I (z : ℂ) :
    (z - conj z) / (2 * I) = ((z.im : ℝ) : ℂ) := by
  rw [div_eq_iff (by simp)]
  apply Complex.ext <;> simp <;> ring

/-- Griffiths Eq. (3.60), last step: `[Im z]² ≤ |z|²`. -/
theorem normSq_ge_im_sq (z : ℂ) : z.im ^ 2 ≤ Complex.normSq z := by
  rw [normSq_eq_re_sq_add_im_sq]
  nlinarith [sq_nonneg z.re]

/-- Griffiths Eq. (3.59), the Schwarz step: `|⟨f|g⟩|² ≤ ‖f‖² ‖g‖²`. -/
theorem schwarz_normSq {f g : H} :
    Complex.normSq ⟪f, g⟫_ℂ ≤ ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) f g) 2
  rwa [mul_pow] at h2

/-- Griffiths Eq. (3.61): `((⟨f|g⟩ − ⟨g|f⟩)/(2i))` is real and equals `Im⟨f|g⟩`, so its
square is bounded by `‖f‖² ‖g‖²`. -/
theorem sub_inner_div_two_I_sq_le {f g : H} :
    ((⟪f, g⟫_ℂ - ⟪g, f⟫_ℂ) / (2 * I)).re ^ 2 ≤ ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  have hc : (starRingEnd ℂ) ⟪f, g⟫_ℂ = ⟪g, f⟫_ℂ := inner_conj_symm g f
  rw [← hc, im_eq_sub_conj_div_two_I, Complex.ofReal_re]
  have h1 : (⟪f, g⟫_ℂ).im ^ 2 ≤ Complex.normSq ⟪f, g⟫_ℂ := normSq_ge_im_sq _
  exact h1.trans (schwarz_normSq)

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

/-- Helper for Eq. (3.68): the vector-level identity `‖f‖² ‖i a f‖² = (Im⟨f|i a f⟩)²`
for `a` real (the two Cauchy–Schwarz-type steps are equalities here). The criterion itself
is `minUncertainty_iff` below. -/
theorem minUncertainty_norm_identity {f : H} (a : ℝ) :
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

/-- Local copy of the (private) Core identity `⟨f|g⟩ − ⟨g|f⟩ = ⟨[Â,B̂]⟩` for
`f = (Â − ⟨Â⟩)Ψ`, `g = (B̂ − ⟨B̂⟩)Ψ`, `‖Ψ‖ = 1`. -/
theorem dev_inner_sub_conj' {A B : H →ₗ[ℂ] H} (hA : Quantum.IsHermitian A)
    (hB : Quantum.IsHermitian B) {ψ : H} (hψ : ‖ψ‖ = 1) :
    ⟪Quantum.deviation A ψ, Quantum.deviation B ψ⟫_ℂ
        - (starRingEnd ℂ) ⟪Quantum.deviation A ψ, Quantum.deviation B ψ⟫_ℂ
      = Quantum.expect ⁅A, B⁆ ψ := by
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  have hAψ' : ⟪A ψ, ψ⟫_ℂ = Quantum.expect A ψ := (hA ψ ψ).symm
  have hBψ' : ⟪B ψ, ψ⟫_ℂ = Quantum.expect B ψ := (hB ψ ψ).symm
  have hcomm : Quantum.expect ⁅A, B⁆ ψ = ⟪ψ, A (B ψ)⟫_ℂ - ⟪ψ, B (A ψ)⟫_ℂ := by
    rw [Quantum.expect, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      inner_sub_right]
  have hAB : ⟪ψ, A (B ψ)⟫_ℂ = ⟪A ψ, B ψ⟫_ℂ := hA ψ (B ψ)
  have hBA : ⟪ψ, B (A ψ)⟫_ℂ = ⟪B ψ, A ψ⟫_ℂ := hB ψ (A ψ)
  rw [hcomm, hAB, hBA]
  unfold Quantum.deviation
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, map_sub,
    map_mul, Complex.conj_conj, inner_conj_symm, hψψ, hAψ', hBψ', mul_one]
  have ha : (starRingEnd ℂ) (Quantum.expect A ψ) = Quantum.expect A ψ :=
    Complex.conj_eq_iff_im.mpr (Quantum.expect_im_eq_zero hA ψ)
  have hb : (starRingEnd ℂ) (Quantum.expect B ψ) = Quantum.expect B ψ :=
    Complex.conj_eq_iff_im.mpr (Quantum.expect_im_eq_zero hB ψ)
  have hψB : ⟪ψ, B ψ⟫_ℂ = Quantum.expect B ψ := rfl
  simp only [ha, hb, hψB]
  ring

/-- Griffiths Eq. (3.61)–(3.62): `⟨[Â,B̂]⟩/(2i) = Im⟨f|g⟩` for `f = (Â−⟨Â⟩)Ψ`,
`g = (B̂−⟨B̂⟩)Ψ` (Hermitian `Â, B̂`, normalized `Ψ`). -/
theorem expect_comm_div_two_I_eq_im {A B : H →ₗ[ℂ] H} (hA : Quantum.IsHermitian A)
    (hB : Quantum.IsHermitian B) {ψ : H} (hψ : ‖ψ‖ = 1) :
    Quantum.expect ⁅A, B⁆ ψ / (2 * I)
      = ((⟪Quantum.deviation A ψ, Quantum.deviation B ψ⟫_ℂ).im : ℂ) := by
  have hkey := dev_inner_sub_conj' hA hB hψ
  have h2I : (2 * I : ℂ) ≠ 0 := by simp
  rw [← hkey, Complex.sub_conj, div_eq_iff h2I]
  push_cast
  ring

/-- Vector-level form of the equality criterion (3.68): for `f ≠ 0`,
`‖f‖²‖g‖² = (Im⟨f|g⟩)²` holds iff `g = i a f` for some real `a`. -/
theorem norm_sq_eq_im_sq_iff {f g : H} (hf : f ≠ 0) :
    ‖f‖ ^ 2 * ‖g‖ ^ 2 = ((⟪f, g⟫_ℂ).im) ^ 2 ↔ ∃ a : ℝ, g = (I * (a : ℂ)) • f := by
  constructor
  · intro heq
    by_cases hg : g = 0
    · exact ⟨0, by simp [hg]⟩
    have hnorm : Complex.normSq ⟪f, g⟫_ℂ = ‖f‖ ^ 2 * ‖g‖ ^ 2 :=
      le_antisymm schwarz_normSq ((le_of_eq heq).trans (normSq_ge_im_sq _))
    have hre : (⟪f, g⟫_ℂ).re = 0 := by
      have h1 := normSq_eq_re_sq_add_im_sq ⟪f, g⟫_ℂ
      have h2 : (⟪f, g⟫_ℂ).re ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.mp h2
    have hcs : ‖⟪f, g⟫_ℂ‖ = ‖f‖ * ‖g‖ := by
      have h3 : ‖⟪f, g⟫_ℂ‖ ^ 2 = (‖f‖ * ‖g‖) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, hnorm, mul_pow]
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3
    obtain ⟨r, _, hgr⟩ := (norm_inner_eq_norm_iff hf hg).mp hcs
    have hfn : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hz : ⟪f, g⟫_ℂ = r * ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      rw [hgr, inner_smul_right, hfn]
    have hrre : r.re = 0 := by
      have hpos : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
      have h := congrArg Complex.re hz
      rw [hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at h
      have h4 : r.re * ‖f‖ ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp h4).resolve_right hpos
    have hr : r = I * (r.im : ℂ) := Complex.ext (by simp [hrre]) (by simp)
    exact ⟨r.im, by rw [hgr]; congr 1⟩
  · rintro ⟨a, rfl⟩
    exact minUncertainty_norm_identity a

/-- Griffiths Eq. (3.68), equality criterion for the generalized uncertainty principle
(Eq. 3.62): for Hermitian `Â, B̂`, a normalized `Ψ` and `σ_A ≠ 0` (i.e. `f = (Â−⟨Â⟩)Ψ ≠ 0`),
equality `σ_A² σ_B² = ((1/2i)⟨[Â,B̂]⟩)²` holds iff `(B̂ − ⟨B̂⟩)Ψ = i a (Â − ⟨Â⟩)Ψ` for some
real `a`. (If `σ_A = 0` both sides of (3.68) are vacuous, so the hypothesis is needed.) -/
theorem minUncertainty_iff {A B : H →ₗ[ℂ] H} (hA : Quantum.IsHermitian A)
    (hB : Quantum.IsHermitian B) {ψ : H} (hψ : ‖ψ‖ = 1) (hf : Quantum.deviation A ψ ≠ 0) :
    Quantum.variance A ψ * Quantum.variance B ψ
        = ((Quantum.expect ⁅A, B⁆ ψ / (2 * I)).re) ^ 2
      ↔ ∃ a : ℝ, Quantum.deviation B ψ = (I * (a : ℂ)) • Quantum.deviation A ψ := by
  rw [expect_comm_div_two_I_eq_im hA hB hψ, Complex.ofReal_re]
  unfold Quantum.variance
  exact norm_sq_eq_im_sq_iff hf

/-- Griffiths Eq. (3.68), sufficiency: if `(B̂ − ⟨B̂⟩)Ψ = i a (Â − ⟨Â⟩)Ψ` with `a` real, then
`σ_A² σ_B² = ((1/2i)⟨[Â,B̂]⟩)²`, i.e. the generalized uncertainty principle (3.62) is saturated. -/
theorem minUncertainty_of_proportional {A B : H →ₗ[ℂ] H} (hA : Quantum.IsHermitian A)
    (hB : Quantum.IsHermitian B) {ψ : H} (hψ : ‖ψ‖ = 1) {a : ℝ}
    (hBA : Quantum.deviation B ψ = (I * (a : ℂ)) • Quantum.deviation A ψ) :
    Quantum.variance A ψ * Quantum.variance B ψ
      = ((Quantum.expect ⁅A, B⁆ ψ / (2 * I)).re) ^ 2 := by
  rw [expect_comm_div_two_I_eq_im hA hB hψ, Complex.ofReal_re]
  unfold Quantum.variance
  rw [hBA]
  exact minUncertainty_norm_identity a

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


/-! ## §3.5.1 Problem 3.15: the "your name" uncertainty principle -/

/-- Griffiths Problem 3.15: for `[x̂, Ĥ] = (iħ/m) p̂` (the commutator computed in
Problem 3.18(c)), `σ_x σ_H ≥ (ħ/2m) |⟨p⟩|`. Stated for Hermitian `x̂`, `Ĥ`, `p̂`
on an abstract Hilbert space with normalized state. -/
theorem problem3_15 {X Ham P : H →ₗ[ℂ] H} (hX : Quantum.IsHermitian X)
    (hH : Quantum.IsHermitian Ham) (hP : Quantum.IsHermitian P) {ħ m : ℝ} (hħ : 0 ≤ ħ)
    (hm : 0 < m) (hcomm : ⁅X, Ham⁆ = (I * ħ / m) • P) {ψ : H} (hψ : ‖ψ‖ = 1) :
    ħ / (2 * m) * |(Quantum.expect P ψ).re| ≤ Quantum.stdDev X ψ * Quantum.stdDev Ham ψ := by
  have hU := Quantum.uncertainty_principle hX hH hψ
  rw [hcomm] at hU
  have hexp : Quantum.expect ((I * ħ / m) • P) ψ = (I * ħ / m) * Quantum.expect P ψ := by
    unfold Quantum.expect
    rw [LinearMap.smul_apply, inner_smul_right]
  rw [hexp] at hU
  have him : (Quantum.expect P ψ).im = 0 := Quantum.expect_im_eq_zero hP ψ
  obtain ⟨r, hr⟩ : ∃ r : ℝ, Quantum.expect P ψ = (r : ℂ) :=
    ⟨(Quantum.expect P ψ).re, Complex.ext (by simp) (by simp [him])⟩
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have key : (I * ħ / m) * Quantum.expect P ψ / (2 * I)
      = ((ħ / (2 * m) * r : ℝ) : ℂ) := by
    rw [hr]
    push_cast
    field_simp
  rw [key, Complex.ofReal_re] at hU
  have hvar : ∀ Q : H →ₗ[ℂ] H, 0 ≤ Quantum.variance Q ψ := fun Q => by
    unfold Quantum.variance; positivity
  have hsd : ∀ Q : H →ₗ[ℂ] H, Quantum.stdDev Q ψ ^ 2 = Quantum.variance Q ψ := fun Q => by
    unfold Quantum.stdDev
    exact Real.sq_sqrt (hvar Q)
  have hs0 : 0 ≤ Quantum.stdDev X ψ * Quantum.stdDev Ham ψ :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hA : 0 ≤ ħ / (2 * m) * |(Quantum.expect P ψ).re| :=
    mul_nonneg (div_nonneg hħ (by positivity)) (abs_nonneg _)
  refine (sq_le_sq₀ hA hs0).mp ?_
  have hsq : (ħ / (2 * m) * |(Quantum.expect P ψ).re|) ^ 2 = (ħ / (2 * m) * r) ^ 2 := by
    rw [hr, mul_pow, mul_pow, sq_abs]
    simp
  rw [hsq, mul_pow (Quantum.stdDev X ψ) (Quantum.stdDev Ham ψ) 2, hsd X, hsd Ham]
  exact hU

/-! ## §3.5.2 The minimum-uncertainty wave packet (Eqs. 3.69, 3.70; Problem 3.17) -/

/-- Griffiths Eq. (3.70) (with `ħ` restored, as printed):
`Ψ(x) = A exp(−a(x − ⟨x⟩)²/(2ħ)) exp(i⟨p⟩x/ħ)`. -/
def wavePacket (ħ a xbar pbar : ℝ) (A : ℂ) (x : ℝ) : ℂ :=
  A * cexp (((-a * (x - xbar) ^ 2 / (2 * ħ) : ℝ) : ℂ))
    * cexp (((pbar * x / ħ : ℝ) : ℂ) * I)

/-- The derivative of the Gaussian wave packet of Eq. (3.70):
`Ψ'(x) = Ψ(x) (−a(x − ⟨x⟩)/ħ + i⟨p⟩/ħ)`. -/
theorem wavePacket_hasDerivAt {ħ : ℝ} (hħ : ħ ≠ 0) (a xbar pbar : ℝ) (A : ℂ) (x : ℝ) :
    HasDerivAt (wavePacket ħ a xbar pbar A)
      (wavePacket ħ a xbar pbar A x * (((-(a * (x - xbar)) / ħ : ℝ) : ℂ)
        + ((pbar / ħ : ℝ) : ℂ) * I)) x := by
  have hg : HasDerivAt (fun y : ℝ => ((-a * (y - xbar) ^ 2 / (2 * ħ) : ℝ) : ℂ))
      ((-(a * (x - xbar)) / ħ : ℝ) : ℂ) x := by
    have h0 : HasDerivAt (fun y : ℝ => -a * (y - xbar) ^ 2 / (2 * ħ))
        (-a * (2 * (x - xbar) ^ (2 - 1) * 1) / (2 * ħ)) x :=
      ((((hasDerivAt_id' x).sub_const xbar).pow 2).const_mul (-a)).div_const (2 * ħ)
    refine (h0.ofReal_comp).congr_deriv ?_
    congr 1
    norm_num
    field_simp
  have hh : HasDerivAt (fun y : ℝ => ((pbar * y / ħ : ℝ) : ℂ) * I)
      (((pbar / ħ : ℝ) : ℂ) * I) x := by
    have h1 : HasDerivAt (fun y : ℝ => pbar * y / ħ) (pbar * 1 / ħ) x :=
      ((hasDerivAt_id' x).const_mul pbar).div_const ħ
    refine (h1.ofReal_comp.mul_const I).congr_deriv ?_
    congr 2
    ring
  have hE := ((hg.cexp).const_mul A).mul hh.cexp
  unfold wavePacket
  refine hE.congr_deriv ?_
  ring

/-- Griffiths Eq. (3.69) for the packet of Eq. (3.70) (with `ħ` restored):
`(−iħ d/dx − ⟨p⟩) Ψ = ia(x − ⟨x⟩) Ψ`. -/
theorem wavePacket_solves_3_69 {ħ : ℝ} (hħ : ħ ≠ 0) (a xbar pbar : ℝ) (A : ℂ) (x : ℝ) :
    (-I * ħ) * deriv (wavePacket ħ a xbar pbar A) x - (pbar : ℂ) * wavePacket ħ a xbar pbar A x
      = I * a * (x - xbar) * wavePacket ħ a xbar pbar A x := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hinv : (ħ : ℂ) * (ħ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hħc
  rw [(wavePacket_hasDerivAt hħ a xbar pbar A x).deriv]
  push_cast
  linear_combination (wavePacket ħ a xbar pbar A x * (I * (a : ℂ) * ((x : ℂ) - (xbar : ℂ))
      - I ^ 2 * (pbar : ℂ))) * hinv + (-(pbar : ℂ) * wavePacket ħ a xbar pbar A x) * I_sq

/-- Griffiths Problem 3.17: every solution of Eq. (3.69) is a constant multiple of the
Gaussian packet (3.70). Stated for differentiable `φ`. -/
theorem problem3_17 {ħ : ℝ} (hħ : ħ ≠ 0) (a xbar pbar : ℝ) {φ : ℝ → ℂ}
    (hφ : Differentiable ℝ φ)
    (hsol : ∀ x, (-I * ħ) * deriv φ x - (pbar : ℂ) * φ x = I * a * (x - xbar) * φ x) :
    ∃ A : ℂ, φ = wavePacket ħ a xbar pbar A := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hinv : (ħ : ℂ) * (ħ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hħc
  have hden : (-I * ħ : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hħc
  have hwn : ∀ x, wavePacket ħ a xbar pbar 1 x ≠ 0 := fun x => by
    simp only [wavePacket]
    exact mul_ne_zero (mul_ne_zero one_ne_zero (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  -- the common logarithmic derivative `c(x) = (ia(x − ⟨x⟩) + ⟨p⟩)/(−iħ)`
  have hw : ∀ x, HasDerivAt (wavePacket ħ a xbar pbar 1)
      (wavePacket ħ a xbar pbar 1 x * ((I * a * (x - xbar) + pbar) / (-I * ħ))) x := by
    intro x
    refine (wavePacket_hasDerivAt hħ a xbar pbar 1 x).congr_deriv ?_
    congr 1
    rw [eq_div_iff hden]
    push_cast
    linear_combination (I * (a : ℂ) * ((x : ℂ) - (xbar : ℂ)) - I ^ 2 * (pbar : ℂ)) * hinv
      + (-(pbar : ℂ)) * I_sq
  have hφ' : ∀ x, deriv φ x = (I * a * (x - xbar) + pbar) / (-I * ħ) * φ x := by
    intro x
    rw [div_mul_eq_mul_div, eq_div_iff hden]
    push_cast at hsol ⊢
    linear_combination hsol x
  have hR : ∀ y, HasDerivAt (fun z => φ z / wavePacket ħ a xbar pbar 1 z) 0 y := by
    intro y
    have h := ((hφ y).hasDerivAt).div (hw y) (hwn y)
    refine h.congr_deriv ?_
    rw [hφ' y]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun u => (hR u).differentiableAt)
    (fun u => (hR u).deriv)
  refine ⟨φ 0 / wavePacket ħ a xbar pbar 1 0, ?_⟩
  funext x
  have hx : φ x / wavePacket ħ a xbar pbar 1 x
      = φ 0 / wavePacket ħ a xbar pbar 1 0 := hconst x 0
  rw [div_eq_div_iff (hwn x) (hwn 0)] at hx
  have h1 : φ x = φ 0 / wavePacket ħ a xbar pbar 1 0 * wavePacket ħ a xbar pbar 1 x := by
    rw [div_mul_eq_mul_div, eq_div_iff (hwn 0)]
    linear_combination hx
  rw [h1]
  simp only [wavePacket]
  ring

/-! ## §3.5.3 Operator algebra for the harmonic oscillator (Problem 3.14(d), Eq. 3.67)

The operators are taken as endomorphisms `x̂, p̂ : Module.End ℂ H` satisfying the
canonical commutator `[x̂, p̂] = iħ`; the identities below are then pure algebra. -/

section OperatorAlgebra

variable {x p : Module.End ℂ H}

/-- `[p̂, x̂] = −iħ` from the canonical commutator `[x̂, p̂] = iħ` (Eq. 2.52 / 3.66). -/
theorem lie_p_x_of_canonical {ħ : ℝ}
    (hcomm : ⁅x, p⁆ = ((I * ħ : ℂ)) • (1 : Module.End ℂ H)) :
    ⁅p, x⁆ = (-(I * ħ : ℂ)) • (1 : Module.End ℂ H) := by
  have h := hcomm
  rw [Ring.lie_def] at h ⊢
  rw [show p * x - x * p = -(x * p - p * x) by abel, h, neg_smul]

/-- Bilinearity helper: `[A + B, C] = [A, C] + [B, C]` on `Module.End`. -/
theorem br_add_left' (A B C : Module.End ℂ H) : ⁅A + B, C⁆ = ⁅A, C⁆ + ⁅B, C⁆ :=
  commutator_add_left A B C

/-- Bilinearity helper: `[A, B + C] = [A, B] + [A, C]`. -/
theorem br_add_right' (A B C : Module.End ℂ H) : ⁅A, B + C⁆ = ⁅A, B⁆ + ⁅A, C⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

/-- Scalar helper: `[c • A, B] = c • [A, B]`. -/
theorem br_smul_left' (c : ℂ) (A B : Module.End ℂ H) : ⁅c • A, B⁆ = c • ⁅A, B⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Scalar helper: `[A, c • B] = c • [A, B]`. -/
theorem br_smul_right' (c : ℂ) (A B : Module.End ℂ H) : ⁅A, c • B⁆ = c • ⁅A, B⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- `[p̂², x̂] = −2iħ p̂` (used in Problem 3.14(d) and Problem 3.18(c)). -/
theorem lie_pp_x {ħ : ℝ} (hcomm : ⁅x, p⁆ = ((I * ħ : ℂ)) • (1 : Module.End ℂ H)) :
    ⁅p * p, x⁆ = (-(2 * (I * ħ : ℂ))) • p := by
  rw [commutator_mul_left, lie_p_x_of_canonical hcomm]
  simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  module

/-- `[x̂², p̂] = 2iħ x̂` (from the canonical commutator). -/
theorem lie_xx_p {ħ : ℝ} (hcomm : ⁅x, p⁆ = ((I * ħ : ℂ)) • (1 : Module.End ℂ H)) :
    ⁅x * x, p⁆ = (2 * (I * ħ : ℂ)) • x := by
  rw [commutator_mul_left, hcomm]
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  module

/-- `[p̂², p̂] = 0`. -/
theorem lie_pp_p : ⁅p * p, p⁆ = 0 := by
  simp only [Ring.lie_def, mul_assoc, sub_self]

/-- `[x̂², x̂] = 0`. -/
theorem lie_xx_x : ⁅x * x, x⁆ = 0 := by
  simp only [Ring.lie_def, mul_assoc, sub_self]

/-- The oscillator Hamiltonian operator `Ĥ = p̂²/(2m) + ½ m ω² x̂²` (Griffiths Eq. 2.47). -/
def hamOp (m ω : ℝ) (x p : Module.End ℂ H) : Module.End ℂ H :=
  ((1 / (2 * m) : ℝ) : ℂ) • (p * p) + ((m * ω ^ 2 / 2 : ℝ) : ℂ) • (x * x)

/-- Griffiths Eq. (2.48) as operators: `â₊ = c (−i p̂ + m ω x̂)` and
`â₋ = c (i p̂ + m ω x̂)`, with the normalisation `c = 1/√(2ħmω)` kept as a real parameter. -/
def ladderPlusOp (c m ω : ℝ) (x p : Module.End ℂ H) : Module.End ℂ H :=
  (c : ℂ) • ((-I) • p + ((m * ω : ℝ) : ℂ) • x)

/-- See `ladderPlusOp`: `â₋ = c (i p̂ + m ω x̂)`. -/
def ladderMinusOp (c m ω : ℝ) (x p : Module.End ℂ H) : Module.End ℂ H :=
  (c : ℂ) • (I • p + ((m * ω : ℝ) : ℂ) • x)

/-- Griffiths Problem 3.14(d) / Eq. (3.67), `+` case: `[Ĥ, â₊] = ħω â₊` for the
simple harmonic oscillator, where `[x̂, p̂] = iħ`, `m ≠ 0`. -/
theorem problem3_14_d_plus {ħ : ℝ} (c m ω : ℝ) (hm : m ≠ 0)
    (hcomm : ⁅x, p⁆ = ((I * ħ : ℂ)) • (1 : Module.End ℂ H)) :
    ⁅hamOp m ω x p, ladderPlusOp c m ω x p⁆ = ((ħ * ω : ℝ) : ℂ) • ladderPlusOp c m ω x p := by
  unfold hamOp ladderPlusOp
  simp only [br_add_left', br_add_right', br_smul_left', br_smul_right', lie_pp_p,
    lie_pp_x hcomm, lie_xx_p hcomm, smul_add, smul_smul, smul_zero, zero_add, add_zero, smul_neg]
  push_cast
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  match_scalars <;> field_simp <;> simp only [Complex.I_sq] <;> ring

/-- Griffiths Problem 3.14(d) / Eq. (3.67), `−` case: `[Ĥ, â₋] = −ħω â₋`. -/
theorem problem3_14_d_minus {ħ : ℝ} (c m ω : ℝ) (hm : m ≠ 0)
    (hcomm : ⁅x, p⁆ = ((I * ħ : ℂ)) • (1 : Module.End ℂ H)) :
    ⁅hamOp m ω x p, ladderMinusOp c m ω x p⁆ = ((-(ħ * ω) : ℝ) : ℂ) • ladderMinusOp c m ω x p := by
  unfold hamOp ladderMinusOp
  simp only [br_add_left', br_add_right', br_smul_left', br_smul_right', lie_pp_p,
    lie_pp_x hcomm, lie_xx_p hcomm, smul_add, smul_smul, smul_zero, zero_add, add_zero, smul_neg]
  push_cast
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  match_scalars <;> field_simp <;> simp only [Complex.I_sq] <;> ring

/-! ## §3.5.3 Time evolution, generalized Ehrenfest theorem, energy–time uncertainty



Time evolution is encoded by a curve `ψ : ℝ → H` solving `iħ ∂ψ/∂t = Ĥ ψ`, i.e.
`ψ'(t) = −(i/ħ) Ĥ ψ(t)` (the time-dependent Schrödinger equation, Griffiths Eq. 1.1, in operator form). Differentiability of `Q̂ ψ(s)` at `t`
is assumed explicitly (regularity side condition, needed when `Q̂` is unbounded). -/

/-- Griffiths Eq. (3.72), the energy–time uncertainty relation in the form `ΔE Δt ≥ ħ/2`
(as a proposition on the two spreads). -/
def energyTime_statement (ħ ΔE Δt : ℝ) : Prop := ħ / 2 ≤ ΔE * Δt

/-- Griffiths Eq. (3.75): the time spread `Δt ≡ σ_Q / |d⟨Q⟩/dt|`. -/
def timeSpread (σQ dQdt : ℝ) : ℝ := σQ / |dQdt|

/-- Real part of the derivative of a complex-valued curve. -/
theorem hasDerivAt_re_of {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) (f'.re) t := by
  exact (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t h

/-- `⟨[Â, B̂]⟩ = ⟨ψ|Â B̂ψ⟩ − ⟨ψ|B̂ Âψ⟩` (the definition of the expectation value of a
commutator, Griffiths Eq. 3.21 with `Q̂ = [Â, B̂]`). -/
theorem expect_lie_eq (A B : H →ₗ[ℂ] H) (φ : H) :
    Quantum.expect ⁅A, B⁆ φ = ⟪φ, A (B φ)⟫_ℂ - ⟪φ, B (A φ)⟫_ℂ := by
  simp only [Quantum.expect, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
    inner_sub_right]

/-- Griffiths Eq. (3.73) for a time-independent observable `Q̂` (`∂Q̂/∂t = 0`):
`d⟨Q⟩/dt = (i/ħ) ⟨[Ĥ, Q̂]⟩`, where `Ψ(t)` solves `iħ ∂Ψ/∂t = ĤΨ` at time `t`.
The Hamiltonian `Ĥ` is Hermitian. -/
theorem generalized_ehrenfest {ħ : ℝ} (hħ : ħ ≠ 0) {Ham Q : H →ₗ[ℂ] H}
    (hH : Quantum.IsHermitian Ham) (ψ : ℝ → H) (t : ℝ)
    (hψ : HasDerivAt ψ ((-I / (ħ : ℂ)) • Ham (ψ t)) t)
    (hQψ : HasDerivAt (fun s => Q (ψ s)) (Q ((-I / (ħ : ℂ)) • Ham (ψ t))) t) :
    HasDerivAt (fun s => Quantum.expect Q (ψ s))
      ((I / (ħ : ℂ)) * Quantum.expect ⁅Ham, Q⁆ (ψ t)) t := by
  have hin := hψ.inner ℂ hQψ
  have hconj : (starRingEnd ℂ) (-I / (ħ : ℂ)) = I / (ħ : ℂ) := by
    simp [map_div₀]
  refine hin.congr_deriv ?_
  rw [expect_lie_eq, map_smul, inner_smul_right, inner_smul_left, hconj,
    ← hH (ψ t) (Q (ψ t))]
  ring

/-- Griffiths Eq. (3.73) with a time-dependent observable `Q̂(s)` (`Q̂' t = ∂Q̂/∂t` at time
`t`): `d⟨Q⟩/dt = (i/ħ)⟨[Ĥ, Q̂]⟩ + ⟨∂Q̂/∂t⟩`. The regularity hypothesis is that `s ↦ Q̂(s)ψ(s)`
is differentiable at `t` with derivative `(∂Q̂/∂t)ψ + Q̂ψ'`, with `ψ' = −(i/ħ)Ĥψ`. -/
theorem generalized_ehrenfest_timedep {ħ : ℝ} (hħ : ħ ≠ 0) {Ham : H →ₗ[ℂ] H}
    (hH : Quantum.IsHermitian Ham) {Q Q' : ℝ → (H →ₗ[ℂ] H)} (ψ : ℝ → H) (t : ℝ)
    (hψ : HasDerivAt ψ ((-I / (ħ : ℂ)) • Ham (ψ t)) t)
    (hQψ : HasDerivAt (fun s => Q s (ψ s))
      (Q' t (ψ t) + Q t ((-I / (ħ : ℂ)) • Ham (ψ t))) t) :
    HasDerivAt (fun s => Quantum.expect (Q s) (ψ s))
      (Quantum.expect (Q' t) (ψ t) + (I / (ħ : ℂ)) * Quantum.expect ⁅Ham, Q t⁆ (ψ t)) t := by
  have hin := hψ.inner ℂ hQψ
  have hconj : (starRingEnd ℂ) (-I / (ħ : ℂ)) = I / (ħ : ℂ) := by
    simp [map_div₀]
  refine hin.congr_deriv ?_
  rw [expect_lie_eq]
  simp only [Quantum.expect, inner_add_right, map_smul, inner_smul_right, inner_smul_left, hconj]
  rw [← hH (ψ t) (Q t (ψ t))]
  ring

/-- Griffiths Eq. (3.74) (energy–time, Hermitian `Ĥ`, `Q̂`): for a normalized state
`Ψ(t)` solving the Schrödinger equation, `σ_H σ_Q ≥ (ħ/2) |d⟨Q⟩/dt|`, where
`dQ` denotes the derivative `d⟨Q⟩/dt` (a real number, the real part of Eq. 3.73). -/
theorem energy_time_uncertainty {ħ : ℝ} (hħ : 0 < ħ) {Ham Q : H →ₗ[ℂ] H}
    (hH : Quantum.IsHermitian Ham) (hQ : Quantum.IsHermitian Q) (ψ : ℝ → H) (t : ℝ)
    (hψ : HasDerivAt ψ ((-I / (ħ : ℂ)) • Ham (ψ t)) t)
    (hQψ : HasDerivAt (fun s => Q (ψ s)) (Q ((-I / (ħ : ℂ)) • Ham (ψ t))) t)
    (hnorm : ‖ψ t‖ = 1) {dQ : ℝ}
    (hdQ : HasDerivAt (fun s => (Quantum.expect Q (ψ s)).re) dQ t) :
    ħ / 2 * |dQ| ≤ Quantum.stdDev Ham (ψ t) * Quantum.stdDev Q (ψ t) := by
  have hD := generalized_ehrenfest hħ.ne' hH ψ t hψ hQψ
  have hre := hasDerivAt_re_of hD
  have hdeq : dQ = ((I / (ħ : ℂ)) * Quantum.expect ⁅Ham, Q⁆ (ψ t)).re := hdQ.unique hre
  have him := Quantum.expect_commutator_div_two_I_im hH hQ (ψ t)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (Quantum.expect ⁅Ham, Q⁆ (ψ t) / (2 * I)).re := ⟨_, rfl⟩
  have hEr : Quantum.expect ⁅Ham, Q⁆ (ψ t) / (2 * I) = (r : ℂ) :=
    Complex.ext (by simp [hr]) (by simpa using him)
  have hE : Quantum.expect ⁅Ham, Q⁆ (ψ t) = (r : ℂ) * (2 * I) := by
    rw [← hEr]
    field_simp
  have hdQ2 : dQ = -2 * r / ħ := by
    rw [hdeq, hE]
    have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
    have hI2 : (I : ℂ) * I = -1 := Complex.I_mul_I
    have : (I / (ħ : ℂ)) * ((r : ℂ) * (2 * I)) = ((-2 * r / ħ : ℝ) : ℂ) := by
      calc (I / (ħ : ℂ)) * ((r : ℂ) * (2 * I)) = (2 * (r : ℂ)) * (I * I) / (ħ : ℂ) := by ring
        _ = ((-2 * r / ħ : ℝ) : ℂ) := by rw [hI2]; push_cast; ring
    rw [this, Complex.ofReal_re]
  have hU := Quantum.uncertainty_principle hH hQ hnorm
  rw [← hr] at hU
  have hvH : 0 ≤ Quantum.variance Ham (ψ t) := by unfold Quantum.variance; positivity
  have hvQ : 0 ≤ Quantum.variance Q (ψ t) := by unfold Quantum.variance; positivity
  have hkey : ħ / 2 * |dQ| = |r| := by
    have h2 : |(-2 : ℝ)| = 2 := by norm_num
    rw [hdQ2, abs_div, abs_mul, abs_of_pos hħ, h2]
    field_simp <;> ring
  unfold Quantum.stdDev
  rw [← Real.sqrt_mul hvH, hkey]
  apply Real.abs_le_sqrt
  exact hU

/-- Griffiths Eq. (3.76), the energy–time uncertainty principle `ΔE Δt ≥ ħ/2`, with the
definitions of Eqs. (3.75): `ΔE = σ_H` and `Δt = timeSpread σ_Q (d⟨Q⟩/dt) = σ_Q / |d⟨Q⟩/dt|`.
Requires `d⟨Q⟩/dt ≠ 0` (otherwise `Δt = ∞` and the inequality is trivial). Note that
`σ_Q = |d⟨Q⟩/dt| Δt` is the identity used in the book after (3.76). -/
theorem energy_time_form {ħ : ℝ} (hħ : 0 < ħ) {Ham Q : H →ₗ[ℂ] H}
    (hH : Quantum.IsHermitian Ham) (hQ : Quantum.IsHermitian Q) (ψ : ℝ → H) (t : ℝ)
    (hψ : HasDerivAt ψ ((-I / (ħ : ℂ)) • Ham (ψ t)) t)
    (hQψ : HasDerivAt (fun s => Q (ψ s)) (Q ((-I / (ħ : ℂ)) • Ham (ψ t))) t)
    (hnorm : ‖ψ t‖ = 1) {dQ : ℝ}
    (hdQ : HasDerivAt (fun s => (Quantum.expect Q (ψ s)).re) dQ t) (hdQne : dQ ≠ 0) :
    energyTime_statement ħ (Quantum.stdDev Ham (ψ t)) (timeSpread (Quantum.stdDev Q (ψ t)) dQ) := by
  have h := energy_time_uncertainty hħ hH hQ ψ t hψ hQψ hnorm hdQ
  unfold energyTime_statement timeSpread
  rw [← mul_div_assoc, le_div_iff₀ (abs_pos.mpr hdQne)]
  exact h


-- Griffiths Eq. (3.71) (`σ_x σ_p ≥ ħ/2`) is `heisenberg_from_commutator` above (Eq. 3.63).
/-! ### Problem 3.18: special cases of the generalized Ehrenfest theorem -/

/-- Griffiths Problem 3.18(a): `Q̂ = 1`. Then `⟨1⟩ = ‖Ψ‖²` is constant (normalization
is preserved). -/
theorem problem3_18_a {ħ : ℝ} (hħ : ħ ≠ 0) {Ham : H →ₗ[ℂ] H}
    (hH : Quantum.IsHermitian Ham) (ψ : ℝ → H) (t : ℝ)
    (hψ : HasDerivAt ψ ((-I / (ħ : ℂ)) • Ham (ψ t)) t) :
    HasDerivAt (fun s => Quantum.expect (1 : H →ₗ[ℂ] H) (ψ s)) 0 t := by
  have h0 : ⁅Ham, (1 : H →ₗ[ℂ] H)⁆ = 0 := by simp [Ring.lie_def]
  have h := generalized_ehrenfest (Q := (1 : H →ₗ[ℂ] H)) hħ hH ψ t hψ (by simpa using hψ)
  simpa [h0, Quantum.expect] using h

/-- Griffiths Problem 3.18(b): `Q̂ = Ĥ`. Then `d⟨H⟩/dt = 0` (conservation of energy for a
time-independent Hamiltonian). -/
theorem problem3_18_b {ħ : ℝ} (hħ : ħ ≠ 0) {Ham : H →ₗ[ℂ] H}
    (hH : Quantum.IsHermitian Ham) (ψ : ℝ → H) (t : ℝ)
    (hψ : HasDerivAt ψ ((-I / (ħ : ℂ)) • Ham (ψ t)) t)
    (hHψ : HasDerivAt (fun s => Ham (ψ s)) (Ham ((-I / (ħ : ℂ)) • Ham (ψ t))) t) :
    HasDerivAt (fun s => Quantum.expect Ham (ψ s)) 0 t := by
  have h0 : ⁅Ham, Ham⁆ = 0 := by simp [Ring.lie_def]
  have h := generalized_ehrenfest hħ hH ψ t hψ hHψ
  simpa [h0, Quantum.expect] using h

/-- The kinetic-plus-potential Hamiltonian operator `p̂²/2m + V̂` (Griffiths §3.5.3, Problems
3.18–3.19), with `V̂` a (multiplication) operator. -/
def kinPlusV (m : ℝ) (V p : Module.End ℂ H) : Module.End ℂ H :=
  ((1 / (2 * m) : ℝ) : ℂ) • (p * p) + V

/-- Griffiths Problem 3.18(c), with `Ĥ = p̂²/2m + V̂` and `[V̂, x̂] = 0` (V a function of x):
`d⟨x⟩/dt = ⟨p⟩/m`, given the canonical commutator `[x̂, p̂] = iħ`. -/
theorem problem3_18_c {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) {x p V : Module.End ℂ H}
    (hcomm : ⁅x, p⁆ = ((I * ħ : ℂ)) • (1 : Module.End ℂ H)) (hVx : ⁅V, x⁆ = 0)
    (hH : Quantum.IsHermitian (kinPlusV m V p))
    (ψ : ℝ → H) (t : ℝ)
    (hψ : HasDerivAt ψ ((-I / (ħ : ℂ)) • (kinPlusV m V p) (ψ t)) t)
    (hxψ : HasDerivAt (fun s => x (ψ s))
      (x ((-I / (ħ : ℂ)) • (kinPlusV m V p) (ψ t))) t) :
    HasDerivAt (fun s => Quantum.expect x (ψ s)) (Quantum.expect p (ψ t) / (m : ℂ)) t := by
  have hcom : ⁅kinPlusV m V p, x⁆ = (-(I * ħ / m : ℂ)) • p := by
    unfold kinPlusV
    rw [br_add_left', br_smul_left', lie_pp_x hcomm, hVx, add_zero, smul_smul]
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    congr 1
    push_cast
    field_simp <;> ring
  have h := generalized_ehrenfest hħ hH ψ t hψ hxψ
  rw [hcom] at h
  convert h using 1
  unfold Quantum.expect
  rw [LinearMap.smul_apply, inner_smul_right]
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  field_simp <;> simp [Complex.I_sq] <;> ring

/-- Griffiths Problem 3.18(d), with `Ĥ = p̂²/2m + V̂` and `[V̂, p̂] = iħ V̂'` (Problem 3.14(c),
`V̂' ≡ Vp` the operator `dV/dx`): `d⟨p⟩/dt = −⟨dV/dx⟩`. -/
theorem problem3_18_d {ħ m : ℝ} (hħ : ħ ≠ 0) {p V Vp : Module.End ℂ H}
    (hVp : ⁅V, p⁆ = ((I * ħ : ℂ)) • Vp)
    (hH : Quantum.IsHermitian (kinPlusV m V p))
    (ψ : ℝ → H) (t : ℝ)
    (hψ : HasDerivAt ψ ((-I / (ħ : ℂ)) • (kinPlusV m V p) (ψ t)) t)
    (hpψ : HasDerivAt (fun s => p (ψ s))
      (p ((-I / (ħ : ℂ)) • (kinPlusV m V p) (ψ t))) t) :
    HasDerivAt (fun s => Quantum.expect p (ψ s)) (-Quantum.expect Vp (ψ t)) t := by
  have h0 : ⁅kinPlusV m V p, p⁆ = ((I * ħ : ℂ)) • Vp := by
    unfold kinPlusV
    rw [br_add_left', br_smul_left', lie_pp_p, smul_zero, zero_add, hVp]
  have h := generalized_ehrenfest hħ hH ψ t hψ hpψ
  rw [h0] at h
  convert h using 1
  unfold Quantum.expect
  rw [LinearMap.smul_apply, inner_smul_right]
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  field_simp <;> simp [Complex.I_sq] <;> ring

/-- The commutator `[x̂, Ĥ]` for `Ĥ = p̂²/2m + V̂` (the computation of Problem 3.18(c), with the
opposite order): `[x̂, Ĥ] = (iħ/m) p̂`, from `[x̂, p̂] = iħ` and `[V̂, x̂] = 0`. -/
theorem lie_x_kinPlusV {ħ m : ℝ} (hm : m ≠ 0) {x p V : Module.End ℂ H}
    (hcomm : ⁅x, p⁆ = ((I * ħ : ℂ)) • (1 : Module.End ℂ H)) (hVx : ⁅V, x⁆ = 0) :
    ⁅x, kinPlusV m V p⁆ = (I * ħ / m : ℂ) • p := by
  have hcom : ⁅kinPlusV m V p, x⁆ = (-(I * ħ / m : ℂ)) • p := by
    unfold kinPlusV
    rw [br_add_left', br_smul_left', lie_pp_x hcomm, hVx, add_zero, smul_smul]
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    congr 1
    push_cast
    field_simp <;> ring
  have hskew : ⁅x, kinPlusV m V p⁆ = -⁅kinPlusV m V p, x⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [hskew, hcom, neg_smul, neg_neg]

/-- Problem 3.15 for the Hamiltonian `Ĥ = p̂²/2m + V̂` (the commutator `[x̂, Ĥ] = (iħ/m)p̂` is
derived by `lie_x_kinPlusV`): `σ_x σ_H ≥ (ħ/2m)|⟨p⟩|`. As in `problem3_15`, the operators are
Hermitian on an abstract inner product space (see the module header for the caveat). -/
theorem problem3_15_kin {ħ m : ℝ} (hħ : 0 ≤ ħ) (hm : 0 < m) {x p V : Module.End ℂ H}
    (hcomm : ⁅x, p⁆ = ((I * ħ : ℂ)) • (1 : Module.End ℂ H)) (hVx : ⁅V, x⁆ = 0)
    (hX : Quantum.IsHermitian x) (hH : Quantum.IsHermitian (kinPlusV m V p))
    (hP : Quantum.IsHermitian p) {ψ : H} (hψ : ‖ψ‖ = 1) :
    ħ / (2 * m) * |(Quantum.expect p ψ).re|
      ≤ Quantum.stdDev x ψ * Quantum.stdDev (kinPlusV m V p) ψ :=
  problem3_15 hX hH hP hħ hm (lie_x_kinPlusV hm.ne' hcomm hVx) hψ

/-- Griffiths §3.5.3, remark on Problem 3.15: for a stationary state `Ĥψ = Eψ` (`‖ψ‖ = 1`)
`σ_H = 0`, so the "your name" bound collapses to `(ħ/2m)|⟨p⟩| ≤ 0`, i.e. `⟨p⟩ = 0`
(real part). This is why the inequality tells you little for stationary states. -/
theorem problem3_15_stationary {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m) {x p V : Module.End ℂ H}
    (hcomm : ⁅x, p⁆ = ((I * ħ : ℂ)) • (1 : Module.End ℂ H)) (hVx : ⁅V, x⁆ = 0)
    (hX : Quantum.IsHermitian x) (hH : Quantum.IsHermitian (kinPlusV m V p))
    (hP : Quantum.IsHermitian p) {ψ : H} (hψ : ‖ψ‖ = 1) {E : ℂ}
    (hEig : kinPlusV m V p ψ = E • ψ) :
    (Quantum.expect p ψ).re = 0 := by
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  have hE : Quantum.expect (kinPlusV m V p) ψ = E := by
    unfold Quantum.expect
    rw [hEig, inner_smul_right, hψψ, mul_one]
  have hdev : Quantum.deviation (kinPlusV m V p) ψ = 0 := by
    unfold Quantum.deviation
    rw [hE, hEig, sub_self]
  have hsd : Quantum.stdDev (kinPlusV m V p) ψ = 0 := by
    unfold Quantum.stdDev Quantum.variance
    rw [hdev]; simp
  have hb := problem3_15_kin hħ.le hm hcomm hVx hX hH hP hψ
  rw [hsd, mul_zero] at hb
  have hpos : 0 < ħ / (2 * m) := by positivity
  have habs : |(Quantum.expect p ψ).re| ≤ 0 := by
    by_contra hc
    push_neg at hc
    have := mul_pos hpos hc
    linarith
  exact abs_nonpos_iff.mp habs

/-! ### Problem 3.22: the energy–time inequality for `Q̂ = x̂` gives the "your name" inequality -/

/-- Griffiths Problem 3.22: for `Q̂ = x̂` (with `Ĥ = p̂²/2m + V̂` as in Problem 3.18(c)) the
energy–time bound `σ_H σ_x ≥ (ħ/2)|d⟨x⟩/dt|` becomes `σ_H σ_x ≥ (ħ/2m)|⟨p⟩|`, the
"your name" uncertainty principle of Problem 3.15. -/
theorem problem3_22 {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m) {x p V : Module.End ℂ H}
    (hcomm : ⁅x, p⁆ = ((I * ħ : ℂ)) • (1 : Module.End ℂ H)) (hVx : ⁅V, x⁆ = 0)
    (hH : Quantum.IsHermitian (kinPlusV m V p)) (hX : Quantum.IsHermitian x)
    (ψ : ℝ → H) (t : ℝ)
    (hψ : HasDerivAt ψ ((-I / (ħ : ℂ)) • (kinPlusV m V p) (ψ t)) t)
    (hxψ : HasDerivAt (fun s => x (ψ s))
      (x ((-I / (ħ : ℂ)) • (kinPlusV m V p) (ψ t))) t)
    (hnorm : ‖ψ t‖ = 1) :
    ħ / (2 * m) * |(Quantum.expect p (ψ t)).re|
      ≤ Quantum.stdDev (kinPlusV m V p) (ψ t) * Quantum.stdDev x (ψ t) := by
  have hd := problem3_18_c (ne_of_gt hħ) (ne_of_gt hm) hcomm hVx hH ψ t hψ hxψ
  have hre := hasDerivAt_re_of hd
  have h := energy_time_uncertainty hħ hH hX ψ t hψ hxψ hnorm hre
  have hdiv : (Quantum.expect p (ψ t) / (m : ℂ)).re = (Quantum.expect p (ψ t)).re / m := by
    rw [Complex.div_ofReal_re]
  rw [hdiv, abs_div, abs_of_pos hm] at h
  have hmne : m ≠ 0 := ne_of_gt hm
  calc ħ / (2 * m) * |(Quantum.expect p (ψ t)).re|
      = ħ / 2 * (|(Quantum.expect p (ψ t)).re| / m) := by field_simp
    _ ≤ _ := h

/-! ### Problem 3.19: free-particle and oscillator motion of the expectation values

The curves `u(t) = Re⟨x⟩(t)` and `v(t) = Re⟨p⟩(t)` satisfy the Ehrenfest relations
`du/dt = v/m` (Problem 3.18(c)) and `dv/dt = −⟨dV/dx⟩` (Problem 3.18(d)); the statements
below are the consequences of these two relations. -/

/-- Griffiths Problem 3.19(a): for a free particle (`dv/dt = 0`), `⟨x⟩` moves at constant
velocity: `u(t) = u(0) + (v(0)/m) t`. -/
theorem problem3_19_a {u v : ℝ → ℝ} {m : ℝ} (hm : m ≠ 0)
    (hu : ∀ s, HasDerivAt u (v s / m) s) (hv : ∀ s, HasDerivAt v 0 s) :
    ∀ s, u s = u 0 + v 0 / m * s := by
  have hvc : ∀ s, v s = v 0 := by
    intro s
    have hc := is_const_of_deriv_eq_zero (fun r => (hv r).differentiableAt) (fun r => (hv r).deriv)
    exact hc s 0
  have hD : ∀ s, HasDerivAt (fun r => u r - (u 0 + v 0 / m * r)) 0 s := by
    intro s
    have h := (hu s).sub (((hasDerivAt_id s).const_mul (v 0 / m)).const_add (u 0))
    refine h.congr_deriv ?_
    rw [hvc s]
    simp
  have hc := is_const_of_deriv_eq_zero (fun r => (hD r).differentiableAt) (fun r => (hD r).deriv)
  intro s
  have := hc s 0
  simp at this
  linarith

/-- Griffiths Problem 3.19(b): for the oscillator potential `V = ½ m ω² x²` the expectation
value oscillates at the classical frequency: `u(t) = u(0) cos ωt + (v(0)/(mω)) sin ωt`. -/
theorem problem3_19_b {u v : ℝ → ℝ} {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0)
    (hu : ∀ s, HasDerivAt u (v s / m) s)
    (hv : ∀ s, HasDerivAt v (-(m * ω ^ 2) * u s) s) :
    ∀ s, u s = u 0 * Real.cos (ω * s) + (v 0 / (m * ω)) * Real.sin (ω * s) := by
  -- the residual `y` and its candidate derivative `Y`
  set y : ℝ → ℝ := fun r => u r - (u 0 * Real.cos (ω * r) + (v 0 / (m * ω)) * Real.sin (ω * r))
    with hy_def
  set Y : ℝ → ℝ := fun r => v r / m - (-(u 0 * ω) * Real.sin (ω * r) + (v 0 / m) * Real.cos (ω * r))
    with hY_def
  have hcs : ∀ r, HasDerivAt (fun r => Real.cos (ω * r)) (-Real.sin (ω * r) * ω) r := by
    intro r
    have := ((hasDerivAt_id r).const_mul ω).cos
    simpa using this
  have hsn : ∀ r, HasDerivAt (fun r => Real.sin (ω * r)) (Real.cos (ω * r) * ω) r := by
    intro r
    have := ((hasDerivAt_id r).const_mul ω).sin
    simpa using this
  have hy : ∀ r, HasDerivAt y (Y r) r := by
    intro r
    have hg := (((hcs r).const_mul (u 0)).add (((hsn r).const_mul (v 0 / (m * ω)))))
    have h := (hu r).sub hg
    refine h.congr_deriv ?_
    simp only [hY_def]
    field_simp <;> ring
  have hYd : ∀ r, HasDerivAt Y (-(ω ^ 2) * y r) r := by
    intro r
    have hA := ((hv r).div_const m).sub
      (((((hsn r).const_mul (-(u 0 * ω)))).add (((hcs r).const_mul (v 0 / m)))))
    refine hA.congr_deriv ?_
    simp only [hy_def]
    field_simp <;> ring
  have hG : ∀ r, HasDerivAt (fun r => Y r ^ 2 + ω ^ 2 * y r ^ 2) 0 r := by
    intro r
    have h1 := (hYd r).pow 2
    have h2 := ((hy r).pow 2).const_mul (ω ^ 2)
    have h3 := h1.add h2
    refine h3.congr_deriv ?_
    push_cast
    ring
  have hGc := is_const_of_deriv_eq_zero (fun r => (hG r).differentiableAt) (fun r => (hG r).deriv)
  have hy0 : y 0 = 0 := by simp [hy_def]
  have hY0 : Y 0 = 0 := by simp [hY_def]
  intro s
  have hGs := hGc s 0
  simp only [hy0, hY0] at hGs
  have hyz : y s = 0 := by
    have hsq : (ω * y s) ^ 2 = 0 := by nlinarith [sq_nonneg (Y s), sq_nonneg (ω * y s)]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hω
    · exact h
  simp only [hy_def] at hyz
  linarith

/-- The oscillator potential `V̂ = ½ m ω² x̂²` as an operator (Griffiths §3.5.3, Problem 3.19(b)). -/
def harmonicV (m ω : ℝ) (x : Module.End ℂ H) : Module.End ℂ H :=
  ((m * ω ^ 2 / 2 : ℝ) : ℂ) • (x * x)

/-- Griffiths Problem 3.19(a), for a wave packet `ψ(s)` of a free particle (`V = 0`), with the
Schrödinger equation `ψ' = −(i/ħ)Ĥψ` and differentiability of `x̂ψ`, `p̂ψ` at every time:
`⟨x⟩` moves at constant velocity, `Re⟨x⟩(s) = Re⟨x⟩(0) + (Re⟨p⟩(0)/m) s`. (Normalization is
not needed for this linear identity.) The `Vp` of Problem 3.18(d) is `0` since `V̂ = 0`. -/
theorem problem3_19_a_wave {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) {x p : Module.End ℂ H}
    (hcomm : ⁅x, p⁆ = ((I * ħ : ℂ)) • (1 : Module.End ℂ H))
    (hH : Quantum.IsHermitian (kinPlusV m 0 p)) (ψ : ℝ → H)
    (hψ : ∀ s, HasDerivAt ψ ((-I / (ħ : ℂ)) • (kinPlusV m 0 p) (ψ s)) s)
    (hxψ : ∀ s, HasDerivAt (fun r => x (ψ r)) (x ((-I / (ħ : ℂ)) • (kinPlusV m 0 p) (ψ s))) s)
    (hpψ : ∀ s, HasDerivAt (fun r => p (ψ r)) (p ((-I / (ħ : ℂ)) • (kinPlusV m 0 p) (ψ s))) s) :
    ∀ s, (Quantum.expect x (ψ s)).re
      = (Quantum.expect x (ψ 0)).re + (Quantum.expect p (ψ 0)).re / m * s := by
  have hVx : ⁅(0 : Module.End ℂ H), x⁆ = 0 := by simp [Ring.lie_def]
  have hVp : ⁅(0 : Module.End ℂ H), p⁆ = ((I * ħ : ℂ)) • (0 : Module.End ℂ H) := by
    simp [Ring.lie_def]
  have hu : ∀ s, HasDerivAt (fun r => (Quantum.expect x (ψ r)).re)
      ((Quantum.expect p (ψ s)).re / m) s := by
    intro s
    have h := problem3_18_c hħ hm hcomm hVx hH ψ s (hψ s) (hxψ s)
    refine (hasDerivAt_re_of h).congr_deriv ?_
    rw [Complex.div_ofReal_re]
  have hv : ∀ s, HasDerivAt (fun r => (Quantum.expect p (ψ r)).re) 0 s := by
    intro s
    have h := problem3_18_d hħ hVp hH ψ s (hψ s) (hpψ s)
    refine (hasDerivAt_re_of h).congr_deriv ?_
    simp [Quantum.expect]
  intro s
  exact problem3_19_a hm hu hv s

/-- Griffiths Problem 3.19(b), for a wave packet `ψ(s)` in the oscillator potential
`V̂ = ½ m ω² x̂²` (`harmonicV`), with `Ĥ = p̂²/2m + V̂`, the Schrödinger equation and
differentiability at every time: `Re⟨x⟩` oscillates at the classical frequency,
`⟨x⟩(s) = ⟨x⟩(0) cos ωs + (⟨p⟩(0)/(mω)) sin ωs` (real parts). The `Vp` of Problem 3.18(d) is
`mω² x̂`, from `[V̂, p̂] = iħ mω² x̂` (Problem 3.14(c) for `V = ½mω²x²`). -/
theorem problem3_19_b_wave {ħ m ω : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (hω : ω ≠ 0)
    {x p : Module.End ℂ H} (hcomm : ⁅x, p⁆ = ((I * ħ : ℂ)) • (1 : Module.End ℂ H))
    (hH : Quantum.IsHermitian (kinPlusV m (harmonicV m ω x) p)) (ψ : ℝ → H)
    (hψ : ∀ s, HasDerivAt ψ ((-I / (ħ : ℂ)) • (kinPlusV m (harmonicV m ω x) p) (ψ s)) s)
    (hxψ : ∀ s, HasDerivAt (fun r => x (ψ r))
      (x ((-I / (ħ : ℂ)) • (kinPlusV m (harmonicV m ω x) p) (ψ s))) s)
    (hpψ : ∀ s, HasDerivAt (fun r => p (ψ r))
      (p ((-I / (ħ : ℂ)) • (kinPlusV m (harmonicV m ω x) p) (ψ s))) s) :
    ∀ s, (Quantum.expect x (ψ s)).re
      = (Quantum.expect x (ψ 0)).re * Real.cos (ω * s)
        + ((Quantum.expect p (ψ 0)).re / (m * ω)) * Real.sin (ω * s) := by
  have hVx : ⁅harmonicV m ω x, x⁆ = 0 := by
    unfold harmonicV
    rw [br_smul_left', lie_xx_x, smul_zero]
  have hVp : ⁅harmonicV m ω x, p⁆ = (I * ħ : ℂ) • (((m * ω ^ 2 : ℝ) : ℂ) • x) := by
    unfold harmonicV
    rw [br_smul_left', lie_xx_p hcomm, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hu : ∀ s, HasDerivAt (fun r => (Quantum.expect x (ψ r)).re)
      ((Quantum.expect p (ψ s)).re / m) s := by
    intro s
    have h := problem3_18_c hħ hm hcomm hVx hH ψ s (hψ s) (hxψ s)
    refine (hasDerivAt_re_of h).congr_deriv ?_
    rw [Complex.div_ofReal_re]
  have hv : ∀ s, HasDerivAt (fun r => (Quantum.expect p (ψ r)).re)
      (-(m * ω ^ 2) * (Quantum.expect x (ψ s)).re) s := by
    intro s
    have h := problem3_18_d hħ hVp hH ψ s (hψ s) (hpψ s)
    refine (hasDerivAt_re_of h).congr_deriv ?_
    simp only [Quantum.expect, LinearMap.smul_apply, inner_smul_right, Complex.neg_re,
      Complex.re_ofReal_mul]
    ring
  intro s
  exact problem3_19_b hm hω hu hv s

/-! ### Problem 3.20: the energy–time test for the two-state packet of Problem 2.5 -/

/-- Griffiths Problem 2.5: the infinite-well energies `E_n = n²π²ħ²/(2ma²)` on `[0, a]`. -/
noncomputable def ex20E (ħ m a n : ℝ) : ℝ := n ^ 2 * Real.pi ^ 2 * ħ ^ 2 / (2 * m * a ^ 2)

/-- Griffiths Problem 2.5: the infinite-well stationary states `ψₙ(x) = √(2/a) sin(nπx/a)`. -/
noncomputable def ex20psi (a n x : ℝ) : ℝ := Real.sqrt (2 / a) * Real.sin (n * Real.pi * x / a)

/-- Griffiths Problem 2.5(a)–(b): `Ψ(x,t) = (ψ₁ e^{−iE₁t/ħ} + ψ₂ e^{−iE₂t/ħ})/√2`
(the normalized even mixture `A[ψ₁ + ψ₂]` with `A = 1/√2`, evolved in time). -/
noncomputable def ex20Psi (ħ m a t x : ℝ) : ℂ :=
  (((1 / Real.sqrt 2) * ex20psi a 1 x : ℝ) : ℂ) * cexp (((-(ex20E ħ m a 1 * t / ħ)) : ℝ) * I)
    + (((1 / Real.sqrt 2) * ex20psi a 2 x : ℝ) : ℂ) * cexp (((-(ex20E ħ m a 2 * t / ħ)) : ℝ) * I)

/-- The expectation value `⟨f(x)⟩ = ∫₀ᵃ f(x) |Ψ(x,t)|² dx` in the packet of Problem 2.5. -/
noncomputable def ex20Expect (ħ m a t : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..a, f x * Complex.normSq (ex20Psi ħ m a t x)

/-- The phase `θ(t) = (E₂ − E₁) t/ħ` (the argument of the cosine in Example 3.5). -/
noncomputable def ex20Theta (ħ m a t : ℝ) : ℝ := (ex20E ħ m a 2 - ex20E ħ m a 1) * t / ħ

/-- `σ_x²/a²` for the packet of Problem 3.20 as a function of the phase `θ`:
`1/12 − 5/(16π²) − (256/(81π⁴)) cos²θ`. -/
noncomputable def ex20VarX (θ : ℝ) : ℝ :=
  1 / 12 - 5 / (16 * Real.pi ^ 2) - 256 / (81 * Real.pi ^ 4) * Real.cos θ ^ 2

/-- Griffiths Problem 3.20 (statement only; the integrals are not evaluated here). It asserts the
exact results the problem asks for, for the packet of `ex20Psi`:
`⟨x⟩(t) = a/2 − (16a/9π²) cos θ`, `σ_x²(t) = a²·ex20VarX θ`, and
`d⟨x⟩/dt = (8ħ/3ma) sin θ`, with `θ = ex20Theta`. These closed forms were checked by hand
(the cross term `⟨ψ₁|x²|ψ₂⟩ = −16a²/(9π²)`), but the integrals are not verified in Lean.
The energy spread `σ_H = (E₂−E₁)/2` is not part of this statement; `problem3_20_energyTime`
only proves the bound assuming these closed forms. -/
def problem3_20_statement (ħ m a : ℝ) : Prop :=
  ∀ t : ℝ,
    ex20Expect ħ m a t (fun x => x)
        = a / 2 - 16 * a / (9 * Real.pi ^ 2) * Real.cos (ex20Theta ħ m a t)
    ∧ ex20Expect ħ m a t (fun x => x ^ 2) - ex20Expect ħ m a t (fun x => x) ^ 2
        = a ^ 2 * ex20VarX (ex20Theta ħ m a t)
    ∧ HasDerivAt (fun s => ex20Expect ħ m a s (fun x => x))
        (8 * ħ / (3 * m * a) * Real.sin (ex20Theta ħ m a t)) t

/-- Griffiths Problem 3.20, the energy–time test in closed form. With `σ_H = (E₂−E₁)/2`,
`σ_x = a √(ex20VarX θ)` and `d⟨x⟩/dt = (8ħ/3ma) sin θ` (the closed forms of
`problem3_20_statement`), the bound `(ħ/2)|d⟨x⟩/dt| ≤ σ_H σ_x` holds for every `t`. This is an
algebraic consequence of the closed forms; it is not a proof of the integrals. -/
theorem problem3_20_energyTime (ħ m a t : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (ha : 0 < a) :
    ħ / 2 * |8 * ħ / (3 * m * a) * Real.sin (ex20Theta ħ m a t)|
      ≤ ((ex20E ħ m a 2 - ex20E ħ m a 1) / 2) * (a * Real.sqrt (ex20VarX (ex20Theta ħ m a t))) := by
  have hΔ : ex20E ħ m a 2 - ex20E ħ m a 1 = 3 * Real.pi ^ 2 * ħ ^ 2 / (2 * m * a ^ 2) := by
    unfold ex20E; ring
  rw [hΔ]
  have hpi : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpi4 : 81 ≤ Real.pi ^ 4 := by nlinarith [hpi]
  have h5 : 5 / (16 * Real.pi ^ 2) ≤ 5 / 144 := by
    apply div_le_div_of_nonneg_left <;> nlinarith
  have hA : 7 / 144 ≤ 1 / 12 - 5 / (16 * Real.pi ^ 2) := by linarith
  have hB : 256 / (81 * Real.pi ^ 4) ≤ 7 / 144 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hB0 : 0 ≤ 256 / (81 * Real.pi ^ 4) := by positivity
  set θ := ex20Theta ħ m a t with hθ
  have hcos2 : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  have hX0 : 0 ≤ ex20VarX θ := by
    unfold ex20VarX
    nlinarith [mul_le_mul_of_nonneg_left hcos2 hB0]
  have hXsq : Real.sqrt (ex20VarX θ) ^ 2 = ex20VarX θ := Real.sq_sqrt hX0
  have hS : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hkey : (3 * Real.pi ^ 2 / 4) ^ 2 * ex20VarX θ
      = 9 * Real.pi ^ 4 / 16 * (1 / 12 - 5 / (16 * Real.pi ^ 2)) - 16 / 9 * Real.cos θ ^ 2 := by
    unfold ex20VarX
    field_simp
    ring
  have hK : 16 / 9 ≤ 9 * Real.pi ^ 4 / 16 * (1 / 12 - 5 / (16 * Real.pi ^ 2)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hpi4) (le_trans (by norm_num : (0 : ℝ) ≤ 7 / 144) hA)]
  have hl : (4 / 3 * |Real.sin θ|) ^ 2 = 16 / 9 * Real.sin θ ^ 2 := by
    rw [mul_pow, sq_abs]; norm_num
  have hr : ((3 * Real.pi ^ 2 / 4) * Real.sqrt (ex20VarX θ)) ^ 2
      = (3 * Real.pi ^ 2 / 4) ^ 2 * ex20VarX θ := by
    rw [mul_pow, hXsq]
  have hsq : (4 / 3 * |Real.sin θ|) ^ 2 ≤ ((3 * Real.pi ^ 2 / 4) * Real.sqrt (ex20VarX θ)) ^ 2 := by
    rw [hl, hr, hkey]
    nlinarith [hS, hK]
  have h2 : 4 / 3 * |Real.sin θ| ≤ 3 * Real.pi ^ 2 / 4 * Real.sqrt (ex20VarX θ) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  have e1 : ħ / 2 * |8 * ħ / (3 * m * a) * Real.sin θ| = (ħ ^ 2 / (m * a)) * (4 / 3 * |Real.sin θ|) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * ħ / (3 * m * a))]
    field_simp
    ring
  have e2 : 3 * Real.pi ^ 2 * ħ ^ 2 / (2 * m * a ^ 2) / 2 * (a * Real.sqrt (ex20VarX θ))
      = (ħ ^ 2 / (m * a)) * (3 * Real.pi ^ 2 / 4 * Real.sqrt (ex20VarX θ)) := by
    field_simp
    ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### Examples 3.5–3.7 and the energy–time spreads -/


/-- Griffiths Example 3.5: for `Ψ = aψ₁ e^{−iE₁t/ħ} + bψ₂ e^{−iE₂t/ħ}` with real `a, b, ψ₁, ψ₂`,
`|Ψ|² = a²ψ₁² + b²ψ₂² + 2abψ₁ψ₂ cos((E₂ − E₁)t/ħ)` (evaluated at one point `x`). -/
theorem example_3_5_density {ħ E1 E2 a b ψ1 ψ2 t : ℝ} (hħ : ħ ≠ 0) :
    Complex.normSq (((a * ψ1 : ℝ) : ℂ) * cexp (((-(E1 * t / ħ)) : ℝ) * I)
        + ((b * ψ2 : ℝ) : ℂ) * cexp (((-(E2 * t / ħ)) : ℝ) * I))
      = a ^ 2 * ψ1 ^ 2 + b ^ 2 * ψ2 ^ 2
          + 2 * a * b * ψ1 * ψ2 * Real.cos ((E2 - E1) * t / ħ) := by
  have hsplit : (E2 - E1) * t / ħ = E2 * t / ħ - E1 * t / ħ := by ring
  rw [hsplit, Real.cos_sub, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  have h1 := Real.sin_sq_add_cos_sq (E1 * t / ħ)
  have h2 := Real.sin_sq_add_cos_sq (E2 * t / ħ)
  linear_combination (a ^ 2 * ψ1 ^ 2) * h1 + (b ^ 2 * ψ2 ^ 2) * h2

/-- The period `τ = 2πħ/(E₂ − E₁)` of Example 3.5. -/
def example35Period (ħ E1 E2 : ℝ) : ℝ := 2 * Real.pi * ħ / (E2 - E1)

/-- Griffiths Example 3.5: `|Ψ|²` is periodic with period `τ = 2πħ/(E₂ − E₁)`, and
`(E₂ − E₁) τ = 2πħ ≥ ħ/2` (energy–time bound). -/
theorem example_3_5_period {ħ E1 E2 : ℝ} (hħ : 0 < ħ) (hE : E1 < E2) :
    (E2 - E1) * example35Period ħ E1 E2 = 2 * Real.pi * ħ ∧
    energyTime_statement ħ (E2 - E1) (example35Period ħ E1 E2) ∧
    ∀ t : ℝ, Real.cos ((E2 - E1) * (t + example35Period ħ E1 E2) / ħ)
      = Real.cos ((E2 - E1) * t / ħ) := by
  have hne : E2 - E1 ≠ 0 := by linarith
  have hpos : 0 < E2 - E1 := by linarith
  have hτ : (E2 - E1) * example35Period ħ E1 E2 = 2 * Real.pi * ħ := by
    unfold example35Period
    field_simp
  refine ⟨hτ, ?_, ?_⟩
  · unfold energyTime_statement
    rw [hτ]
    nlinarith [Real.pi_gt_three]
  · intro t
    have hshift : (E2 - E1) * (t + example35Period ħ E1 E2) / ħ
        = (E2 - E1) * t / ħ + 2 * Real.pi := by
      unfold example35Period
      field_simp <;> ring
    rw [hshift, Real.cos_add_two_pi]

/-- Griffiths Example 3.6: for a free particle, `E = p²/2m` so `ΔE = (p/m) Δp`, and the
time for the packet to pass a point is `Δt = m Δx/p`. Then `ΔE Δt = Δx Δp`. -/
theorem example_3_6_algebra {m p dp dx : ℝ} (hm : m ≠ 0) (hp : p ≠ 0) :
    (p / m * dp) * (m * dx / p) = dx * dp := by
  field_simp

/-- Griffiths Example 3.6: the energy derivative `dE/dp = p/m` for `E = p²/2m`. -/
theorem example_3_6_energy_deriv {m p : ℝ} (hm : m ≠ 0) :
    HasDerivAt (fun q : ℝ => q ^ 2 / (2 * m)) (p / m) p := by
  have h := (hasDerivAt_pow 2 p).div_const (2 * m)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- Griffiths Example 3.6: the energy–time bound `ΔE Δt ≥ ħ/2` for a free-particle packet,
given the position–momentum bound `Δx Δp ≥ ħ/2` (Eq. 3.63). -/
theorem example_3_6 {ħ m p dp dx : ℝ} (hm : 0 < m) (hp : 0 < p)
    (hHeis : ħ / 2 ≤ dx * dp) :
    energyTime_statement ħ (p / m * dp) (m * dx / p) := by
  unfold energyTime_statement
  rw [example_3_6_algebra (ne_of_gt hm) (ne_of_gt hp)]
  exact hHeis

/-- Value of `ħ` in MeV·s (CODATA, `ħ = 6.582 × 10⁻²² MeV s`; Griffiths rounds it to 6.6). -/
def hbarMeVs : ℝ := 6.582119569e-22

/-- Griffiths Example 3.7: the lifetime `t ≈ 10⁻²³ s` and the mass spread `Γ ≈ 120 MeV/c²`
give `ΔE Δt = (120/2) MeV × 10⁻²³ s = 6 × 10⁻²² MeV s`, which exceeds `ħ/2 ≈ 3 × 10⁻²² MeV s`. -/
theorem example_3_7 :
    (120 : ℝ) / 2 * 1e-23 = 6e-22 ∧
    energyTime_statement hbarMeVs (120 / 2) 1e-23 ∧
    |hbarMeVs / 2 - 3e-22| < 0.5e-22 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · unfold energyTime_statement hbarMeVs
    norm_num
  · unfold hbarMeVs
    norm_num [abs_lt]

end OperatorAlgebra

end Griffiths.Ch3
