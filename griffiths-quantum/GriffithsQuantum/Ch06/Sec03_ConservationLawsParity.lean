import Mathlib
import GriffithsQuantum.Core.Basic
import GriffithsQuantum.Core.Postulates

/-!
# Griffiths & Schroeter §6.3–6.4: Conservation laws; Parity

Formalises Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.), §6.3
(book pp. 242–243, PDF pp. 250–251), §6.4 (book pp. 243–248, PDF pp. 251–256) and
Problems 6.8–6.13.

* §6.3 (conservation laws): the two candidate definitions of conservation (expectation value
  constant; probability of each value constant), Eq. (6.15) with the degeneracy sum of
  footnote 11, and the criterion "`∂Q/∂t = 0` and `[Q̂, Ĥ] = 0`" for both definitions.
* §6.4.1 (parity in one dimension): the parity operator `P̂ψ(x) = ψ(−x)`, Eqs. (6.16)–(6.20),
  parity eigenvalues `±1`, Problems 6.8 and 6.10.
* §6.4.2 (parity in three dimensions): Eqs. (6.21)–(6.23), the parity invariance of
  `Ĥ` for `V(−r) = V(r)`, Example 6.2 (`L̂` is a pseudovector, Eq. (6.24)).
* §6.4.3 (selection rules): Eqs. (6.25)–(6.26) (Laporte's rule), Problems 6.9, 6.11, 6.12, 6.13.

Conventions. One-dimensional wave functions are `ℝ → ℂ` (as in `GriffithsQuantum.Core.Basic`).
Three-dimensional wave functions are `EuclideanSpace ℝ (Fin 3) → ℂ`; `r i` is the i-th
Cartesian coordinate (`i = 0, 1, 2` for `x, y, z`). Derivatives are Lean's `deriv`, which is
`0` at points of non-differentiability; the identities below that involve derivatives are
stated for arbitrary functions and need no regularity hypotheses (they hold because Lean's
`deriv` obeys the same reflection rules), except where a hypothesis is named explicitly.

Operator algebra (Eqs. (6.16), (6.17), (6.20), (6.24), (6.26), Problems 6.9, 6.11, 6.12) is
formalised in an abstract ring / Hilbert space, following the book's argument.

Not formalised as theorems (see the docstrings): the general claim that a parity eigenstate of a
central potential has parity `(−1)^ℓ` (needs spherical harmonics; only the `ℓ = 1` shape
`f(|r|)·z` is proved), the uniqueness argument "even at `t = 0` ⇒ even at all `t`" (needs
uniqueness for the Schrödinger equation), the existence of a simultaneous eigenbasis of commuting
Hermitian operators (Appendix A.5; taken as a hypothesis), the numerical value of `⟨p̂_e⟩` in
Problem 6.13(b) (statement only), and the figures and footnotes that are pictorial or historical.
Problem 6.7, Problem 6.14 and §6.5 belong to other units.
-/

noncomputable section

open Complex MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open Quantum
open scoped Matrix

namespace Griffiths.Ch6

/-! ## §6.3 Conservation laws -/

section Conservation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- First definition of conservation (Griffiths §6.3): the expectation value `⟨Q⟩` of the
time-independent observable `Q̂` is the same at all times, for the evolving state `Ψ(t) = ψ t`. -/
def ExpectConserved (Q : H →L[ℂ] H) (ψ : ℝ → H) : Prop :=
  ∀ s t, Quantum.expect (Q : H →ₗ[ℂ] H) (ψ s) = Quantum.expect (Q : H →ₗ[ℂ] H) (ψ t)

/-- Probability of getting the value `v` for the observable whose orthonormal eigenbasis is
`f i` with eigenvalues `q i` (Griffiths Eq. (6.15), with the sum over degenerate eigenvectors of
footnote 11):
`P(v) = ∑_{i : q i = v} |⟨f_i | Ψ⟩|²`. -/
def valueProb {ι : Type*} [Fintype ι] (f : ι → H) (q : ι → ℝ) (v : ℝ) (ψ : H) : ℝ :=
  ∑ i, if q i = v then ‖⟪f i, ψ⟫_ℂ‖ ^ 2 else 0

/-- Second definition of conservation (Griffiths §6.3): the probability of getting any
particular value of `Q̂` is independent of time. -/
def ProbConserved {ι : Type*} [Fintype ι] (f : ι → H) (q : ι → ℝ) (ψ : ℝ → H) : Prop :=
  ∀ v s t, valueProb f q v (ψ s) = valueProb f q v (ψ t)

/-- Key step of Griffiths' proof (§6.3, Eqs. (6.15)–(6.16) with `Ĥ f = E f`): for a solution
`Ψ(t)` of the Schrödinger equation and an eigenvector `f` of `Ĥ` with real eigenvalue `E`,
the modulus `|⟨f|Ψ(t)⟩|` does not depend on `t`. (The amplitude picks up the phase
`e^{−iEt/ħ}`.) -/
theorem amplitude_norm_const {ħ E : ℝ} (hħ : 0 < ħ) {Ham : H →L[ℂ] H}
    (hH : Quantum.IsHermitian (Ham : H →ₗ[ℂ] H)) {ψ : ℝ → H}
    (hψ : Quantum.SolvesSchrodinger ħ Ham ψ) {f : H} (hf : Ham f = (E : ℂ) • f) (s t : ℝ) :
    ‖⟪f, ψ s⟫_ℂ‖ = ‖⟪f, ψ t⟫_ℂ‖ := by
  set c : ℂ := I * E / ħ with hc
  -- d/dt ⟨f|Ψ⟩ = −(iE/ħ) ⟨f|Ψ⟩
  have hg : ∀ u, HasDerivAt (fun v => ⟪f, ψ v⟫_ℂ) (-c * ⟪f, ψ u⟫_ℂ) u := by
    intro u
    have h := HasDerivAt.inner ℂ (hasDerivAt_const u f) (hψ u)
    have hHf : ⟪f, Ham (ψ u)⟫_ℂ = (E : ℂ) * ⟪f, ψ u⟫_ℂ := by
      have h1 := hH f (ψ u)
      simp only [ContinuousLinearMap.coe_coe] at h1
      rw [h1, hf, inner_smul_left, Complex.conj_ofReal]
    convert h using 1
    simp only [inner_zero_left, add_zero, inner_neg_right, inner_smul_right, hHf, hc]
    ring
  -- the phase-corrected amplitude `e^{cs} ⟨f|Ψ(s)⟩` is constant
  have he : ∀ u : ℝ, HasDerivAt (fun v : ℝ => cexp (c * (v : ℂ))) (cexp (c * (u : ℂ)) * c) u := by
    intro u
    have h1 : HasDerivAt (fun v : ℝ => c * (v : ℂ)) (c * 1) u :=
      ((hasDerivAt_id u).ofReal_comp).const_mul c
    simpa [mul_one] using h1.cexp
  have hzero : ∀ u : ℝ, HasDerivAt (fun v : ℝ => cexp (c * (v : ℂ)) * ⟪f, ψ v⟫_ℂ) 0 u := by
    intro u
    have h := (he u).mul (hg u)
    convert h using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun u => (hzero u).differentiableAt)
    (fun u => (hzero u).deriv) s t
  have hnorm : ∀ u : ℝ, ‖cexp (c * (u : ℂ))‖ = 1 := by
    intro u
    have : c * (u : ℂ) = ((E * u / ħ : ℝ) : ℂ) * I := by
      rw [hc]; push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h2 := congrArg norm hconst
  simp only [norm_mul, hnorm, one_mul] at h2
  exact h2

/-- Griffiths §6.3, second definition: if `Ĥ` and `Q̂` have a common eigenbasis `f i`
(`Q̂ f_i = q_i f_i`, `Ĥ f_i = E_i f_i`; for commuting `Q̂, Ĥ` such a basis exists, Appendix A.5),
then the probability of each value of `Q̂` is independent of time. The commutator
`[Ĥ, Q̂] = 0` is recorded as hypothesis `hcomm`; the proof uses the common eigenbasis, exactly
as in the book's argument ("without loss of generality `|f_n⟩ = |ψ_n⟩`"). -/
theorem valueProb_const {ι : Type*} [Fintype ι] {ħ : ℝ} (hħ : 0 < ħ) {Ham Q : H →L[ℂ] H}
    (hH : Quantum.IsHermitian (Ham : H →ₗ[ℂ] H)) (hcomm : ⁅Ham, Q⁆ = 0)
    {ψ : ℝ → H} (hψ : Quantum.SolvesSchrodinger ħ Ham ψ)
    (f : ι → H) (q E : ι → ℝ)
    (hfQ : ∀ i, Q (f i) = (q i : ℂ) • f i) (hfH : ∀ i, Ham (f i) = (E i : ℂ) • f i) :
    ProbConserved f q ψ := by
  intro v s t
  unfold valueProb
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : q i = v
  · simp only [if_pos h]
    rw [amplitude_norm_const hħ hH hψ (hfH i) s t]
  · simp only [if_neg h]

/-- Griffiths §6.3, first definition (Ehrenfest): if `∂Q̂/∂t = 0` and `[Ĥ, Q̂] = 0`, then the
expectation value `⟨Q⟩` is independent of time (generalized Ehrenfest theorem, Eq. (3.73)). -/
theorem expect_conserved_of_commute {ħ : ℝ} {Ham Q : H →L[ℂ] H}
    (hH : Quantum.IsHermitian (Ham : H →ₗ[ℂ] H)) (hcomm : ⁅Ham, Q⁆ = 0)
    {ψ : ℝ → H} (hψ : Quantum.SolvesSchrodinger ħ Ham ψ) :
    ExpectConserved Q ψ := by
  have hd : ∀ u, HasDerivAt (fun v => Quantum.expect (Q : H →ₗ[ℂ] H) (ψ v)) 0 u := by
    intro u
    have h := Quantum.ehrenfest hH hψ Q u
    have h0 : Quantum.expect ((⁅Ham, Q⁆ : H →L[ℂ] H) : H →ₗ[ℂ] H) (ψ u) = 0 := by
      rw [hcomm]
      simp [Quantum.expect]
    rw [h0, mul_zero] at h
    exact h
  intro s t
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s t

end Conservation

/-! ## §6.4 Parity: the abstract algebra (Eqs. (6.16), (6.17), (6.23), Problems 6.9, 6.11) -/

section ParityAlgebra

variable {R : Type*} [Ring R]

/-- The transformed operator `P̂† Q̂ P̂` (Griffiths Eq. (6.17)); for parity `P̂† = P̂`. -/
def transf (P Q : R) : R := P * Q * P

/-- Transformation by a parity operator is multiplicative (the step used in Griffiths' argument
"identical to the one by which we arrived at Equation 6.6"). -/
theorem transf_mul (P A B : R) (hP : P * P = 1) : transf P (A * B) = transf P A * transf P B := by
  unfold transf
  rw [show P * A * P * (P * B * P) = P * A * (P * P) * B * P by noncomm_ring, hP]
  noncomm_ring

/-- Griffiths Eq. (6.16): with `P̂⁻¹ = P̂`, the parity operator is involutive, so applying the
transformation twice returns the operator. -/
theorem transf_transf (P Q : R) (hP : P * P = 1) : transf P (transf P Q) = Q := by
  unfold transf
  rw [show P * (P * Q * P) * P = (P * P) * Q * (P * P) by noncomm_ring, hP]
  noncomm_ring

/-- Problem 6.9(a) / §6.4.3: a "true" scalar (`P̂† f̂ P̂ = f̂`) commutes with parity,
`[P̂, f̂] = 0`. -/
theorem true_scalar_commute {P f : R} (hP : P * P = 1) (h : transf P f = f) :
    P * f - f * P = 0 := by
  unfold transf at h
  have : P * f = f * P := by
    calc P * f = P * f * (P * P) := by rw [hP, mul_one]
      _ = (P * f * P) * P := by noncomm_ring
      _ = f * P := by rw [h]
  rw [this, sub_self]

/-- Problem 6.9(a): a pseudoscalar (`P̂† f̂ P̂ = −f̂`) anticommutes with parity,
`{P̂, f̂} = P̂ f̂ + f̂ P̂ = 0`. The same computation shows that a "true" vector (Problem 6.9(b),
`P̂† V̂ P̂ = −V̂`) satisfies `{P̂, V̂} = 0`, and a pseudovector satisfies `[P̂, V̂] = 0`. -/
theorem odd_anticommute {P f : R} (hP : P * P = 1) (h : transf P f = -f) :
    P * f + f * P = 0 := by
  unfold transf at h
  have : P * f = -(f * P) := by
    calc P * f = P * f * (P * P) := by rw [hP, mul_one]
      _ = (P * f * P) * P := by noncomm_ring
      _ = -f * P := by rw [h]
      _ = -(f * P) := by noncomm_ring
  rw [this, neg_add_cancel]

/-- Griffiths Problem 6.9(b): a pseudovector `V̂` (`P̂† V̂ P̂ = V̂`) commutes with parity. -/
theorem even_commute_pseudovector {P V : R} (hP : P * P = 1) (h : transf P V = V) :
    P * V - V * P = 0 :=
  true_scalar_commute hP h

end ParityAlgebra

/-- Griffiths Problem 6.8(b) (for a general involutive operator): an eigenvalue `ev` of `P̂` with
`P̂² = 1` satisfies `ev² = 1`, so `ev = ±1`. Stated for the eigenvector equation on a
ring-valued module element represented as a function. -/
theorem parity_eigenvalue_pm_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : V →ₗ[ℂ] V) (hP2 : ∀ v, P (P v) = v) {a : V} (ha : a ≠ 0) {ev : ℂ}
    (h : P a = ev • a) : ev = 1 ∨ ev = -1 := by
  have h2 : ev • ev • a = a := by
    calc ev • ev • a = ev • P a := by rw [h]
      _ = P (ev • a) := (map_smul P ev a).symm
      _ = P (P a) := by rw [h]
      _ = a := hP2 a
  have h3 : (ev * ev - 1) • a = 0 := by
    rw [sub_smul, one_smul, mul_smul, h2, sub_self]
  have h4 : ev * ev - 1 = 0 := by
    rcases smul_eq_zero.mp h3 with h5 | h5
    · exact h5
    · exact absurd h5 ha
  have h5 : ev * ev = 1 := sub_eq_zero.mp h4
  exact mul_self_eq_one_iff.mp h5

/-! ## §6.4.1 Parity in one dimension -/

section OneDim

/-- The parity operator in one dimension, `P̂ψ(x) = ψ(−x)` (Griffiths §6.4.1). -/
def parity1 (ψ : ℝ → ℂ) : ℝ → ℂ := fun x => ψ (-x)

theorem parity1_eq (ψ : ℝ → ℂ) : parity1 ψ = fun x => ψ (-x) := rfl

/-- Griffiths Eq. (6.16): `P̂⁻¹ = P̂` (the parity operator is its own inverse). -/
theorem parity1_parity1 (ψ : ℝ → ℂ) : parity1 (parity1 ψ) = ψ := by
  funext x
  simp [parity1]

/-- Griffiths Problem 6.8(a): the parity operator is Hermitian, `⟨f|P̂g⟩ = ⟨P̂f|g⟩`.
(Substitution `x ↦ −x` in the integral.) -/
theorem parity1_hermitian (f g : ℝ → ℂ) : l2inner f (parity1 g) = l2inner (parity1 f) g := by
  unfold l2inner parity1
  have h := integral_neg_eq_self (fun x => conj (f x) * g (-x)) volume
  simp only [neg_neg] at h
  exact h.symm

/-- Griffiths Eq. (6.18): `x̂ ↦ P̂† x̂ P̂ = −x̂`. -/
theorem parity1_xOp (ψ : ℝ → ℂ) : parity1 (xOp (parity1 ψ)) = fun x => -(xOp ψ x) := by
  funext x
  simp [parity1, xOp]

/-- Griffiths Eq. (6.19): `p̂ ↦ P̂† p̂ P̂ = −p̂`, with `p̂ = −iħ d/dx` (Problem 6.10). -/
theorem parity1_pOp (ħ : ℝ) (ψ : ℝ → ℂ) :
    parity1 (pOp ħ (parity1 ψ)) = fun x => -(pOp ħ ψ x) := by
  funext x
  simp only [pOp, parity1_eq]
  rw [deriv_comp_neg, neg_neg]
  ring

/-- Pointwise form of the one-dimensional Hamiltonian `Ĥψ = −(ħ²/2m)ψ'' + Vψ` (Griffiths Eq. (2.11)). -/
theorem hamiltonian_apply (ħ m : ℝ) (V : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    hamiltonian ħ m V ψ x = -((ħ : ℂ) ^ 2 / (2 * m)) * deriv (deriv ψ) x + (V x : ℂ) * ψ x :=
  rfl

/-- Griffiths Eq. (6.20) in one dimension: for a potential with `V(x) = V(−x)` (inversion
symmetry), the Hamiltonian commutes with parity, `Ĥ P̂ψ = P̂ Ĥψ`, i.e. `[Ĥ, P̂] = 0`. -/
theorem parity1_hamiltonian_comm (ħ m : ℝ) (V : ℝ → ℝ) (hV : ∀ x, V (-x) = V x)
    (ψ : ℝ → ℂ) :
    hamiltonian ħ m V (parity1 ψ) = parity1 (hamiltonian ħ m V ψ) := by
  funext x
  have h1 : deriv (parity1 ψ) = fun y => -deriv ψ (-y) := by
    funext y
    rw [parity1_eq]
    exact deriv_comp_neg (f := ψ) y
  have h2 : deriv (deriv (parity1 ψ)) x = deriv (deriv ψ) (-x) := by
    rw [h1, show (fun y => -deriv ψ (-y)) = -(fun y => deriv ψ (-y)) from rfl, deriv.neg,
      deriv_comp_neg, neg_neg]
  show hamiltonian ħ m V (parity1 ψ) x = hamiltonian ħ m V ψ (-x)
  rw [hamiltonian_apply, hamiltonian_apply, h2, ← hV x]
  rfl

/-- Griffiths §6.4.1 / Problem 6.8(b): the one-dimensional parity eigenfunctions have eigenvalue
`±1`: if `P̂ψ = evψ` with `ψ ≠ 0`, then `ev² = 1`. -/
theorem parity1_eigenvalue (ψ : ℝ → ℂ) (hψ : ψ ≠ 0) {ev : ℂ} (h : parity1 ψ = fun x => ev * ψ x) :
    ev = 1 ∨ ev = -1 := by
  have hpt : ∀ x, ψ x = ev * ev * ψ x := by
    intro x
    have h1 : ψ x = ev * ψ (-x) := by
      have := congrFun h (-x)
      simpa [parity1] using this
    have h2 : ψ (-x) = ev * ψ x := by
      have := congrFun h x
      simpa [parity1] using this
    calc ψ x = ev * ψ (-x) := h1
      _ = ev * (ev * ψ x) := by rw [h2]
      _ = ev * ev * ψ x := by ring
  obtain ⟨x0, hx0⟩ : ∃ x0, ψ x0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hψ (funext hcon)
  have h3 : ev * ev = 1 := by
    have := hpt x0
    have hne : ψ x0 ≠ 0 := hx0
    have h4 : (ev * ev - 1) * ψ x0 = 0 := by linear_combination -this
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact sub_eq_zero.mp h5
    · exact absurd h5 hne
  exact mul_self_eq_one_iff.mp h3

end OneDim

/-! ## §6.4.2 Parity in three dimensions -/

section ThreeDim

/-- Position space `ℝ³` (Euclidean). -/
abbrev Pos3 := EuclideanSpace ℝ (Fin 3)

/-- Parity in three dimensions, `P̂ψ(r) = ψ(−r)` (Griffiths §6.4.2). -/
def parity3 (ψ : Pos3 → ℂ) : Pos3 → ℂ := fun r => ψ (-r)

theorem parity3_eq (ψ : Pos3 → ℂ) : parity3 ψ = fun r => ψ (-r) := rfl

/-- Partial derivative `∂ψ/∂x_i` at `r`: the derivative along the `i`-th unit vector. -/
def pdI (i : Fin 3) (ψ : Pos3 → ℂ) (r : Pos3) : ℂ :=
  deriv (fun s : ℝ => ψ (r + s • EuclideanSpace.single i (1 : ℝ))) 0

/-- Position operator component `r̂_i ψ(r) = r_i ψ(r)`. -/
def rhat (i : Fin 3) (ψ : Pos3 → ℂ) (r : Pos3) : ℂ := ((r i : ℝ) : ℂ) * ψ r

/-- Momentum operator component `p̂_i = −iħ ∂/∂x_i`. -/
def phat (ħ : ℝ) (i : Fin 3) (ψ : Pos3 → ℂ) (r : Pos3) : ℂ := -I * ħ * pdI i ψ r

/-- Reflection of the partial derivative: `∂_i [ψ(−·)](r) = −(∂_iψ)(−r)`. -/
theorem pdI_neg_arg (i : Fin 3) (ψ : Pos3 → ℂ) (r : Pos3) :
    pdI i (fun y => ψ (-y)) r = -(pdI i ψ (-r)) := by
  simp only [pdI]
  have h : (fun s : ℝ => ψ (-(r + s • EuclideanSpace.single i (1 : ℝ)))) =
      fun s : ℝ => ψ (-r + (-s) • EuclideanSpace.single i (1 : ℝ)) := by
    funext s
    congr 1
    rw [neg_add, neg_smul]
  rw [h]
  have key := deriv_comp_neg (f := fun u : ℝ => ψ (-r + u • EuclideanSpace.single i (1 : ℝ)))
    (x := (0 : ℝ))
  simp only [neg_zero] at key
  exact key

/-- Partial derivative of a negated function: `∂_i(−g) = −∂_i g`. -/
theorem pdI_neg_val (i : Fin 3) (g : Pos3 → ℂ) (r : Pos3) :
    pdI i (fun y => -(g y)) r = -(pdI i g r) := by
  simp only [pdI]
  exact deriv.neg

/-- Griffiths Eqs. (6.21)–(6.22): `r̂ ↦ P̂† r̂ P̂ = −r̂` (componentwise). -/
theorem parity3_rhat (i : Fin 3) (ψ : Pos3 → ℂ) :
    parity3 (rhat i (parity3 ψ)) = fun r => -(rhat i ψ r) := by
  funext r
  simp [parity3, rhat]

/-- Griffiths Eq. (6.22) / Problem 6.10: `p̂ ↦ P̂† p̂ P̂ = −p̂` (componentwise). -/
theorem parity3_phat (ħ : ℝ) (i : Fin 3) (ψ : Pos3 → ℂ) :
    parity3 (phat ħ i (parity3 ψ)) = fun r => -(phat ħ i ψ r) := by
  funext r
  simp only [parity3_eq, phat]
  rw [pdI_neg_arg i ψ (-r)]
  simp only [neg_neg]
  ring

/-- Griffiths Eq. (6.23) for the product `r̂_i p̂_j`: `P̂†(r̂_i p̂_j)P̂ = (−r̂_i)(−p̂_j) = r̂_i p̂_j`.
Pointwise form: the value at `−r` of `r̂_i p̂_j P̂ψ` is `r_i ⋅ (p̂_jψ)(r)`. -/
theorem rhat_phat_parity (ħ : ℝ) (i j : Fin 3) (ψ : Pos3 → ℂ) (r : Pos3) :
    rhat i (phat ħ j (parity3 ψ)) (-r) = rhat i (phat ħ j ψ) r := by
  have h : phat ħ j (parity3 ψ) (-r) = -(phat ħ j ψ r) := congrFun (parity3_phat ħ j ψ) r
  unfold rhat
  rw [h]
  simp only [PiLp.neg_apply, Complex.ofReal_neg]
  ring

/-- Griffiths Example 6.2 (Eq. (6.24)): the angular-momentum components `L̂_{ij} = r̂_i p̂_j − r̂_j p̂_i`
(`L̂ = r̂ × p̂`) are even under parity, `P̂† L̂ P̂ = L̂`. (Each `L̂_k` is `±L̂_{ij}` for a cyclic
triple, so this covers all components.) -/
def Lij (ħ : ℝ) (i j : Fin 3) (ψ : Pos3 → ℂ) (r : Pos3) : ℂ :=
  rhat i (phat ħ j ψ) r - rhat j (phat ħ i ψ) r

theorem parity3_Lij (ħ : ℝ) (i j : Fin 3) (ψ : Pos3 → ℂ) :
    parity3 (fun r => Lij ħ i j (parity3 ψ) r) = fun r => Lij ħ i j ψ r := by
  funext r
  show Lij ħ i j (parity3 ψ) (-r) = Lij ħ i j ψ r
  unfold Lij
  rw [rhat_phat_parity, rhat_phat_parity]

/-- Griffiths Eq. (6.25): the dipole operator `p̂_e = q r̂` is odd, `P̂† p̂_e P̂ = −p̂_e`. -/
theorem parity3_dipole (q : ℝ) (i : Fin 3) (ψ : Pos3 → ℂ) :
    parity3 (fun r => (q : ℂ) * rhat i (parity3 ψ) r) = fun r => -((q : ℂ) * rhat i ψ r) := by
  funext r
  show (q : ℂ) * rhat i (parity3 ψ) (-r) = -((q : ℂ) * rhat i ψ r)
  have h := congrFun (parity3_rhat i ψ) r
  rw [show rhat i (parity3 ψ) (-r) = -(rhat i ψ r) from h]
  ring

/-- Griffiths Eqs. (6.21)–(6.22) in the 3D Hamiltonian: the partial derivatives transform as
`∂_i(P̂ψ)(r) = −(∂_iψ)(−r)`, so the second derivatives are even. -/
theorem pdI_pdI_parity (i : Fin 3) (ψ : Pos3 → ℂ) (r : Pos3) :
    pdI i (pdI i (parity3 ψ)) r = pdI i (pdI i ψ) (-r) := by
  have h1 : pdI i (parity3 ψ) = fun y => -(pdI i ψ (-y)) := by
    funext y
    exact pdI_neg_arg i ψ y
  rw [h1, pdI_neg_val, pdI_neg_arg, neg_neg]

/-- Griffiths Eq. (6.20) in three dimensions: for a potential with `V(−r) = V(r)` (in particular
any central potential), the Hamiltonian `Ĥ = −(ħ²/2m)∇² + V` commutes with parity. -/
def hamiltonian3 (ħ m : ℝ) (V : Pos3 → ℝ) (ψ : Pos3 → ℂ) : Pos3 → ℂ :=
  fun r => -((ħ : ℂ) ^ 2 / (2 * m)) * ∑ i, pdI i (pdI i ψ) r + (V r : ℂ) * ψ r

theorem parity3_hamiltonian_comm (ħ m : ℝ) (V : Pos3 → ℝ) (hV : ∀ r, V (-r) = V r)
    (ψ : Pos3 → ℂ) :
    hamiltonian3 ħ m V (parity3 ψ) = parity3 (hamiltonian3 ħ m V ψ) := by
  funext r
  have hs : ∑ i, pdI i (pdI i (parity3 ψ)) r = ∑ i, pdI i (pdI i ψ) (-r) :=
    Finset.sum_congr rfl fun i _ => pdI_pdI_parity i ψ r
  show hamiltonian3 ħ m V (parity3 ψ) r = hamiltonian3 ħ m V ψ (-r)
  unfold hamiltonian3
  rw [hs, hV r]
  simp only [parity3]

/-- Griffiths §6.4.2: a central potential `V(r) = v(|r|)` satisfies `V(−r) = V(r)`. -/
theorem central_potential_even (v : ℝ → ℝ) (r : Pos3) : (fun x : Pos3 => v ‖x‖) (-r) = v ‖r‖ := by
  simp [norm_neg]

end ThreeDim


/-- Griffiths Problem 6.8(a) in three dimensions: `⟨f|P̂g⟩ = ⟨P̂f|g⟩` (Hermiticity of parity). -/
theorem parity3_hermitian (f g : Pos3 → ℂ) :
    ∫ r, conj (f r) * parity3 g r = ∫ r, conj (parity3 f r) * g r := by
  have h := integral_neg_eq_self (fun r => conj (f r) * g (-r)) volume
  simp only [neg_neg] at h
  exact h.symm

/-- An integral of a function that is odd under `r ↦ −r` vanishes (substitution `r ↦ −r`). -/
theorem integral_odd_eq_zero (G : Pos3 → ℂ) (hG : ∀ r, G (-r) = -G r) : ∫ r, G r = 0 := by
  have h := integral_neg_eq_self G volume
  simp only [hG, integral_neg] at h
  have h2 : (2 : ℂ) * ∫ r, G r = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The expectation value of the dipole component `p̂_e,i = q r̂_i` (Griffiths Eq. (6.25)) in the
state `ψ`: `⟨p̂_e,i⟩ = ∫ ψ* (q r_i) ψ d³r`. -/
def expectDipole (q : ℝ) (i : Fin 3) (ψ : Pos3 → ℂ) : ℂ :=
  ∫ r, conj (ψ r) * ((q * r i : ℝ) : ℂ) * ψ r

/-- Griffiths Problem 6.13(a) (general form): if `ψ` has even parity, `ψ(−r) = ψ(r)`, then
`⟨p̂_e⟩ = 0`. This is the parity argument of the problem, with no calculation. -/
theorem expectDipole_of_even (q : ℝ) (i : Fin 3) (ψ : Pos3 → ℂ) (hψ : ∀ r, ψ (-r) = ψ r) :
    expectDipole q i ψ = 0 := by
  apply integral_odd_eq_zero
  intro r
  show conj (ψ (-r)) * ((q * (-r) i : ℝ) : ℂ) * ψ (-r) =
    -(conj (ψ r) * ((q * r i : ℝ) : ℂ) * ψ r)
  rw [hψ r]
  simp only [PiLp.neg_apply, mul_neg, Complex.ofReal_neg]
  ring

/-- The hydrogen ground-state wave function `ψ₁₀₀(r) = (π a³)^{−1/2} e^{−r/a}` (Griffiths Eq. (4.80)). -/
def psi100 (a : ℝ) (r : Pos3) : ℂ := ((Real.sqrt (Real.pi * a ^ 3))⁻¹ * Real.exp (-‖r‖ / a) : ℝ)

theorem psi100_even (a : ℝ) (r : Pos3) : psi100 a (-r) = psi100 a r := by
  simp [psi100, norm_neg]

/-- Griffiths Problem 6.13(a): for the electron in the hydrogen ground state, `⟨p̂_e⟩ = 0`
(no calculation: the ground state is even and `p̂_e` is odd). -/
theorem hydrogen_ground_pe_zero (a q : ℝ) (i : Fin 3) : expectDipole q i (psi100 a) = 0 :=
  expectDipole_of_even q i (psi100 a) (psi100_even a)

/-- Griffiths Eq. (6.16) and Problem 6.8(b) in three dimensions: the parity operator has
eigenvalues `±1` (on any eigenvector). -/
theorem parity3_eigenvalue (ψ : Pos3 → ℂ) (hψ : ψ ≠ 0) {ev : ℂ}
    (h : parity3 ψ = fun x => ev * ψ x) : ev = 1 ∨ ev = -1 := by
  have hpt : ∀ x, ψ x = ev * ev * ψ x := by
    intro x
    have h1 : ψ x = ev * ψ (-x) := by
      have := congrFun h (-x)
      simpa [parity3] using this
    have h2 : ψ (-x) = ev * ψ x := by
      have := congrFun h x
      simpa [parity3] using this
    calc ψ x = ev * ψ (-x) := h1
      _ = ev * (ev * ψ x) := by rw [h2]
      _ = ev * ev * ψ x := by ring
  obtain ⟨x0, hx0⟩ : ∃ x0, ψ x0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hψ (funext hcon)
  have h4 : (ev * ev - 1) * ψ x0 = 0 := by linear_combination -(hpt x0)
  have h3 : ev * ev = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hx0)
  exact mul_self_eq_one_iff.mp h3

/-- Griffiths §6.4.2 (special case of the central-potential statement `ψ_nℓm = R_n Y_ℓm`, parity
`(−1)^ℓ`): a function of the form `f(|r|) · z` (the `ℓ = 1`, `m = 0` shape `cos θ`) is odd. -/
theorem parity3_radial_times_z (f : ℝ → ℂ) :
    parity3 (fun r => f ‖r‖ * ((r 2 : ℝ) : ℂ)) = fun r => -(f ‖r‖ * ((r 2 : ℝ) : ℂ)) := by
  funext r
  show f ‖-r‖ * (((-r) 2 : ℝ) : ℂ) = -(f ‖r‖ * ((r 2 : ℝ) : ℂ))
  rw [norm_neg]
  simp only [PiLp.neg_apply, Complex.ofReal_neg]
  ring

/-- Griffiths §6.4.1 (text): for a potential with `V(x) = V(−x)`, the (normalizable, hence
nondegenerate) stationary states are parity eigenstates, `P̂ψ = ±ψ`. Here the nondegeneracy of
normalizable solutions at a given energy is the hypothesis `hnd` (Griffiths' argument: `P̂ψ` is
again a normalizable solution at the same energy, hence a multiple of `ψ`); the parity
eigenvalue `c` is then forced to be `±1` by `P̂² = 1`. -/
theorem parity_eigen_of_nondegenerate (ħ m : ℝ) (V : ℝ → ℝ) (hV : ∀ x, V (-x) = V x) (E : ℝ)
    (hnd : ∀ φ χ : ℝ → ℂ, TISE ħ m V φ E → TISE ħ m V χ E →
      Integrable (fun x => ‖φ x‖ ^ 2) → Integrable (fun x => ‖χ x‖ ^ 2) →
        ∃ c : ℂ, χ = fun x => c * φ x)
    (ψ : ℝ → ℂ) (hψ : TISE ħ m V ψ E) (hL : Integrable (fun x => ‖ψ x‖ ^ 2))
    (hψ0 : ψ ≠ 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ parity1 ψ = fun x => ε * ψ x := by
  have hTP : TISE ħ m V (parity1 ψ) E := by
    intro x
    have h := congrFun (parity1_hamiltonian_comm ħ m V hV ψ) x
    rw [show hamiltonian ħ m V (parity1 ψ) x = parity1 (hamiltonian ħ m V ψ) x from h]
    exact hψ (-x)
  have hLp : Integrable (fun x => ‖parity1 ψ x‖ ^ 2) := hL.comp_neg
  obtain ⟨c, hc⟩ := hnd ψ (parity1 ψ) hψ hTP hL hLp
  have hc2 : c * c = 1 := by
    obtain ⟨x0, hx0⟩ : ∃ x0, ψ x0 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hψ0 (funext hcon)
    have e1 : ψ (-x0) = c * ψ x0 := by
      have h3 : parity1 ψ x0 = c * ψ x0 := by rw [hc]
      exact h3
    have e2 : c * ψ (-x0) = ψ x0 := by
      have h1 : parity1 ψ (-x0) = c * ψ (-x0) := by rw [hc]
      have h2 : parity1 ψ (-x0) = ψ x0 := by
        show ψ (-(-x0)) = ψ x0
        rw [neg_neg]
      exact h1.symm.trans h2
    have h4 : (c * c - 1) * ψ x0 = 0 := by
      linear_combination e2 - c * e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hx0)
  exact ⟨c, mul_self_eq_one_iff.mp hc2, hc⟩

/-! ### Problem 6.13(b): the n = 2 state with a nonvanishing dipole moment -/

/-- Hydrogen `ψ₂₀₀(r) = (32π a³)^{−1/2} (2 − r/a) e^{−r/2a}` (Griffiths Table 4.1 / §4.2.3). -/
def psi200 (a : ℝ) (r : Pos3) : ℂ :=
  (((Real.sqrt (32 * Real.pi * a ^ 3))⁻¹ * (2 - ‖r‖ / a) * Real.exp (-‖r‖ / (2 * a)) : ℝ) : ℂ)

/-- Hydrogen `ψ₂₁₀(r) = (32π a³)^{−1/2} (r/a) e^{−r/2a} cos θ = (32π a³)^{−1/2} (z/a) e^{−r/2a}`. -/
def psi210 (a : ℝ) (r : Pos3) : ℂ :=
  (((Real.sqrt (32 * Real.pi * a ^ 3))⁻¹ * (r 2 / a) * Real.exp (-‖r‖ / (2 * a)) : ℝ) : ℂ)

/-- The superposition `ψ = (ψ₂₀₀ + ψ₂₁₀)/√2` of Problem 6.13(b). -/
def psiMix (a : ℝ) (r : Pos3) : ℂ := ((Real.sqrt 2)⁻¹ : ℝ) * (psi200 a r + psi210 a r)

/-- Griffiths Problem 6.13(b), the part that does not need a calculation: `ψ = (ψ₂₀₀+ψ₂₁₀)/√2` is
not an even function (its `ψ₂₁₀` part is odd), so the parity argument of part (a) does not force
`⟨p̂_e⟩ = 0` for this state. -/
theorem psiMix_not_even {a : ℝ} (ha : 0 < a) (r : Pos3) (hz : r 2 ≠ 0) :
    psiMix a (-r) ≠ psiMix a r := by
  have hN : (Real.sqrt (32 * Real.pi * a ^ 3))⁻¹ ≠ 0 := by
    have : 0 < Real.sqrt (32 * Real.pi * a ^ 3) := Real.sqrt_pos.mpr (by positivity)
    exact (inv_pos.mpr this).ne'
  have h200 : psi200 a (-r) = psi200 a r := by
    simp [psi200, norm_neg]
  have h210 : psi210 a (-r) = -psi210 a r := by
    simp only [psi210, PiLp.neg_apply, norm_neg]
    push_cast
    ring
  have hp : psi210 a r ≠ 0 := by
    have hr : (Real.sqrt (32 * Real.pi * a ^ 3))⁻¹ * (r 2 / a) * Real.exp (-‖r‖ / (2 * a)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hN (div_ne_zero hz ha.ne')) (Real.exp_pos _).ne'
    exact Complex.ofReal_ne_zero.mpr hr
  have hs : ((Real.sqrt 2)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (by positivity)
  intro h
  unfold psiMix at h
  rw [h200, h210] at h
  have h3 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (2 * psi210 a r) = 0 := by
    linear_combination -h
  have h4 : (2 : ℂ) * psi210 a r = 0 :=
    (mul_eq_zero.mp h3).resolve_left (Complex.ofReal_ne_zero.mpr hs)
  exact hp ((mul_eq_zero.mp h4).resolve_left two_ne_zero)


/-- Griffiths Problem 6.13(b), value (statement only). For `ψ = (ψ₂₀₀+ψ₂₁₀)/√2`, the cross term
`∫ ψ* z ψ` is `−3a` (radial integral `∫₀^∞ v⁴(2−v)e^{−v} dv = −72`, angular factor `4π/3`, and the
normalization `(32π a³)^{−1}`), so `⟨p̂_e,z⟩ = q⟨z⟩ = −3 q a` (for the electron, `q = −e`, this is
`+3ea`). Statement only: the three-dimensional integral needs the spherical-coordinate reduction
(`integral_fun_norm_addHaar`) and the Gamma-function integrals, which were not completed. -/
def hydrogen_n2_pe_statement (a q : ℝ) : Prop :=
  expectDipole q 2 (psiMix a) = ((-(3 * q * a) : ℝ) : ℂ)

/-! ## §6.4.3 Selection rules -/

section Selection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Matrix-element lemma behind Laporte's rule and Problem 6.11 (Griffiths §6.4.3). Let `P̂` be
Hermitian with `P̂² = 1`, and suppose `P̂ Ô P̂ = s Ô` (`s = ±1`). If `a`, `b` are parity eigenstates
with eigenvalues `πa`, `πb`, and `s πa πb = −1`, then `⟨a|Ô|b⟩ = 0`. -/
theorem matrix_element_eq_zero {P Op : H →ₗ[ℂ] H} (hP : Quantum.IsHermitian P)
    (hP2 : ∀ v, P (P v) = v) {s : ℝ} (hOp : ∀ v, P (Op (P v)) = (s : ℂ) • Op v)
    {a b : H} {πa πb : ℝ} (ha : P a = (πa : ℂ) • a) (hb : P b = (πb : ℂ) • b)
    (hsign : s * πa * πb = -1) : ⟪a, Op b⟫_ℂ = 0 := by
  have h1 : P (Op b) = (s : ℂ) • Op (P b) := by
    have h := hOp (P b)
    rw [hP2 b] at h
    exact h
  have h2 : ⟪a, Op b⟫_ℂ = ⟪P a, P (Op b)⟫_ℂ := by
    rw [← hP a (P (Op b)), hP2]
  have h3 : ⟪P a, P (Op b)⟫_ℂ = (πa : ℂ) * ⟪a, P (Op b)⟫_ℂ := by
    rw [ha, inner_smul_left, Complex.conj_ofReal]
  have h4 : ⟪a, P (Op b)⟫_ℂ = (s : ℂ) * (πb : ℂ) * ⟪a, Op b⟫_ℂ := by
    simp only [h1, hb, map_smul, inner_smul_right]
    ring
  have hc : ((s * πa * πb : ℝ) : ℂ) = -1 := by rw [hsign]; simp
  push_cast at hc
  set x := ⟪a, Op b⟫_ℂ with hx
  have e : x = (πa : ℂ) * ((s : ℂ) * (πb : ℂ) * x) :=
    h2.trans (h3.trans (congrArg (fun z => (πa : ℂ) * z) h4))
  have h2x : (2 : ℂ) * x = 0 := by linear_combination e + x * hc
  exact (mul_eq_zero.mp h2x).resolve_left two_ne_zero

/-- Griffiths Eq. (6.26), Laporte's rule: for an operator odd under parity (`P̂ Ô P̂ = −Ô`), with
states of parity `(−1)^ℓ` and `(−1)^ℓ'`, the matrix element vanishes when `ℓ + ℓ'` is even. -/
theorem laporte_rule {P Op : H →ₗ[ℂ] H} (hP : Quantum.IsHermitian P)
    (hP2 : ∀ v, P (P v) = v) (hOp : ∀ v, P (Op (P v)) = -Op v) {a b : H} {ℓ ℓ' : ℕ}
    (ha : P a = (((-1 : ℝ) ^ ℓ : ℝ) : ℂ) • a) (hb : P b = (((-1 : ℝ) ^ ℓ' : ℝ) : ℂ) • b)
    (hEven : Even (ℓ + ℓ')) : ⟪a, Op b⟫_ℂ = 0 := by
  refine matrix_element_eq_zero hP hP2 (s := -1) (πa := (-1 : ℝ) ^ ℓ) (πb := (-1 : ℝ) ^ ℓ')
    (fun v => by rw [hOp v]; simp) ha hb ?_
  have hp : (-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ ℓ' = 1 := by
    rw [← pow_add]
    exact hEven.neg_one_pow
  calc (-1 : ℝ) * (-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ ℓ' = -1 * ((-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ ℓ') := by ring
    _ = -1 := by rw [hp, mul_one]

/-- Griffiths Problem 6.11: for an operator even under parity (`P̂ Ô P̂ = Ô`, e.g. `L̂`, any
pseudovector, or any "true" scalar), the matrix element `⟨a|Ô|b⟩` vanishes whenever the two
states have opposite parity (`πa πb = −1`). -/
theorem even_op_matrix_zero {P Op : H →ₗ[ℂ] H} (hP : Quantum.IsHermitian P)
    (hP2 : ∀ v, P (P v) = v) (hOp : ∀ v, P (Op (P v)) = Op v) {a b : H} {πa πb : ℝ}
    (ha : P a = (πa : ℂ) • a) (hb : P b = (πb : ℂ) • b) (hopp : πa * πb = -1) :
    ⟪a, Op b⟫_ℂ = 0 :=
  matrix_element_eq_zero hP hP2 (s := 1) (fun v => by rw [hOp v]; simp) ha hb (by linarith)

end Selection

/-! ## Problem 6.12: spin is even under parity -/

/-- Pauli matrices in the standard basis `χ₊ = (1,0)`, `χ₋ = (0,1)` (Griffiths Eq. (4.139)); the
spin operators are `Ŝ_i = (ħ/2) σ_i`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Griffiths Problem 6.12: the parity operator acting on a spinor is a 2×2 matrix `M` with
`M†M = 1` (unitarity, Eq. (6.16)) and `M† Ŝ_i M = Ŝ_i` (Eq. (6.27)). Then `M` is a constant times
the identity. The factor `ħ/2` in `Ŝ_i = (ħ/2) σ_i` cancels, so the hypotheses are stated for `σ_i`. -/
theorem spin_parity_scalar (M : Matrix (Fin 2) (Fin 2) ℂ) (hU : Mᴴ * M = 1)
    (hx : Mᴴ * sigmaX * M = sigmaX) (hy : Mᴴ * sigmaY * M = sigmaY)
    (hz : Mᴴ * sigmaZ * M = sigmaZ) :
    ∃ c : ℂ, M = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hMM : M * Mᴴ = 1 := mul_eq_one_comm.mp hU
  have comm : ∀ σ : Matrix (Fin 2) (Fin 2) ℂ, Mᴴ * σ * M = σ → M * σ = σ * M := by
    intro σ h
    calc M * σ = M * (Mᴴ * σ * M) := by rw [h]
      _ = (M * Mᴴ) * σ * M := by simp only [Matrix.mul_assoc]
      _ = σ * M := by rw [hMM, Matrix.one_mul]
  have cx := comm _ hx
  have cz := comm _ hz
  have ez01 := congrFun (congrFun cz 0) 1
  have ez10 := congrFun (congrFun cz 1) 0
  have ex00 := congrFun (congrFun cx 0) 0
  have ex01 := congrFun (congrFun cx 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, sigmaX, sigmaZ] at ez01 ez10 ex00 ex01
  have h01 : M 0 1 = 0 := by linear_combination (-1 / 2 : ℂ) * ez01
  have h10 : M 1 0 = 0 := by linear_combination (1 / 2 : ℂ) * ez10
  have h00 : M 0 0 = M 1 1 := by linear_combination ex01
  refine ⟨M 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]

/-! ## Statement-only claim (§6.4.1): parity is preserved in time -/

/-- Griffiths §6.4.1 (statement only; the proof needs uniqueness for the Schrödinger
initial-value problem, which Mathlib does not provide). For a continuous even potential `V` and a
solution `Ψ` of the time-dependent Schrödinger equation (`C²` in `x`, differentiable in `t`,
square-integrable at each time), an initial wave function that is even in `x` stays even for all
`t`: "if the wave function of a particle in a harmonic oscillator potential is even at `t = 0` then
it will be even at any later time" (Griffiths p. 244, Figure 6.7). -/
def evenPreserved_statement : Prop :=
  ∀ (ħ m : ℝ), 0 < ħ → 0 < m → ∀ V : ℝ → ℝ, Continuous V → (∀ x, V (-x) = V x) →
    ∀ Ψ : ℝ → ℝ → ℂ,
      (∀ t, ContDiff ℝ 2 (fun y => Ψ y t)) →
      (∀ x, Differentiable ℝ (fun s => Ψ x s)) →
      SchrodingerEq ħ m (fun x _ => V x) Ψ →
      (∀ t, Integrable (fun x => ‖Ψ x t‖ ^ 2)) →
      (∀ x, Ψ (-x) 0 = Ψ x 0) →
      ∀ t x, Ψ (-x) t = Ψ x t

end Griffiths.Ch6
