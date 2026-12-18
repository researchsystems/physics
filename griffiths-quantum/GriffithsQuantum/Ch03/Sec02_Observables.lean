import Mathlib
import GriffithsQuantum.Core.Basic
import GriffithsQuantum.Core.Hilbert
import GriffithsQuantum.Core.Postulates

/-!
# Section 3.2 — Observables (Griffiths & Schroeter, *Introduction to Quantum Mechanics*, 3rd ed.)

This file formalises the text of §3.2 (PDF pp. 102–105, book pp. 94–97):

* §3.2.1 *Hermitian operators*: the expectation value as an inner product (Eq. 3.13),
  reality of expectation values (Eqs. 3.14–3.15), the two equivalent definitions of
  hermiticity (Eqs. 3.16, 3.17; footnotes 7 and 8), the observables-are-hermitian
  postulate (Eq. 3.18), integration by parts for `p̂ = −iħ d/dx` (Eq. 3.19) and the
  hermitian conjugate (Eq. 3.20).
* §3.2.2 *Determinate states*: the variance vanishes exactly for eigenstates (Eqs.
  3.21–3.23), and the time-independent Schrödinger equation as an eigenvalue equation
  (Eq. 3.24).
* Example 3.1: the operator `i d/dφ` on `2π`-periodic functions.
* Problems 3.3, 3.4(a)–(d), 3.5(a)–(c), 3.6.

Abstract statements are phrased on an arbitrary complex inner product space `H`
(Core `Quantum.IsHermitian`, `Quantum.expect`, `Quantum.variance`). Statements about
differential operators act on functions `ℝ → ℂ` (or `2π`-periodic functions on `ℝ`)
with `l2inner` (`∫ f* g dx`, Core); integrability and boundary-decay side conditions
that the book states in words ("square-integrable", "vanish at ±∞") are carried as
explicit hypotheses, never silently dropped.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped Real
open scoped InnerProductSpace ComplexConjugate

namespace Griffiths.Ch3

open Quantum

/-! ## Definitions from §3.2 -/

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Griffiths Eq. (3.16): the first (weaker) definition of hermiticity,
`⟨f|Q̂f⟩ = ⟨Q̂f|f⟩` for all `f`. -/
def IsHermitianDiag (Q : H →ₗ[ℂ] H) : Prop := ∀ f : H, ⟪f, Q f⟫_ℂ = ⟪Q f, f⟫_ℂ

/-- Griffiths Eq. (3.20): `Qd` is the hermitian conjugate of `Q`, i.e.
`⟨f|Q̂g⟩ = ⟨Q̂†f|g⟩` for all `f, g`. -/
def IsAdjointOf (Q Qd : H →ₗ[ℂ] H) : Prop := ∀ f g : H, ⟪f, Q g⟫_ℂ = ⟪Qd f, g⟫_ℂ

/-- Griffiths §3.2.2, eigenvalue equation (3.22): `ψ` is an eigenfunction of `Q̂` with
eigenvalue `q`, i.e. `Q̂ψ = qψ`. The zero vector is excluded (`ψ ≠ 0`), since otherwise
every `q` would be an eigenvalue (`Q̂0 = q0 = 0`). -/
def IsEigenfunction (Q : H →ₗ[ℂ] H) (ψ : H) (q : ℂ) : Prop := ψ ≠ 0 ∧ Q ψ = q • ψ

/-- Griffiths §3.2.2: the spectrum of `Q̂`, the set of its eigenvalues
`{q | ∃ ψ, Q̂ψ = qψ, ψ ≠ 0}`. -/
def spectrum' (Q : H →ₗ[ℂ] H) : Set ℂ := {q | ∃ ψ : H, IsEigenfunction Q ψ q}

/-- Griffiths §3.2.2: the eigenvalue `q` is degenerate when two linearly independent
eigenfunctions share it. -/
def IsDegenerateAt (Q : H →ₗ[ℂ] H) (q : ℂ) : Prop :=
  ∃ ψ₁ ψ₂ : H, IsEigenfunction Q ψ₁ q ∧ IsEigenfunction Q ψ₂ q ∧
    LinearIndependent ℂ ![ψ₁, ψ₂]

/-- Griffiths §3.2.2 remark: `Q̂0 = q0` holds for every `q`, which is why the zero function
is not an eigenfunction. -/
theorem zero_is_eigenvector_for_all (Q : H →ₗ[ℂ] H) (q : ℂ) : Q 0 = q • (0 : H) := by
  simp

/-- Griffiths Eq. (3.13) (definitional): `⟨Q⟩ = ∫ Ψ* Q̂ Ψ dx = ⟨Ψ|Q̂Ψ⟩`, in the abstract setting
(this is the Core definition `Quantum.expect`). -/
theorem eq3_13 (Q : H →ₗ[ℂ] H) (ψ : H) : expect Q ψ = ⟪ψ, Q ψ⟫_ℂ := rfl

/-- Griffiths Eq. (3.15) for an arbitrary linear `Q̂`: the reality condition of Eq. (3.14),
`⟨Q⟩ = ⟨Q⟩*` at `Ψ`, is equivalent to `⟨Ψ|Q̂Ψ⟩ = ⟨Q̂Ψ|Ψ⟩`. The proof uses Eq. (3.8),
`⟨Ψ|Q̂Ψ⟩* = ⟨Q̂Ψ|Ψ⟩`, which turns the reality condition into the stated equality. -/
theorem eq3_14_iff_eq3_15 (Q : H →ₗ[ℂ] H) (ψ : H) :
    expect Q ψ = (starRingEnd ℂ) (expect Q ψ) ↔ ⟪ψ, Q ψ⟫_ℂ = ⟪Q ψ, ψ⟫_ℂ := by
  unfold expect
  rw [inner_conj_symm (Q ψ) ψ]

/-- Griffiths Eq. (3.14): for a hermitian operator the expectation value is real,
`⟨Q⟩ = ⟨Q⟩*`. Proof: Eq. (3.17) at `f = g = Ψ` gives Eq. (3.15), which is the reality
condition by `eq3_14_iff_eq3_15`. -/
theorem eq3_14 {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) (ψ : H) :
    expect Q ψ = (starRingEnd ℂ) (expect Q ψ) :=
  (eq3_14_iff_eq3_15 Q ψ).mpr (hQ ψ ψ)

/-- Griffiths Eq. (3.15) for hermitian `Q̂`: `⟨Ψ|Q̂Ψ⟩ = ⟨Q̂Ψ|Ψ⟩`. This is Eq. (3.17) specialised
to `f = g = Ψ`; that the converse also holds is `eq3_14_iff_eq3_15`. -/
theorem eq3_15 {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) (ψ : H) :
    ⟪ψ, Q ψ⟫_ℂ = ⟪Q ψ, ψ⟫_ℂ := hQ ψ ψ

/-- Griffiths Eq. (3.17) (the stronger definition) implies Eq. (3.16). -/
theorem eq3_17_implies_eq3_16 {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) : IsHermitianDiag Q :=
  fun f => hQ f f

/-- **Problem 3.3.** If `⟨h|Q̂h⟩ = ⟨Q̂h|h⟩` for all `h`, then `⟨f|Q̂g⟩ = ⟨Q̂f|g⟩` for all
`f, g` (Eqs. 3.16 and 3.17 are equivalent). Proof: `IsHermitian Q` is
`LinearMap.IsSymmetric Q`, and the complex polarization identity reduces the claim to
the diagonal condition (Mathlib `isSymmetric_iff_inner_map_self_real`). -/
theorem problem3_3 {Q : H →ₗ[ℂ] H} (h : IsHermitianDiag Q) : IsHermitian Q := by
  rw [isHermitian_iff_isSymmetric, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  rw [inner_conj_symm v (Q v)]
  exact h v

/-- Griffiths Eq. (3.16) ⟺ (3.17), stated as the equivalence of the two definitions of
hermiticity (Problem 3.3). -/
theorem eq3_16_iff_eq3_17 (Q : H →ₗ[ℂ] H) : IsHermitianDiag Q ↔ IsHermitian Q :=
  ⟨problem3_3, eq3_17_implies_eq3_16⟩

/-- Griffiths §3.2.1 (the argument for Eq. 3.16): an operator has only real expectation values,
`⟨Q⟩ = ⟨Q⟩*` for every `Ψ`, exactly when `Q̂` is hermitian. This is the physical motivation
for the hermiticity condition. The forward direction is Problem 3.3 applied to the
diagonal condition Eq. (3.16). -/
theorem reality_iff_hermitian (Q : H →ₗ[ℂ] H) :
    (∀ ψ : H, expect Q ψ = (starRingEnd ℂ) (expect Q ψ)) ↔ IsHermitian Q := by
  constructor
  · intro h
    apply problem3_3
    intro ψ
    exact (eq3_14_iff_eq3_15 Q ψ).mp (h ψ)
  · intro hQ ψ
    exact eq3_14 hQ ψ

/-- **Problem 3.4(a).** The sum of two hermitian operators is hermitian. -/
theorem problem3_4a {Q R : H →ₗ[ℂ] H} (hQ : IsHermitian Q) (hR : IsHermitian R) :
    IsHermitian (Q + R) := by
  intro f g
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right, hQ f g, hR f g]

/-- Hermitian conjugate is unique (used in Problem 3.5). -/
theorem isAdjointOf_unique {Q A B : H →ₗ[ℂ] H} (hA : IsAdjointOf Q A) (hB : IsAdjointOf Q B) :
    A = B := by
  apply LinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [← hA f g, hB f g]

/-- Griffiths Eq. (3.20), existence: on a complete inner product space every bounded
(continuous linear) operator `Q̂` has a hermitian conjugate `Q̂†`, namely Mathlib's
`ContinuousLinearMap.adjoint`, so `⟨f|Q̂g⟩ = ⟨Q̂†f|g⟩` for all `f, g`. -/
theorem exists_adjoint_of_continuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Q : H →L[ℂ] H) :
    ∃ Qd : H →ₗ[ℂ] H, IsAdjointOf (Q : H →ₗ[ℂ] H) Qd :=
  ⟨(ContinuousLinearMap.adjoint Q : H →ₗ[ℂ] H),
    fun f g => (ContinuousLinearMap.adjoint_inner_left Q g f).symm⟩

/-- Griffiths Eq. (3.20): an operator is hermitian exactly when it is its own hermitian
conjugate, `Q̂ = Q̂†`. -/
theorem isHermitian_iff_isAdjointOf_self (Q : H →ₗ[ℂ] H) : IsHermitian Q ↔ IsAdjointOf Q Q :=
  Iff.rfl

/-- Griffiths Eq. (3.20) as an equality of operators: if `Q̂†` is a hermitian conjugate of `Q̂`
(`IsAdjointOf Q Qd`), then `Q̂` is hermitian exactly when `Q̂ = Q̂†`. Uses the uniqueness of
the hermitian conjugate (`isAdjointOf_unique`). -/
theorem isHermitian_iff_eq_adjoint {Q Qd : H →ₗ[ℂ] H} (h : IsAdjointOf Q Qd) :
    IsHermitian Q ↔ Q = Qd := by
  constructor
  · intro hQ
    exact isAdjointOf_unique ((isHermitian_iff_isAdjointOf_self Q).mp hQ) h
  · intro hQd
    subst hQd
    exact (isHermitian_iff_isAdjointOf_self Q).mpr h

/-- **Problem 3.4(b).** For a hermitian `Q̂ ≠ 0`, the multiple `α Q̂` is hermitian iff
`α` is real. (The hypothesis `Q̂ ≠ 0` is needed: for `Q̂ = 0` every `α` works.) -/
theorem problem3_4b {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) (hQ0 : Q ≠ 0) (α : ℂ) :
    IsHermitian (α • Q) ↔ α.im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  constructor
  · intro h
    obtain ⟨g, hg⟩ : ∃ g, Q g ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hQ0 (LinearMap.ext hcon)
    have h1 := h (Q g) g
    have h2 := hQ (Q g) g
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right] at h1
    have hne : ⟪Q (Q g), g⟫_ℂ ≠ 0 := by
      rw [← h2]; exact inner_self_ne_zero.mpr hg
    rw [h2] at h1
    have : (α - (starRingEnd ℂ) α) * ⟪Q (Q g), g⟫_ℂ = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp this with h3 | h3
    · exact (sub_eq_zero.mp h3).symm
    · exact absurd h3 hne
  · intro h f g
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, hQ f g]
    rw [h]

/-- **Problem 3.4(c).** The product of two hermitian operators is hermitian iff they
commute, `⁅Q̂, R̂⁆ = 0`. -/
theorem problem3_4c {Q R : H →ₗ[ℂ] H} (hQ : IsHermitian Q) (hR : IsHermitian R) :
    IsHermitian (Q * R) ↔ ⁅Q, R⁆ = 0 := by
  have key : ∀ f g : H, ⟪f, Q (R g)⟫_ℂ = ⟪R (Q f), g⟫_ℂ := fun f g =>
    (hQ f (R g)).trans (hR (Q f) g)
  have step : IsHermitian (Q * R) ↔ R * Q = Q * R := by
    constructor
    · intro h
      apply LinearMap.ext
      intro f
      apply ext_inner_right ℂ
      intro g
      have h' : ⟪f, Q (R g)⟫_ℂ = ⟪Q (R f), g⟫_ℂ := h f g
      rw [key f g] at h'
      exact h'
    · intro h f g
      show ⟪f, Q (R g)⟫_ℂ = ⟪Q (R f), g⟫_ℂ
      rw [key f g]
      have e : (R * Q) f = (Q * R) f := by rw [h]
      exact congrArg (fun x => ⟪x, g⟫_ℂ) e
  rw [step, Ring.lie_def, sub_eq_zero]
  constructor
  · intro h; exact h.symm
  · intro h; exact h.symm

/-- **Problem 3.5(b).** `(Q̂R̂)† = R̂†Q̂†` (note the reversed order). The adjoints are
hypotheses here; for bounded operators on a complete space they exist by
`exists_adjoint_of_continuous`. -/
theorem problem3_5b_mul {Q R Qd Rd : H →ₗ[ℂ] H} (hQ : IsAdjointOf Q Qd)
    (hR : IsAdjointOf R Rd) : IsAdjointOf (Q * R) (Rd * Qd) := by
  intro f g
  show ⟪f, Q (R g)⟫_ℂ = ⟪Rd (Qd f), g⟫_ℂ
  rw [hQ f (R g), hR (Qd f) g]

/-- **Problem 3.5(b).** `(Q̂ + R̂)† = Q̂† + R̂†`. -/
theorem problem3_5b_add {Q R Qd Rd : H →ₗ[ℂ] H} (hQ : IsAdjointOf Q Qd)
    (hR : IsAdjointOf R Rd) : IsAdjointOf (Q + R) (Qd + Rd) := by
  intro f g
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right, hQ f g, hR f g]

/-- **Problem 3.5(b).** `(c Q̂)† = c* Q̂†` for a complex number `c`. -/
theorem problem3_5b_smul {Q Qd : H →ₗ[ℂ] H} (hQ : IsAdjointOf Q Qd) (c : ℂ) :
    IsAdjointOf (c • Q) ((starRingEnd ℂ) c • Qd) := by
  intro f g
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_conj, hQ f g]

/-- Griffiths §3.2.2, Eq. (3.21) (for real `q`): `σ²` at `q = ⟨Q⟩` is `⟨Ψ|(Q̂ − q)²Ψ⟩`,
which equals `‖(Q̂ − q)Ψ‖²` for hermitian `Q̂`. -/
theorem eq3_21 {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) (q : ℝ) (ψ : H) :
    ⟪ψ, (Q - (q : ℂ) • (1 : H →ₗ[ℂ] H)) ((Q - (q : ℂ) • (1 : H →ₗ[ℂ] H)) ψ)⟫_ℂ
      = ⟪(Q - (q : ℂ) • (1 : H →ₗ[ℂ] H)) ψ, (Q - (q : ℂ) • (1 : H →ₗ[ℂ] H)) ψ⟫_ℂ := by
  have hA : IsHermitian (Q - (q : ℂ) • (1 : H →ₗ[ℂ] H)) := by
    intro f g
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, hQ f g, Complex.conj_ofReal]
  exact hA ψ _

/-- Griffiths Eq. (3.21), first equality, `σ² = ⟨(Q̂ − ⟨Q⟩)²⟩`: for hermitian `Q̂` and real
`q` with `⟨Q⟩ = q`, the Core variance `σ² = ‖(Q̂ − ⟨Q⟩)Ψ‖²` equals `⟨Ψ|(Q̂ − q)²Ψ⟩`
(no normalization is needed). -/
theorem eq3_21_variance {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) {ψ : H} {q : ℝ}
    (hq : expect Q ψ = (q : ℂ)) :
    (variance Q ψ : ℂ)
      = ⟪ψ, (Q - (q : ℂ) • (1 : H →ₗ[ℂ] H)) ((Q - (q : ℂ) • (1 : H →ₗ[ℂ] H)) ψ)⟫_ℂ := by
  rw [eq3_21 hQ q ψ, inner_self_eq_norm_sq_to_K]
  have hdev : (Q - (q : ℂ) • (1 : H →ₗ[ℂ] H)) ψ = deviation Q ψ := by
    unfold deviation
    rw [hq]
    simp [LinearMap.sub_apply, LinearMap.smul_apply]
  rw [hdev]
  unfold variance
  norm_cast

/-- Griffiths Eq. (3.21)–(3.22): if `⟨Ψ|(Q̂ − q)²Ψ⟩ = 0` (i.e. `σ² = 0` at `⟨Q⟩ = q`),
then `Q̂Ψ = qΨ`. -/
theorem eq3_22 {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) (q : ℝ) (ψ : H)
    (h : ⟪ψ, (Q - (q : ℂ) • (1 : H →ₗ[ℂ] H)) ((Q - (q : ℂ) • (1 : H →ₗ[ℂ] H)) ψ)⟫_ℂ = 0) :
    Q ψ = (q : ℂ) • ψ := by
  rw [eq3_21 hQ q ψ] at h
  have h0 : (Q - (q : ℂ) • (1 : H →ₗ[ℂ] H)) ψ = 0 := inner_self_eq_zero.mp h
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at h0
  exact h0

/-- Griffiths Eq. (3.21)–(3.22) from the variance: if `⟨Q⟩ = q` and `σ² = 0`, then
`Q̂Ψ = qΨ` (the determinate-state condition stated through the Core `variance`). -/
theorem eq3_22_of_variance {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) {ψ : H} {q : ℝ}
    (hq : expect Q ψ = (q : ℂ)) (hvar : variance Q ψ = 0) : Q ψ = (q : ℂ) • ψ := by
  apply eq3_22 hQ q ψ
  have h := eq3_21_variance hQ hq
  rw [hvar, Complex.ofReal_zero] at h
  exact h.symm

/-- Griffiths Eq. (3.23): a normalized state of zero variance in `Q̂` is an eigenfunction
of `Q̂`, with eigenvalue `⟨Q⟩` (which is real). -/
theorem eq3_23 {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) {ψ : H} (hψ : ‖ψ‖ = 1)
    (hvar : variance Q ψ = 0) : ψ ≠ 0 ∧ ∃ q : ℝ, Q ψ = (q : ℂ) • ψ := by
  refine ⟨norm_ne_zero_iff.mp (by rw [hψ]; norm_num), (expect Q ψ).re, ?_⟩
  have h := (variance_eq_zero_iff ψ).mp hvar
  have hc : expect Q ψ = (((expect Q ψ).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [expect_im_eq_zero hQ ψ])
  rw [h]
  congr 1

/-- Ingredient for the remark on p. 95 that `d/dx` is not hermitian (abstract form, not the
concrete `d/dx` statement): a `D̂` that is both hermitian and anti-hermitian
(`D̂† = -D̂`) vanishes. The concrete `(d/dx)† = -d/dx` is `problem3_5a_deriv`. -/
theorem hermitian_and_antihermitian_eq_zero {D : H →ₗ[ℂ] H} (hD : IsHermitian D)
    (hanti : IsAdjointOf D (-D)) : D = 0 := by
  have key : ∀ f g : H, ⟪f, D g⟫_ℂ = 0 := by
    intro f g
    have h1 : ⟪f, D g⟫_ℂ = ⟪D f, g⟫_ℂ := hD f g
    have h2 : ⟪f, D g⟫_ℂ = ⟪(-D) f, g⟫_ℂ := hanti f g
    simp only [LinearMap.neg_apply, inner_neg_left] at h2
    have h3 : (2 : ℂ) * ⟪f, D g⟫_ℂ = 0 := by linear_combination h1 + h2
    rcases mul_eq_zero.mp h3 with h | h
    · norm_num at h
    · exact h
  apply LinearMap.ext
  intro g
  have h := inner_self_eq_zero.mp (key (D g) g)
  rw [LinearMap.zero_apply]
  exact h

/-- Converse of Eq. (3.23): an eigenfunction of a hermitian `Q̂` (normalized) is a
determinate state, `σ_Q = 0`. -/
theorem eigen_variance_zero {Q : H →ₗ[ℂ] H} {ψ : H} {q : ℝ} (hψ : ‖ψ‖ = 1)
    (h : Q ψ = (q : ℂ) • ψ) : variance Q ψ = 0 := by
  rw [variance_eq_zero_iff]
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  have hexp : expect Q ψ = (q : ℂ) := by
    unfold expect
    rw [h, inner_smul_right, hψψ, mul_one]
  rw [hexp, h]

/-- Griffiths Eq. (3.22)/(3.23) remark: if `ψ` is an eigenfunction, so is every nonzero
constant multiple, with the same eigenvalue. -/
theorem eigen_smul {Q : H →ₗ[ℂ] H} {ψ : H} {q : ℂ} (c : ℂ) (h : Q ψ = q • ψ) :
    Q (c • ψ) = q • (c • ψ) := by
  rw [map_smul, h, smul_comm]

end Abstract

/-! ## Operators on functions of one variable (Griffiths Eqs. 3.19, 3.20; Problem 3.4(d)) -/

/-- Griffiths Eq. (3.18), boxed: observables are represented by hermitian operators.
This is the Core postulate `Observable.hermitian`. -/
theorem eq3_18 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q : Observable H) : IsHermitian Q.op :=
  Q.hermitian

/-- Griffiths Footnote 7: the operator `Q̂ = Q(x, −iħ d/dx)` is linear,
`Q̂[a f + b g] = a Q̂f + b Q̂g`; checked for `p̂ = −iħ d/dx` at points of differentiability. -/
theorem footnote7_pOp_linear (ħ : ℝ) {f g : ℝ → ℂ} (a b : ℂ) {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pOp ħ (fun y => a * f y + b * g y) x = a * pOp ħ f x + b * pOp ħ g x := by
  unfold pOp
  have : deriv (fun y => a * f y + b * g y) x = a * deriv f x + b * deriv g x :=
    ((hf.hasDerivAt.const_mul a).add (hg.hasDerivAt.const_mul b)).deriv
  rw [this]
  ring

/-- Griffiths Footnote 7 for position: `x̂[a f + b g] = a x̂f + b x̂g`. -/
theorem footnote7_xOp_linear (a b : ℂ) (f g : ℝ → ℂ) :
    xOp (fun y => a * f y + b * g y) = fun x => a * xOp f x + b * xOp g x := by
  funext x
  unfold xOp
  ring

/-- Griffiths Footnote 8: a hermitian matrix equals its transpose conjugate,
`T = T† = (Tᵀ)*`. -/
theorem footnote8_matrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    T.IsHermitian ↔ T = (Matrix.transpose T).map (starRingEnd ℂ) := by
  unfold Matrix.IsHermitian
  constructor
  · intro h
    ext i j
    have := congrFun (congrFun h j) i
    simp only [Matrix.conjTranspose_apply] at this
    simp only [Matrix.map_apply, Matrix.transpose_apply]
    rw [← this, Complex.star_def, Complex.conj_conj]
  · intro h
    ext i j
    have := congrFun (congrFun h j) i
    simp only [Matrix.map_apply, Matrix.transpose_apply] at this
    rw [Matrix.conjTranspose_apply, this, Complex.star_def, Complex.conj_conj]

/-- Griffiths Eq. (3.13) for momentum (definitional): `⟨p⟩ = ∫ Ψ* (−iħ ∂Ψ/∂x) dx = ⟨Ψ|p̂Ψ⟩`, matching the
Core definition `Quantum.expectP` (time is a fixed parameter here). -/
theorem eq3_13_momentum (ħ : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) :
    expectP ħ Ψ t = l2inner (fun x => Ψ x t) (pOp ħ (fun x => Ψ x t)) := rfl

/-! ## Calculus on `ℝ` (integration by parts; Griffiths Eq. 3.19) -/

/-- Fundamental theorem on `ℝ`: an integrable derivative of a function that vanishes at
`±∞` integrates to zero. -/
theorem integral_deriv_eq_zero_of_tendsto {u u' : ℝ → ℂ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hint : Integrable u')
    (hbot : Tendsto u atBot (𝓝 0)) (htop : Tendsto u atTop (𝓝 0)) :
    ∫ x, u' x = 0 := by
  have h := integral_of_hasDerivAt_of_tendsto hu hint hbot htop
  simpa using h

/-- Integration by parts on `ℝ`, first order (the content of Griffiths Eq. 3.19):
`∫ f* g' dx = −∫ (f')* g dx`, when the boundary term `f* g` vanishes at `±∞`
(the book's "square-integrable functions must go to zero at ±∞"). -/
theorem integral_conj_mul_deriv_eq_neg {f g : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g)
    (hint1 : Integrable (fun x => conj (deriv f x) * g x))
    (hint2 : Integrable (fun x => conj (f x) * deriv g x))
    (hbot : Tendsto (fun x => conj (f x) * g x) atBot (𝓝 0))
    (htop : Tendsto (fun x => conj (f x) * g x) atTop (𝓝 0)) :
    ∫ x, conj (f x) * deriv g x = -∫ x, conj (deriv f x) * g x := by
  have hd : ∀ x, HasDerivAt (fun y => conj (f y) * g y)
      (conj (deriv f x) * g x + conj (f x) * deriv g x) x := by
    intro x
    have h1 : HasDerivAt (fun y => conj (f y)) (conj (deriv f x)) x := by
      simpa only [Complex.star_def] using (hf x).hasDerivAt.star
    exact h1.mul (hg x).hasDerivAt
  have h := integral_deriv_eq_zero_of_tendsto hd (hint1.add hint2) hbot htop
  rw [integral_add hint1 hint2] at h
  linear_combination h

/-- Integration by parts on `ℝ`, second order: `∫ f* g'' dx = ∫ (f'')* g dx`, when the
boundary term `f* g' − (f')* g` vanishes at `±∞`. -/
theorem integral_conj_mul_deriv_deriv_eq {f g : ℝ → ℂ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (hint1 : Integrable (fun x => conj (f x) * deriv (deriv g) x))
    (hint2 : Integrable (fun x => conj (deriv (deriv f) x) * g x))
    (hbot : Tendsto (fun x => conj (f x) * deriv g x - conj (deriv f x) * g x) atBot (𝓝 0))
    (htop : Tendsto (fun x => conj (f x) * deriv g x - conj (deriv f x) * g x) atTop (𝓝 0)) :
    ∫ x, conj (f x) * deriv (deriv g) x = ∫ x, conj (deriv (deriv f) x) * g x := by
  have hd : ∀ x, HasDerivAt (fun y => conj (f y) * deriv g y - conj (deriv f y) * g y)
      (conj (f x) * deriv (deriv g) x - conj (deriv (deriv f) x) * g x) x := by
    intro x
    have hfc : HasDerivAt (fun y => conj (f y)) (conj (deriv f x)) x := by
      simpa only [Complex.star_def] using (hf x).hasDerivAt.star
    have hfc' : HasDerivAt (fun y => conj (deriv f y)) (conj (deriv (deriv f) x)) x := by
      simpa only [Complex.star_def] using (hf' x).hasDerivAt.star
    have A := hfc.mul (hg' x).hasDerivAt
    have B := hfc'.mul (hg x).hasDerivAt
    convert A.sub B using 1
    ring
  have h := integral_deriv_eq_zero_of_tendsto hd (hint1.sub hint2) hbot htop
  rw [integral_sub hint1 hint2] at h
  linear_combination h

/-- **Griffiths Eq. (3.19)**: `p̂ = −iħ d/dx` is hermitian on (square-integrable,
differentiable, vanishing at `±∞`) functions:
`⟨f|p̂g⟩ = ⟨p̂f|g⟩`. The integrability hypotheses are the convergence of the two
integrals in Eq. (3.19); the vanishing of `f* g` at `±∞` is the book's stated condition. -/
theorem eq3_19 (ħ : ℝ) {f g : ℝ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hint1 : Integrable (fun x => conj (deriv f x) * g x))
    (hint2 : Integrable (fun x => conj (f x) * deriv g x))
    (hbot : Tendsto (fun x => conj (f x) * g x) atBot (𝓝 0))
    (htop : Tendsto (fun x => conj (f x) * g x) atTop (𝓝 0)) :
    l2inner f (pOp ħ g) = l2inner (pOp ħ f) g := by
  have key := integral_conj_mul_deriv_eq_neg hf hg hint1 hint2 hbot htop
  simp only [l2inner, pOp]
  have L : ∫ x, conj (f x) * (-I * (ħ : ℂ) * deriv g x)
      = (-I * (ħ : ℂ)) * ∫ x, conj (f x) * deriv g x := by
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  have R : ∫ x, conj (-I * (ħ : ℂ) * deriv f x) * g x
      = (-I * (ħ : ℂ)) * ∫ x, -(conj (deriv f x) * g x) := by
    rw [← integral_const_mul]
    congr 1
    funext x
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [L, R, integral_neg, key]

/-- **Problem 3.4(d)**, position operator: `⟨f|x̂g⟩ = ⟨x̂f|g⟩` for all `f, g` (no side
conditions are needed: the integrands agree pointwise since `x` is real). -/
theorem problem3_4d_position (f g : ℝ → ℂ) : l2inner f (xOp g) = l2inner (xOp f) g := by
  simp only [l2inner, xOp]
  congr 1
  funext x
  simp only [map_mul, Complex.conj_ofReal]
  ring

/-- The constant `−ħ²/(2m)` is real, so it is unchanged by complex conjugation. -/
private lemma conj_kinetic (ħ m : ℝ) :
    conj (-((ħ : ℂ) ^ 2 / (2 * (m : ℂ)))) = -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) := by
  simp only [map_neg, map_div₀, map_pow, map_mul, Complex.conj_ofReal, map_ofNat]

/-- **Problem 3.4(d)**, Hamiltonian: `Ĥ = −(ħ²/2m) d²/dx² + V(x)` is hermitian for real
`V`, on twice-differentiable functions with the integrability and boundary conditions of
Eq. (3.19) (applied to the second-order term). -/
theorem problem3_4d_hamiltonian (ħ m : ℝ) (V : ℝ → ℝ) {f g : ℝ → ℂ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (hint1 : Integrable (fun x => conj (f x) * deriv (deriv g) x))
    (hint2 : Integrable (fun x => conj (deriv (deriv f) x) * g x))
    (hint3 : Integrable (fun x => conj (f x) * (V x * g x)))
    (hbot : Tendsto (fun x => conj (f x) * deriv g x - conj (deriv f x) * g x) atBot (𝓝 0))
    (htop : Tendsto (fun x => conj (f x) * deriv g x - conj (deriv f x) * g x) atTop (𝓝 0)) :
    l2inner f (hamiltonian ħ m V g) = l2inner (hamiltonian ħ m V f) g := by
  have key := integral_conj_mul_deriv_deriv_eq hf hf' hg hg' hint1 hint2 hbot htop
  set c : ℂ := -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) with hc_def
  have hc : conj c = c := conj_kinetic ħ m
  clear_value c
  have eL : (fun x => conj (f x) * hamiltonian ħ m V g x)
      = fun x => c * (conj (f x) * deriv (deriv g) x) + conj (f x) * (V x * g x) := by
    funext x
    simp only [hamiltonian, hc_def]
    ring
  have eR : (fun x => conj (hamiltonian ħ m V f x) * g x)
      = fun x => c * (conj (deriv (deriv f) x) * g x) + conj (f x) * (V x * g x) := by
    funext x
    simp only [hamiltonian, map_add, map_mul, Complex.conj_ofReal, conj_kinetic, hc_def]
    ring
  simp only [l2inner]
  rw [eL, eR, integral_add (hint1.const_mul c) hint3, integral_add (hint2.const_mul c) hint3,
    integral_const_mul, integral_const_mul, key]

/-! ## Problem 3.5 — hermitian conjugates on functions -/

/-- **Problem 3.5(a)**: `x̂† = x̂` (follows from Problem 3.4(d)). -/
theorem problem3_5a_position (f g : ℝ → ℂ) : l2inner f (xOp g) = l2inner (xOp f) g :=
  problem3_4d_position f g

/-- **Problem 3.5(a)**: `i† = −i`, i.e. `⟨f|(i g)⟩ = ⟨(−i f)|g⟩`. -/
theorem problem3_5a_i (f g : ℝ → ℂ) :
    l2inner f (fun x => I * g x) = l2inner (fun x => -I * f x) g := by
  simp only [l2inner]
  congr 1
  funext x
  simp only [map_mul, map_neg, Complex.conj_I]
  ring

/-- **Problem 3.5(a)**: `(d/dx)† = −d/dx`, i.e. `⟨f|g'⟩ = −⟨f'|g⟩` (same hypotheses as
Eq. 3.19). -/
theorem problem3_5a_deriv {f g : ℝ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hint1 : Integrable (fun x => conj (deriv f x) * g x))
    (hint2 : Integrable (fun x => conj (f x) * deriv g x))
    (hbot : Tendsto (fun x => conj (f x) * g x) atBot (𝓝 0))
    (htop : Tendsto (fun x => conj (f x) * g x) atTop (𝓝 0)) :
    l2inner f (deriv g) = -l2inner (deriv f) g := by
  unfold l2inner
  exact integral_conj_mul_deriv_eq_neg hf hg hint1 hint2 hbot htop

/-- Linearity of `⟨f|·⟩` in the second slot, for two integrable pieces. -/
theorem l2inner_right_lin (f P Q : ℝ → ℂ) (α β : ℂ)
    (hP : Integrable (fun x => conj (f x) * P x))
    (hQ : Integrable (fun x => conj (f x) * Q x)) :
    l2inner f (fun x => α * P x + β * Q x) = α * l2inner f P + β * l2inner f Q := by
  unfold l2inner
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hP.const_mul α) (hQ.const_mul β)]
  congr 1
  funext x
  ring

/-- Linearity of `⟨·|g⟩` in the first slot (with conjugated coefficients). -/
theorem l2inner_left_lin (P Q g : ℝ → ℂ) (α β : ℂ)
    (hP : Integrable (fun x => conj (P x) * g x))
    (hQ : Integrable (fun x => conj (Q x) * g x)) :
    l2inner (fun x => α * P x + β * Q x) g = conj α * l2inner P g + conj β * l2inner Q g := by
  unfold l2inner
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hP.const_mul _) (hQ.const_mul _)]
  congr 1
  funext x
  simp only [map_add, map_mul]
  ring

/-! ### The ladder operators (Griffiths Eq. 2.48, Problem 3.5(c))

With the book's normalization `a_± = (2ħmω)^{−1/2} (∓ i p̂ + mω x̂)`. The adjoint identity
below holds for any real normalizing constant, so the result does not depend on the
precise prefactor. -/

/-- `a₊ = (2ħmω)^{−1/2} (−i p̂ + mω x̂)` (Griffiths Eq. 2.48), as an operator on functions. -/
def aPlus (ħ m ω : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun x => (((1 / Real.sqrt (2 * ħ * m * ω)) : ℝ) : ℂ) *
    (-I * pOp ħ ψ x + ((m * ω : ℝ) : ℂ) * xOp ψ x)

/-- `a₋ = (2ħmω)^{−1/2} (+i p̂ + mω x̂)` (Griffiths Eq. 2.48, lower sign). -/
def aMinus (ħ m ω : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun x => (((1 / Real.sqrt (2 * ħ * m * ω)) : ℝ) : ℂ) *
    (I * pOp ħ ψ x + ((m * ω : ℝ) : ℂ) * xOp ψ x)

/-- **Problem 3.5(c)**: the hermitian conjugate of `a₊` is `a₋`:
`⟨f|a₊g⟩ = ⟨a₋f|g⟩` for all `f, g` satisfying the hypotheses of Eq. (3.19), together
with `x f g`-integrability. -/
theorem problem3_5c (ħ m ω : ℝ) {f g : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g)
    (hint1 : Integrable (fun x => conj (deriv f x) * g x))
    (hint2 : Integrable (fun x => conj (f x) * deriv g x))
    (hbot : Tendsto (fun x => conj (f x) * g x) atBot (𝓝 0))
    (htop : Tendsto (fun x => conj (f x) * g x) atTop (𝓝 0))
    (hX : Integrable (fun x => conj (f x) * ((x : ℂ) * g x))) :
    l2inner f (aPlus ħ m ω g) = l2inner (aMinus ħ m ω f) g := by
  set c : ℂ := (((1 / Real.sqrt (2 * ħ * m * ω)) : ℝ) : ℂ) with hc_def
  have hcconj : conj c = c := Complex.conj_ofReal _
  clear_value c
  have hp := eq3_19 ħ hf hg hint1 hint2 hbot htop
  have hpint1 : Integrable (fun x => conj (pOp ħ f x) * g x) := by
    have e : (fun x => conj (pOp ħ f x) * g x) = fun x => (I * (ħ : ℂ)) * (conj (deriv f x) * g x) := by
      funext x
      simp only [pOp, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [e]
    exact hint1.const_mul _
  have hXint : Integrable (fun x => conj (xOp f x) * g x) := by
    have e : (fun x => conj (xOp f x) * g x) = fun x => conj (f x) * ((x : ℂ) * g x) := by
      funext x
      simp only [xOp, map_mul, Complex.conj_ofReal]
      ring
    rw [e]
    exact hX
  have hPg : Integrable (fun x => conj (f x) * pOp ħ g x) := by
    have e : (fun x => conj (f x) * pOp ħ g x) = fun x => (-I * (ħ : ℂ)) * (conj (f x) * deriv g x) := by
      funext x
      simp only [pOp]
      ring
    rw [e]
    exact hint2.const_mul _
  have hXg : Integrable (fun x => conj (f x) * xOp g x) := by
    have e : (fun x => conj (f x) * xOp g x) = fun x => conj (f x) * ((x : ℂ) * g x) := by
      funext x
      simp only [xOp]
    rw [e]
    exact hX
  have hxf : l2inner f (xOp g) = l2inner (xOp f) g := problem3_4d_position f g
  have eA : aPlus ħ m ω g = fun x => (c * (-I)) * pOp ħ g x + (c * ((m * ω : ℝ) : ℂ)) * xOp g x := by
    funext x
    simp only [aPlus, hc_def]
    ring
  have eB : aMinus ħ m ω f = fun x => (c * I) * pOp ħ f x + (c * ((m * ω : ℝ) : ℂ)) * xOp f x := by
    funext x
    simp only [aMinus, hc_def]
    ring
  rw [eA, eB, l2inner_right_lin f _ _ _ _ hPg hXg, l2inner_left_lin _ _ g _ _ hpint1 hXint, hxf, hp]
  simp only [map_mul, hcconj, Complex.conj_I, Complex.conj_ofReal]

/-! ## Example 3.1 — the operator `i d/dφ` on `2π`-periodic functions -/

/-- Eigenfunctions `A e^{−iqφ}` of `i d/dφ` with eigenvalue `q` (Griffiths Eq. 3.28). -/
theorem example3_1_eigen (q A : ℂ) (φ : ℝ) :
    I * deriv (fun y : ℝ => A * exp (-I * q * (y : ℂ))) φ
      = q * (A * exp (-I * q * (φ : ℂ))) := by
  have hl : HasDerivAt (fun y : ℝ => -I * q * (y : ℂ)) (-I * q) φ := by
    simpa using ((hasDerivAt_id φ).ofReal_comp).const_mul (-I * q)
  have h : HasDerivAt (fun y : ℝ => A * exp (-I * q * (y : ℂ)))
      (A * (exp (-I * q * (φ : ℂ)) * (-I * q))) φ := (hl.cexp).const_mul A
  rw [h.deriv]
  linear_combination (-(A * exp (-I * q * (φ : ℂ)) * q)) * I_sq

/-- Griffiths Eq. (3.27)–(3.28): every solution of `i f' = q f` is `f(φ) = f(0) e^{−iqφ}`. -/
theorem example3_1_form {f : ℝ → ℂ} {q : ℂ} (hf : Differentiable ℝ f)
    (heig : ∀ φ, I * deriv f φ = q * f φ) (φ : ℝ) :
    f φ = f 0 * exp (-I * q * (φ : ℂ)) := by
  have hd : ∀ y, deriv f y = -I * q * f y := fun y => by
    linear_combination (-I) * heig y + deriv f y * I_sq
  have hF : ∀ t : ℝ, HasDerivAt (fun y => f y * exp (I * q * (y : ℂ))) 0 t := by
    intro t
    have hl : HasDerivAt (fun y : ℝ => I * q * (y : ℂ)) (I * q) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (I * q)
    have h := (((hf t).hasDerivAt).mul hl.cexp)
    convert h using 1
    rw [hd t]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
    (fun t => (hF t).deriv) φ 0
  have hprod : exp (I * q * (φ : ℂ)) * exp (-I * q * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  simp only [Complex.ofReal_zero, mul_zero, exp_zero, mul_one] at hconst
  linear_combination (exp (-I * q * (φ : ℂ))) * hconst - f φ * hprod

/-- Griffiths §3.2 Example 3.1 (degeneracy, book p. 97): all eigenfunctions of `i d/dφ` with a
given eigenvalue are proportional, so the spectrum is nondegenerate. Periodicity is not used:
the proof holds for all differentiable solutions on `ℝ`. -/
theorem example3_1_nondegenerate {f₁ f₂ : ℝ → ℂ} {q : ℂ} (h₁ : Differentiable ℝ f₁)
    (h₂ : Differentiable ℝ f₂) (e₁ : ∀ φ, I * deriv f₁ φ = q * f₁ φ)
    (e₂ : ∀ φ, I * deriv f₂ φ = q * f₂ φ) (hne : f₂ ≠ 0) :
    ∃ c : ℂ, ∀ φ, f₁ φ = c * f₂ φ := by
  have h0 : f₂ 0 ≠ 0 := by
    intro h
    apply hne
    funext φ
    rw [example3_1_form h₂ e₂ φ, h, zero_mul]
    rfl
  refine ⟨f₁ 0 / f₂ 0, fun φ => ?_⟩
  rw [example3_1_form h₁ e₁ φ, example3_1_form h₂ e₂ φ]
  field_simp

/-- Griffiths Example 3.1 (hermiticity): `i d/dφ` is hermitian on `2π`-periodic functions
(Eq. 3.26): `∫₀^{2π} f* (i g') dφ = ∫₀^{2π} (i f')* g dφ`. -/
theorem example3_1_hermitian {f g : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hpf : Function.Periodic f (2 * π)) (hpg : Function.Periodic g (2 * π)) :
    ∫ φ in (0 : ℝ)..(2 * π), conj (f φ) * (I * deriv g φ)
      = ∫ φ in (0 : ℝ)..(2 * π), conj (I * deriv f φ) * g φ := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf1 : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hg1 : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hpfd : Function.Periodic (deriv f) (2 * π) := by
    intro x
    have h := deriv_comp_add_const f (2 * π) x
    have hfun : (fun y => f (y + 2 * π)) = f := funext hpf
    rw [hfun] at h
    exact h.symm
  have hpgd : Function.Periodic (deriv g) (2 * π) := by
    intro x
    have h := deriv_comp_add_const g (2 * π) x
    have hfun : (fun y => g (y + 2 * π)) = g := funext hpg
    rw [hfun] at h
    exact h.symm
  have hu : ∀ φ, HasDerivAt (fun y => conj (f y) * g y)
      (conj (deriv f φ) * g φ + conj (f φ) * deriv g φ) φ := by
    intro φ
    have h1 : HasDerivAt (fun y => conj (f y)) (conj (deriv f φ)) φ := by
      simpa only [Complex.star_def] using (hfd φ).hasDerivAt.star
    exact h1.mul (hgd φ).hasDerivAt
  have c1 : Continuous (fun φ => conj (deriv f φ)) := Complex.continuous_conj.comp hf1
  have c2 : Continuous (fun φ => conj (f φ)) := Complex.continuous_conj.comp hfd.continuous
  have ia : IntervalIntegrable (fun φ => conj (deriv f φ) * g φ) volume 0 (2 * π) :=
    ((c1.mul hgd.continuous)).intervalIntegrable _ _
  have ib : IntervalIntegrable (fun φ => conj (f φ) * deriv g φ) volume 0 (2 * π) :=
    ((c2.mul hg1)).intervalIntegrable _ _
  have hFTC : ∫ φ in (0 : ℝ)..(2 * π), (conj (deriv f φ) * g φ + conj (f φ) * deriv g φ)
      = conj (f (2 * π)) * g (2 * π) - conj (f 0) * g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hu φ) (ia.add ib)
  have hper : conj (f (2 * π)) * g (2 * π) - conj (f 0) * g 0 = 0 := by
    have h1 : f (2 * π) = f 0 := by simpa using hpf 0
    have h2 : g (2 * π) = g 0 := by simpa using hpg 0
    rw [h1, h2, sub_self]
  rw [hper, intervalIntegral.integral_add ia ib] at hFTC
  have eL : (fun φ => conj (f φ) * (I * deriv g φ)) = fun φ => I * (conj (f φ) * deriv g φ) := by
    funext φ; ring
  have eR : (fun φ => conj (I * deriv f φ) * g φ)
      = fun φ => I * (-(conj (deriv f φ) * g φ)) := by
    funext φ
    simp only [map_mul, Complex.conj_I]
    ring
  rw [eL, eR, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_neg]
  linear_combination I * hFTC

/-- Griffiths Example 3.1 (spectrum): the eigenvalues of `i d/dφ` on `2π`-periodic functions
are exactly the integers `q = 0, ±1, ±2, …` (Eq. 3.29). -/
theorem example3_1_spectrum :
    {q : ℂ | ∃ f : ℝ → ℂ, ContDiff ℝ 1 f ∧ Function.Periodic f (2 * π) ∧ f ≠ 0 ∧
        ∀ φ, I * deriv f φ = q * f φ} = Set.range (fun n : ℤ => (n : ℂ)) := by
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨f, hf, hper, hne, heig⟩
    have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hper2 : f (2 * π) = f 0 := by simpa using hper 0
    have hf0 : f 0 ≠ 0 := by
      intro h
      apply hne
      funext φ
      rw [example3_1_form hfd heig φ, h, zero_mul]
      rfl
    have hexp : exp (-I * q * ((2 * π : ℝ) : ℂ)) = 1 := by
      have h := example3_1_form hfd heig (2 * π)
      rw [hper2] at h
      have h' : f 0 * exp (-I * q * ((2 * π : ℝ) : ℂ)) = f 0 * 1 := by
        rw [mul_one]; exact h.symm
      exact mul_left_cancel₀ hf0 h'
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
    refine ⟨-n, ?_⟩
    have h2 : (2 * π * I : ℂ) * (q + n) = 0 := by
      push_cast at hn
      linear_combination -hn
    have h3 : (2 * π * I : ℂ) ≠ 0 := by
      have : (2 * π : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      exact mul_ne_zero this I_ne_zero
    have h4 := (mul_eq_zero.mp h2).resolve_left h3
    push_cast
    linear_combination -h4
  · rintro ⟨n, rfl⟩
    refine ⟨fun φ => (1 : ℂ) * exp (-I * (n : ℂ) * (φ : ℂ)), ?_, ?_, ?_, ?_⟩
    · have hl : ContDiff ℝ 1 (fun φ : ℝ => (φ : ℂ)) := Complex.ofRealCLM.contDiff
      exact contDiff_const.mul ((contDiff_const.mul hl).cexp)
    · intro x
      have e : -I * (n : ℂ) * ((x + 2 * π : ℝ) : ℂ)
          = -I * (n : ℂ) * (x : ℂ) + ((-n : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; ring
      have h1 : exp (((-n : ℤ) : ℂ) * (2 * π * I)) = 1 :=
        Complex.exp_eq_one_iff.mpr ⟨-n, by push_cast; ring⟩
      simp only [one_mul]
      rw [e, Complex.exp_add, h1, mul_one]
    · intro h
      have := congrFun h 0
      simp at this
    · intro φ
      exact example3_1_eigen (n : ℂ) 1 φ

/-! ## Problem 3.6 — `d²/dφ²` on `2π`-periodic functions -/

/-- Derivatives of a `2π`-periodic function are `2π`-periodic. -/
theorem periodic_deriv_of_periodic {f : ℝ → ℂ} {T : ℝ} (hp : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  have h := deriv_comp_add_const f T x
  have hfun : (fun y => f (y + T)) = f := funext hp
  rw [hfun] at h
  exact h.symm

/-- Solutions of `w' = c w` on `ℝ`: `w(y) = w(0) e^{cy}`. -/
theorem linear_ode_solution {w : ℝ → ℂ} {c : ℂ} (hw : ∀ y, HasDerivAt w (c * w y) y)
    (y : ℝ) : w y = w 0 * exp (c * (y : ℂ)) := by
  have hF : ∀ t : ℝ, HasDerivAt (fun s => w s * exp (-c * (s : ℂ))) 0 t := by
    intro t
    have hl : HasDerivAt (fun s : ℝ => -c * (s : ℂ)) (-c) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-c)
    have h := (hw t).mul hl.cexp
    convert h using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
    (fun t => (hF t).deriv) y 0
  simp only [Complex.ofReal_zero, mul_zero, exp_zero, mul_one] at hconst
  have hprod : exp (-c * (y : ℂ)) * exp (c * (y : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (exp (c * (y : ℂ))) * hconst - w y * hprod

/-- **Problem 3.6** (hermiticity): `d²/dφ²` is hermitian on `2π`-periodic `C²` functions,
`∫₀^{2π} f* g'' dφ = ∫₀^{2π} (f'')* g dφ`. -/
theorem problem3_6_hermitian {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hpf : Function.Periodic f (2 * π)) (hpg : Function.Periodic g (2 * π)) :
    ∫ φ in (0 : ℝ)..(2 * π), conj (f φ) * deriv (deriv g) φ
      = ∫ φ in (0 : ℝ)..(2 * π), conj (deriv (deriv f) φ) * g φ := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf1 : Differentiable ℝ (deriv f) := (hf.deriv' : ContDiff ℝ 1 (deriv f)).differentiable (by norm_num)
  have hg1 : Differentiable ℝ (deriv g) := (hg.deriv' : ContDiff ℝ 1 (deriv g)).differentiable (by norm_num)
  have hf2 : Continuous (deriv (deriv f)) := (hf.deriv' : ContDiff ℝ 1 (deriv f)).continuous_deriv (by norm_num)
  have hg2 : Continuous (deriv (deriv g)) := (hg.deriv' : ContDiff ℝ 1 (deriv g)).continuous_deriv (by norm_num)
  have hpfd := periodic_deriv_of_periodic hpf
  have hpgd := periodic_deriv_of_periodic hpg
  have hu : ∀ φ, HasDerivAt (fun y => conj (f y) * deriv g y - conj (deriv f y) * g y)
      (conj (f φ) * deriv (deriv g) φ - conj (deriv (deriv f) φ) * g φ) φ := by
    intro φ
    have hfc : HasDerivAt (fun y => conj (f y)) (conj (deriv f φ)) φ := by
      simpa only [Complex.star_def] using (hfd φ).hasDerivAt.star
    have hfc' : HasDerivAt (fun y => conj (deriv f y)) (conj (deriv (deriv f) φ)) φ := by
      simpa only [Complex.star_def] using (hf1 φ).hasDerivAt.star
    have A := hfc.mul (hg1 φ).hasDerivAt
    have B := hfc'.mul (hgd φ).hasDerivAt
    convert A.sub B using 1
    ring
  have c1 : Continuous (fun φ => conj (f φ)) := Complex.continuous_conj.comp hfd.continuous
  have c2 : Continuous (fun φ => conj (deriv (deriv f) φ)) := Complex.continuous_conj.comp hf2
  have c3 : Continuous (fun φ => conj (deriv f φ)) :=
    Complex.continuous_conj.comp (hf1.continuous)
  have ia : IntervalIntegrable (fun φ => conj (f φ) * deriv (deriv g) φ - conj (deriv (deriv f) φ) * g φ) volume 0 (2 * π) :=
    ((c1.mul hg2).sub (c2.mul hgd.continuous)).intervalIntegrable _ _
  have hFTC : ∫ φ in (0 : ℝ)..(2 * π),
      (conj (f φ) * deriv (deriv g) φ - conj (deriv (deriv f) φ) * g φ)
      = (conj (f (2 * π)) * deriv g (2 * π) - conj (deriv f (2 * π)) * g (2 * π))
        - (conj (f 0) * deriv g 0 - conj (deriv f 0) * g 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hu φ) ia
  have hper : (conj (f (2 * π)) * deriv g (2 * π) - conj (deriv f (2 * π)) * g (2 * π))
        - (conj (f 0) * deriv g 0 - conj (deriv f 0) * g 0) = 0 := by
    have h1 : f (2 * π) = f 0 := by simpa using hpf 0
    have h2 : g (2 * π) = g 0 := by simpa using hpg 0
    have h3 : deriv f (2 * π) = deriv f 0 := by simpa using hpfd 0
    have h4 : deriv g (2 * π) = deriv g 0 := by simpa using hpgd 0
    rw [h1, h2, h3, h4, sub_self]
  rw [hper] at hFTC
  have ib : IntervalIntegrable (fun φ => conj (f φ) * deriv (deriv g) φ) volume 0 (2 * π) :=
    (c1.mul hg2).intervalIntegrable _ _
  have ic : IntervalIntegrable (fun φ => conj (deriv (deriv f) φ) * g φ) volume 0 (2 * π) :=
    (c2.mul hgd.continuous).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ib ic] at hFTC
  linear_combination hFTC

/-- If `a e^{ry} + b e^{−ry} = 0` for all real `y` and `r ≠ 0`, then `a = b = 0`. -/
theorem two_exp_zero {a b r : ℂ} (hr : r ≠ 0)
    (hk : ∀ y : ℝ, a * exp (r * (y : ℂ)) + b * exp (-r * (y : ℂ)) = 0) : a = 0 ∧ b = 0 := by
  have hlin : ∀ s : ℂ, ∀ t : ℝ, HasDerivAt (fun y : ℝ => exp (s * (y : ℂ))) (exp (s * (t : ℂ)) * s) t := by
    intro s t
    have hl : HasDerivAt (fun y : ℝ => s * (y : ℂ)) s t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul s
    exact hl.cexp
  have hfun : (fun y : ℝ => a * exp (r * (y : ℂ)) + b * exp (-r * (y : ℂ))) = fun _ => 0 :=
    funext hk
  have hkd : HasDerivAt (fun y : ℝ => a * exp (r * (y : ℂ)) + b * exp (-r * (y : ℂ)))
      (a * (exp (r * ((0 : ℝ) : ℂ)) * r) + b * (exp (-r * ((0 : ℝ) : ℂ)) * (-r))) 0 :=
    ((hlin r 0).const_mul a).add ((hlin (-r) 0).const_mul b)
  rw [hfun] at hkd
  have hz := (hasDerivAt_const (0 : ℝ) (0 : ℂ)).unique hkd
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hz
  have hd : r * (a - b) = 0 := by linear_combination -hz
  have hd' : a - b = 0 := (mul_eq_zero.mp hd).resolve_left hr
  have hs : a + b = 0 := by
    have := hk 0
    simpa using this
  constructor
  · linear_combination (hd' + hs) / 2
  · linear_combination (hs - hd') / 2

/-- Problem 3.6, the eigenvalue equation: a nonzero `2π`-periodic `C²` solution of
`f'' = q f` forces `q = −n²` for some integer `n` (`q` may a priori be complex). -/
theorem problem3_6_eigenvalue {f : ℝ → ℂ} {q : ℂ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * π)) (heig : ∀ φ, deriv (deriv f) φ = q * f φ)
    (hne : f ≠ 0) : ∃ n : ℤ, q = -(n : ℂ) ^ 2 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.isSquare q
  by_cases h0 : r = 0
  · exact ⟨0, by simp [hr, h0]⟩
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : Differentiable ℝ (deriv f) := (hf.deriv' : ContDiff ℝ 1 (deriv f)).differentiable (by norm_num)
  -- u = f' − r f and v = f' + r f solve first-order equations
  have hu : ∀ y, HasDerivAt (fun s => deriv f s - r * f s) (-r * (deriv f y - r * f y)) y := by
    intro y
    have h := (hf1 y).hasDerivAt.sub ((hfd y).hasDerivAt.const_mul r)
    have e : -r * (deriv f y - r * f y) = deriv (deriv f) y - r * deriv f y := by
      rw [heig y, hr]; ring
    rw [e]; exact h
  have hv : ∀ y, HasDerivAt (fun s => deriv f s + r * f s) (r * (deriv f y + r * f y)) y := by
    intro y
    have h := (hf1 y).hasDerivAt.add ((hfd y).hasDerivAt.const_mul r)
    have e : r * (deriv f y + r * f y) = deriv (deriv f) y + r * deriv f y := by
      rw [heig y, hr]; ring
    rw [e]; exact h
  have hU := linear_ode_solution (w := fun s => deriv f s - r * f s) (c := -r) hu
  have hV := linear_ode_solution (w := fun s => deriv f s + r * f s) (c := r) hv
  -- f(y) = A e^{ry} + B e^{−ry} with A = v₀/(2r), B = −u₀/(2r)
  set u0 : ℂ := deriv f 0 - r * f 0 with hu0
  set v0 : ℂ := deriv f 0 + r * f 0 with hv0
  have hform : ∀ y : ℝ, f y = v0 / (2 * r) * exp (r * (y : ℂ))
      + (-u0) / (2 * r) * exp (-r * (y : ℂ)) := by
    intro y
    have h1 : 2 * r * f y = (deriv f y + r * f y) - (deriv f y - r * f y) := by ring
    have hUy : deriv f y - r * f y = u0 * exp (-r * (y : ℂ)) := hU y
    have hVy : deriv f y + r * f y = v0 * exp (r * (y : ℂ)) := hV y
    have key : f y = (v0 * exp (r * (y : ℂ)) + (-u0) * exp (-r * (y : ℂ))) / (2 * r) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero h0)]
      linear_combination h1 + hVy - hUy
    rw [key]
    ring
  -- periodicity forces the coefficients to vanish unless e^{2πr} = 1
  set A : ℂ := v0 / (2 * r) with hA
  set B : ℂ := (-u0) / (2 * r) with hB
  have hk : ∀ y : ℝ, (A * (exp (r * ((2 * π : ℝ) : ℂ)) - 1)) * exp (r * (y : ℂ))
      + (B * (exp (-r * ((2 * π : ℝ) : ℂ)) - 1)) * exp (-r * (y : ℂ)) = 0 := by
    intro y
    have h := hper y
    rw [hform (y + 2 * π), hform y] at h
    have e1 : exp (r * (((y + 2 * π : ℝ)) : ℂ)) = exp (r * (y : ℂ)) * exp (r * ((2 * π : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : exp (-r * (((y + 2 * π : ℝ)) : ℂ)) = exp (-r * (y : ℂ)) * exp (-r * ((2 * π : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, e2] at h
    linear_combination h
  have hab := two_exp_zero h0 hk
  obtain ⟨ha, hb⟩ := hab
  have hE : exp (r * ((2 * π : ℝ) : ℂ)) = 1 := by
    by_contra hE1
    have hA0 : A = 0 := (mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr hE1)
    have hE' : exp (-r * ((2 * π : ℝ) : ℂ)) ≠ 1 := by
      intro h1
      apply hE1
      have hprod : exp (r * ((2 * π : ℝ) : ℂ)) * exp (-r * ((2 * π : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      rw [h1, mul_one] at hprod
      exact hprod
    have hB0 : B = 0 := (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr hE')
    apply hne
    funext y
    rw [hform y, hA0, hB0]
    simp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hE
  have h2 : (2 * π : ℂ) * (r - n * I) = 0 := by
    push_cast at hn
    linear_combination hn
  have h3 : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hrn : r = n * I := by
    have := (mul_eq_zero.mp h2).resolve_left h3
    linear_combination this
  refine ⟨n, ?_⟩
  rw [hr, hrn]
  linear_combination (n : ℂ) ^ 2 * I_sq


/-- The functions `e_n(φ) = e^{inφ}` are `2π`-periodic for integer `n`. -/
theorem periodic_exp_int (n : ℤ) :
    Function.Periodic (fun y : ℝ => exp (I * (n : ℂ) * (y : ℂ))) (2 * π) := by
  intro x
  have e : I * (n : ℂ) * ((x + 2 * π : ℝ) : ℂ) = I * (n : ℂ) * (x : ℂ) + (n : ℂ) * (2 * π * I) := by
    push_cast; ring
  simp only
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `e_n(φ) = e^{inφ}` is `C^∞` (in particular `C²`). -/
theorem contDiff_exp_int (n : ℤ) :
    ContDiff ℝ 2 (fun y : ℝ => exp (I * (n : ℂ) * (y : ℂ))) := by
  have hl : ContDiff ℝ 2 (fun φ : ℝ => (φ : ℂ)) := Complex.ofRealCLM.contDiff
  exact (contDiff_const.mul hl).cexp

/-- **Problem 3.6** (eigenfunctions): `e_n(φ) = e^{inφ}` satisfies
`d²e_n/dφ² = −n² e_n`, so `e_n` is an eigenfunction with eigenvalue `−n²`. -/
theorem problem3_6_eigenfunction (n : ℤ) (φ : ℝ) :
    deriv (deriv (fun y : ℝ => exp (I * (n : ℂ) * (y : ℂ)))) φ
      = -(n : ℂ) ^ 2 * exp (I * (n : ℂ) * (φ : ℂ)) := by
  have hl : ∀ t : ℝ, HasDerivAt (fun y : ℝ => exp (I * (n : ℂ) * (y : ℂ)))
      (exp (I * (n : ℂ) * (t : ℂ)) * (I * (n : ℂ))) t := by
    intro t
    have hl' : HasDerivAt (fun y : ℝ => I * (n : ℂ) * (y : ℂ)) (I * (n : ℂ)) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (I * (n : ℂ))
    exact hl'.cexp
  have hd : deriv (fun y : ℝ => exp (I * (n : ℂ) * (y : ℂ)))
      = fun t : ℝ => exp (I * (n : ℂ) * (t : ℂ)) * (I * (n : ℂ)) :=
    funext fun t => (hl t).deriv
  rw [hd, ((hl φ).mul_const (I * (n : ℂ))).deriv]
  linear_combination (exp (I * (n : ℂ) * (φ : ℂ)) * (n : ℂ) ^ 2) * I_sq

/-- **Problem 3.6** (degeneracy): for `n ≠ 0` the eigenfunctions `e^{inφ}` and `e^{−inφ}`
share the eigenvalue `−n²` but are not proportional, so that eigenvalue is doubly
degenerate. -/
theorem problem3_6_degenerate (n : ℤ) (hn : n ≠ 0) :
    ¬ ∃ c : ℂ, ∀ φ : ℝ,
      exp (I * (n : ℂ) * (φ : ℂ)) = c * exp (I * ((-n : ℤ) : ℂ) * (φ : ℂ)) := by
  rintro ⟨c, hc⟩
  have hc1 : c = 1 := by
    have h0 := hc 0
    simpa using h0.symm
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have key : (n : ℝ) * (π / (2 * n)) = π / 2 := by
    field_simp
  have key' : (n : ℂ) * ((π / (2 * n) : ℝ) : ℂ) = ((π / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, key]
  have hE1 : exp (I * ((π / 2 : ℝ) : ℂ)) = I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hz := hc ((π / (2 * n) : ℝ))
  have lhs : exp (I * (n : ℂ) * (((π / (2 * n) : ℝ)) : ℂ)) = I := by
    rw [mul_assoc, key', hE1]
  have rhs : exp (I * ((-n : ℤ) : ℂ) * (((π / (2 * n) : ℝ)) : ℂ)) = -I := by
    have : I * ((-n : ℤ) : ℂ) * (((π / (2 * n) : ℝ)) : ℂ)
        = -(I * ((n : ℂ) * ((π / (2 * n) : ℝ) : ℂ))) := by
      push_cast; ring
    rw [this, Complex.exp_neg, key', hE1, Complex.inv_I]
  rw [lhs, rhs, hc1, one_mul] at hz
  have h2 : (2 : ℂ) * I = 0 := by linear_combination hz
  exact (mul_ne_zero two_ne_zero I_ne_zero) h2

/-- **Problem 3.6** (`n = 0`): the only `2π`-periodic `C²` solutions of `f'' = 0` are
constants, so the eigenvalue `0` is nondegenerate. -/
theorem problem3_6_zero_eigen {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * π)) (heig : ∀ φ, deriv (deriv f) φ = 0) :
    ∀ φ, f φ = f 0 := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : Differentiable ℝ (deriv f) :=
    (hf.deriv' : ContDiff ℝ 1 (deriv f)).differentiable (by norm_num)
  have hc : ∀ φ, deriv f φ = deriv f 0 :=
    fun φ => is_const_of_deriv_eq_zero hf1 (fun x => heig x) φ 0
  set c : ℂ := deriv f 0 with hc_def
  have hl : ∀ x : ℝ, HasDerivAt (fun y : ℝ => c * (y : ℂ)) c x := fun x => by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul c
  have hconst := is_const_of_deriv_eq_zero
    (fun x => ((hfd x).hasDerivAt.sub (hl x)).differentiableAt)
    (fun x => by
      rw [((hfd x).hasDerivAt.sub (hl x)).deriv, hc x, sub_self])
  have hlin : ∀ φ : ℝ, f φ = f 0 + c * (φ : ℂ) := by
    intro φ
    have := hconst φ 0
    simp only [Pi.sub_apply, Complex.ofReal_zero, mul_zero, sub_zero] at this
    linear_combination this
  have hper2 : f (2 * π) = f 0 := by simpa using hper 0
  have hc0 : c = 0 := by
    have h1 := hlin (2 * π)
    rw [hper2] at h1
    have h2 : c * ((2 * π : ℝ) : ℂ) = 0 := by linear_combination -h1
    have h3 : ((2 * π : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    exact (mul_eq_zero.mp h2).resolve_right h3
  intro φ
  rw [hlin φ, hc0, zero_mul, add_zero]

/-- **Problem 3.6** (spectrum): the eigenvalues of `d²/dφ²` on `2π`-periodic `C²`
functions are exactly `{−n² : n ∈ ℤ} = {0, −1, −4, −9, …}`. -/
theorem problem3_6_spectrum :
    {q : ℂ | ∃ f : ℝ → ℂ, ContDiff ℝ 2 f ∧ Function.Periodic f (2 * π) ∧ f ≠ 0 ∧
        ∀ φ, deriv (deriv f) φ = q * f φ} = Set.range (fun n : ℤ => -(n : ℂ) ^ 2) := by
  ext q
  constructor
  · rintro ⟨f, hf, hper, hne, heig⟩
    obtain ⟨n, hn⟩ := problem3_6_eigenvalue hf hper heig hne
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, rfl⟩
    refine ⟨fun y : ℝ => exp (I * (n : ℂ) * (y : ℂ)), contDiff_exp_int n, periodic_exp_int n, ?_,
      fun φ => problem3_6_eigenfunction n φ⟩
    intro h
    have := congrFun h 0
    simp at this

/-- Solutions of `f'' = r² f` with `r ≠ 0` (no periodicity assumed) are
`f(y) = A e^{ry} + B e^{−ry}` for constants `A, B`. -/
theorem second_order_solution {f : ℝ → ℂ} {r : ℂ} (hr0 : r ≠ 0) (hf : ContDiff ℝ 2 f)
    (heig : ∀ y, deriv (deriv f) y = r * r * f y) :
    ∃ A B : ℂ, ∀ y : ℝ, f y = A * exp (r * (y : ℂ)) + B * exp (-r * (y : ℂ)) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : Differentiable ℝ (deriv f) :=
    (hf.deriv' : ContDiff ℝ 1 (deriv f)).differentiable (by norm_num)
  have hu : ∀ y, HasDerivAt (fun s => deriv f s - r * f s) (-r * (deriv f y - r * f y)) y := by
    intro y
    have h := (hf1 y).hasDerivAt.sub ((hfd y).hasDerivAt.const_mul r)
    have e : -r * (deriv f y - r * f y) = deriv (deriv f) y - r * deriv f y := by
      rw [heig y]; ring
    rw [e]; exact h
  have hv : ∀ y, HasDerivAt (fun s => deriv f s + r * f s) (r * (deriv f y + r * f y)) y := by
    intro y
    have h := (hf1 y).hasDerivAt.add ((hfd y).hasDerivAt.const_mul r)
    have e : r * (deriv f y + r * f y) = deriv (deriv f) y + r * deriv f y := by
      rw [heig y]; ring
    rw [e]; exact h
  have hU := linear_ode_solution (w := fun s => deriv f s - r * f s) (c := -r) hu
  have hV := linear_ode_solution (w := fun s => deriv f s + r * f s) (c := r) hv
  set u0 : ℂ := deriv f 0 - r * f 0 with hu0
  set v0 : ℂ := deriv f 0 + r * f 0 with hv0
  refine ⟨v0 / (2 * r), (-u0) / (2 * r), fun y => ?_⟩
  have h1 : 2 * r * f y = (deriv f y + r * f y) - (deriv f y - r * f y) := by ring
  have hUy : deriv f y - r * f y = u0 * exp (-r * (y : ℂ)) := hU y
  have hVy : deriv f y + r * f y = v0 * exp (r * (y : ℂ)) := hV y
  have key : f y = (v0 * exp (r * (y : ℂ)) + (-u0) * exp (-r * (y : ℂ))) / (2 * r) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hr0)]
    linear_combination h1 + hVy - hUy
  rw [key]
  ring

/-- **Problem 3.6** (complete eigenspace): for `n ∈ ℤ`, a function `f` is a `2π`-periodic `C²`
eigenfunction of `d²/dφ²` with eigenvalue `−n²` iff `f = A e^{inφ} + B e^{−inφ}` for constants
`A, B`. For `n ≠ 0` the eigenspace is therefore spanned by the two non-proportional functions
`e^{±inφ}` (`problem3_6_degenerate`), so the eigenvalue `−n²` is doubly degenerate; for `n = 0`
the eigenspace consists of the constants (`problem3_6_zero_eigen`). -/
theorem problem3_6_eigenspace (n : ℤ) (f : ℝ → ℂ) :
    (ContDiff ℝ 2 f ∧ Function.Periodic f (2 * π) ∧
        ∀ φ, deriv (deriv f) φ = -(n : ℂ) ^ 2 * f φ)
      ↔ ∃ A B : ℂ, ∀ φ : ℝ,
          f φ = A * exp (I * (n : ℂ) * (φ : ℂ)) + B * exp (-I * (n : ℂ) * (φ : ℂ)) := by
  constructor
  · rintro ⟨hf, _hper, heig⟩
    by_cases hn : n = 0
    · subst hn
      have hc := problem3_6_zero_eigen hf _hper (fun φ => by simpa using heig φ)
      exact ⟨f 0, 0, fun φ => by simp [hc φ]⟩
    · have hr0 : I * (n : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hn)
      obtain ⟨A, B, h⟩ := second_order_solution hr0 hf
        (fun y => by linear_combination heig y + (-(n : ℂ) ^ 2 * f y) * I_sq)
      refine ⟨A, B, fun φ => ?_⟩
      rw [h φ, show -(I * (n : ℂ)) * (φ : ℂ) = -I * (n : ℂ) * (φ : ℂ) by ring]
  · rintro ⟨A, B, h⟩
    have hfun : f = fun φ : ℝ =>
        A * exp (I * (n : ℂ) * (φ : ℂ)) + B * exp (-I * (n : ℂ) * (φ : ℂ)) := funext h
    subst hfun
    have hC : ∀ c : ℂ, ContDiff ℝ 2 (fun y : ℝ => exp (c * (y : ℂ))) := fun c => by
      have hl : ContDiff ℝ 2 (fun φ : ℝ => (φ : ℂ)) := Complex.ofRealCLM.contDiff
      exact (contDiff_const.mul hl).cexp
    have hD : ∀ (c : ℂ) (t : ℝ),
        HasDerivAt (fun y : ℝ => exp (c * (y : ℂ))) (c * exp (c * (t : ℂ))) t := by
      intro c t
      have hl : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).const_mul c
      convert hl.cexp using 1
      ring
    refine ⟨?_, ?_, ?_⟩
    · exact ((contDiff_const (c := A)).mul (hC (I * (n : ℂ)))).add
        ((contDiff_const (c := B)).mul (hC (-I * (n : ℂ))))
    · intro x
      have e1 : exp (I * (n : ℂ) * ((x + 2 * π : ℝ) : ℂ)) = exp (I * (n : ℂ) * (x : ℂ)) := by
        rw [show I * (n : ℂ) * ((x + 2 * π : ℝ) : ℂ)
            = I * (n : ℂ) * (x : ℂ) + (n : ℂ) * (2 * π * I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have e2 : exp (-I * (n : ℂ) * ((x + 2 * π : ℝ) : ℂ)) = exp (-I * (n : ℂ) * (x : ℂ)) := by
        rw [show -I * (n : ℂ) * ((x + 2 * π : ℝ) : ℂ)
            = -I * (n : ℂ) * (x : ℂ) + ((-n : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp only
      rw [e1, e2]
    · intro φ
      have hd1 : deriv (fun y : ℝ => A * exp (I * (n : ℂ) * (y : ℂ))
            + B * exp (-I * (n : ℂ) * (y : ℂ)))
          = fun t : ℝ => A * (I * (n : ℂ) * exp (I * (n : ℂ) * (t : ℂ)))
            + B * (-I * (n : ℂ) * exp (-I * (n : ℂ) * (t : ℂ))) := by
        funext t
        exact (((hD (I * (n : ℂ)) t).const_mul A).add ((hD (-I * (n : ℂ)) t).const_mul B)).deriv
      have hdd : deriv (deriv (fun y : ℝ => A * exp (I * (n : ℂ) * (y : ℂ))
            + B * exp (-I * (n : ℂ) * (y : ℂ)))) φ
          = A * (I * (n : ℂ) * (I * (n : ℂ) * exp (I * (n : ℂ) * (φ : ℂ))))
            + B * (-I * (n : ℂ) * (-I * (n : ℂ) * exp (-I * (n : ℂ) * (φ : ℂ)))) := by
        rw [hd1]
        exact (((((hD (I * (n : ℂ)) φ).const_mul (I * (n : ℂ))).const_mul A).add
          ((((hD (-I * (n : ℂ)) φ).const_mul (-I * (n : ℂ))).const_mul B)))).deriv
      rw [hdd]
      linear_combination (A * exp (I * (n : ℂ) * (φ : ℂ)) * (n : ℂ) ^ 2) * I_sq
        + (B * exp (-I * (n : ℂ) * (φ : ℂ)) * (n : ℂ) ^ 2) * I_sq

/-! ## Eq. (3.24): the time-independent Schrödinger equation as an eigenvalue equation -/

/-- Griffiths Eq. (3.24) (definitional unfolding of `TISE`): `Ĥψ = Eψ` (as functions) is the
time-independent Schrödinger equation. -/
theorem eq3_24_iff (ħ m : ℝ) (V : ℝ → ℝ) (ψ : ℝ → ℂ) (E : ℝ) :
    TISE ħ m V ψ E ↔ hamiltonian ħ m V ψ = fun x => (E : ℂ) * ψ x :=
  ⟨fun h => funext h, fun h x => congrFun h x⟩

/-- Griffiths §3.2.2 remark after Eq. (3.24): the stationary state `ψ(x) e^{−iEt/ħ}` is still
an eigenfunction of `Ĥ` with eigenvalue `E` at every fixed time `t`. -/
theorem eq3_24_stationary (ħ m E : ℝ) (V : ℝ → ℝ) {ψ : ℝ → ℂ} (h : TISE ħ m V ψ E) (t : ℝ) :
    hamiltonian ħ m V (fun x => stationaryState ħ E ψ x t)
      = fun x => (E : ℂ) * stationaryState ħ E ψ x t := by
  funext x
  have hx := h x
  unfold hamiltonian at hx ⊢
  have hD : deriv (fun y => ψ y * exp (-I * (E : ℂ) * (t : ℂ) / (ħ : ℂ)))
      = fun y => deriv ψ y * exp (-I * (E : ℂ) * (t : ℂ) / (ħ : ℂ)) :=
    funext fun y => deriv_mul_const_field _
  simp only [stationaryState, hD, deriv_mul_const_field]
  linear_combination (exp (-I * (E : ℂ) * (t : ℂ) / (ħ : ℂ))) * hx

end Griffiths.Ch3
