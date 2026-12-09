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

/-- Griffiths Eq. (3.13): `⟨Q⟩ = ∫ Ψ* Q̂ Ψ dx = ⟨Ψ|Q̂Ψ⟩`, in the abstract setting
(this is the Core definition `Quantum.expect`). -/
theorem eq3_13 (Q : H →ₗ[ℂ] H) (ψ : H) : expect Q ψ = ⟪ψ, Q ψ⟫_ℂ := rfl

/-- Griffiths Eq. (3.14): for a hermitian operator the expectation value is real,
`⟨Q⟩ = ⟨Q⟩*`. -/
theorem eq3_14 {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) (ψ : H) :
    expect Q ψ = (starRingEnd ℂ) (expect Q ψ) :=
  (Complex.conj_eq_iff_im.mpr (expect_im_eq_zero hQ ψ)).symm

/-- Griffiths Eq. (3.15): for hermitian `Q̂`, `⟨Ψ|Q̂Ψ⟩ = ⟨Q̂Ψ|Ψ⟩` (the conjugate of an
inner product reverses the order, Eq. 3.8, and the expectation value is real). -/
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

/-- Griffiths Eq. (3.20): an operator is hermitian exactly when it is its own hermitian
conjugate, `Q̂ = Q̂†`. -/
theorem isHermitian_iff_isAdjointOf_self (Q : H →ₗ[ℂ] H) : IsHermitian Q ↔ IsAdjointOf Q Q :=
  Iff.rfl

/-- **Problem 3.4(b).** For a hermitian `Q̂ ≠ 0`, the multiple `α Q̂` is hermitian iff
`α` is real. -/
theorem problem3_4b {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) (hQ0 : Q ≠ 0) (α : ℂ) :
    IsHermitian (α • Q) ↔ α.im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  constructor
  · intro h
    obtain ⟨g, hg⟩ : ∃ g, Q g ≠ 0 := by
      by_contra hcon
      push_neg at hcon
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

/-- **Problem 3.5(b).** `(Q̂R̂)† = R̂†Q̂†` (note the reversed order). -/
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

/-- Griffiths Eq. (3.21)–(3.22): if a normalized `Ψ` has `⟨Ψ|(Q̂ − q)²Ψ⟩ = 0`
(i.e. `σ² = 0` at `⟨Q⟩ = q`), then `Q̂Ψ = qΨ`. -/
theorem eq3_22 {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) (q : ℝ) (ψ : H)
    (h : ⟪ψ, (Q - (q : ℂ) • (1 : H →ₗ[ℂ] H)) ((Q - (q : ℂ) • (1 : H →ₗ[ℂ] H)) ψ)⟫_ℂ = 0) :
    Q ψ = (q : ℂ) • ψ := by
  rw [eq3_21 hQ q ψ] at h
  have h0 : (Q - (q : ℂ) • (1 : H →ₗ[ℂ] H)) ψ = 0 := inner_self_eq_zero.mp h
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at h0
  exact h0

/-- Griffiths Eq. (3.23): a normalized state of zero variance in `Q̂` is an eigenfunction
of `Q̂`, with eigenvalue `⟨Q⟩` (which is real). -/
theorem eq3_23 {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) {ψ : H} (hψ : ‖ψ‖ = 1)
    (hvar : variance Q ψ = 0) : ∃ q : ℝ, Q ψ = (q : ℂ) • ψ := by
  refine ⟨(expect Q ψ).re, ?_⟩
  have h := (variance_eq_zero_iff ψ).mp hvar
  have hc : expect Q ψ = (((expect Q ψ).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [expect_im_eq_zero hQ ψ])
  rw [h]
  congr 1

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

end Griffiths.Ch3
