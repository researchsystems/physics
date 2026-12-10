import Mathlib
import GriffithsQuantum.Core.Hilbert

/-!
# Griffiths & Schroeter §3.6 — Problems 3.23–3.30

Formalisation of the problems printed in §3.6 *Vectors and Operators* of *Introduction to
Quantum Mechanics* (3rd ed.) (companion to `Sec06_VectorsAndOperators.lean`, which contains the
text of the section). Each problem has its own namespace `Griffiths.Ch3.Problem3_N`.

The projector `|u⟩⟨v|`, the matrix element `⟨eₘ|Q̂|eₙ⟩` and the bra–ket product of ℂⁿ are
defined locally in each namespace, so that this file depends only on Mathlib and `Quantum.IsHermitian`.
-/

noncomputable section

open Complex
open scoped ComplexConjugate InnerProductSpace

namespace Griffiths.Ch3

/-! ### Problem 3.23 — projection operators -/

namespace Problem3_23

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator `|u⟩⟨v|`: `w ↦ ⟨v|w⟩ |u⟩`. -/
def ketBra (u v : H) : H →ₗ[ℂ] H :=
  LinearMap.smulRight (innerSL ℂ v : H →L[ℂ] ℂ).toLinearMap u

@[simp] theorem ketBra_apply (u v w : H) : ketBra u v w = ⟪v, w⟫_ℂ • u := rfl

/-- Griffiths Problem 3.23: the projection operator `P̂ = |α⟩⟨α|` (for normalised `|α⟩`) is
idempotent, `P̂² = P̂`. -/
theorem projector_idempotent {α : H} (hα : ‖α‖ = 1) :
    ketBra α α * ketBra α α = ketBra α α := by
  ext w
  simp [inner_self_eq_norm_sq_to_K, hα]

/-- Griffiths Problem 3.23: `P̂|α⟩ = |α⟩`, so `|α⟩` is an eigenvector of `P̂` with eigenvalue `1`. -/
theorem projector_apply_self {α : H} (hα : ‖α‖ = 1) : ketBra α α α = α := by
  simp [inner_self_eq_norm_sq_to_K, hα]

/-- Griffiths Problem 3.23: the only possible eigenvalues of `P̂` are `0` and `1`. -/
theorem eigenvalue_zero_or_one {α : H} (hα : ‖α‖ = 1) {v : H} {c : ℂ}
    (hv : ketBra α α v = c • v) (hv0 : v ≠ 0) : c = 0 ∨ c = 1 := by
  have h1 : ketBra α α (ketBra α α v) = ketBra α α v := by
    have := congrArg (fun f : H →ₗ[ℂ] H => f v) (projector_idempotent hα)
    simpa only [Module.End.mul_apply] using this
  rw [hv, map_smul, hv, smul_smul] at h1
  have h2 : (c * c - c) • v = 0 := by rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.mp h2 with h | h
  · have : c * (c - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by linear_combination h')
  · exact absurd h hv0

/-- Griffiths Problem 3.23: the eigenvectors of `P̂` with eigenvalue `1` are the multiples of `|α⟩`. -/
theorem eigenvector_one_iff {α : H} (hα : ‖α‖ = 1) (v : H) :
    ketBra α α v = v ↔ ∃ c : ℂ, v = c • α := by
  constructor
  · intro h
    have h' := h
    simp only [ketBra_apply] at h'
    exact ⟨⟪α, v⟫_ℂ, h'.symm⟩
  · rintro ⟨c, rfl⟩
    simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hα]

/-- Griffiths Problem 3.23: the eigenvectors of `P̂` with eigenvalue `0` are exactly the vectors
orthogonal to `|α⟩`, `⟨α|v⟩ = 0`. -/
theorem eigenvector_zero_iff {α : H} (hα : ‖α‖ = 1) (v : H) :
    ketBra α α v = 0 ↔ ⟪α, v⟫_ℂ = 0 := by
  have hα0 : α ≠ 0 := by
    intro h; rw [h, norm_zero] at hα; exact zero_ne_one hα
  simp only [ketBra_apply, smul_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hα0
  · intro h; exact Or.inl h

end Problem3_23

/-! ### Problem 3.24 — matrix elements of a hermitian operator -/

namespace Problem3_24

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Matrix elements `Qₘₙ = ⟨eₘ|Q̂|eₙ⟩` in the basis `e` (Griffiths Eq. (3.83)). -/
def matrixElem {ι : Type*} (e : ι → H) (Q : H →ₗ[ℂ] H) (m n : ι) : ℂ :=
  ⟪e m, Q (e n)⟫_ℂ

/-- Griffiths Problem 3.24: if `Q̂` is hermitian, its matrix elements in any orthonormal basis
satisfy `Qₘₙ = Qₙₘ*`. -/
theorem matrixElem_hermitian {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    {Q : H →ₗ[ℂ] H} (hQ : Quantum.IsHermitian Q) (m n : ι) :
    matrixElem (⇑b) Q m n = (starRingEnd ℂ) (matrixElem (⇑b) Q n m) := by
  unfold matrixElem
  rw [hQ, ← inner_conj_symm]

/-- Griffiths Problem 3.24, in matrix form: the matrix of a hermitian operator equals its
transposed complex conjugate, `Q = Q†`. -/
theorem matrix_eq_conjTranspose {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    {Q : H →ₗ[ℂ] H} (hQ : Quantum.IsHermitian Q) :
    Matrix.of (fun m n => matrixElem (⇑b) Q m n) =
      (Matrix.of (fun m n => matrixElem (⇑b) Q m n)).conjTranspose := by
  ext m n
  simp only [Matrix.of_apply, Matrix.conjTranspose_apply]
  exact matrixElem_hermitian b hQ m n

end Problem3_24

/-! ### Problem 3.26 — three-dimensional vector space -/

namespace Problem3_26

/-- `conj 2 = 2`. -/
theorem conj_two : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2

/-- The inner product `⟨u|v⟩ = ∑ᵢ uᵢ* vᵢ` of ℂ³ in the orthonormal basis `|1⟩, |2⟩, |3⟩`. -/
def dotC (u v : Fin 3 → ℂ) : ℂ := ∑ i, (starRingEnd ℂ) (u i) * v i

/-- The ket `|α⟩ = i|1⟩ − 2|2⟩ − i|3⟩`. -/
def alpha : Fin 3 → ℂ := ![I, -2, -I]

/-- The ket `|β⟩ = i|1⟩ + 2|3⟩`. -/
def beta : Fin 3 → ℂ := ![I, 0, 2]

/-- The operator `Â = |α⟩⟨β|`, acting as `w ↦ ⟨β|w⟩ |α⟩`. -/
def opA (w : Fin 3 → ℂ) : Fin 3 → ℂ := dotC beta w • alpha

/-- The standard basis vector `|m⟩` of ℂ³. -/
def ket (m : Fin 3) : Fin 3 → ℂ := Pi.single m 1

/-- Griffiths Problem 3.26(a): the bra `⟨α|` written in the dual basis,
`⟨α| = −i⟨1| − 2⟨2| + i⟨3|`. -/
theorem bra_alpha (v : Fin 3 → ℂ) :
    dotC alpha v = -I * v 0 - 2 * v 1 + I * v 2 := by
  simp [dotC, alpha, Fin.sum_univ_three, conj_two]
  ring

/-- Griffiths Problem 3.26(a): the bra `⟨β|` in the dual basis, `⟨β| = −i⟨1| + 2⟨3|`. -/
theorem bra_beta (v : Fin 3 → ℂ) :
    dotC beta v = -I * v 0 + 2 * v 2 := by
  simp [dotC, beta, Fin.sum_univ_three, conj_two]

/-- Griffiths Problem 3.26(b): `⟨α|β⟩ = 1 + 2i`. -/
theorem inner_alpha_beta : dotC alpha beta = 1 + 2 * I := by
  simp [dotC, alpha, beta, Fin.sum_univ_three, conj_two]
  ring

/-- Griffiths Problem 3.26(b): `⟨β|α⟩ = 1 − 2i`, and `⟨β|α⟩ = ⟨α|β⟩*`. -/
theorem inner_beta_alpha : dotC beta alpha = 1 - 2 * I := by
  simp [dotC, alpha, beta, Fin.sum_univ_three, conj_two]
  ring

theorem inner_beta_alpha_eq_conj : dotC beta alpha = (starRingEnd ℂ) (dotC alpha beta) := by
  rw [inner_alpha_beta, inner_beta_alpha]
  simp only [map_add, map_one, map_mul, Complex.conj_I, map_ofNat]
  ring

/-- Griffiths Problem 3.26(c): the nine matrix elements `Aₘₙ = ⟨eₘ|Â|eₙ⟩` of `Â = |α⟩⟨β|`. -/
theorem matrix_A :
    Matrix.of (fun m n => dotC (ket m) (opA (ket n))) =
      !![1, 0, 2 * I; 2 * I, 0, -4; -1, 0, -2 * I] := by
  ext m n
  fin_cases m <;> fin_cases n <;>
    simp [dotC, opA, ket, alpha, beta, Fin.sum_univ_three, conj_two] <;> ring

/-- Griffiths Problem 3.26(c): `Â` is not hermitian, since `A₁₃ = 2i` but `A₃₁* = −1`. -/
theorem not_hermitian :
    ¬ (∀ m n : Fin 3, dotC (ket m) (opA (ket n)) =
        (starRingEnd ℂ) (dotC (ket n) (opA (ket m)))) := by
  intro h
  have h13 := h 0 2
  simp [dotC, opA, ket, alpha, beta, Fin.sum_univ_three, conj_two] at h13
  have := congrArg Complex.im h13
  norm_num at this

end Problem3_26

/-! ### Problem 3.28 — functions of the derivative operator -/

namespace Problem3_28

/-- Griffiths Problem 3.28(a): `(sin D̂) x⁵` with `D̂ = d/dx`, using the power series
`sin D̂ = ∑ₖ (−1)ᵏ D̂^{2k+1}/(2k+1)!`; the series terminates on polynomials. -/
theorem sin_D_x5 (x : ℝ) :
    ∑' k : ℕ, ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) *
      iteratedDeriv (2 * k + 1) (fun y : ℝ => y ^ 5) x = 5 * x ^ 4 - 10 * x ^ 2 + 1 := by
  -- derivative of `c * yⁿ`
  have dpow : ∀ (c : ℝ) (n : ℕ), deriv (fun y : ℝ => c * y ^ n) =
      fun y => c * ((n : ℝ) * y ^ (n - 1)) := by
    intro c n; funext y; exact ((hasDerivAt_pow n y).const_mul c).deriv
  have i1 : iteratedDeriv 1 (fun y : ℝ => y ^ 5) = fun y => 5 * y ^ 4 := by
    rw [iteratedDeriv_one]; funext y; simpa using (hasDerivAt_pow 5 y).deriv
  have i2 : iteratedDeriv 2 (fun y : ℝ => y ^ 5) = fun y => 20 * y ^ 3 := by
    rw [iteratedDeriv_succ, i1, dpow]; funext y; norm_num; ring
  have i3 : iteratedDeriv 3 (fun y : ℝ => y ^ 5) = fun y => 60 * y ^ 2 := by
    rw [iteratedDeriv_succ, i2, dpow]; funext y; norm_num; ring
  have i4 : iteratedDeriv 4 (fun y : ℝ => y ^ 5) = fun y => 120 * y := by
    rw [iteratedDeriv_succ, i3, dpow]; funext y; norm_num; ring
  have i5 : iteratedDeriv 5 (fun y : ℝ => y ^ 5) = fun _ => 120 := by
    rw [iteratedDeriv_succ, i4]; funext y; simpa using ((hasDerivAt_id y).const_mul (120 : ℝ)).deriv
  have hz : ∀ n, 6 ≤ n → iteratedDeriv n (fun y : ℝ => y ^ 5) = fun _ => 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [iteratedDeriv_succ, i5]; funext y; simp
    | succ n hn ih => rw [iteratedDeriv_succ, ih]; funext y; simp
  rw [tsum_eq_sum (s := Finset.range 3)]
  · norm_num [Finset.sum_range_succ, i1, i3, i5, Nat.factorial]
    ring
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [hz (2 * k + 1) (by omega)]
    simp

end Problem3_28

/-! ### Problem 3.29 — commutators and the Baker–Campbell–Hausdorff formula -/

namespace Problem3_29

/-- Griffiths Problem 3.29(a) (in any ring): if `[A, B] = C` and `[A, C] = [B, C] = 0`, then
`[Aⁿ⁺¹, B] = (n+1) Aⁿ C`. -/
theorem commutator_pow_succ {R : Type*} [Ring R] (A B : R)
    (hAC : Commute A (A * B - B * A)) (n : ℕ) :
    A ^ (n + 1) * B - B * A ^ (n + 1) = (n + 1) • (A ^ n * (A * B - B * A)) := by
  have hCX : ∀ k : ℕ, (A * B - B * A) * A ^ k = A ^ k * (A * B - B * A) :=
    fun k => ((Commute.pow_left hAC k).eq).symm
  have aux : ∀ X : R, A * X * B - B * (A * X) = A * (X * B - B * X) + (A * B - B * A) * X := by
    intro X; noncomm_ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' A (n + 1), aux (A ^ (n + 1)), ih, mul_smul_comm, hCX (n + 1),
      ← mul_assoc, ← pow_succ', ← succ_nsmul]

end Problem3_29

end Griffiths.Ch3
