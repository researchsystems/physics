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

section Exp

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- Griffiths Problem 3.29(b): `[e^{λÂ}, B̂] = λ e^{λÂ} Ĉ`, where `Ĉ = [Â, B̂]` commutes with `Â`
(the hypothesis of Problem 3.29(a)). Proof: term-by-term commutator of the exponential series,
using (a) with the index shifted by one, and `(λÂ)ⁿ = λⁿ Âⁿ`. -/
theorem commutator_exp_smul (A B : 𝔸) (lam : ℂ) (hAC : Commute A (A * B - B * A)) :
    NormedSpace.exp (lam • A) * B - B * NormedSpace.exp (lam • A) =
      lam • (NormedSpace.exp (lam • A) * (A * B - B * A)) := by
  set C : 𝔸 := A * B - B * A with hC
  set g : ℕ → 𝔸 := fun n => ((n.factorial : ℂ)⁻¹) • (lam • A) ^ n with hg
  have hsum : Summable g := NormedSpace.expSeries_summable' (𝕂 := ℂ) (lam • A)
  have hexp : NormedSpace.exp (lam • A) = ∑' n, g n :=
    congrFun (NormedSpace.exp_eq_tsum ℂ) (lam • A)
  have hterm0 : g 0 * B - B * g 0 = 0 := by simp [hg]
  have htermS : ∀ n : ℕ, g (n + 1) * B - B * g (n + 1) = lam • (g n * C) := by
    intro n
    have hcomm := Problem3_29.commutator_pow_succ A B hAC n
    have hfac : ((n + 1).factorial : ℂ)⁻¹ * ((n + 1 : ℕ) : ℂ) = (n.factorial : ℂ)⁻¹ := by
      rw [Nat.factorial_succ]
      push_cast
      have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp
    simp only [hg, smul_pow, smul_mul_assoc, mul_smul_comm, ← smul_sub, hcomm, hC]
    simp only [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    rw [Nat.factorial_succ]
    have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    push_cast
    field_simp
    ring
  have hdiff : Summable fun n => g n * B - B * g n :=
    (hsum.mul_right B).sub (hsum.mul_left B)
  have hL : NormedSpace.exp (lam • A) * B - B * NormedSpace.exp (lam • A) =
      ∑' n, (g n * B - B * g n) := by
    rw [hexp, ← hsum.tsum_mul_right B, ← hsum.tsum_mul_left B, ← Summable.tsum_sub
      (hsum.mul_right B) (hsum.mul_left B)]
  rw [hL, hdiff.tsum_eq_zero_add, hterm0, zero_add]
  simp only [htermS]
  rw [Summable.tsum_const_smul, hexp, hsum.tsum_mul_right C]
  exact hsum.mul_right C

set_option maxHeartbeats 1000000 in
/-- Griffiths Problem 3.29(c), the Baker–Campbell–Hausdorff formula: if `Ĉ = [Â, B̂]` commutes with
both `Â` and `B̂`, then `e^{Â+B̂} = e^Â e^B̂ e^{−Ĉ/2}`. Proof (as in the hint): the functions
`G(λ) = e^{λÂ} e^{λB̂} e^{−λ²Ĉ/2}` and `H(λ) = e^{−λ(Â+B̂)} G(λ)` satisfy `G′ = (Â+B̂) G`
(using Problem 3.29(b) and `[B̂, Ĉ] = 0`), so `H′ = 0`, `H ≡ H(0) = 1`, and `G(1) = e^{Â+B̂}`. -/
theorem bch_central (A B : 𝔸) (hAC : Commute A (A * B - B * A))
    (hBC : Commute B (A * B - B * A)) :
    NormedSpace.exp (A + B) =
      NormedSpace.exp A * NormedSpace.exp B * NormedSpace.exp (-(1 / 2 : ℂ) • (A * B - B * A)) := by
  set C : 𝔸 := A * B - B * A with hC
  set X : 𝔸 := A + B with hX
  set G : ℂ → 𝔸 := fun l => NormedSpace.exp (l • A) * NormedSpace.exp (l • B) *
    NormedSpace.exp ((-(l ^ 2) / 2) • C) with hG
  set H : ℂ → 𝔸 := fun l => NormedSpace.exp ((-l) • X) * G l with hH
  -- commutation facts
  have K1 : ∀ l : ℂ, NormedSpace.exp (l • A) * B =
      B * NormedSpace.exp (l • A) + l • (NormedSpace.exp (l • A) * C) := by
    intro l
    have h := Problem3_29.commutator_exp_smul A B l hAC
    rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]
  have K2 : ∀ l : ℂ, C * NormedSpace.exp (l • B) = NormedSpace.exp (l • B) * C := by
    intro l
    exact ((hBC.smul_left l).exp_left).eq.symm
  have K3 : ∀ l : ℂ, X * NormedSpace.exp ((-l) • X) = NormedSpace.exp ((-l) • X) * X := by
    intro l
    have hc : Commute X ((-l) • X) := (Commute.refl X).smul_right (-l)
    exact (hc.exp_right).eq
  -- derivatives
  have hEA : ∀ l : ℂ, HasDerivAt (fun u : ℂ => NormedSpace.exp (u • A))
      (A * NormedSpace.exp (l • A)) l := fun l => hasDerivAt_exp_smul_const' A l
  have hEB : ∀ l : ℂ, HasDerivAt (fun u : ℂ => NormedSpace.exp (u • B))
      (B * NormedSpace.exp (l • B)) l := fun l => hasDerivAt_exp_smul_const' B l
  -- chain rule for `u ↦ exp(μ(u) • D)`
  have hEgen : ∀ (D : 𝔸) (μ : ℂ → ℂ) (μ' l : ℂ), HasDerivAt μ μ' l →
      HasDerivAt (fun u => NormedSpace.exp (μ u • D)) (μ' • (D * NormedSpace.exp (μ l • D))) l :=
    fun D μ μ' l h => (hasDerivAt_exp_smul_const' D (μ l)).scomp l h
  have hEC : ∀ l : ℂ, HasDerivAt (fun u : ℂ => NormedSpace.exp ((-(u ^ 2) / 2) • C))
      ((-l) • (C * NormedSpace.exp ((-(l ^ 2) / 2) • C))) l := by
    intro l
    have hμ : HasDerivAt (fun u : ℂ => -(u ^ 2) / 2) (-l) l := by
      have := ((hasDerivAt_pow 2 l).neg).div_const 2
      convert this using 1
      ring
    exact hEgen C (fun u => -(u ^ 2) / 2) (-l) l hμ
  have hEX : ∀ l : ℂ, HasDerivAt (fun u : ℂ => NormedSpace.exp ((-u) • X))
      ((-1 : ℂ) • (X * NormedSpace.exp ((-l) • X))) l := by
    intro l
    have hν : HasDerivAt (fun u : ℂ => -u) (-1) l := (hasDerivAt_id l).neg
    exact hEgen X (fun u => -u) (-1) l hν
  have hG' : ∀ l : ℂ, HasDerivAt G
      (((A * NormedSpace.exp (l • A)) * NormedSpace.exp (l • B) +
          NormedSpace.exp (l • A) * (B * NormedSpace.exp (l • B))) *
            NormedSpace.exp ((-(l ^ 2) / 2) • C) +
        (NormedSpace.exp (l • A) * NormedSpace.exp (l • B)) *
          ((-l) • (C * NormedSpace.exp ((-(l ^ 2) / 2) • C)))) l := by
    intro l
    exact ((hEA l).mul (hEB l)).mul (hEC l)
  -- G′ = (A + B) G
  have hGeq : ∀ l : ℂ,
      ((A * NormedSpace.exp (l • A)) * NormedSpace.exp (l • B) +
          NormedSpace.exp (l • A) * (B * NormedSpace.exp (l • B))) *
            NormedSpace.exp ((-(l ^ 2) / 2) • C) +
        (NormedSpace.exp (l • A) * NormedSpace.exp (l • B)) *
          ((-l) • (C * NormedSpace.exp ((-(l ^ 2) / 2) • C))) =
      X * G l := by
    intro l
    have h1 : NormedSpace.exp (l • A) * B =
        B * NormedSpace.exp (l • A) + l • (NormedSpace.exp (l • A) * C) := K1 l
    have h2 : C * NormedSpace.exp (l • B) = NormedSpace.exp (l • B) * C := K2 l
    have e1 : NormedSpace.exp (l • A) * B * NormedSpace.exp (l • B) =
        B * (NormedSpace.exp (l • A) * NormedSpace.exp (l • B)) +
          l • (NormedSpace.exp (l • A) * NormedSpace.exp (l • B) * C) := by
      rw [h1, add_mul, smul_mul_assoc, mul_assoc (NormedSpace.exp (l • A)) C, h2,
        ← mul_assoc (NormedSpace.exp (l • A)) (NormedSpace.exp (l • B)) C, mul_assoc B]
    simp only [hG, hX]
    rw [← mul_assoc (NormedSpace.exp (l • A)) B (NormedSpace.exp (l • B)), e1]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_smul,
      neg_one_smul, mul_neg, neg_mul]
    abel
  have hH' : ∀ l : ℂ, HasDerivAt H 0 l := by
    intro l
    have := (hEX l).mul (hG' l)
    convert this using 1
    rw [hGeq l]
    simp only [neg_one_smul, K3 l, neg_mul, mul_assoc, neg_add_cancel]
  have hconst : ∀ l : ℂ, H l = H 0 := fun l =>
    is_const_of_deriv_eq_zero (fun u => (hH' u).differentiableAt) (fun u => (hH' u).deriv) l 0
  have hH0 : H 0 = 1 := by
    simp [H, G, NormedSpace.exp_zero]
  have hcomm : Commute X ((-1 : ℂ) • X) := (Commute.refl X).smul_right (-1)
  have hprod : NormedSpace.exp X * NormedSpace.exp ((-1 : ℂ) • X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
      ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)]
    simp
  have hG1 : G 1 = NormedSpace.exp X := by
    have h1 : H 1 = 1 := by rw [hconst 1, hH0]
    calc G 1 = (NormedSpace.exp X * NormedSpace.exp ((-1 : ℂ) • X)) * G 1 := by rw [hprod, one_mul]
      _ = NormedSpace.exp X * (NormedSpace.exp ((-1 : ℂ) • X) * G 1) := by rw [mul_assoc]
      _ = NormedSpace.exp X := by rw [show NormedSpace.exp ((-1 : ℂ) • X) * G 1 = H 1 from rfl, h1,
          mul_one]
  have hfin : G 1 = NormedSpace.exp A * NormedSpace.exp B * NormedSpace.exp (-(1 / 2 : ℂ) • C) := by
    simp only [hG, one_smul]
    norm_num
  rw [← hG1, hfin]

end Exp

end Problem3_29

/-! ### Problem 3.25 — a two-level Hamiltonian -/

namespace Problem3_25

/-- The matrix of `Ĥ = ε(|1⟩⟨1| − |2⟩⟨2| + |1⟩⟨2| + |2⟩⟨1|)` in the orthonormal basis `|1⟩, |2⟩`. -/
def Hmat (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![ε, ε; ε, -ε]

/-- The outer product `|u⟩⟨v|` of real column vectors, as a matrix. -/
def outer (u v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec u v

/-- Griffiths Problem 3.25: the operator `ε(|1⟩⟨1| − |2⟩⟨2| + |1⟩⟨2| + |2⟩⟨1|)` has the matrix
`H = [[ε, ε], [ε, −ε]]`. -/
theorem hamiltonian_matrix (ε : ℝ) :
    ε • (outer ![1, 0] ![1, 0] - outer ![0, 1] ![0, 1] + outer ![1, 0] ![0, 1]
      + outer ![0, 1] ![1, 0]) = Hmat ε := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [outer, Hmat, Matrix.vecMulVec, Matrix.vecHead, Matrix.vecTail]

/-- `√2`, with `√2² = 2`. -/
theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- The normalised eigenvector `(1, √2 − 1)ᵀ/√(4 − 2√2)` (Griffiths Problem 3.25). -/
def vPlus : Fin 2 → ℝ :=
  ![1 / Real.sqrt (4 - 2 * Real.sqrt 2), (Real.sqrt 2 - 1) / Real.sqrt (4 - 2 * Real.sqrt 2)]

/-- The normalised eigenvector `(1, −(√2 + 1))ᵀ/√(4 + 2√2)` (Griffiths Problem 3.25). -/
def vMinus : Fin 2 → ℝ :=
  ![1 / Real.sqrt (4 + 2 * Real.sqrt 2), -(Real.sqrt 2 + 1) / Real.sqrt (4 + 2 * Real.sqrt 2)]

/-- `H v₊ = √2 ε v₊`: the eigenvalue of `vPlus` is `+√2 ε`. -/
theorem eigen_plus (ε : ℝ) : (Hmat ε).mulVec vPlus = (Real.sqrt 2 * ε) • vPlus := by
  have hs2 := sqrt_two_sq
  ext i
  fin_cases i
  · simp [Hmat, vPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    ring
  · simp [Hmat, vPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    linear_combination (-(ε / Real.sqrt (4 - 2 * Real.sqrt 2))) * hs2

/-- `H v₋ = −√2 ε v₋`: the eigenvalue of `vMinus` is `−√2 ε`. -/
theorem eigen_minus (ε : ℝ) : (Hmat ε).mulVec vMinus = (-(Real.sqrt 2 * ε)) • vMinus := by
  have hs2 := sqrt_two_sq
  ext i
  fin_cases i
  · simp [Hmat, vMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    ring
  · simp [Hmat, vMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    linear_combination (-(ε / Real.sqrt (4 + 2 * Real.sqrt 2))) * hs2

/-- The two eigenvectors are normalised and orthogonal (Griffiths Problem 3.25). -/
theorem orthonormal_eigenvectors :
    (∑ i, vPlus i * vPlus i = 1) ∧ (∑ i, vMinus i * vMinus i = 1) ∧
      (∑ i, vPlus i * vMinus i = 0) := by
  have hs2 := sqrt_two_sq
  have hs : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hp : 0 < 4 - 2 * Real.sqrt 2 := by linarith
  have hm : 0 < 4 + 2 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hNp : Real.sqrt (4 - 2 * Real.sqrt 2) ^ 2 = 4 - 2 * Real.sqrt 2 := Real.sq_sqrt hp.le
  have hNm : Real.sqrt (4 + 2 * Real.sqrt 2) ^ 2 = 4 + 2 * Real.sqrt 2 := Real.sq_sqrt hm.le
  have hNp0 : Real.sqrt (4 - 2 * Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hNm0 : Real.sqrt (4 + 2 * Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    show (1 / Real.sqrt (4 - 2 * Real.sqrt 2)) * (1 / Real.sqrt (4 - 2 * Real.sqrt 2)) +
        ((Real.sqrt 2 - 1) / Real.sqrt (4 - 2 * Real.sqrt 2)) *
          ((Real.sqrt 2 - 1) / Real.sqrt (4 - 2 * Real.sqrt 2)) = 1
    rw [show (1 / Real.sqrt (4 - 2 * Real.sqrt 2)) * (1 / Real.sqrt (4 - 2 * Real.sqrt 2)) +
        ((Real.sqrt 2 - 1) / Real.sqrt (4 - 2 * Real.sqrt 2)) *
          ((Real.sqrt 2 - 1) / Real.sqrt (4 - 2 * Real.sqrt 2)) =
        (1 + (Real.sqrt 2 - 1) ^ 2) / Real.sqrt (4 - 2 * Real.sqrt 2) ^ 2 by ring, hNp,
        div_eq_one_iff_eq hp.ne']
    linear_combination hs2
  · rw [Fin.sum_univ_two]
    show (1 / Real.sqrt (4 + 2 * Real.sqrt 2)) * (1 / Real.sqrt (4 + 2 * Real.sqrt 2)) +
        (-(Real.sqrt 2 + 1) / Real.sqrt (4 + 2 * Real.sqrt 2)) *
          (-(Real.sqrt 2 + 1) / Real.sqrt (4 + 2 * Real.sqrt 2)) = 1
    rw [show (1 / Real.sqrt (4 + 2 * Real.sqrt 2)) * (1 / Real.sqrt (4 + 2 * Real.sqrt 2)) +
        (-(Real.sqrt 2 + 1) / Real.sqrt (4 + 2 * Real.sqrt 2)) *
          (-(Real.sqrt 2 + 1) / Real.sqrt (4 + 2 * Real.sqrt 2)) =
        (1 + (Real.sqrt 2 + 1) ^ 2) / Real.sqrt (4 + 2 * Real.sqrt 2) ^ 2 by ring, hNm,
        div_eq_one_iff_eq hm.ne']
    linear_combination hs2
  · rw [Fin.sum_univ_two]
    show (1 / Real.sqrt (4 - 2 * Real.sqrt 2)) * (1 / Real.sqrt (4 + 2 * Real.sqrt 2)) +
        ((Real.sqrt 2 - 1) / Real.sqrt (4 - 2 * Real.sqrt 2)) *
          (-(Real.sqrt 2 + 1) / Real.sqrt (4 + 2 * Real.sqrt 2)) = 0
    rw [show (1 / Real.sqrt (4 - 2 * Real.sqrt 2)) * (1 / Real.sqrt (4 + 2 * Real.sqrt 2)) +
        ((Real.sqrt 2 - 1) / Real.sqrt (4 - 2 * Real.sqrt 2)) *
          (-(Real.sqrt 2 + 1) / Real.sqrt (4 + 2 * Real.sqrt 2)) =
        (2 - Real.sqrt 2 ^ 2) / (Real.sqrt (4 - 2 * Real.sqrt 2) * Real.sqrt (4 + 2 * Real.sqrt 2))
        by field_simp; ring, hs2]
    norm_num

/-- Griffiths Problem 3.25: the only eigenvalues of `H` are `±√2 ε`. -/
theorem eigenvalues_of_H (ε E : ℝ) (v : Fin 2 → ℝ) (hv : v ≠ 0)
    (h : (Hmat ε).mulVec v = E • v) : E = Real.sqrt 2 * ε ∨ E = -(Real.sqrt 2 * ε) := by
  have hs2 := sqrt_two_sq
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp [Hmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  have hA : (E ^ 2 - 2 * ε ^ 2) * v 0 = 0 := by
    linear_combination (-ε - E) * e0 - ε * e1
  have hB : (E ^ 2 - 2 * ε ^ 2) * v 1 = 0 := by
    linear_combination (-ε) * e0 + (ε - E) * e1
  have hsq : E ^ 2 = (Real.sqrt 2 * ε) ^ 2 := by
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hv
      ext i
      fin_cases i <;> simp [hc.1, hc.2]
    rcases hv' with h0 | h1
    · have := (mul_eq_zero.mp hA).resolve_right h0
      linear_combination this - ε ^ 2 * hs2
    · have := (mul_eq_zero.mp hB).resolve_right h1
      linear_combination this - ε ^ 2 * hs2
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

end Problem3_25

/-! ### Problem 3.28(b) — the operator `(1 − D̂/2)⁻¹` acting on `cos x` -/

namespace Problem3_28b

/-- Griffiths Problem 3.28(b): with `D̂ = d/dx`, `(1/(1 − D̂/2)) cos x = ∑ₙ (D̂/2)ⁿ cos x`
equals `(4/5) cos x − (2/5) sin x`. The series converges absolutely, since
`(1/2)ⁿ |cos⁽ⁿ⁾ x| ≤ (1/2)ⁿ`. -/
theorem inv_one_sub_halfD_cos (x : ℝ) :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n * iteratedDeriv n Real.cos x)
      (4 / 5 * Real.cos x - 2 / 5 * Real.sin x) := by
  set f : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n * iteratedDeriv n Real.cos x with hf
  have hr : |(-1 / 4 : ℝ)| < 1 := by norm_num [abs_of_neg]
  have hev : ∀ k : ℕ, (1 / 2 : ℝ) ^ (2 * k) * ((-1 : ℝ) ^ k * Real.cos x) =
      (-1 / 4 : ℝ) ^ k * Real.cos x := by
    intro k
    rw [show (-1 / 4 : ℝ) = (1 / 2) ^ 2 * (-1) by norm_num, mul_pow, pow_mul]
    ring
  have hod : ∀ k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 1) * ((-1 : ℝ) ^ (k + 1) * Real.sin x) =
      -(1 / 2) * ((-1 / 4 : ℝ) ^ k * Real.sin x) := by
    intro k
    rw [show (-1 / 4 : ℝ) = (1 / 2) ^ 2 * (-1) by norm_num, mul_pow, pow_succ, pow_mul]
    ring
  have he : HasSum (fun k => f (2 * k)) (4 / 5 * Real.cos x) := by
    have := (hasSum_geometric_of_abs_lt_one hr).mul_right (Real.cos x)
    convert this using 1
    · funext k
      show (1 / 2 : ℝ) ^ (2 * k) * iteratedDeriv (2 * k) Real.cos x = _
      rw [Real.iteratedDeriv_even_cos]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
      exact hev k
    · norm_num
  have ho : HasSum (fun k => f (2 * k + 1)) (-(2 / 5) * Real.sin x) := by
    have := (((hasSum_geometric_of_abs_lt_one hr).mul_right (Real.sin x)).mul_left (-(1 / 2 : ℝ)))
    convert this using 1
    · funext k
      show (1 / 2 : ℝ) ^ (2 * k + 1) * iteratedDeriv (2 * k + 1) Real.cos x = _
      rw [Real.iteratedDeriv_odd_cos]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
      exact hod k
    · norm_num <;> ring
  have := he.even_add_odd ho
  convert this using 1
  ring

end Problem3_28b

/-! ### Problem 3.30 — the transformation to energy space -/

namespace Problem3_30

/-- Griffiths Problem 3.30 (finite-expansion form, derived as in Example 3.9): if
`ψ₁,…,ψ_N` are orthonormal on `[a, b]` and `Ψ(x) = ∑ₙ cₙ ψₙ(x)`, then the energy-space
coefficients are `cₙ = ∫ ψₙ* Ψ dx`. The infinite expansion `∑ₙ` converges in `L²` and is not
formalised; the finite expansion carries the same computation. -/
theorem energy_coefficient_eq_integral {N : ℕ} (a b : ℝ) (ψ : Fin N → ℝ → ℂ) (c : Fin N → ℂ)
    (Ψ : ℝ → ℂ)
    (hint : ∀ m n, IntervalIntegrable (fun x => (starRingEnd ℂ) (ψ m x) * ψ n x) MeasureTheory.volume a b)
    (horth : ∀ m n, ∫ x in a..b, (starRingEnd ℂ) (ψ m x) * ψ n x = if m = n then 1 else 0)
    (hΨ : ∀ x, Ψ x = ∑ m, c m * ψ m x) (n : Fin N) :
    ∫ x in a..b, (starRingEnd ℂ) (ψ n x) * Ψ x = c n := by
  have hfun : (fun x => (starRingEnd ℂ) (ψ n x) * Ψ x) =
      fun x => ∑ m, c m * ((starRingEnd ℂ) (ψ n x) * ψ m x) := by
    funext x
    rw [hΨ x, Finset.mul_sum]
    congr 1
    funext m
    ring
  rw [hfun, intervalIntegral.integral_finsetSum (fun m _ => (hint n m).const_mul (c m))]
  simp only [intervalIntegral.integral_const_mul, horth]
  simp

/-- Griffiths Problem 3.30 at each time: if `Ψ(x,t) = ∑ₙ cₙ(t) ψₙ(x)` for every `t`, then
`cₙ(t) = ∫ ψₙ* Ψ(x,t) dx` for every `t` (finite expansion, as above). -/
theorem energy_coefficient_time {N : ℕ} (a b : ℝ) (ψ : Fin N → ℝ → ℂ) (c : ℝ → Fin N → ℂ)
    (Ψ : ℝ → ℝ → ℂ)
    (hint : ∀ m n, IntervalIntegrable (fun x => (starRingEnd ℂ) (ψ m x) * ψ n x) MeasureTheory.volume a b)
    (horth : ∀ m n, ∫ x in a..b, (starRingEnd ℂ) (ψ m x) * ψ n x = if m = n then 1 else 0)
    (hΨ : ∀ x t, Ψ x t = ∑ m, c t m * ψ m x) (t : ℝ) (n : Fin N) :
    ∫ x in a..b, (starRingEnd ℂ) (ψ n x) * Ψ x t = c t n :=
  energy_coefficient_eq_integral a b ψ (c t) (fun x => Ψ x t) hint horth (fun x => hΨ x t) n

end Problem3_30

/-! ### Problem 3.27 — spectral decomposition and functions of an operator

Stated for a finite-dimensional space `H` with an orthonormal eigenbasis `{eₙ}` of `Q̂`
(the case `dim H < ∞`; the infinite-dimensional case needs domain considerations and is not
formalised). -/

namespace Problem3_27

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator `|u⟩⟨v|`: `w ↦ ⟨v|w⟩ |u⟩`. -/
def ketBra (u v : H) : H →ₗ[ℂ] H :=
  LinearMap.smulRight (innerSL ℂ v : H →L[ℂ] ℂ).toLinearMap u

@[simp] theorem ketBra_apply (u v w : H) : ketBra u v w = ⟪v, w⟫_ℂ • u := rfl

/-- Griffiths Problem 3.27(a) (finite-dimensional case), Eq. (3.103): if `{eₙ}` is an orthonormal
basis with `Q̂ eₙ = qₙ eₙ`, then `Q̂ = ∑ₙ qₙ |eₙ⟩⟨eₙ|`. -/
theorem spectral_decomposition {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (q : ι → ℂ) (Q : H →ₗ[ℂ] H) (hQ : ∀ n, Q (b n) = q n • b n) :
    Q = ∑ n, q n • ketBra (b n) (b n) := by
  refine LinearMap.ext fun α => ?_
  have h1 : Q α = ∑ n, ⟪b n, α⟫_ℂ • Q (b n) := by
    conv_lhs => rw [← b.sum_repr' α]
    simp [map_sum]
  simp only [h1, hQ, LinearMap.sum_apply, LinearMap.smul_apply, ketBra_apply, smul_smul]
  exact Finset.sum_congr rfl fun n _ => by rw [mul_comm]

/-- Griffiths Problem 3.27(b) (finite-dimensional case): the power series `∑ₖ Q̂ᵏ/k!` of Eq. (3.100)
applied to `|α⟩` converges to `∑ₙ eˣᵖ(qₙ) |eₙ⟩⟨eₙ| α⟩`, i.e. the spectral definition
`f(Q̂) = ∑ₙ f(qₙ)|eₙ⟩⟨eₙ|` (Eq. (3.104)) with `f = exp`. -/
theorem exp_series_eq_spectral {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (q : ι → ℂ) (Q : H →ₗ[ℂ] H) (hQ : ∀ n, Q (b n) = q n • b n) (α : H) :
    HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (Q ^ k) α)
      (∑ n, Complex.exp (q n) • ⟪b n, α⟫_ℂ • b n) := by
  -- `Q̂ᵏ α = ∑ₙ qₙᵏ ⟨eₙ|α⟩ eₙ`
  have hpow : ∀ k : ℕ, (Q ^ k) α = ∑ n, (q n ^ k) • ⟪b n, α⟫_ℂ • b n := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Module.End.one_apply, one_smul]
      exact (b.sum_repr' α).symm
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [map_smul, hQ, smul_smul, pow_succ]
      congr 1
      ring
  -- each eigen-component is the exponential series of a scalar
  have hterm : ∀ n : ι, HasSum (fun k : ℕ => (q n ^ k / (k.factorial : ℂ)) • (⟪b n, α⟫_ℂ • b n))
      (Complex.exp (q n) • ⟪b n, α⟫_ℂ • b n) := by
    intro n
    have h : HasSum (fun k : ℕ => q n ^ k / (k.factorial : ℂ)) (Complex.exp (q n)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (q n)
    exact h.smul_const _
  have hsum := hasSum_sum (s := Finset.univ) (fun n (_ : n ∈ Finset.univ) => hterm n)
  convert hsum using 1
  funext k
  rw [hpow k, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [smul_smul, div_eq_mul_inv]
  congr 1
  ring

end Problem3_27

end Griffiths.Ch3
