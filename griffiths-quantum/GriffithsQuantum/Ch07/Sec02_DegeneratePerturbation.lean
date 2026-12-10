import Mathlib
import GriffithsQuantum.Core.Hilbert

/-!
# Section 7.2: Degenerate Perturbation Theory (Griffiths & Schroeter, 3rd ed.)

Formalisation of the text of Section 7.2 and of Problems 7.8–7.13.

* Two-fold degeneracy (Eqs. 7.16–7.18): a two-dimensional eigenspace of `H⁰`
  spanned by orthonormal `ψₐ⁰, ψ_b⁰`; every linear combination is again an
  eigenstate.
* First-order equations (Eqs. 7.26–7.30): inner products of the order-`λ`
  Schrödinger equation with `ψₐ⁰, ψ_b⁰` give `W v = E¹ v` for the `2×2`
  matrix `W_ij = ⟨ψᵢ⁰|H'|ψⱼ⁰⟩`; the characteristic equation (7.32) and its
  roots (7.33) are proved.
* Example 7.2 (2D oscillator, rotated coordinates), Example 7.3 (matrix `W`),
  Example 7.4 (symmetry operators `D` and `R(π)`), and the "good states"
  theorem of Section 7.2.2 (the dichotomy part of its proof).
* Higher-order degeneracy (Eqs. 7.40–7.42), realised as Problem 7.13.

Conventions: the Hilbert space `H` is an abstract complex inner-product space;
the inner product `⟪f, g⟫_ℂ` is conjugate-linear in `f` as Griffiths' `⟨f|g⟩`.
Operators are `H →ₗ[ℂ] H`; `H'` is the perturbation, `Quantum.IsHermitian` is
the Core notion of hermiticity.
-/

noncomputable section

open Complex
open scoped ComplexConjugate InnerProductSpace

namespace Griffiths.Ch7

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Griffiths Eqs. (7.16)–(7.17): two normalized, mutually orthogonal eigenstates
`ψₐ⁰, ψ_b⁰` of the unperturbed Hamiltonian `H⁰`, sharing the eigenvalue `E⁰`
(two-fold degeneracy). -/
structure TwoFoldDegenerate (H0 : H →ₗ[ℂ] H) (E0 : ℝ) (ψa ψb : H) : Prop where
  eig_a : H0 ψa = (E0 : ℂ) • ψa
  eig_b : H0 ψb = (E0 : ℂ) • ψb
  norm_a : ⟪ψa, ψa⟫_ℂ = 1
  norm_b : ⟪ψb, ψb⟫_ℂ = 1
  orth : ⟪ψa, ψb⟫_ℂ = 0

/-- Griffiths Eqs. (7.17)–(7.18): every linear combination `ψ⁰ = α ψₐ⁰ + β ψ_b⁰`
is again an eigenstate of `H⁰` with the same eigenvalue `E⁰`. -/
theorem superposition_eigen (H0 : H →ₗ[ℂ] H) {E0 : ℝ} {ψa ψb : H}
    (h : TwoFoldDegenerate H0 E0 ψa ψb) (α β : ℂ) :
    H0 (α • ψa + β • ψb) = (E0 : ℂ) • (α • ψa + β • ψb) := by
  simp only [map_add, map_smul, h.eig_a, h.eig_b]
  module

/-- Auxiliary: inner product of two combinations of an orthonormal pair
(Griffiths' `⟨ψ|ψ'⟩` for `ψ = α ψₐ⁰ + β ψ_b⁰`). -/
theorem inner_lin_lin {H0 : H →ₗ[ℂ] H} {E0 : ℝ} {ψa ψb : H}
    (h : TwoFoldDegenerate H0 E0 ψa ψb) (α β γ δ : ℂ) :
    ⟪α • ψa + β • ψb, γ • ψa + δ • ψb⟫_ℂ = conj α * γ + conj β * δ := by
  have hba : ⟪ψb, ψa⟫_ℂ = 0 := inner_eq_zero_symm.mp h.orth
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    h.norm_a, h.norm_b, h.orth, hba]
  ring

/-- Auxiliary: `⟪ψₐ⁰, α ψₐ⁰ + β ψ_b⁰⟫ = α`. -/
theorem inner_a_lin {H0 : H →ₗ[ℂ] H} {E0 : ℝ} {ψa ψb : H}
    (h : TwoFoldDegenerate H0 E0 ψa ψb) (α β : ℂ) :
    ⟪ψa, α • ψa + β • ψb⟫_ℂ = α := by
  simp only [inner_add_right, inner_smul_right, h.norm_a, h.orth]
  ring

/-- Auxiliary: `⟪ψ_b⁰, α ψₐ⁰ + β ψ_b⁰⟫ = β`. -/
theorem inner_b_lin {H0 : H →ₗ[ℂ] H} {E0 : ℝ} {ψa ψb : H}
    (h : TwoFoldDegenerate H0 E0 ψa ψb) (α β : ℂ) :
    ⟪ψb, α • ψa + β • ψb⟫_ℂ = β := by
  have hba : ⟪ψb, ψa⟫_ℂ = 0 := inner_eq_zero_symm.mp h.orth
  simp only [inner_add_right, inner_smul_right, h.norm_b, hba]
  ring

/-- Griffiths Eqs. (7.26)–(7.29): the order-`λ` Schrödinger equation
`H⁰ψ¹ + H'ψ⁰ = E⁰ψ¹ + E¹ψ⁰`, with `ψ⁰ = α ψₐ⁰ + β ψ_b⁰`, implies
`α Wₐₐ + β Wₐ_b = α E¹` and `α W_bₐ + β W_bb = β E¹`, where
`W_ij = ⟨ψᵢ⁰|H'|ψⱼ⁰⟩` (`H⁰` hermitian). -/
theorem first_order_relations (H0 H' : H →ₗ[ℂ] H) (hH0 : Quantum.IsHermitian H0)
    {E0 E1 : ℝ} {ψa ψb ψ1 : H} (h : TwoFoldDegenerate H0 E0 ψa ψb) (α β : ℂ)
    (heq : H0 ψ1 + H' (α • ψa + β • ψb) = (E0 : ℂ) • ψ1 + (E1 : ℂ) • (α • ψa + β • ψb)) :
    α * ⟪ψa, H' ψa⟫_ℂ + β * ⟪ψa, H' ψb⟫_ℂ = α * E1 ∧
    α * ⟪ψb, H' ψa⟫_ℂ + β * ⟪ψb, H' ψb⟫_ℂ = β * E1 := by
  have hA : ⟪ψa, H0 ψ1⟫_ℂ = (E0 : ℂ) * ⟪ψa, ψ1⟫_ℂ := by
    rw [hH0 ψa ψ1, h.eig_a, inner_smul_left, conj_ofReal]
  have hB : ⟪ψb, H0 ψ1⟫_ℂ = (E0 : ℂ) * ⟪ψb, ψ1⟫_ℂ := by
    rw [hH0 ψb ψ1, h.eig_b, inner_smul_left, conj_ofReal]
  have kA := congrArg (fun v => ⟪ψa, v⟫_ℂ) heq
  have kB := congrArg (fun v => ⟪ψb, v⟫_ℂ) heq
  simp only [inner_add_right, inner_smul_right, map_add, map_smul, inner_a_lin h, inner_b_lin h,
    hA, hB] at kA kB
  constructor
  · linear_combination kA
  · linear_combination kB

/-- Griffiths Eq. (7.30)/(7.31): the pair of first-order equations is the
eigenvalue equation `W (α,β)ᵀ = E¹ (α,β)ᵀ` for the matrix
`W = [[Wₐₐ, Wₐ_b],[W_bₐ, W_bb]]`. -/
theorem matrix_form_iff (Waa Wab Wba Wbb E1 α β : ℂ) :
    ((!![Waa, Wab; Wba, Wbb]).mulVec ![α, β] = E1 • ![α, β]) ↔
      (α * Waa + β * Wab = α * E1 ∧ α * Wba + β * Wbb = β * E1) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by linear_combination h0, by linear_combination h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨by linear_combination h0, by linear_combination h1⟩

/-- Griffiths Eq. (7.33): the two roots `E±` of the characteristic equation
`(Wₐₐ − E)(W_bb − E) − |W_ab|² = 0` (Eq. 7.32) are
`E± = ½[Wₐₐ + W_bb ± √((Wₐₐ − W_bb)² + 4|W_ab|²)]`, for real `Wₐₐ, W_bb`. -/
theorem characteristic_roots (a d : ℝ) (c : ℂ) (E : ℝ) :
    (a - E) * (d - E) - ‖c‖ ^ 2 = 0 ↔
      E = (a + d + Real.sqrt ((a - d) ^ 2 + 4 * ‖c‖ ^ 2)) / 2 ∨
      E = (a + d - Real.sqrt ((a - d) ^ 2 + 4 * ‖c‖ ^ 2)) / 2 := by
  have hD : 0 ≤ (a - d) ^ 2 + 4 * ‖c‖ ^ 2 := by positivity
  set s := Real.sqrt ((a - d) ^ 2 + 4 * ‖c‖ ^ 2) with hs
  have hs2 : s ^ 2 = (a - d) ^ 2 + 4 * ‖c‖ ^ 2 := Real.sq_sqrt hD
  have key : (a - E) * (d - E) - ‖c‖ ^ 2 =
      (E - (a + d + s) / 2) * (E - (a + d - s) / 2) := by
    linear_combination (1 / 4 : ℝ) * hs2
  rw [key, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Griffiths Eq. (7.35), eigen-part: if `W_ab = W_ba = 0` then `(1,0)` and `(0,1)` are
eigenvectors of `W = diag(Wₐₐ, W_bb)` with eigenvalues `Wₐₐ` and `W_bb`; so the good states
are `ψₐ⁰, ψ_b⁰` with first-order energies `Wₐₐ`, `W_bb`. -/
theorem eq7_35 (Waa Wbb : ℂ) :
    (!![Waa, 0; 0, Wbb]).mulVec ![1, 0] = Waa • ![1, 0] ∧
      (!![Waa, 0; 0, Wbb]).mulVec ![0, 1] = Wbb • ![0, 1] := by
  constructor
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Auxiliary for Eq. (7.35): if `diag(Wₐₐ, W_bb)` has an eigenvector `(α, β)` with both
components nonzero, then `Wₐₐ = W_bb = E¹` (so the diagonal case is genuinely degenerate
only when the eigenvector is not a coordinate axis). -/
theorem diagonal_case (Waa Wbb E1 : ℂ) (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ((!![Waa, 0; 0, Wbb]).mulVec ![α, β] = E1 • ![α, β])) : Waa = E1 ∧ Wbb = E1 := by
  rw [matrix_form_iff] at h
  obtain ⟨h0, h1⟩ := h
  constructor
  · have : α * (Waa - E1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hα
    · linear_combination h'
  · have : β * (Wbb - E1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hβ
    · linear_combination h'

/-- Auxiliary: `⟪α ψₐ⁰ + β ψ_b⁰|H'|γ ψₐ⁰ + δ ψ_b⁰⟫` in terms of the matrix elements
`Wᵢⱼ = ⟪ψᵢ⁰|H'|ψⱼ⁰⟫` (Griffiths Eq. (7.28) bilinearity). -/
theorem mel_lin_lin {H0 H' : H →ₗ[ℂ] H} {E0 : ℝ} {ψa ψb : H}
    (h : TwoFoldDegenerate H0 E0 ψa ψb) (α β γ δ : ℂ) :
    ⟪α • ψa + β • ψb, H' (γ • ψa + δ • ψb)⟫_ℂ =
      conj α * (γ * ⟪ψa, H' ψa⟫_ℂ + δ * ⟪ψa, H' ψb⟫_ℂ) +
      conj β * (γ * ⟪ψb, H' ψa⟫_ℂ + δ * ⟪ψb, H' ψb⟫_ℂ) := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right]
  ring

/-- Algebraic core of Problem 7.8(a),(b): if `(α₁,β₁)` and `(α₂,β₂)` solve the
first-order eigen-equations (Eq. 7.27/7.29) with distinct eigenvalues `E₊ ≠ E₋`,
then `conj α₁ α₂ + conj β₁ β₂ = 0`. Uses hermiticity of `W`. -/
theorem eig_orth_core {Waa Wab Wba Wbb : ℂ} (hWaa : conj Waa = Waa) (hWbb : conj Wbb = Wbb)
    (hWab : conj Wab = Wba) {Ep Em : ℝ} (hne : Ep ≠ Em) (α₁ β₁ α₂ β₂ : ℂ)
    (e1 : α₁ * Waa + β₁ * Wab = α₁ * Ep) (e2 : α₁ * Wba + β₁ * Wbb = β₁ * Ep)
    (e3 : α₂ * Waa + β₂ * Wab = α₂ * Em) (e4 : α₂ * Wba + β₂ * Wbb = β₂ * Em) :
    conj α₁ * α₂ + conj β₁ * β₂ = 0 := by
  have hWba' : conj Wba = Wab := by rw [← hWab, conj_conj]
  have f1 : conj α₁ * Waa + conj β₁ * Wba = conj α₁ * Ep := by
    have := congrArg conj e1
    simp only [map_add, map_mul, Complex.conj_ofReal, hWaa, hWab] at this
    linear_combination this
  have f2 : conj α₁ * Wab + conj β₁ * Wbb = conj β₁ * Ep := by
    have := congrArg conj e2
    simp only [map_add, map_mul, Complex.conj_ofReal, hWbb, hWba'] at this
    linear_combination this
  have hX : ((Ep : ℂ) - (Em : ℂ)) * (conj α₁ * α₂ + conj β₁ * β₂) = 0 := by
    linear_combination (-α₂) * f1 + (-β₂) * f2 + (conj α₁) * e3 + (conj β₁) * e4
  rcases mul_eq_zero.mp hX with h | h
  · exact absurd (sub_eq_zero.mp (by exact_mod_cast h)) hne
  · exact h

/-- Griffiths Problem 7.8: for two good states `ψ± = α± ψₐ⁰ + β± ψ_b⁰`, normalized and solving
the first-order equations (7.27), (7.29) with energies `E₊ ≠ E₋` (the roots of Eq. (7.33) are
not needed: any pair of distinct first-order energies works):
(a) `⟨ψ₊|ψ₋⟩ = 0`; (b) `⟨ψ₊|H'|ψ₋⟩ = 0`; (c) `⟨ψ±|H'|ψ±⟩ = E±`. -/
theorem problem7_8 {H0 H' : H →ₗ[ℂ] H} (hH' : Quantum.IsHermitian H') {E0 : ℝ} {ψa ψb : H}
    (h : TwoFoldDegenerate H0 E0 ψa ψb) (Ep Em : ℝ)
    (hne : Ep ≠ Em) (α₁ β₁ α₂ β₂ : ℂ)
    (hn1 : conj α₁ * α₁ + conj β₁ * β₁ = 1) (hn2 : conj α₂ * α₂ + conj β₂ * β₂ = 1)
    (e1 : α₁ * ⟪ψa, H' ψa⟫_ℂ + β₁ * ⟪ψa, H' ψb⟫_ℂ = α₁ * Ep)
    (e2 : α₁ * ⟪ψb, H' ψa⟫_ℂ + β₁ * ⟪ψb, H' ψb⟫_ℂ = β₁ * Ep)
    (e3 : α₂ * ⟪ψa, H' ψa⟫_ℂ + β₂ * ⟪ψa, H' ψb⟫_ℂ = α₂ * Em)
    (e4 : α₂ * ⟪ψb, H' ψa⟫_ℂ + β₂ * ⟪ψb, H' ψb⟫_ℂ = β₂ * Em) :
    ⟪α₁ • ψa + β₁ • ψb, α₂ • ψa + β₂ • ψb⟫_ℂ = 0 ∧
    ⟪α₁ • ψa + β₁ • ψb, H' (α₂ • ψa + β₂ • ψb)⟫_ℂ = 0 ∧
    ⟪α₁ • ψa + β₁ • ψb, H' (α₁ • ψa + β₁ • ψb)⟫_ℂ = (Ep : ℂ) ∧
    ⟪α₂ • ψa + β₂ • ψb, H' (α₂ • ψa + β₂ • ψb)⟫_ℂ = (Em : ℂ) := by
  have hWaa : conj ⟪ψa, H' ψa⟫_ℂ = ⟪ψa, H' ψa⟫_ℂ := by
    rw [inner_conj_symm, hH' ψa ψa]
  have hWbb : conj ⟪ψb, H' ψb⟫_ℂ = ⟪ψb, H' ψb⟫_ℂ := by
    rw [inner_conj_symm, hH' ψb ψb]
  have hWab : conj ⟪ψa, H' ψb⟫_ℂ = ⟪ψb, H' ψa⟫_ℂ := by
    rw [inner_conj_symm, hH' ψb ψa]
  have hX := eig_orth_core hWaa hWbb hWab hne α₁ β₁ α₂ β₂ e1 e2 e3 e4
  have hX' : ⟪α₁ • ψa + β₁ • ψb, α₂ • ψa + β₂ • ψb⟫_ℂ = 0 := by
    rw [inner_lin_lin h]; exact hX
  refine ⟨hX', ?_, ?_, ?_⟩
  · rw [mel_lin_lin h]
    linear_combination (conj α₁) * e3 + (conj β₁) * e4 + (Em : ℂ) * hX
  · rw [mel_lin_lin h]
    linear_combination (conj α₁) * e1 + (conj β₁) * e2 + (Ep : ℂ) * hn1
  · rw [mel_lin_lin h]
    linear_combination (conj α₂) * e3 + (conj β₂) * e4 + (Em : ℂ) * hn2

/-- Griffiths Eq. (7.40)–(7.42) and Problem 7.13: for an `n`-fold degenerate level with
orthonormal unperturbed states `ψⱼ⁰` (`j : Fin n`), a good state
`ψ⁰ = ∑ⱼ αⱼ ψⱼ⁰` obeys the first-order equations iff `W α = E¹ α`, where
`Wᵢⱼ = ⟨ψᵢ⁰|H'|ψⱼ⁰⟩`. -/
theorem problem7_13 {n : ℕ} (H0 H' : H →ₗ[ℂ] H) (hH0 : Quantum.IsHermitian H0)
    {E0 E1 : ℝ} (ψ : Fin n → H) (hψ : Orthonormal ℂ ψ)
    (hE : ∀ j, H0 (ψ j) = (E0 : ℂ) • ψ j) (ψ1 : H) (α : Fin n → ℂ)
    (heq : H0 ψ1 + H' (∑ j, α j • ψ j) = (E0 : ℂ) • ψ1 + (E1 : ℂ) • (∑ j, α j • ψ j)) :
    ∀ i, ∑ j, ⟪ψ i, H' (ψ j)⟫_ℂ * α j = (E1 : ℂ) * α i := by
  intro i
  have hortho := (orthonormal_iff_ite).mp hψ
  have hA : ⟪ψ i, H0 ψ1⟫_ℂ = (E0 : ℂ) * ⟪ψ i, ψ1⟫_ℂ := by
    rw [hH0 (ψ i) ψ1, hE i, inner_smul_left, conj_ofReal]
  have h1 : ⟪ψ i, H' (∑ j, α j • ψ j)⟫_ℂ = ∑ j, ⟪ψ i, H' (ψ j)⟫_ℂ * α j := by
    rw [map_sum]
    simp only [map_smul, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 : ⟪ψ i, ∑ j, α j • ψ j⟫_ℂ = α i := by
    simp only [inner_sum, inner_smul_right, hortho, mul_ite, mul_one, mul_zero]
    simp
  have key := congrArg (fun v => ⟪ψ i, v⟫_ℂ) heq
  simp only [inner_add_right, inner_smul_right] at key
  rw [h1, h2, hA] at key
  linear_combination key

/-- Griffiths Section 7.2.2, "Good" states theorem (proof core, Eqs. (7.36)–(7.38)):
if `A` is hermitian with `Aψₐ = μψₐ`, `Aψ_b = νψ_b`, `μ ≠ ν`, and `φ = αψₐ + βψ_b`
is an eigenvector of `A` with eigenvalue `γ` (as the limit `λ → 0` of simultaneous
eigenstates is), then either `φ ∝ ψₐ` with `γ = μ`, or `φ ∝ ψ_b` with `γ = ν`. -/
theorem good_state_dichotomy (A : H →ₗ[ℂ] H) (hA : Quantum.IsHermitian A) {μ ν : ℝ}
    (hμν : μ ≠ ν) {ψa ψb : H} (hna : ⟪ψa, ψa⟫_ℂ = 1) (hnb : ⟪ψb, ψb⟫_ℂ = 1)
    (hab : ⟪ψa, ψb⟫_ℂ = 0) (ha : A ψa = (μ : ℂ) • ψa) (hb : A ψb = (ν : ℂ) • ψb)
    {α β γ : ℂ} (hne : α ≠ 0 ∨ β ≠ 0)
    (hφ : A (α • ψa + β • ψb) = γ • (α • ψa + β • ψb)) :
    (β = 0 ∧ γ = (μ : ℂ)) ∨ (α = 0 ∧ γ = (ν : ℂ)) := by
  have hb0 : ⟪ψb, ψa⟫_ℂ = 0 := inner_eq_zero_symm.mp hab
  have ia : ⟪ψa, α • ψa + β • ψb⟫_ℂ = α := by
    simp only [inner_add_right, inner_smul_right, hna, hab]; ring
  have ib : ⟪ψb, α • ψa + β • ψb⟫_ℂ = β := by
    simp only [inner_add_right, inner_smul_right, hnb, hb0]; ring
  have ea : (γ - μ) * α = 0 := by
    have h1 := hA ψa (α • ψa + β • ψb)
    rw [hφ, ha, inner_smul_right, inner_smul_left, conj_ofReal, ia] at h1
    linear_combination h1
  have eb : (γ - ν) * β = 0 := by
    have h1 := hA ψb (α • ψa + β • ψb)
    rw [hφ, hb, inner_smul_right, inner_smul_left, conj_ofReal, ib] at h1
    linear_combination h1
  by_cases hα : α = 0
  · right
    refine ⟨hα, ?_⟩
    have hβ : β ≠ 0 := hne.resolve_left (not_not.mpr hα)
    rcases mul_eq_zero.mp eb with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hβ
  · left
    have hγ : γ = (μ : ℂ) := by
      rcases mul_eq_zero.mp ea with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hα
    refine ⟨?_, hγ⟩
    have hd : ((μ : ℂ) - (ν : ℂ)) * β = 0 := by
      linear_combination eb + (-β) * hγ
    have hμν' : (μ : ℂ) - (ν : ℂ) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hμν
    rcases mul_eq_zero.mp hd with h | h
    · exact absurd h hμν'
    · exact h

/-- Griffiths Section 7.2.2 (consequence stated after Eq. (7.42)): if `A` is hermitian,
commutes with `H'`, and `Aψₐ = μψₐ`, `Aψ_b = νψ_b` with `μ ≠ ν` real, then the matrix
element `⟨ψₐ|H'|ψ_b⟩` vanishes. Hence `W` is automatically diagonal in the good basis. -/
theorem good_state_W_diag (A H' : H →ₗ[ℂ] H) (hA : Quantum.IsHermitian A)
    (hcomm : ∀ v, A (H' v) = H' (A v)) {μ ν : ℝ} (hμν : μ ≠ ν) {ψa ψb : H}
    (ha : A ψa = (μ : ℂ) • ψa) (hb : A ψb = (ν : ℂ) • ψb) :
    ⟪ψa, H' ψb⟫_ℂ = 0 := by
  have h1 : ⟪A ψa, H' ψb⟫_ℂ = ⟪ψa, A (H' ψb)⟫_ℂ := (hA ψa (H' ψb)).symm
  rw [ha, inner_smul_left, conj_ofReal, hcomm, hb, map_smul, inner_smul_right] at h1
  have hd : ((μ : ℂ) - (ν : ℂ)) * ⟪ψa, H' ψb⟫_ℂ = 0 := by
    linear_combination h1
  have hμν' : (μ : ℂ) - (ν : ℂ) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hμν
  exact (mul_eq_zero.mp hd).resolve_left hμν'

/-! ## Concrete examples: the two-dimensional oscillator (Examples 7.2–7.4) -/

/-- Griffiths Eq. (2.86), `n = 0`: `ψ₀(x) = (κ/π)^{1/4} e^{−κx²/2}` with `κ = mω/ħ`. -/
def osc0 (κ x : ℝ) : ℝ := (κ / Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (-(κ * x ^ 2 / 2))

/-- Griffiths Eq. (2.86), `n = 1`: `ψ₁(x) = √2 (κ/π)^{1/4} √κ x e^{−κx²/2}`. -/
def osc1 (κ x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sqrt κ * (κ / Real.pi) ^ ((1 : ℝ) / 4) * x * Real.exp (-(κ * x ^ 2 / 2))

/-- Griffiths Eq. (7.19): `ψₐ⁰(x,y) = ψ₀(x)ψ₁(y)`. -/
def psiA (κ x y : ℝ) : ℂ := ((osc0 κ x * osc1 κ y : ℝ) : ℂ)

/-- Griffiths Eq. (7.19): `ψ_b⁰(x,y) = ψ₁(x)ψ₀(y)`. -/
def psiB (κ x y : ℝ) : ℂ := ((osc1 κ x * osc0 κ y : ℝ) : ℂ)

/-- Griffiths Eq. (7.20)-(7.22): the rotated-coordinate pointwise identity
`ψ₀(x′)ψ₁(y′) = (−ψₐ⁰ + ψ_b⁰)/√2` with `x′ = (x+y)/√2`, `y′ = (x−y)/√2`. -/
theorem eq7_22_psi01 (κ x y : ℝ) :
    osc0 κ ((x + y) / Real.sqrt 2) * osc1 κ ((x - y) / Real.sqrt 2) =
      (-(osc0 κ x * osc1 κ y) + osc1 κ x * osc0 κ y) / Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hx2 : ((x + y) / Real.sqrt 2) ^ 2 = (x + y) ^ 2 / 2 := by rw [div_pow, h2]
  have hy2 : ((x - y) / Real.sqrt 2) ^ 2 = (x - y) ^ 2 / 2 := by rw [div_pow, h2]
  have hE : Real.exp (-(κ * ((x + y) / Real.sqrt 2) ^ 2 / 2)) *
      Real.exp (-(κ * ((x - y) / Real.sqrt 2) ^ 2 / 2)) =
      Real.exp (-(κ * x ^ 2 / 2)) * Real.exp (-(κ * y ^ 2 / 2)) := by
    rw [hx2, hy2, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hy' : Real.sqrt 2 * ((x - y) / Real.sqrt 2) = x - y := by field_simp
  unfold osc0 osc1
  rw [eq_div_iff hs]
  linear_combination (((κ / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 * Real.sqrt κ * Real.sqrt 2 * (x - y)) * hE
    + (((κ / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 * Real.sqrt κ * Real.sqrt 2 *
        Real.exp (-(κ * ((x + y) / Real.sqrt 2) ^ 2 / 2)) * Real.exp (-(κ * ((x - y) / Real.sqrt 2) ^ 2 / 2))) * hy'

/-- Griffiths Eq. (7.22), second line: `ψ₁(x′)ψ₀(y′) = (ψₐ⁰ + ψ_b⁰)/√2`. -/
theorem eq7_22_psi10 (κ x y : ℝ) :
    osc1 κ ((x + y) / Real.sqrt 2) * osc0 κ ((x - y) / Real.sqrt 2) =
      (osc0 κ x * osc1 κ y + osc1 κ x * osc0 κ y) / Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hx2 : ((x + y) / Real.sqrt 2) ^ 2 = (x + y) ^ 2 / 2 := by rw [div_pow, h2]
  have hy2 : ((x - y) / Real.sqrt 2) ^ 2 = (x - y) ^ 2 / 2 := by rw [div_pow, h2]
  have hE : Real.exp (-(κ * ((x + y) / Real.sqrt 2) ^ 2 / 2)) *
      Real.exp (-(κ * ((x - y) / Real.sqrt 2) ^ 2 / 2)) =
      Real.exp (-(κ * x ^ 2 / 2)) * Real.exp (-(κ * y ^ 2 / 2)) := by
    rw [hx2, hy2, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hx' : Real.sqrt 2 * ((x + y) / Real.sqrt 2) = x + y := by field_simp
  unfold osc0 osc1
  rw [eq_div_iff hs]
  linear_combination (((κ / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 * Real.sqrt κ * Real.sqrt 2 * (x + y)) * hE
    + (((κ / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 * Real.sqrt κ * Real.sqrt 2 *
        Real.exp (-(κ * ((x + y) / Real.sqrt 2) ^ 2 / 2)) * Real.exp (-(κ * ((x - y) / Real.sqrt 2) ^ 2 / 2))) * hx'

/-- Griffiths Example 7.2, rotated coordinates: with `x′ = (x+y)/√2`, `y′ = (x−y)/√2`,
`½mω²(x²+y²) + εmω²xy = ½mω²(1+ε)x′² + ½mω²(1−ε)y′²`, so `H⁰+H'` separates into
oscillators of frequencies `√(1±ε) ω` (Eq. 7.21). -/
theorem example7_2_potential_rotated (m ω ε x y : ℝ) :
    (1 / 2) * m * ω ^ 2 * (x ^ 2 + y ^ 2) + ε * m * ω ^ 2 * x * y =
      (1 / 2) * m * ω ^ 2 * (1 + ε) * ((x + y) / Real.sqrt 2) ^ 2 +
        (1 / 2) * m * ω ^ 2 * (1 - ε) * ((x - y) / Real.sqrt 2) ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, div_pow, h2]
  ring

/-- Griffiths Eq. (7.22), first line, as a limit: the oscillator frequencies of Example 7.2
are `ω± = √(1±ε) ω`, so `κ± = mω±/ħ = κ √(1±ε)`; the state `ψ₀⁺(x′)ψ₁⁻(y′)` tends to
`(−ψₐ⁰ + ψ_b⁰)/√2` as `ε → 0`. (Here `κ > 0` is `mω/ħ`.) -/
theorem example7_2_limit_psi01 {κ : ℝ} (hκ : 0 < κ) (x y : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ => osc0 (κ * Real.sqrt (1 + ε)) ((x + y) / Real.sqrt 2) *
        osc1 (κ * Real.sqrt (1 - ε)) ((x - y) / Real.sqrt 2))
      (nhds 0)
      (nhds ((-(osc0 κ x * osc1 κ y) + osc1 κ x * osc0 κ y) / Real.sqrt 2)) := by
  have hc : ContinuousAt (fun ε : ℝ =>
      osc0 (κ * Real.sqrt (1 + ε)) ((x + y) / Real.sqrt 2) *
        osc1 (κ * Real.sqrt (1 - ε)) ((x - y) / Real.sqrt 2)) 0 := by
    unfold osc0 osc1
    fun_prop (disch := first | positivity | norm_num | exact Or.inr (by norm_num))
  have := hc.tendsto
  simp only [add_zero, sub_zero, Real.sqrt_one, mul_one] at this
  rw [eq7_22_psi01] at this
  exact this

/-- Griffiths Eq. (7.22), second line, as a limit: `ψ₁⁺(x′)ψ₀⁻(y′) → (ψₐ⁰ + ψ_b⁰)/√2`
as `ε → 0`, with `ω± = √(1±ε) ω` as in Example 7.2. -/
theorem example7_2_limit_psi10 {κ : ℝ} (x y : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ => osc1 (κ * Real.sqrt (1 + ε)) ((x + y) / Real.sqrt 2) *
        osc0 (κ * Real.sqrt (1 - ε)) ((x - y) / Real.sqrt 2))
      (nhds 0)
      (nhds ((osc0 κ x * osc1 κ y + osc1 κ x * osc0 κ y) / Real.sqrt 2)) := by
  have hc : ContinuousAt (fun ε : ℝ =>
      osc1 (κ * Real.sqrt (1 + ε)) ((x + y) / Real.sqrt 2) *
        osc0 (κ * Real.sqrt (1 - ε)) ((x - y) / Real.sqrt 2)) 0 := by
    unfold osc0 osc1
    fun_prop (disch := first | positivity | norm_num | exact Or.inr (by norm_num))
  have := hc.tendsto
  simp only [add_zero, sub_zero, Real.sqrt_one, mul_one] at this
  rw [eq7_22_psi10] at this
  exact this

/-- Griffiths Eq. (7.21): exact energies `E_mn = (m + ½)ħω₊ + (n + ½)ħω₋` with
`ω± = √(1±ε) ω` (Example 7.2). -/
def exactE (ħ ω ε : ℝ) (m n : ℕ) : ℝ :=
  ((m : ℝ) + 1 / 2) * ħ * (Real.sqrt (1 + ε) * ω) + ((n : ℝ) + 1 / 2) * ħ * (Real.sqrt (1 - ε) * ω)

/-- Griffiths Example 7.2 / Problem 7.10: the two states that grow out of the degenerate
level `E⁰ = 2ħω` (`(m,n) = (0,1)` and `(1,0)`) have `E_mn(0) = 2ħω` and first-order
slopes `∓ħω/2`, i.e. `E¹ = ±εħω/2` (Eq. 7.34). Stated as derivatives at `ε = 0`. -/
theorem problem7_10_slopes {ħ ω : ℝ} :
    exactE ħ ω 0 0 1 = 2 * ħ * ω ∧ exactE ħ ω 0 1 0 = 2 * ħ * ω ∧
    HasDerivAt (fun ε => exactE ħ ω ε 0 1) (-(ħ * ω / 2)) 0 ∧
    HasDerivAt (fun ε => exactE ħ ω ε 1 0) (ħ * ω / 2) 0 := by
  have hsq : ∀ c : ℝ, HasDerivAt (fun ε : ℝ => Real.sqrt (1 + c * ε)) (c / 2) 0 := by
    intro c
    have h1 : HasDerivAt (fun ε : ℝ => 1 + c * ε) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add 1
    have h2 := h1.sqrt (by norm_num)
    convert h2 using 1
    norm_num
  have hs1 : HasDerivAt (fun ε : ℝ => Real.sqrt (1 + ε)) (1 / 2) 0 := by
    convert hsq 1 using 1
    · funext ε; congr 1; ring
  have hs2 : HasDerivAt (fun ε : ℝ => Real.sqrt (1 - ε)) (-(1 / 2)) 0 := by
    convert hsq (-1) using 1
    · funext ε; congr 1; ring
    · norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [exactE]; ring
  · norm_num [exactE]; ring
  · have hA := (hs1.mul_const ω).const_mul (ħ * (((0 : ℕ) : ℝ) + 1 / 2))
    have hB := (hs2.mul_const ω).const_mul (ħ * (((1 : ℕ) : ℝ) + 1 / 2))
    convert hA.add hB using 1
    · funext ε; simp only [exactE, Pi.add_apply]; ring
    · norm_num; ring
  · have hA := (hs1.mul_const ω).const_mul (ħ * (((1 : ℕ) : ℝ) + 1 / 2))
    have hB := (hs2.mul_const ω).const_mul (ħ * (((0 : ℕ) : ℝ) + 1 / 2))
    convert hA.add hB using 1
    · funext ε; simp only [exactE, Pi.add_apply]; ring
    · norm_num; ring

/-- Griffiths Example 7.4: the reflection `D` about the 45° diagonal, `(Df)(x,y) = f(y,x)`. -/
def swapXY (f : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ := fun x y => f y x

/-- Griffiths Example 7.4: the rotation `R(π)`, `(R f)(x,y) = f(−x,−y)`. -/
def rotPi (f : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ := fun x y => f (-x) (-y)

/-- Griffiths Example 7.4: `D ψₐ⁰ = ψ_b⁰` and `D ψ_b⁰ = ψₐ⁰` (Eq. 7.19 states). -/
theorem example7_4_swap (κ : ℝ) :
    swapXY (psiA κ) = psiB κ ∧ swapXY (psiB κ) = psiA κ := by
  constructor
  · funext x y; simp only [swapXY, psiA, psiB]; push_cast; ring
  · funext x y; simp only [swapXY, psiA, psiB]; push_cast; ring

/-- Griffiths Example 7.4: `D(ψₐ⁰ + ψ_b⁰) = +(ψₐ⁰ + ψ_b⁰)` and
`D(−ψₐ⁰ + ψ_b⁰) = −(−ψₐ⁰ + ψ_b⁰)` (Eq. 7.39): the combinations `ψ±⁰ = ±ψₐ⁰ + ψ_b⁰` are
eigenstates of `D` with eigenvalues `±1`. -/
theorem example7_4_eigen_D (κ : ℝ) :
    swapXY (fun x y => psiA κ x y + psiB κ x y) = (fun x y => psiA κ x y + psiB κ x y) ∧
    swapXY (fun x y => -psiA κ x y + psiB κ x y) = (fun x y => -(-psiA κ x y + psiB κ x y)) := by
  constructor
  · funext x y; simp only [swapXY, psiA, psiB]; push_cast; ring
  · funext x y; simp only [swapXY, psiA, psiB]; push_cast; ring

/-- Griffiths Example 7.4: `R(π) ψₐ⁰ = −ψₐ⁰` and `R(π) ψ_b⁰ = −ψ_b⁰` (parity of the
oscillator profiles: `ψ₀` even, `ψ₁` odd). -/
theorem example7_4_rotPi (κ : ℝ) :
    rotPi (psiA κ) = (fun x y => -psiA κ x y) ∧ rotPi (psiB κ) = (fun x y => -psiB κ x y) := by
  constructor
  · funext x y
    simp only [rotPi, psiA, osc0, osc1]
    rw [neg_sq, neg_sq]
    push_cast
    ring
  · funext x y
    simp only [rotPi, psiB, osc0, osc1]
    rw [neg_sq, neg_sq]
    push_cast
    ring

/-- Griffiths Eq. (7.34) and Example 7.3: the matrix `W = c[[0,1],[1,0]]` with `c = εħω/2`
satisfies `W (1,1) = c (1,1)` and `W (−1,1) = −c (−1,1)`, so `(1,±1)/√2` are the
normalized eigenvectors with eigenvalues `±c`. -/
theorem eq7_34_eigen (c : ℝ) :
    (!![(0 : ℂ), c; c, 0]).mulVec ![1, 1] = (c : ℂ) • ![1, 1] ∧
    (!![(0 : ℂ), c; c, 0]).mulVec ![-1, 1] = (-(c : ℂ)) • ![-1, 1] := by
  constructor
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ## Problem 7.9: a particle on a ring with a "dimple" -/

namespace Problem7_9

/-- Griffiths Problem 7.9(a): `ψₙ(x) = L^{-1/2} e^{2πinx/L}` on the ring. -/
def ringPsi (L : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  ((1 / Real.sqrt L : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (L : ℂ))

/-- The energy `Eₙ = (2/m)(nπħ/L)²` of Problem 7.9(a). -/
def ringEnergy (ħ m L : ℝ) (n : ℤ) : ℝ := (2 / m) * ((n : ℝ) * Real.pi * ħ / L) ^ 2

/-- Derivative of the ring state (auxiliary). -/
theorem ringPsi_hasDerivAt (L : ℝ) (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y => ringPsi L n y)
      (2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ) * ringPsi L n x) x := by
  have h0 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have h1 : HasDerivAt (fun y : ℝ => 2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ) / (L : ℂ))
      (2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ)) x := by
    have := (h0.const_mul (2 * Real.pi * Complex.I * (n : ℂ))).div_const (L : ℂ)
    simpa [mul_one] using this
  have h2 := (h1.cexp).const_mul ((1 / Real.sqrt L : ℝ) : ℂ)
  unfold ringPsi
  refine h2.congr_deriv ?_
  ring

/-- Griffiths Problem 7.9(a): `ψₙ` solves `−(ħ²/2m) ψₙ'' = Eₙ ψₙ` with `Eₙ = (2/m)(nπħ/L)²`. -/
theorem problem7_9a_eigen {ħ m L : ℝ} (hm : m ≠ 0) (n : ℤ) (x : ℝ) :
    -(ħ : ℂ) ^ 2 / (2 * (m : ℂ)) * deriv (deriv (fun y => ringPsi L n y)) x =
      (ringEnergy ħ m L n : ℂ) * ringPsi L n x := by
  have hd : deriv (fun y => ringPsi L n y) = fun y =>
      2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ) * ringPsi L n y := by
    funext y; exact (ringPsi_hasDerivAt L n y).deriv
  have h2 := ((ringPsi_hasDerivAt L n x).const_mul (2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ)))
  rw [hd, h2.deriv]
  have key : (2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ)) *
      ((2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ)) * ringPsi L n x) =
      -((2 * Real.pi * (n : ℂ) / (L : ℂ)) ^ 2) * ringPsi L n x := by
    linear_combination ((2 * Real.pi * (n : ℂ) / (L : ℂ)) ^ 2 * ringPsi L n x) * Complex.I_sq
  rw [key]
  unfold ringEnergy
  push_cast
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  field_simp

/-- Griffiths Problem 7.9(b), the diagonal element (extension of the limits to `±∞`, as the
hint instructs): `∫ (−V₀ e^{−x²/a²}) dx = −V₀ a √π`, so `Wₙₙ = (1/L)·(−V₀ a √π)`. -/
theorem problem7_9b_gauss {V0 a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, -V0 * Real.exp (-(x ^ 2 / a ^ 2)) = -V0 * (a * Real.sqrt Real.pi) := by
  have h := integral_gaussian (1 / a ^ 2)
  have hc : ∀ x : ℝ, -V0 * Real.exp (-(x ^ 2 / a ^ 2)) = -V0 * Real.exp (-(1 / a ^ 2) * x ^ 2) := by
    intro x; congr 2; ring
  simp only [hc]
  rw [MeasureTheory.integral_const_mul, h]
  congr 1
  rw [show Real.pi / (1 / a ^ 2) = (a * Real.sqrt Real.pi) ^ 2 by
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; field_simp]
  rw [Real.sqrt_sq (by positivity)]

/-- Griffiths Problem 7.9(c): with `Wₙₙ = W₋ₙ,₋ₙ = w` and `Wₙ,₋ₙ = c` (real), the vectors
`(1, ±1)/√2` (i.e. `ψ± = (ψₙ ± ψ₋ₙ)/√2`, Eq. 7.27) are eigenvectors with first-order
energies `w ± c`; so `⟨ψ±|H'|ψ±⟩ = w ± c` (Eq. 7.9 applies to these good states). -/
theorem problem7_9c (w c : ℝ) :
    (!![(w : ℂ), (c : ℂ); (c : ℂ), (w : ℂ)]).mulVec ![1, 1] = ((w + c : ℝ) : ℂ) • ![1, 1] ∧
    (!![(w : ℂ), (c : ℂ); (c : ℂ), (w : ℂ)]).mulVec ![1, -1] = ((w - c : ℝ) : ℂ) • ![1, -1] := by
  constructor
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Griffiths Problem 7.9(d): the reflection `P` (`x ↦ −x`) maps `ψₙ ↦ ψ₋ₙ`; hence
`ψₙ ± ψ₋ₙ` are its eigenstates with eigenvalues `±1`. Since the even potential `H'`
commutes with `P`, these are the simultaneous eigenstates of `H⁰` and `P`. -/
theorem problem7_9d_parity (L : ℝ) (n : ℤ) :
    (fun x => ringPsi L n (-x)) = ringPsi L (-n) ∧
    (fun x => ringPsi L n (-x) + ringPsi L (-n) (-x)) = (fun x => ringPsi L n x + ringPsi L (-n) x) ∧
    (fun x => ringPsi L n (-x) - ringPsi L (-n) (-x)) = (fun x => -(ringPsi L n x - ringPsi L (-n) x)) := by
  have h1 : (fun x => ringPsi L n (-x)) = ringPsi L (-n) := by
    funext x; unfold ringPsi; congr 2; push_cast; ring
  have h2 : ∀ x, ringPsi L (-n) (-x) = ringPsi L n x := by
    intro x; unfold ringPsi; congr 2; push_cast; ring
  have h1x : ∀ x, ringPsi L n (-x) = ringPsi L (-n) x := fun x => congrFun h1 x
  refine ⟨h1, ?_, ?_⟩
  · funext x; rw [h1x x, h2 x, add_comm]
  · funext x; rw [h1x x, h2 x]; ring

/-- Griffiths Problem 7.9(d): the perturbation `H' = −V₀ e^{−x²/a²}` is even, so it
commutes with the reflection `P`. -/
theorem problem7_9d_even (V0 a : ℝ) :
    ∀ x : ℝ, -V0 * Real.exp (-((-x) ^ 2 / a ^ 2)) = -V0 * Real.exp (-(x ^ 2 / a ^ 2)) := by
  intro x; rw [neg_sq]

end Problem7_9

/-! ## Problem 7.12: a three-state system -/

namespace Problem7_12

/-- The Hamiltonian of Problem 7.12, `H = V₀ [[1−ε, 0, 0],[0, 1, ε],[0, ε, 2]]`. -/
def Hmat (V0 ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  V0 • !![1 - ε, 0, 0; 0, 1, ε; 0, ε, 2]

/-- Problem 7.12(a),(b): the state `(1,0,0)` is an exact eigenvector with eigenvalue `V₀(1−ε)`. -/
theorem eigen_e1 (V0 ε : ℝ) :
    (Hmat V0 ε).mulVec ![1, 0, 0] = (V0 * (1 - ε)) • ![1, 0, 0] := by
  ext i; fin_cases i <;> simp [Hmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Problem 7.12(b): for `t² − t − ε² = 0`, `(0, ε, t)` is an exact eigenvector of `H` with
eigenvalue `V₀(1 + t)`; with `t± = (1 ± √(1+4ε²))/2` these give the two exact eigenvalues
`V₀(3 ± √(1+4ε²))/2`. -/
theorem eigen_block (V0 ε t : ℝ) (ht : t ^ 2 - t - ε ^ 2 = 0) :
    (Hmat V0 ε).mulVec ![0, ε, t] = (V0 * (1 + t)) • ![0, ε, t] := by
  ext i; fin_cases i
  · simp [Hmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [Hmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · simp [Hmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linear_combination (-V0) * ht

/-- Auxiliary: two-sided bound for `s = √(1+4ε²)`, `|ε| ≤ 1`. -/
theorem sqrt_bounds {ε : ℝ} (hε : ε ^ 2 ≤ 1) :
    1 + 2 * ε ^ 2 - 2 * ε ^ 4 ≤ Real.sqrt (1 + 4 * ε ^ 2) ∧
      Real.sqrt (1 + 4 * ε ^ 2) ≤ 1 + 2 * ε ^ 2 := by
  have hD : (0 : ℝ) ≤ 1 + 4 * ε ^ 2 := by positivity
  have hs2 : Real.sqrt (1 + 4 * ε ^ 2) ^ 2 = 1 + 4 * ε ^ 2 := Real.sq_sqrt hD
  have hs0 : 0 ≤ Real.sqrt (1 + 4 * ε ^ 2) := Real.sqrt_nonneg _
  constructor
  · by_contra h
    push_neg at h
    have hq0 : 0 ≤ 1 + 2 * ε ^ 2 - 2 * ε ^ 4 := by nlinarith [sq_nonneg ε]
    have : (1 + 2 * ε ^ 2 - 2 * ε ^ 4) ^ 2 > Real.sqrt (1 + 4 * ε ^ 2) ^ 2 := by
      nlinarith
    nlinarith [sq_nonneg ε, mul_nonneg (pow_nonneg (sq_nonneg ε) 3) (by nlinarith : (0:ℝ) ≤ 2 - ε ^ 2)]
  · nlinarith [sq_nonneg ε, sq_nonneg (ε ^ 2)]

/-- Problem 7.12(b): the exact eigenvalues `λ₋ = V₀(3 − s)/2` and `λ₊ = V₀(3 + s)/2`,
`s = √(1+4ε²)`, satisfy, for `|ε| ≤ 1`:
`0 ≤ λ₋ − V₀(1 − ε²) ≤ V₀ε⁴` and `−V₀ε⁴ ≤ λ₊ − V₀(2 + ε²) ≤ 0`, i.e. they agree with
the second-order expansions `V₀(1 − ε²)` and `V₀(2 + ε²)` up to `O(ε⁴)`. -/
theorem problem7_12b_expansion {V0 ε : ℝ} (hV : 0 ≤ V0) (hε : ε ^ 2 ≤ 1) :
    0 ≤ V0 * ((3 - Real.sqrt (1 + 4 * ε ^ 2)) / 2) - V0 * (1 - ε ^ 2) ∧
    V0 * ((3 - Real.sqrt (1 + 4 * ε ^ 2)) / 2) - V0 * (1 - ε ^ 2) ≤ V0 * ε ^ 4 ∧
    -(V0 * ε ^ 4) ≤ V0 * ((3 + Real.sqrt (1 + 4 * ε ^ 2)) / 2) - V0 * (2 + ε ^ 2) ∧
    V0 * ((3 + Real.sqrt (1 + 4 * ε ^ 2)) / 2) - V0 * (2 + ε ^ 2) ≤ 0 := by
  obtain ⟨hlo, hhi⟩ := sqrt_bounds hε
  have h4 : 0 ≤ V0 * ε ^ 4 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- Problem 7.12(b): the exact eigenvectors `(0, ε, t±)` with `t± = (1 ∓ s)/2`, i.e.
`λ = V₀(1 + t)`, are `(0,ε,t)` for `t² − t − ε² = 0` (which `t±` satisfy). -/
theorem problem7_12b_exact (V0 ε : ℝ) :
    (Hmat V0 ε).mulVec ![0, ε, (1 - Real.sqrt (1 + 4 * ε ^ 2)) / 2] =
      (V0 * (1 + (1 - Real.sqrt (1 + 4 * ε ^ 2)) / 2)) • ![0, ε, (1 - Real.sqrt (1 + 4 * ε ^ 2)) / 2] ∧
    (Hmat V0 ε).mulVec ![0, ε, (1 + Real.sqrt (1 + 4 * ε ^ 2)) / 2] =
      (V0 * (1 + (1 + Real.sqrt (1 + 4 * ε ^ 2)) / 2)) • ![0, ε, (1 + Real.sqrt (1 + 4 * ε ^ 2)) / 2] := by
  have hs2 : Real.sqrt (1 + 4 * ε ^ 2) ^ 2 = 1 + 4 * ε ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · apply eigen_block
    linear_combination hs2 / 4
  · apply eigen_block
    linear_combination hs2 / 4

/-- Problem 7.12(c): the matrix element coupling the nondegenerate state `e₃` (energy `2V₀`)
to `e₂` (energy `V₀`) is `V₀ε`; the second-order shift is `|V₀ε|²/(2V₀ − V₀) = V₀ε²`,
matching the exact `λ₊ ≈ V₀(2 + ε²)`. -/
theorem problem7_12c_second_order {V0 ε : ℝ} (hV : V0 ≠ 0) :
    (V0 * ε) ^ 2 / (2 * V0 - V0) = V0 * ε ^ 2 := by
  have : 2 * V0 - V0 ≠ 0 := by intro h; apply hV; linarith
  field_simp
  ring

/-- Problem 7.12(c),(d): the perturbation `H' = H(ε) − H(0)` has matrix elements
`H'₁₁ = −V₀ε` and `H'₂₂ = H'₁₂ = H'₃₃ = 0`, `H'₂₃ = V₀ε` (first-order degenerate block
`W = diag(−V₀ε, 0)` on `{e₁, e₂}`). -/
theorem problem7_12d_matrix (V0 ε : ℝ) :
    (Hmat V0 ε - Hmat V0 0) 0 0 = -(V0 * ε) ∧ (Hmat V0 ε - Hmat V0 0) 1 1 = 0 ∧
    (Hmat V0 ε - Hmat V0 0) 0 1 = 0 ∧ (Hmat V0 ε - Hmat V0 0) 2 2 = 0 ∧
    (Hmat V0 ε - Hmat V0 0) 1 2 = V0 * ε := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Hmat] <;> ring

/-- Problem 7.12(d): the first-order corrections to the two degenerate levels `V₀` are the
eigenvalues `−V₀ε` and `0` of `W = diag(−V₀ε, 0)`: the exact `λ₋` deviates from `V₀` by at
most `2V₀ε²` (no first-order term), and `V₀(1−ε)` has slope `−V₀`. -/
theorem problem7_12d_first_order {V0 ε : ℝ} (hV : 0 ≤ V0) (hε : ε ^ 2 ≤ 1) :
    |V0 * ((3 - Real.sqrt (1 + 4 * ε ^ 2)) / 2) - V0| ≤ 2 * V0 * ε ^ 2 := by
  obtain ⟨h1, h2, _, _⟩ := problem7_12b_expansion hV hε
  have h4 : ε ^ 4 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h4 hV, sq_nonneg ε]

end Problem7_12

/-- Griffiths Example 7.3, statement only (proof needs the Gaussian second moment
`∫x² e^{−κx²} = √π/(2κ^{3/2})`, whose FTC proof needs limit bookkeeping not yet written).
The off-diagonal element `W_ab = εmω² · (∫ψ₀ x ψ₁ dx)(∫ψ₁ y ψ₀ dy)` of Eq. (7.27)-(7.30),
with `κ = mω/ħ`, equals `εħω/2`. The positivity hypotheses are the physical setting
(`κ > 0` is needed: for `κ ≤ 0` the printed statement is false). -/
def example7_3_Wab_statement (ħ m ω ε : ℝ) (_hħ : 0 < ħ) (_hm : 0 < m) (_hω : 0 < ω) : Prop :=
  ε * m * ω ^ 2 * (∫ x : ℝ, osc0 (m * ω / ħ) x * x * osc1 (m * ω / ħ) x) *
      (∫ y : ℝ, osc1 (m * ω / ħ) y * y * osc0 (m * ω / ħ) y) = ε * ħ * ω / 2

/-- Griffiths Problem 7.9(b), statement only (the off-diagonal element `⟨ψₙ|H'|ψ₋ₙ⟩`, with the
Gaussian Fourier integral extended to `ℝ` as the hint instructs; the closed form
`∫ e^{−ikx} e^{−x²/a²} dx = a√π e^{−k²a²/4}` is not proved here). -/
def problem7_9b_offdiag_statement (V0 a L : ℝ) (n : ℤ) : Prop :=
  (∫ x : ℝ, ((-V0 * Real.exp (-(x ^ 2 / a ^ 2)) : ℝ) : ℂ) *
      Complex.exp (-(4 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (L : ℂ))) / (L : ℂ)) =
    ((-(V0 * a * Real.sqrt Real.pi / L) * Real.exp (-((2 * Real.pi * n * a / L) ^ 2)) : ℝ) : ℂ)

/-! ## Problem 7.11: delta-function bump in the infinite cubical well -/

namespace Problem7_11

/-- Stationary states of the infinite cubical well (Problem 4.2):
`ψ_{nx ny nz}(x,y,z) = (2/a)^{3/2} sin(nxπx/a) sin(nyπy/a) sin(nzπz/a)`. -/
def cube (a : ℝ) (nx ny nz : ℕ) (x y z : ℝ) : ℝ :=
  (2 / a) * Real.sqrt (2 / a) * Real.sin (nx * Real.pi * x / a) *
    Real.sin (ny * Real.pi * y / a) * Real.sin (nz * Real.pi * z / a)

/-- Matrix element `⟨φ|H'|ψ⟩` for `H' = a³V₀ δ(x−a/4)δ(y−a/2)δ(z−3a/4)`: by the sifting
property of the delta functions, `⟨φ|H'|ψ⟩ = a³V₀ φ(p) ψ(p)` with `p = (a/4, a/2, 3a/4)`. -/
def deltaME (a V0 : ℝ) (φ ψ : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  a ^ 3 * V0 * φ (1 / 4 * a) (1 / 2 * a) (3 / 4 * a) * ψ (1 / 4 * a) (1 / 2 * a) (3 / 4 * a)

/-- Auxiliary: the sine arguments at `p` reduce to `kπc` with `c ∈ {1/4, 1/2, 3/4}`. -/
theorem sin_arg (a : ℝ) (ha : a ≠ 0) (k : ℕ) (c : ℝ) :
    Real.sin (k * Real.pi * (c * a) / a) = Real.sin (k * Real.pi * c) := by
  congr 1
  field_simp

/-- Auxiliary: the sine values needed at the point `p`. -/
theorem sin_values :
    Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 ∧ Real.sin (Real.pi / 2) = 1 ∧
    Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 ∧ Real.sin Real.pi = 0 ∧
    Real.sin (3 * Real.pi / 2) = -1 := by
  refine ⟨Real.sin_pi_div_four, Real.sin_pi_div_two, ?_, Real.sin_pi, ?_⟩
  · rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  · rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]

/-- Value of the eigenfunctions at the bump: `ψ(p) = g · sin(nxπ/4) sin(nyπ/2) sin(nz·3π/4)`
with `g = (2/a)^{3/2}`. -/
theorem cube_at_p {a : ℝ} (ha : a ≠ 0) (nx ny nz : ℕ) :
    cube a nx ny nz (1 / 4 * a) (1 / 2 * a) (3 / 4 * a) =
      (2 / a) * Real.sqrt (2 / a) * Real.sin (nx * Real.pi * (1 / 4)) *
        Real.sin (ny * Real.pi * (1 / 2)) * Real.sin (nz * Real.pi * (3 / 4)) := by
  unfold cube
  rw [sin_arg a ha, sin_arg a ha, sin_arg a ha]

/-- The squared prefactor: `g² = (2/a)³ · a³ / a³`, i.e. `g² = 8/a³`. -/
theorem g_sq {a : ℝ} (ha : 0 < a) : ((2 / a) * Real.sqrt (2 / a)) ^ 2 = 8 / a ^ 3 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- Griffiths Problem 7.11: the ground state `ψ₁₁₁` has first-order correction `E¹ = 2V₀`. -/
theorem problem7_11_ground {a V0 : ℝ} (ha : 0 < a) :
    deltaME a V0 (cube a 1 1 1) (cube a 1 1 1) = 2 * V0 := by
  obtain ⟨s1, s2, s3, -, -⟩ := sin_values
  unfold deltaME
  rw [cube_at_p ha.ne']
  have e1 : ((1 : ℕ) : ℝ) * Real.pi * (1 / 4) = Real.pi / 4 := by push_cast; ring
  have e2 : ((1 : ℕ) : ℝ) * Real.pi * (1 / 2) = Real.pi / 2 := by push_cast; ring
  have e3 : ((1 : ℕ) : ℝ) * Real.pi * (3 / 4) = 3 * Real.pi / 4 := by push_cast; ring
  rw [e1, e2, e3, s1, s2, s3]
  have hg := g_sq ha
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  linear_combination (a ^ 3 * V0 * (Real.sqrt 2 ^ 2) ^ 2 / 16) * hg + (V0 * (Real.sqrt 2 ^ 2 + 2) / 2) * h2
    + (V0 * (Real.sqrt 2 ^ 2) ^ 2 / 2 * ((a * a⁻¹) ^ 2 + a * a⁻¹ + 1)) * hinv

/-- Problem 7.11, excited states: `ψ₂₁₁(p) = g√2/2`, `ψ₁₂₁(p) = 0`, `ψ₁₁₂(p) = −g√2/2`. -/
theorem excited_at_p {a : ℝ} (ha : 0 < a) :
    cube a 2 1 1 (1 / 4 * a) (1 / 2 * a) (3 / 4 * a) = (2 / a) * Real.sqrt (2 / a) * (Real.sqrt 2 / 2) ∧
    cube a 1 2 1 (1 / 4 * a) (1 / 2 * a) (3 / 4 * a) = 0 ∧
    cube a 1 1 2 (1 / 4 * a) (1 / 2 * a) (3 / 4 * a) = -((2 / a) * Real.sqrt (2 / a) * (Real.sqrt 2 / 2)) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := sin_values
  have e1 : ((2 : ℕ) : ℝ) * Real.pi * (1 / 4) = Real.pi / 2 := by push_cast; ring
  have e2 : ((1 : ℕ) : ℝ) * Real.pi * (1 / 2) = Real.pi / 2 := by push_cast; ring
  have e3 : ((1 : ℕ) : ℝ) * Real.pi * (3 / 4) = 3 * Real.pi / 4 := by push_cast; ring
  have f1 : ((1 : ℕ) : ℝ) * Real.pi * (1 / 4) = Real.pi / 4 := by push_cast; ring
  have f2 : ((2 : ℕ) : ℝ) * Real.pi * (1 / 2) = Real.pi := by push_cast; ring
  have f3 : ((2 : ℕ) : ℝ) * Real.pi * (3 / 4) = 3 * Real.pi / 2 := by push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [cube_at_p ha.ne', e1, e2, e3, s2, s3]
    ring
  · rw [cube_at_p ha.ne', f1, f2, e3, s1, s3, s4]
    ring
  · rw [cube_at_p ha.ne', f1, e2, f3, s1, s2, s5]
    ring

/-- Problem 7.11, excited-state matrix: the entries `⟨ψᵢ|H'|ψⱼ⟩` in the basis
`(ψ₂₁₁, ψ₁₂₁, ψ₁₁₂)` are `4V₀ [[1,0,−1],[0,0,0],[−1,0,1]]`. -/
theorem excited_matrix {a V0 : ℝ} (ha : 0 < a) :
    deltaME a V0 (cube a 2 1 1) (cube a 2 1 1) = 4 * V0 ∧
    deltaME a V0 (cube a 2 1 1) (cube a 1 1 2) = -(4 * V0) ∧
    deltaME a V0 (cube a 1 1 2) (cube a 1 1 2) = 4 * V0 ∧
    deltaME a V0 (cube a 1 2 1) (cube a 2 1 1) = 0 ∧
    deltaME a V0 (cube a 1 2 1) (cube a 1 1 2) = 0 ∧
    deltaME a V0 (cube a 1 2 1) (cube a 1 2 1) = 0 := by
  obtain ⟨p1, p2, p3⟩ := excited_at_p ha
  have hg := g_sq ha
  have hx : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha.ne'
  unfold deltaME
  rw [p1, p2, p3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : a ^ 3 * V0 * ((2 / a) * Real.sqrt (2 / a) * (Real.sqrt 2 / 2)) *
        ((2 / a) * Real.sqrt (2 / a) * (Real.sqrt 2 / 2)) =
        a ^ 3 * V0 * ((2 / a) * Real.sqrt (2 / a)) ^ 2 * (Real.sqrt 2 / 2) ^ 2 := by ring
    rw [e, hg, hx]
    field_simp
    ring
  · have e : a ^ 3 * V0 * ((2 / a) * Real.sqrt (2 / a) * (Real.sqrt 2 / 2)) *
        (-((2 / a) * Real.sqrt (2 / a) * (Real.sqrt 2 / 2))) =
        -(a ^ 3 * V0 * ((2 / a) * Real.sqrt (2 / a)) ^ 2 * (Real.sqrt 2 / 2) ^ 2) := by ring
    rw [e, hg, hx]
    field_simp
    ring
  · have e : a ^ 3 * V0 * (-((2 / a) * Real.sqrt (2 / a) * (Real.sqrt 2 / 2))) *
        (-((2 / a) * Real.sqrt (2 / a) * (Real.sqrt 2 / 2))) =
        a ^ 3 * V0 * ((2 / a) * Real.sqrt (2 / a)) ^ 2 * (Real.sqrt 2 / 2) ^ 2 := by ring
    rw [e, hg, hx]
    field_simp
    ring
  · ring
  · ring
  · ring

/-- Problem 7.11, excited states: in the basis `(ψ₂₁₁, ψ₁₂₁, ψ₁₁₂)` the matrix
`W = 4V₀ [[1,0,−1],[0,0,0],[−1,0,1]]` has eigenvalues `8V₀, 0, 0`: the good states are
`(ψ₂₁₁ − ψ₁₁₂)/√2` (energy `8V₀`), `ψ₁₂₁` and `(ψ₂₁₁ + ψ₁₁₂)/√2` (energy `0`). -/
theorem excited_eigen (V0 : ℝ) :
    (!![4 * V0, 0, -(4 * V0); 0, 0, 0; -(4 * V0), 0, 4 * V0]).mulVec ![1, 0, -1] =
        (8 * V0) • ![1, 0, -1] ∧
    (!![4 * V0, 0, -(4 * V0); 0, 0, 0; -(4 * V0), 0, 4 * V0]).mulVec ![0, 1, 0] = 0 ∧
    (!![4 * V0, 0, -(4 * V0); 0, 0, 0; -(4 * V0), 0, 4 * V0]).mulVec ![1, 0, 1] = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

end Problem7_11

end Griffiths.Ch7
