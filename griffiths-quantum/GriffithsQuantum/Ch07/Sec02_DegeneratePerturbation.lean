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

/-- Griffiths Eq. (7.23): the normalized combinations `ψ₊ = (ψₐ + ψ_b)/√2` and
`ψ₋ = (ψ_b − ψₐ)/√2` are orthonormal, given the orthonormality of `ψₐ⁰, ψ_b⁰`. -/
theorem eq7_23_orthonormal {H0 : H →ₗ[ℂ] H} {E0 : ℝ} {ψa ψb : H}
    (h : TwoFoldDegenerate H0 E0 ψa ψb) :
    ⟪((Real.sqrt 2 / 2 : ℝ) : ℂ) • ψa + ((Real.sqrt 2 / 2 : ℝ) : ℂ) • ψb,
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • ψa + ((Real.sqrt 2 / 2 : ℝ) : ℂ) • ψb⟫_ℂ = 1 ∧
    ⟪(-((Real.sqrt 2 / 2 : ℝ) : ℂ)) • ψa + ((Real.sqrt 2 / 2 : ℝ) : ℂ) • ψb,
      (-((Real.sqrt 2 / 2 : ℝ) : ℂ)) • ψa + ((Real.sqrt 2 / 2 : ℝ) : ℂ) • ψb⟫_ℂ = 1 ∧
    ⟪((Real.sqrt 2 / 2 : ℝ) : ℂ) • ψa + ((Real.sqrt 2 / 2 : ℝ) : ℂ) • ψb,
      (-((Real.sqrt 2 / 2 : ℝ) : ℂ)) • ψa + ((Real.sqrt 2 / 2 : ℝ) : ℂ) • ψb⟫_ℂ = 0 := by
  have hr2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hrc : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, hr2]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_lin_lin h, Complex.conj_ofReal]
    linear_combination 2 * hrc
  · rw [inner_lin_lin h, map_neg, Complex.conj_ofReal]
    linear_combination 2 * hrc
  · rw [inner_lin_lin h, Complex.conj_ofReal]
    ring

/-- Griffiths Eqs. (7.26)–(7.29): the order-`λ` Schrödinger equation
`H⁰ψ¹ + H'ψ⁰ = E⁰ψ¹ + E¹ψ⁰`, with `ψ⁰ = α ψₐ⁰ + β ψ_b⁰`, implies
`α Wₐₐ + β Wₐ_b = α E¹` and `α W_bₐ + β W_bb = β E¹`, where
`W_ij = ⟨ψᵢ⁰|H'|ψⱼ⁰⟩` (`H⁰` hermitian). Eq. (7.26) is taken as the hypothesis `heq`;
the λ-expansion (Eqs. 7.24–7.25) that produces it is not formalised here. -/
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

/-- Griffiths Eqs. (7.31)–(7.32), the key step after Eq. (7.33): a nontrivial solution
`(α,β) ≠ 0` of `W (α,β)ᵀ = E¹ (α,β)ᵀ` for `W = [[Wₐₐ, Wₐ_b],[W_bₐ, W_bb]]` (hermitian,
`W_bₐ = conj Wₐ_b`) exists iff `det(W − E¹·1) = 0`, i.e. `(Wₐₐ−E)(W_bb−E) − Wₐ_b conj Wₐ_b = 0`. -/
theorem eigenvalue_iff_charpoly (Waa Wab Wbb E : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (!![Waa, Wab; conj Wab, Wbb]).mulVec v = E • v) ↔
      (Waa - E) * (Wbb - E) - Wab * conj Wab = 0 := by
  have hM : ∀ v : Fin 2 → ℂ, (!![Waa, Wab; conj Wab, Wbb]).mulVec v = E • v ↔
      (!![Waa - E, Wab; conj Wab, Wbb - E]).mulVec v = 0 := by
    intro v
    rw [← sub_eq_zero]
    congr! 1
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hdet : (!![Waa - E, Wab; conj Wab, Wbb - E]).det = (Waa - E) * (Wbb - E) - Wab * conj Wab := by
    rw [Matrix.det_fin_two_of]
  constructor
  · rintro ⟨v, hv, hW⟩
    rw [← hdet]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, (hM v).mp hW⟩
  · intro h
    rw [← hdet] at h
    obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    exact ⟨v, hv, (hM v).mpr hz⟩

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

/-- Griffiths Section 7.2.2, "Good" states theorem (algebraic core, Eqs. (7.36)–(7.38)):
if `A` is hermitian with `Aψₐ = μψₐ`, `Aψ_b = νψ_b`, `μ ≠ ν`, and `φ = αψₐ + βψ_b ≠ 0`
is an eigenvector of `A` with eigenvalue `γ`, then either `φ ∝ ψₐ` with `γ = μ`, or
`φ ∝ ψ_b` with `γ = ν`. The hypothesis `hφ` is the conclusion of the `λ → 0` limit; the
limit version, which derives it from a family of simultaneous eigenstates, is
`good_state_limit`. -/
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

/-- Griffiths Section 7.2.2, "Good" states theorem, limit form (Eqs. (7.36)–(7.38)): let
`ψ : ℝ → H` be a family of exact eigenstates of `A` with a common eigenvalue `γ`
(`Aψ(λ) = γψ(λ)` for every `λ`), converging to `φ = αψₐ + βψ_b` as `λ → 0`, where
`Aψₐ = μψₐ`, `Aψ_b = νψ_b`, `μ ≠ ν`, and `φ ≠ 0`. Then `φ ∝ ψₐ` with `γ = μ`, or
`φ ∝ ψ_b` with `γ = ν`. The eigen-equation `(γ−μ)⟪ψₐ,ψ(λ)⟫ = 0` holds for every `λ`;
passing to the limit (`Filter.Tendsto.inner`, `tendsto_nhds_unique`) gives `(γ−μ)α = 0`
and `(γ−ν)β = 0`. -/
theorem good_state_limit (A : H →ₗ[ℂ] H) (hA : Quantum.IsHermitian A) {μ ν : ℝ}
    (hμν : μ ≠ ν) {ψa ψb : H} (hna : ⟪ψa, ψa⟫_ℂ = 1) (hnb : ⟪ψb, ψb⟫_ℂ = 1)
    (hab : ⟪ψa, ψb⟫_ℂ = 0) (ha : A ψa = (μ : ℂ) • ψa) (hb : A ψb = (ν : ℂ) • ψb)
    {α β γ : ℂ} (hne : α ≠ 0 ∨ β ≠ 0)
    (ψ : ℝ → H) (hψ : ∀ lam, A (ψ lam) = γ • ψ lam)
    (hlim : Filter.Tendsto ψ (nhds 0) (nhds (α • ψa + β • ψb))) :
    (β = 0 ∧ γ = (μ : ℂ)) ∨ (α = 0 ∧ γ = (ν : ℂ)) := by
  have hb0 : ⟪ψb, ψa⟫_ℂ = 0 := inner_eq_zero_symm.mp hab
  have ia : ⟪ψa, α • ψa + β • ψb⟫_ℂ = α := by
    simp only [inner_add_right, inner_smul_right, hna, hab]; ring
  have ib : ⟪ψb, α • ψa + β • ψb⟫_ℂ = β := by
    simp only [inner_add_right, inner_smul_right, hnb, hb0]; ring
  -- eigen-equation for each λ: (γ − μ)⟪ψₐ, ψ(λ)⟫ = 0 and (γ − ν)⟪ψ_b, ψ(λ)⟫ = 0
  have ea_lam : ∀ lam, (γ - μ) * ⟪ψa, ψ lam⟫_ℂ = 0 := by
    intro lam
    have h1 := hA ψa (ψ lam)
    rw [hψ lam, ha, inner_smul_right, inner_smul_left, conj_ofReal] at h1
    linear_combination h1
  have eb_lam : ∀ lam, (γ - ν) * ⟪ψb, ψ lam⟫_ℂ = 0 := by
    intro lam
    have h1 := hA ψb (ψ lam)
    rw [hψ lam, hb, inner_smul_right, inner_smul_left, conj_ofReal] at h1
    linear_combination h1
  -- pass to the limit λ → 0
  have ea_lim : (γ - μ) * ⟪ψa, α • ψa + β • ψb⟫_ℂ = 0 := by
    have ht : Filter.Tendsto (fun lam => (γ - μ) * ⟪ψa, ψ lam⟫_ℂ) (nhds 0)
        (nhds ((γ - μ) * ⟪ψa, α • ψa + β • ψb⟫_ℂ)) :=
      tendsto_const_nhds.inner hlim |>.const_mul _
    have hc : Filter.Tendsto (fun lam => (γ - μ) * ⟪ψa, ψ lam⟫_ℂ) (nhds 0) (nhds 0) := by
      simp only [ea_lam]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht hc
  have eb_lim : (γ - ν) * ⟪ψb, α • ψa + β • ψb⟫_ℂ = 0 := by
    have ht : Filter.Tendsto (fun lam => (γ - ν) * ⟪ψb, ψ lam⟫_ℂ) (nhds 0)
        (nhds ((γ - ν) * ⟪ψb, α • ψa + β • ψb⟫_ℂ)) :=
      tendsto_const_nhds.inner hlim |>.const_mul _
    have hc : Filter.Tendsto (fun lam => (γ - ν) * ⟪ψb, ψ lam⟫_ℂ) (nhds 0) (nhds 0) := by
      simp only [eb_lam]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht hc
  rw [ia] at ea_lim
  rw [ib] at eb_lim
  by_cases hα : α = 0
  · right
    refine ⟨hα, ?_⟩
    have hβ : β ≠ 0 := hne.resolve_left (not_not.mpr hα)
    rcases mul_eq_zero.mp eb_lim with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hβ
  · left
    have hγ : γ = (μ : ℂ) := by
      rcases mul_eq_zero.mp ea_lim with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hα
    refine ⟨?_, hγ⟩
    have hd : ((μ : ℂ) - (ν : ℂ)) * β = 0 := by
      linear_combination eb_lim + (-β) * hγ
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

/-- Griffiths Example 7.2, rotated-coordinate pointwise identity `ψ₀(x′)ψ₁(y′) = (−ψₐ⁰ + ψ_b⁰)/√2`
with `x′ = (x+y)/√2`, `y′ = (x−y)/√2` (the unnumbered display preceding Eq. (7.22), first line). -/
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

/-- Griffiths Example 7.2, rotated coordinates, POTENTIAL PART ONLY: with `x′ = (x+y)/√2`,
`y′ = (x−y)/√2`, `½mω²(x²+y²) + εmω²xy = ½mω²(1+ε)x′² + ½mω²(1−ε)y′²`. The claim that
`H⁰+H'` therefore separates into oscillators of frequencies `√(1±ε) ω` (Eq. 7.21) also needs
the kinetic term to be invariant under the rotation, which is NOT formalised here. -/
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

/-- Griffiths Example 7.4 (commutation with `D`, potential part): the perturbation `H' = εmω²xy`
and the unperturbed potential `½mω²(x²+y²)` are invariant under `D` (`(x,y) ↦ (y,x)`), so
`D H' = H' D` and `D H⁰ = H⁰ D` on the potential terms. (The kinetic term is not treated.) -/
theorem example7_4_potential_swap (m ω ε : ℝ) :
    swapXY (fun x y => ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ)) =
        (fun x y => ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ)) ∧
    swapXY (fun x y => ((1 / 2 * m * ω ^ 2 * (x ^ 2 + y ^ 2) : ℝ) : ℂ)) =
        (fun x y => ((1 / 2 * m * ω ^ 2 * (x ^ 2 + y ^ 2) : ℝ) : ℂ)) := by
  constructor
  · funext x y; simp only [swapXY]; push_cast; ring
  · funext x y; simp only [swapXY]; push_cast; ring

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

/-- Auxiliary: the Laplacian `∂²ₓf + ∂²_yf` of `f : ℝ → ℝ → ℂ` (the kinetic term of `H⁰`, up to
the factor `−ħ²/2m`). -/
def lap (f : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ := fun x y =>
  deriv (deriv (fun x' => f x' y)) x + deriv (deriv (fun y' => f x y')) y

/-- Griffiths Example 7.4 (commutation with `D`, kinetic part): the Laplacian commutes with
the reflection `D` about the 45° diagonal, `lap (D f) = D (lap f)`. This is the kinetic-term
half of `D H⁰ = H⁰ D` (the potential half is `example7_4_potential_swap`). -/
theorem example7_4_lap_swap (f : ℝ → ℝ → ℂ) : lap (swapXY f) = swapXY (lap f) := by
  funext x y
  simp only [lap, swapXY]
  exact add_comm _ _

/-- Auxiliary: `∂ₓ²[g(−x)] = (∂²g)(−x)` for `g : ℝ → ℂ`. -/
theorem deriv_deriv_comp_neg (g : ℝ → ℂ) (x : ℝ) :
    deriv (deriv (fun x' => g (-x'))) x = deriv (deriv g) (-x) := by
  have h1 : deriv (fun t => g (-t)) = fun t => -deriv g (-t) := funext (deriv_comp_neg g)
  rw [h1, deriv.fun_neg, deriv_comp_neg (deriv g) x, neg_neg]

/-- Griffiths Example 7.4 (commutation with `R(π)`, kinetic part): the Laplacian commutes with
the rotation `R(π)`, `(R f)(x,y) = f(−x,−y)`: `lap (R f) = R (lap f)`. -/
theorem example7_4_lap_rotPi (f : ℝ → ℝ → ℂ) : lap (rotPi f) = rotPi (lap f) := by
  funext x y
  have t1 : deriv (deriv (fun x' => f (-x') (-y))) x = deriv (deriv (fun x' => f x' (-y))) (-x) :=
    deriv_deriv_comp_neg (fun z => f z (-y)) x
  have t2 : deriv (deriv (fun y' => f (-x) (-y'))) y = deriv (deriv (fun y' => f (-x) y')) (-y) :=
    deriv_deriv_comp_neg (fun z => f (-x) z) y
  simp only [lap, rotPi]
  rw [t1, t2]

/-- Griffiths Eq. (7.34) and Example 7.3: the matrix `W = c[[0,1],[1,0]]` with `c = εħω/2`
satisfies `W (1,1) = c (1,1)` and `W (−1,1) = −c (−1,1)`, so `(1,1)` and `(−1,1)` are
eigenvectors with eigenvalues `±c` (the normalisation `(1,±1)/√2` is not part of this
statement). The link to `example7_3_matrix` (the actual integrals) is by reading the two
statements together; the eigenvectors are not identified with `ψ±` as functions here. -/
theorem eq7_34_eigen (c : ℝ) :
    (!![(0 : ℂ), c; c, 0]).mulVec ![1, 1] = (c : ℂ) • ![1, 1] ∧
    (!![(0 : ℂ), c; c, 0]).mulVec ![-1, 1] = (-(c : ℂ)) • ![-1, 1] := by
  constructor
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- Auxiliary (Problem 7.9(b) hint, via Mathlib's `fourierIntegral_gaussian`): for `a > 0`,
-- `∫ e^{−x²/a²} e^{−ikx} dx = a√π e^{−k²a²/4}`.
section GaussFourier

open MeasureTheory

theorem gauss_fourier (a : ℝ) (ha : 0 < a) (k : ℝ) :
    ∫ x : ℝ, ((Real.exp (-(x ^ 2 / a ^ 2)) : ℝ) : ℂ) * cexp (-(I * (k : ℂ) * (x : ℂ))) =
      ((a * Real.sqrt Real.pi * Real.exp (-(k ^ 2 * a ^ 2 / 4)) : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < ((1 / a ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have key := fourierIntegral_gaussian hb (-(k : ℂ))
  have e : ∀ x : ℝ, ((Real.exp (-(x ^ 2 / a ^ 2)) : ℝ) : ℂ) * cexp (-(I * (k : ℂ) * (x : ℂ))) =
      cexp (I * (-(k : ℂ)) * (x : ℂ)) * cexp (-((1 / a ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
    intro x
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [e]
  rw [key]
  have hsq : Real.pi / (1 / a ^ 2) = (a * Real.sqrt Real.pi) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
    field_simp
  have hpow : ((Real.pi : ℂ) / ((1 / a ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((a * Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, hsq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    rw [← Complex.ofReal_cpow (show (0 : ℝ) ≤ (a * Real.sqrt Real.pi) ^ 2 by positivity)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [hpow, show ((a * Real.sqrt Real.pi * Real.exp (-(k ^ 2 * a ^ 2 / 4)) : ℝ) : ℂ) =
      ((a * Real.sqrt Real.pi : ℝ) : ℂ) * cexp (((-(k ^ 2 * a ^ 2 / 4)) : ℝ) : ℂ) by
        rw [Complex.ofReal_mul, Complex.ofReal_exp]]
  congr 2
  push_cast
  field_simp

end GaussFourier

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

/-- Griffiths Problem 7.9(c), matrix part only: with `Wₙₙ = W₋ₙ,₋ₙ = w` and `Wₙ,₋ₙ = c`
(real), the vectors `(1, ±1)` (i.e. `ψ± = (ψₙ ± ψ₋ₙ)/√2`, Eq. 7.27) are eigenvectors of the
`2×2` matrix `[[w, c],[c, w]]` with eigenvalues `w ± c`. The statement `⟨ψ±|H'|ψ±⟩ = w ± c`
for the actual wave functions is NOT formalised here (it would need the integrals of
`problem7_9b_diag`/`problem7_9b_offdiag_ring` assembled over `ψ±`; not done). -/
theorem problem7_9c (w c : ℝ) :
    (!![(w : ℂ), (c : ℂ); (c : ℂ), (w : ℂ)]).mulVec ![1, 1] = ((w + c : ℝ) : ℂ) • ![1, 1] ∧
    (!![(w : ℂ), (c : ℂ); (c : ℂ), (w : ℂ)]).mulVec ![1, -1] = ((w - c : ℝ) : ℂ) • ![1, -1] := by
  constructor
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Griffiths Problem 7.9(d): the reflection `P` (`x ↦ −x`) maps `ψₙ ↦ ψ₋ₙ`; hence
`ψₙ ± ψ₋ₙ` are its eigenstates with eigenvalues `±1` (formalised pointwise, as functions).
NOT formalised: that `P` commutes with `H⁰` and `H'` and that `P` is hermitian (which
would be needed to conclude that these are simultaneous eigenstates of `H⁰` and `P`). -/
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

section Offdiag

open MeasureTheory

/-- Auxiliary: `conj(ψₙ(x)) ψₙ(x) = 1/L` for the ring states (Problem 7.9(a)). -/
theorem ringPsi_sq_inv (L : ℝ) (hL : 0 < L) :
    ((1 / Real.sqrt L : ℝ) : ℂ) * ((1 / Real.sqrt L : ℝ) : ℂ) = 1 / (L : ℂ) := by
  have h : (1 / Real.sqrt L) * (1 / Real.sqrt L) = 1 / L := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hL.le]
  rw [← Complex.ofReal_mul, h]
  push_cast
  ring

/-- Auxiliary: pointwise diagonal matrix element of a real potential between ring states. -/
theorem ring_diag_pt (L : ℝ) (hL : 0 < L) (n : ℤ) (x h : ℝ) :
    (starRingEnd ℂ) (ringPsi L n x) * ((h : ℝ) : ℂ) * ringPsi L n x = ((h / L : ℝ) : ℂ) := by
  have hz : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * I * (n : ℂ) * (x : ℂ) / (L : ℂ)) +
      (2 * (Real.pi : ℂ) * I * (n : ℂ) * (x : ℂ) / (L : ℂ)) = 0 := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring
  have hc : (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (x : ℂ) / (L : ℂ))) *
      Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (x : ℂ) / (L : ℂ)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add, hz, Complex.exp_zero]
  unfold ringPsi
  rw [map_mul, Complex.conj_ofReal]
  have hr := ringPsi_sq_inv L hL
  have hHL : ((h / L : ℝ) : ℂ) = (h : ℂ) / (L : ℂ) := by push_cast; ring
  rw [hHL]
  linear_combination ((h : ℂ) * ((starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (x : ℂ) / (L : ℂ))) *
      Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (x : ℂ) / (L : ℂ)))) * hr
    + ((h : ℂ) / (L : ℂ)) * hc

/-- Auxiliary: pointwise off-diagonal matrix element `conj(ψₙ) H' ψ₋ₙ = H' e^{−4πinx/L}/L`. -/
theorem ring_offdiag_pt (L : ℝ) (hL : 0 < L) (n : ℤ) (x h : ℝ) :
    (starRingEnd ℂ) (ringPsi L n x) * ((h : ℝ) : ℂ) * ringPsi L (-n) x =
      ((h : ℂ)) * cexp (-(4 * Real.pi * I * (n : ℂ) * (x : ℂ) / (L : ℂ))) / (L : ℂ) := by
  have hc : (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (x : ℂ) / (L : ℂ))) *
      Complex.exp (2 * (Real.pi : ℂ) * I * ((-n : ℤ) : ℂ) * (x : ℂ) / (L : ℂ)) =
      cexp (-(4 * Real.pi * I * (n : ℂ) * (x : ℂ) / (L : ℂ))) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    push_cast
    ring
  have hr := ringPsi_sq_inv L hL
  unfold ringPsi
  rw [map_mul, Complex.conj_ofReal]
  linear_combination ((h : ℂ) * cexp (-(4 * Real.pi * I * (n : ℂ) * (x : ℂ) / (L : ℂ)))) * hr
    + ((h : ℂ) * (((1 / Real.sqrt L : ℝ) : ℂ) * ((1 / Real.sqrt L : ℝ) : ℂ))) * hc

/-- Griffiths Problem 7.9(b), diagonal element: `Wₙₙ = ⟨ψₙ|H'|ψₙ⟩ = −V₀a√π/L` for the
Gaussian perturbation `H' = −V₀ e^{−x²/a²}` (integral extended to `ℝ`, as the hint says). -/
theorem problem7_9b_diag (V0 a L : ℝ) (ha : 0 < a) (hL : 0 < L) (n : ℤ) :
    ∫ x : ℝ, (starRingEnd ℂ) (ringPsi L n x) * ((-V0 * Real.exp (-(x ^ 2 / a ^ 2)) : ℝ) : ℂ) *
      ringPsi L n x = ((-(V0 * a * Real.sqrt Real.pi / L) : ℝ) : ℂ) := by
  simp only [ring_diag_pt L hL n _ _]
  rw [integral_complex_ofReal, integral_div, problem7_9b_gauss ha]
  congr 1
  ring

/-- Griffiths Problem 7.9(b), off-diagonal element (integral extended to `ℝ`):
`Wₙ,₋ₙ = ⟨ψₙ|H'|ψ₋ₙ⟩ = −(V₀a√π/L) e^{−(2πna/L)²}`. Proof: Mathlib's Fourier transform of
the Gaussian (`gauss_fourier`) with `k = 4πn/L`. -/
theorem problem7_9b_offdiag (V0 a L : ℝ) (ha : 0 < a) (n : ℤ) :
    (∫ x : ℝ, ((-V0 * Real.exp (-(x ^ 2 / a ^ 2)) : ℝ) : ℂ) *
      cexp (-(4 * Real.pi * I * (n : ℂ) * (x : ℂ) / (L : ℂ))) / (L : ℂ)) =
    ((-(V0 * a * Real.sqrt Real.pi / L) * Real.exp (-((2 * Real.pi * n * a / L) ^ 2)) : ℝ) : ℂ) := by
  have hf : ∀ x : ℝ, ((-V0 * Real.exp (-(x ^ 2 / a ^ 2)) : ℝ) : ℂ) *
      cexp (-(4 * Real.pi * I * (n : ℂ) * (x : ℂ) / (L : ℂ))) / (L : ℂ) =
      (-(V0 : ℂ) / (L : ℂ)) * (((Real.exp (-(x ^ 2 / a ^ 2)) : ℝ) : ℂ) *
        cexp (-(I * ((4 * Real.pi * n / L : ℝ) : ℂ) * (x : ℂ)))) := by
    intro x
    have h1 : cexp (-(4 * Real.pi * I * (n : ℂ) * (x : ℂ) / (L : ℂ))) =
        cexp (-(I * ((4 * Real.pi * n / L : ℝ) : ℂ) * (x : ℂ))) := by
      congr 1
      push_cast
      ring
    rw [h1]
    push_cast
    ring
  simp only [hf]
  rw [integral_const_mul, gauss_fourier a ha (4 * Real.pi * n / L)]
  have hk : (4 * Real.pi * n / L) ^ 2 * a ^ 2 / 4 = (2 * Real.pi * n * a / L) ^ 2 := by ring
  rw [hk]
  push_cast
  ring

/-- Griffiths Problem 7.9(b), off-diagonal element as a matrix element of the ring states. -/
theorem problem7_9b_offdiag_ring (V0 a L : ℝ) (ha : 0 < a) (hL : 0 < L) (n : ℤ) :
    ∫ x : ℝ, (starRingEnd ℂ) (ringPsi L n x) * ((-V0 * Real.exp (-(x ^ 2 / a ^ 2)) : ℝ) : ℂ) *
      ringPsi L (-n) x =
      ((-(V0 * a * Real.sqrt Real.pi / L) * Real.exp (-((2 * Real.pi * n * a / L) ^ 2)) : ℝ) : ℂ) := by
  simp only [ring_offdiag_pt L hL n _ _]
  exact problem7_9b_offdiag V0 a L ha n

/-- Griffiths Problem 7.9(b): the first-order matrix of `H'` in the degenerate pair
`{ψₙ, ψ₋ₙ}` is `W = [[w, c],[c, w]]` with `w = −V₀a√π/L` (diagonal, both entries) and
`c = w e^{−(2πna/L)²}` (off-diagonal). Its eigenvalues `w ± c = −(V₀a√π/L)(1 ± e^{−(2πna/L)²})`
are the first-order energies, with good states `(ψₙ ± ψ₋ₙ)/√2` (see `problem7_9c`). -/
theorem problem7_9b_first_order (V0 a L : ℝ) (ha : 0 < a) (hL : 0 < L) (n : ℤ) :
    (∫ x : ℝ, (starRingEnd ℂ) (ringPsi L n x) * ((-V0 * Real.exp (-(x ^ 2 / a ^ 2)) : ℝ) : ℂ) *
      ringPsi L n x = ((-(V0 * a * Real.sqrt Real.pi / L) : ℝ) : ℂ)) ∧
    (∫ x : ℝ, (starRingEnd ℂ) (ringPsi L (-n) x) * ((-V0 * Real.exp (-(x ^ 2 / a ^ 2)) : ℝ) : ℂ) *
      ringPsi L (-n) x = ((-(V0 * a * Real.sqrt Real.pi / L) : ℝ) : ℂ)) ∧
    (∫ x : ℝ, (starRingEnd ℂ) (ringPsi L n x) * ((-V0 * Real.exp (-(x ^ 2 / a ^ 2)) : ℝ) : ℂ) *
      ringPsi L (-n) x =
      ((-(V0 * a * Real.sqrt Real.pi / L) * Real.exp (-((2 * Real.pi * n * a / L) ^ 2)) : ℝ) : ℂ)) :=
  ⟨problem7_9b_diag V0 a L ha hL n, problem7_9b_diag V0 a L ha hL (-n),
    problem7_9b_offdiag_ring V0 a L ha hL n⟩

/-- Griffiths Problem 7.9(b), first-order energies (Eq. 7.33 for the matrix of
`problem7_9b_first_order`, with `Wₙₙ = W₋ₙ,₋ₙ = w` and `Wₙ,₋ₙ = c = w e` real): the roots of
`(w − E)² − c² = 0` are exactly `E = w(1 ± e)`. With `w = −V₀a√π/L` and
`e = e^{−(2πna/L)²}` these are `E± = −(V₀a√π/L)(1 ± e^{−(2πna/L)²})`. -/
theorem problem7_9b_energies (w e E : ℝ) :
    (w - E) * (w - E) - (w * e) ^ 2 = 0 ↔ E = w * (1 + e) ∨ E = w * (1 - e) := by
  have key : (E - w * (1 + e)) * (E - w * (1 - e)) = (w - E) * (w - E) - (w * e) ^ 2 := by ring
  constructor
  · intro h
    rw [← key] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact Or.inl (sub_eq_zero.mp h')
    · exact Or.inr (sub_eq_zero.mp h')
  · rintro (h | h)
    · rw [← key, h]; ring
    · rw [← key, h]; ring

end Offdiag

/-- Griffiths Problem 7.9(a): the two states `ψₙ` and `ψ₋ₙ` have the same energy,
`E₋ₙ = Eₙ` (the degeneracy of the ring). -/
theorem ringEnergy_neg (ħ m L : ℝ) (n : ℤ) : ringEnergy ħ m L (-n) = ringEnergy ħ m L n := by
  unfold ringEnergy
  push_cast
  ring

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

/-- Problem 7.12(b), non-vanishing: for `ε ≠ 0` the vector `(0, ε, t)` is nonzero
(so `eigen_block` really produces an eigenvector, not the trivial solution). -/
theorem eigen_block_ne_zero {ε t : ℝ} (hε : ε ≠ 0) : (![0, ε, t] : Fin 3 → ℝ) ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp at h1
  exact hε h1

/-- Problem 7.12(a): the unperturbed `H⁰ = V₀ [[1,0,0],[0,1,0],[0,0,2]]` has eigenvectors
`e₁, e₂` with eigenvalue `V₀` and `e₃` with eigenvalue `2V₀`. -/
theorem problem7_12a (V0 : ℝ) :
    (Hmat V0 0).mulVec ![1, 0, 0] = V0 • ![1, 0, 0] ∧
    (Hmat V0 0).mulVec ![0, 1, 0] = V0 • ![0, 1, 0] ∧
    (Hmat V0 0).mulVec ![0, 0, 1] = (2 * V0) • ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [Hmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Auxiliary: two-sided bound for `s = √(1+4ε²)`, `|ε| ≤ 1`. -/
theorem sqrt_bounds {ε : ℝ} (hε : ε ^ 2 ≤ 1) :
    1 + 2 * ε ^ 2 - 2 * ε ^ 4 ≤ Real.sqrt (1 + 4 * ε ^ 2) ∧
      Real.sqrt (1 + 4 * ε ^ 2) ≤ 1 + 2 * ε ^ 2 := by
  have hD : (0 : ℝ) ≤ 1 + 4 * ε ^ 2 := by positivity
  have hs2 : Real.sqrt (1 + 4 * ε ^ 2) ^ 2 = 1 + 4 * ε ^ 2 := Real.sq_sqrt hD
  have hs0 : 0 ≤ Real.sqrt (1 + 4 * ε ^ 2) := Real.sqrt_nonneg _
  constructor
  · by_contra h
    simp only [not_le] at h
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

/-- Problem 7.12(c), second-order sum of Eq. (7.15) for the level `e₃` (`E⁰₃ = 2V₀`) with the
degenerate-block states `e₁, e₂` (`E⁰ = V₀`) as the intermediate states, `H' = H(ε) − H(0)`:
`∑_{m∈{e₁,e₂}} |H'_{m3}|²/(E⁰₃ − E⁰_m) = V₀ε²` (in Lean, indices `0,1,2` for `e₁,e₂,e₃`;
the `e₁` term vanishes since `H'_{13} = 0`). -/
theorem problem7_12c_sum {V0 ε : ℝ} (hV : V0 ≠ 0) :
    ∑ m ∈ ({0, 1} : Finset (Fin 3)),
      ((Hmat V0 ε - Hmat V0 0) m 2) ^ 2 / (![V0, V0, 2 * V0] 2 - ![V0, V0, 2 * V0] m) =
      V0 * ε ^ 2 := by
  rw [Finset.sum_pair (by decide)]
  have h2 : (2 * V0 - V0 : ℝ) ≠ 0 := by intro h; apply hV; linarith
  simp [Hmat]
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

section Example7_3

open MeasureTheory

theorem osc0_even (κ x : ℝ) : osc0 κ (-x) = osc0 κ x := by
  unfold osc0; rw [neg_sq]

theorem osc1_odd (κ x : ℝ) : osc1 κ (-x) = -osc1 κ x := by
  unfold osc1; rw [neg_sq]; ring

/-- Auxiliary: an odd real integrand over `ℝ` integrates to zero. -/
theorem integral_odd_zero_real (f : ℝ → ℝ) (hf : ∀ x, f (-x) = -f x) : ∫ x, f x = 0 := by
  have h := integral_neg_eq_self f volume
  simp only [hf, integral_neg] at h
  linarith

/-- Auxiliary: `c² √π = √κ` for `c = (κ/π)^{1/4}` and `κ > 0`. -/
theorem c_sq_sqrt_pi {κ : ℝ} (hκ : 0 < κ) :
    ((κ / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 * Real.sqrt Real.pi = Real.sqrt κ := by
  have hc4 : ((κ / Real.pi) ^ ((1 : ℝ) / 4)) ^ 4 = κ / Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsq : (((κ / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 * Real.sqrt Real.pi) ^ 2 = (Real.sqrt κ) ^ 2 := by
    calc (((κ / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 * Real.sqrt Real.pi) ^ 2
        = ((κ / Real.pi) ^ ((1 : ℝ) / 4)) ^ 4 * Real.pi := by
          rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
      _ = κ := by rw [hc4]; field_simp
      _ = (Real.sqrt κ) ^ 2 := (Real.sq_sqrt hκ.le).symm
  rw [← Real.sqrt_sq (show 0 ≤ ((κ / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 * Real.sqrt Real.pi by positivity),
    hsq, Real.sqrt_sq (Real.sqrt_nonneg _)]

/-- Auxiliary Gaussian second moment: `∫ x² e^{−κx²} dx = √π / (2 κ √κ)` for `κ > 0`
(Mathlib's Gamma-function integral over `(0,∞)`, doubled by parity). -/
theorem gauss_second_moment {κ : ℝ} (hκ : 0 < κ) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-(κ * x ^ 2)) = Real.sqrt Real.pi / (2 * (κ * Real.sqrt κ)) := by
  have hint : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(κ * x ^ 2))) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hκ (s := 2) (by norm_num)
    simpa only [Real.rpow_two, neg_mul] using this
  have hsplit := intervalIntegral.integral_Iic_add_Ioi
    (f := fun x : ℝ => x ^ 2 * Real.exp (-(κ * x ^ 2))) (b := 0) (hint.integrableOn) (hint.integrableOn)
  have hneg := integral_comp_neg_Ioi (c := 0) (f := fun x : ℝ => x ^ 2 * Real.exp (-(κ * x ^ 2)))
  simp only [neg_zero, neg_sq] at hneg
  have hpos := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := κ)
    (by norm_num) (by norm_num) hκ
  simp only [Real.rpow_two, neg_mul] at hpos
  have hG : Real.Gamma ((2 + 1) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hk : κ ^ (-((2 : ℝ) + 1) / 2) = (κ * Real.sqrt κ)⁻¹ := by
    rw [show -((2 : ℝ) + 1) / 2 = -(1 + 1 / 2) by norm_num, Real.rpow_neg hκ.le,
      Real.rpow_add hκ, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hk, hG] at hpos
  rw [← hsplit, ← hneg, hpos]
  field_simp
  ring

/-- Auxiliary: the pointwise product `x ψ₀(x) ψ₁(x)` in terms of `x² e^{−κx²}`. -/
theorem osc_prod_pointwise (κ x : ℝ) :
    x * osc0 κ x * osc1 κ x =
      (Real.sqrt 2 * Real.sqrt κ * ((κ / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2) *
        (x ^ 2 * Real.exp (-(κ * x ^ 2))) := by
  have hee : Real.exp (-(κ * x ^ 2 / 2)) * Real.exp (-(κ * x ^ 2 / 2)) =
      Real.exp (-(κ * x ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold osc0 osc1
  linear_combination (Real.sqrt 2 * Real.sqrt κ * ((κ / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 * x ^ 2) * hee

/-- Griffiths Example 7.3 building block: `∫ x ψ₀(x) ψ₁(x) dx = √2 / (2√κ)` for `κ > 0`. -/
theorem example7_3_integral_I {κ : ℝ} (hκ : 0 < κ) :
    ∫ x : ℝ, x * osc0 κ x * osc1 κ x = Real.sqrt 2 / (2 * Real.sqrt κ) := by
  simp only [osc_prod_pointwise]
  rw [integral_const_mul, gauss_second_moment hκ]
  have h := c_sq_sqrt_pi hκ
  have hk2 : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  rw [show Real.sqrt 2 * Real.sqrt κ * ((κ / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 *
      (Real.sqrt Real.pi / (2 * (κ * Real.sqrt κ))) =
      Real.sqrt 2 * (((κ / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 * Real.sqrt Real.pi) * Real.sqrt κ /
        (2 * (κ * Real.sqrt κ)) by ring, h]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2 * Real.sqrt 2 * Real.sqrt κ) * hk2

/-- Griffiths Example 7.3, diagonal element `W_aa = ⟨ψₐ|H'|ψₐ⟩ = 0` for `H' = εmω² xy`
(the integral is a 2D integral written as an iterated integral; `κ` arbitrary). Vanishes by
parity: the integrand factorises into an odd function of `x` times one of `y`. -/
theorem example7_3_Waa (ε m ω κ : ℝ) :
    ∫ x : ℝ, ∫ y : ℝ, conj (psiA κ x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) * psiA κ x y = 0 := by
  have hin : ∀ x : ℝ, ∫ y : ℝ, conj (psiA κ x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) * psiA κ x y
      = 0 := by
    intro x
    have hpt : ∀ y : ℝ, conj (psiA κ x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) * psiA κ x y =
        ((ε * m * ω ^ 2 * x * osc0 κ x ^ 2 : ℝ) : ℂ) * ((y * osc1 κ y ^ 2 : ℝ) : ℂ) := by
      intro y
      unfold psiA
      rw [Complex.conj_ofReal]
      push_cast
      ring
    simp only [hpt]
    have hodd : ∫ y : ℝ, y * osc1 κ y ^ 2 = 0 :=
      integral_odd_zero_real (fun y => y * osc1 κ y ^ 2) (by intro y; simp only [osc1_odd]; ring)
    rw [integral_const_mul, integral_complex_ofReal, hodd]
    simp
  simp only [hin, integral_zero]

/-- Griffiths Example 7.3, diagonal element `W_bb = ⟨ψ_b|H'|ψ_b⟩ = 0` (parity, as for `W_aa`). -/
theorem example7_3_Wbb (ε m ω κ : ℝ) :
    ∫ x : ℝ, ∫ y : ℝ, conj (psiB κ x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) * psiB κ x y = 0 := by
  have hin : ∀ x : ℝ, ∫ y : ℝ, conj (psiB κ x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) * psiB κ x y
      = 0 := by
    intro x
    have hpt : ∀ y : ℝ, conj (psiB κ x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) * psiB κ x y =
        ((ε * m * ω ^ 2 * x * osc1 κ x ^ 2 : ℝ) : ℂ) * ((y * osc0 κ y ^ 2 : ℝ) : ℂ) := by
      intro y
      unfold psiB
      rw [Complex.conj_ofReal]
      push_cast
      ring
    simp only [hpt]
    have hodd : ∫ y : ℝ, y * osc0 κ y ^ 2 = 0 :=
      integral_odd_zero_real (fun y => y * osc0 κ y ^ 2) (by intro y; simp only [osc0_even]; ring)
    rw [integral_const_mul, integral_complex_ofReal, hodd]
    simp
  simp only [hin, integral_zero]

/-- Griffiths Example 7.3, off-diagonal element `W_ab = ⟨ψₐ|H'|ψ_b⟩ = εħω/2` with
`κ = mω/ħ` (positive constants). The 2D integral is written as an iterated integral. -/
theorem example7_3_Wab {ħ m ω ε : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    ∫ x : ℝ, ∫ y : ℝ, conj (psiA (m * ω / ħ) x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) *
      psiB (m * ω / ħ) x y = ((ε * ħ * ω / 2 : ℝ) : ℂ) := by
  have hκ : 0 < m * ω / ħ := by positivity
  set κ := m * ω / ħ with hκdef
  have hI := example7_3_integral_I hκ
  have hin : ∀ x : ℝ, ∫ y : ℝ, conj (psiA κ x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) *
      psiB κ x y = ((ε * m * ω ^ 2 * (x * osc0 κ x * osc1 κ x) : ℝ) : ℂ) *
        ((Real.sqrt 2 / (2 * Real.sqrt κ) : ℝ) : ℂ) := by
    intro x
    have hpt : ∀ y : ℝ, conj (psiA κ x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) *
        psiB κ x y = ((ε * m * ω ^ 2 * (x * osc0 κ x * osc1 κ x) : ℝ) : ℂ) *
          ((y * osc0 κ y * osc1 κ y : ℝ) : ℂ) := by
      intro y
      unfold psiA psiB
      rw [Complex.conj_ofReal]
      push_cast
      ring
    simp only [hpt]
    rw [integral_const_mul, integral_complex_ofReal, hI]
  simp only [hin]
  rw [integral_mul_const, integral_complex_ofReal, ← Complex.ofReal_mul]
  congr 1
  rw [integral_const_mul, hI]
  have hL : (Real.sqrt 2 / (2 * Real.sqrt κ)) ^ 2 = 1 / (2 * κ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hκ.le]
    ring
  have hfac : ε * m * ω ^ 2 * (Real.sqrt 2 / (2 * Real.sqrt κ)) * (Real.sqrt 2 / (2 * Real.sqrt κ))
      = ε * m * ω ^ 2 * (Real.sqrt 2 / (2 * Real.sqrt κ)) ^ 2 := by ring
  rw [hfac, hL, hκdef]
  field_simp

/-- Griffiths Example 7.3, off-diagonal element `W_ba = ⟨ψ_b|H'|ψₐ⟩ = εħω/2` (`κ = mω/ħ`),
the same computation as `example7_3_Wab` with the roles of `ψₐ⁰` and `ψ_b⁰` exchanged
(the integrand is `ε m ω² (x ψ₀ψ₁)(y ψ₁ψ₀)`, the same product). -/
theorem example7_3_Wba {ħ m ω ε : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    ∫ x : ℝ, ∫ y : ℝ, conj (psiB (m * ω / ħ) x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) *
      psiA (m * ω / ħ) x y = ((ε * ħ * ω / 2 : ℝ) : ℂ) := by
  have hκ : 0 < m * ω / ħ := by positivity
  set κ := m * ω / ħ with hκdef
  have hI := example7_3_integral_I hκ
  have hin : ∀ x : ℝ, ∫ y : ℝ, conj (psiB κ x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) *
      psiA κ x y = ((ε * m * ω ^ 2 * (x * osc0 κ x * osc1 κ x) : ℝ) : ℂ) *
        ((Real.sqrt 2 / (2 * Real.sqrt κ) : ℝ) : ℂ) := by
    intro x
    have hpt : ∀ y : ℝ, conj (psiB κ x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) *
        psiA κ x y = ((ε * m * ω ^ 2 * (x * osc0 κ x * osc1 κ x) : ℝ) : ℂ) *
          ((y * osc0 κ y * osc1 κ y : ℝ) : ℂ) := by
      intro y
      unfold psiA psiB
      rw [Complex.conj_ofReal]
      push_cast
      ring
    simp only [hpt]
    rw [integral_const_mul, integral_complex_ofReal, hI]
  simp only [hin]
  rw [integral_mul_const, integral_complex_ofReal, ← Complex.ofReal_mul]
  congr 1
  rw [integral_const_mul, hI]
  have hL : (Real.sqrt 2 / (2 * Real.sqrt κ)) ^ 2 = 1 / (2 * κ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hκ.le]
    ring
  have hfac : ε * m * ω ^ 2 * (Real.sqrt 2 / (2 * Real.sqrt κ)) * (Real.sqrt 2 / (2 * Real.sqrt κ))
      = ε * m * ω ^ 2 * (Real.sqrt 2 / (2 * Real.sqrt κ)) ^ 2 := by ring
  rw [hfac, hL, hκdef]
  field_simp

/-- Griffiths Example 7.3, capstone: the full `2×2` matrix of `H' = εmω² xy` in the basis
`(ψₐ⁰, ψ_b⁰)` (iterated integrals, `κ = mω/ħ`) is `W = [[0, c],[c, 0]]` with `c = εħω/2`.
Combined with `eq7_34_eigen`, `(1, ±1)` are its eigenvectors with eigenvalues `±c`, i.e.
the good states are `(ψₐ⁰ ± ψ_b⁰)/√2`, the combinations which Example 7.2 identified as the
limits `ψ₀⁺ψ₁⁻`, `ψ₁⁺ψ₀⁻` (the link between the two examples is stated in the docstrings
of `example7_2_limit_psi01` and `example7_2_limit_psi10`; it is not re-derived here). -/
theorem example7_3_matrix {ħ m ω ε : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    (!![∫ x : ℝ, ∫ y : ℝ, conj (psiA (m * ω / ħ) x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) *
          psiA (m * ω / ħ) x y,
        ∫ x : ℝ, ∫ y : ℝ, conj (psiA (m * ω / ħ) x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) *
          psiB (m * ω / ħ) x y;
        ∫ x : ℝ, ∫ y : ℝ, conj (psiB (m * ω / ħ) x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) *
          psiA (m * ω / ħ) x y,
        ∫ x : ℝ, ∫ y : ℝ, conj (psiB (m * ω / ħ) x y) * ((ε * m * ω ^ 2 * x * y : ℝ) : ℂ) *
          psiB (m * ω / ħ) x y] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(0 : ℂ), ((ε * ħ * ω / 2 : ℝ) : ℂ); ((ε * ħ * ω / 2 : ℝ) : ℂ), 0] := by
  have hAA := example7_3_Waa ε m ω (m * ω / ħ)
  have hBB := example7_3_Wbb ε m ω (m * ω / ħ)
  have hAB := example7_3_Wab (ε := ε) hħ hm hω
  have hBA := example7_3_Wba (ε := ε) hħ hm hω
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using hAA
  · simpa using hAB
  · simpa using hBA
  · simpa using hBB

end Example7_3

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
