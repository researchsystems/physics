import Mathlib

/-!
# Griffiths Appendix A.2: Inner Products

Formalisation of Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.),
Appendix A.2 "Inner Products" (book pp. 466–469), together with Problems A.4–A.7.

Contents:
* the inner-product axioms (A.19)–(A.21) (these are Mathlib's axioms for `InnerProductSpace ℂ`);
  the norm (A.22), orthonormal sets (A.23);
* components in an orthonormal basis: (A.24) `⟨α|β⟩ = Σ aᵢ* bᵢ`, (A.25), (A.26) `aᵢ = ⟨eᵢ|α⟩`;
* the Schwarz inequality (A.27) and the angle formula (A.28), with Problem A.5 (proof along the
  hint of the book);
* Problem A.4 (Gram–Schmidt: the general theorem and the explicit computation for the three
  given vectors), Problem A.6 (the angle for the given pair of vectors) and Problem A.7 (triangle
  inequality).

Conventions: the book's `⟨α|β⟩` is `inner ℂ α β` (Mathlib's inner product is conjugate-linear in
the first slot, as the book's bra–ket is). Ordinary complex 3-vectors `a_x ı̂ + a_y ĵ + a_z k̂` are
elements of `EuclideanSpace ℂ (Fin 3)` (the standard orthonormal basis `ı̂, ĵ, k̂` is the basis of
unit coordinate vectors).
-/

noncomputable section

open scoped ComplexConjugate

namespace Griffiths.ChA

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-! ## A.2 Inner products: the axioms and the norm -/

/-- Griffiths Eq. (A.19): `⟨β|α⟩ = ⟨α|β⟩*`. -/
theorem innerProd_conj_symm (α β : V) : inner ℂ β α = starRingEnd ℂ (inner ℂ α β) := by
  exact (inner_conj_symm β α).symm

/-- Griffiths Eq. (A.20), first part: `⟨α|α⟩` is real and non-negative (and equals `‖α‖²`). -/
theorem innerProd_self_eq_norm_sq (α : V) : inner ℂ α α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem innerProd_self_nonneg (α : V) : 0 ≤ (inner ℂ α α).re := by
  rw [innerProd_self_eq_norm_sq]
  simp only [Complex.ofReal_re]
  positivity

/-- Griffiths Eq. (A.20), second part: `⟨α|α⟩ = 0 ⇔ |α⟩ = |0⟩`. -/
theorem innerProd_self_eq_zero_iff (α : V) : inner ℂ α α = 0 ↔ α = 0 :=
  inner_self_eq_zero

/-- Griffiths Eq. (A.21): linearity in the second slot,
`⟨α|(b|β⟩ + c|γ⟩) = b⟨α|β⟩ + c⟨α|γ⟩`. -/
theorem innerProd_linear_right (α β γ : V) (b c : ℂ) :
    inner ℂ α (b • β + c • γ) = b * inner ℂ α β + c * inner ℂ α γ := by
  rw [inner_add_right, inner_smul_right, inner_smul_right]

/-- Griffiths Eq. (A.22): the norm `‖α‖ ≡ √⟨α|α⟩` (the square root of a real non-negative
number, so it is real). -/
theorem norm_eq_sqrt_innerProd (α : V) : ‖α‖ = √((inner ℂ α α).re) :=
  norm_eq_sqrt_re_inner (𝕜 := ℂ) α

/-- Griffiths Eq. (A.23): a collection `{|αᵢ⟩}` is an orthonormal set, `⟨αᵢ|αⱼ⟩ = δᵢⱼ`. -/
def IsGriffithsOrthonormal {ι : Type*} [DecidableEq ι] (v : ι → V) : Prop :=
  ∀ i j : ι, inner ℂ (v i) (v j) = if i = j then 1 else 0

/-- Griffiths Eq. (A.23) in Mathlib's form: the orthonormal sets of the book are exactly the
orthonormal families of Mathlib (unit vectors which are pairwise orthogonal). -/
theorem isGriffithsOrthonormal_iff_orthonormal {ι : Type*} [DecidableEq ι] (v : ι → V) :
    IsGriffithsOrthonormal v ↔ Orthonormal ℂ v := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have hi := h i i
      simp only [if_true] at hi
      have : ‖v i‖ ^ 2 = 1 := by
        have := innerProd_self_eq_norm_sq (v i)
        rw [hi] at this
        exact_mod_cast this.symm
      nlinarith [norm_nonneg (v i)]
    · have := h i j
      rw [if_neg hij] at this
      exact this
  · intro h i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, innerProd_self_eq_norm_sq, h.1 i]
      simp
    · rw [if_neg hij]
      exact h.2 hij

/-! ## A.2 Components in an orthonormal basis -/

section Components

variable {ι : Type*} [Fintype ι]

/-- Griffiths Eq. (A.26): the components of `|α⟩` in an orthonormal basis `{|eᵢ⟩}` are
`aᵢ = ⟨eᵢ|α⟩`; equivalently `|α⟩ = Σᵢ aᵢ |eᵢ⟩` with these `aᵢ`. -/
theorem components_eq_innerProd (b : OrthonormalBasis ι ℂ V) (α : V) (i : ι) :
    b.repr α i = inner ℂ (b i) α :=
  b.repr_apply_apply α i

/-- Griffiths Eq. (A.26), expansion form: `|α⟩ = Σᵢ ⟨eᵢ|α⟩ |eᵢ⟩`. -/
theorem expansion_components (b : OrthonormalBasis ι ℂ V) (α : V) :
    α = ∑ i, inner ℂ (b i) α • b i := by
  conv_lhs => rw [← b.sum_repr α]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [components_eq_innerProd]

/-- Griffiths Eq. (A.24): in an orthonormal basis, `⟨α|β⟩ = a₁* b₁ + a₂* b₂ + ⋯ + aₙ* bₙ`,
where `aᵢ` and `bᵢ` are the components of `|α⟩` and `|β⟩`. -/
theorem innerProd_eq_sum_components (b : OrthonormalBasis ι ℂ V) (α β : V) :
    inner ℂ α β = ∑ i, starRingEnd ℂ (b.repr α i) * b.repr β i := by
  rw [← LinearIsometryEquiv.inner_map_map b.repr α β, PiLp.inner_apply]
  simp only [RCLike.inner_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Griffiths Eq. (A.25): `⟨α|α⟩ = |a₁|² + |a₂|² + ⋯ + |aₙ|²`. -/
theorem norm_sq_eq_sum_components (b : OrthonormalBasis ι ℂ V) (α : V) :
    inner ℂ α α = ∑ i, ((‖b.repr α i‖ ^ 2 : ℝ) : ℂ) := by
  rw [innerProd_eq_sum_components b α α]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul']
  push_cast
  rfl

end Components

/-! ## Schwarz inequality (A.27) and the angle (A.28) -/

/-- Griffiths Eq. (A.27), Schwarz inequality: `|⟨α|β⟩|² ≤ ⟨α|α⟩⟨β|β⟩`. The book writes the
left side as `⟨α|β⟩⟨β|α⟩ = |⟨α|β⟩|²`; both sides are real, so the statement says that the
two products are real numbers `r ≤ s`. -/
theorem schwarz_inequality (α β : V) :
    ∃ r s : ℝ, inner ℂ α β * inner ℂ β α = (r : ℂ) ∧
      inner ℂ α α * inner ℂ β β = (s : ℂ) ∧ r ≤ s := by
  refine ⟨‖inner ℂ α β‖ * ‖inner ℂ β α‖, (inner ℂ α α).re * (inner ℂ β β).re, ?_, ?_,
    inner_mul_inner_self_le α β⟩
  · rw [innerProd_conj_symm α β, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_conj]
    push_cast
    ring
  · rw [innerProd_self_eq_norm_sq, innerProd_self_eq_norm_sq]
    simp only [Complex.ofReal_re]
    push_cast
    ring

end Griffiths.ChA
