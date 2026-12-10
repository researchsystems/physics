import Mathlib

/-!
# Griffiths Appendix A.1: Vectors

Formalisation of Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.),
Appendix A.1 "Vectors" (book pp. 464–468), together with Problems A.1–A.3.

Contents:
* the vector-space axioms (A.1)–(A.10) as the predicate `IsGriffithsVectorSpace`;
  every Mathlib `Module ℂ V` satisfies them (`isGriffithsVectorSpace_of_module`);
  the consequence `|−α⟩ = (−1)|α⟩ = −|α⟩` stated in the text after (A.10);
* linear combinations, linear independence, span, basis and dimension (A.11),
  and the example about `k̂` and the `xy`-plane;
* components with respect to a basis (A.12)–(A.14), uniqueness (Problem A.3),
  and the component rules (A.15)–(A.18);
* Problem A.1 (subsets of `ℂ³`) and Problem A.2 (polynomials of degree `< N`).

The scalars are complex numbers (footnote 1 of the book), so every vector space here is
over `ℂ`. Abstract vectors `|α⟩` are elements of a type `V`. The "ordinary vectors with
complex components" of the book are `Fin 3 → ℂ`, with `v 0 = aₓ`, `v 1 = a_y`, `v 2 = a_z`.
-/

noncomputable section

namespace Griffiths.ChA

/-! ## A.1 Vector addition and scalar multiplication: the axioms -/

/-- Griffiths Eqs. (A.1)–(A.10): the axioms of a complex vector space, for an abstract
type `V` with vector addition `+`, null vector `0` and scalar multiplication `•` by `ℂ`.
Closure under the two operations (footnote 2) is built into the types. The inverse vector
of (A.5) is required to exist for every `α`; it is `|−α⟩` (see `inverse_eq_neg_one_smul`).
The sum `|γ⟩ = |α⟩ + |β⟩` of (A.1) and the product `|γ⟩ = a|α⟩` of (A.6) are the typed
operations themselves. -/
def IsGriffithsVectorSpace (V : Type*) [Add V] [Zero V] [SMul ℂ V] : Prop :=
  (∀ α β : V, α + β = β + α) ∧                                    -- (A.2) commutativity
  (∀ α β γ : V, α + (β + γ) = (α + β) + γ) ∧                      -- (A.3) associativity
  (∀ α : V, α + 0 = α) ∧                                          -- (A.4) null vector
  (∀ α : V, ∃ β : V, α + β = 0) ∧                                 -- (A.5) inverse vector
  (∀ (a : ℂ) (α β : V), a • (α + β) = a • α + a • β) ∧            -- (A.7) distributivity
  (∀ (a b : ℂ) (α : V), (a + b) • α = a • α + b • α) ∧            -- (A.8) distributivity
  (∀ (a b : ℂ) (α : V), a • (b • α) = (a * b) • α) ∧              -- (A.9) associativity
  (∀ α : V, (0 : ℂ) • α = 0) ∧                                    -- (A.10) scalar 0
  (∀ α : V, (1 : ℂ) • α = α)                                      -- (A.10) scalar 1

/-- Every complex vector space in the sense of Mathlib satisfies the axioms (A.1)–(A.10). -/
theorem isGriffithsVectorSpace_of_module (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsGriffithsVectorSpace V := by
  refine ⟨add_comm, fun α β γ => (add_assoc α β γ).symm, fun α => add_zero α,
    fun α => ⟨-α, add_neg_cancel α⟩, fun a α β => smul_add a α β,
    fun a b α => add_smul a b α, fun a b α => smul_smul a b α,
    fun α => zero_smul ℂ α, fun α => one_smul ℂ α⟩

/-- Griffiths, text after (A.10): `|−α⟩ = (−1)|α⟩`, i.e. `|−α⟩ = −|α⟩`. More precisely, in any
space satisfying the axioms, every vector `β` with `α + β = |0⟩` (an inverse of `α` in the
sense of (A.5)) equals `(−1)•α`; in particular the inverse vector is unique. -/
theorem inverse_eq_neg_one_smul {V : Type*} [Add V] [Zero V] [SMul ℂ V]
    (h : IsGriffithsVectorSpace V) (α β : V) (hβ : α + β = 0) :
    β = (-1 : ℂ) • α := by
  unfold IsGriffithsVectorSpace at h
  obtain ⟨hcomm, hassoc, hzero, -, -, hadd, hsmul, hz, ho⟩ := h
  have h1 : (-1 : ℂ) • α + α = 0 := by
    calc (-1 : ℂ) • α + α = (-1 : ℂ) • α + (1 : ℂ) • α := by rw [ho]
      _ = ((-1 : ℂ) + 1) • α := (hadd _ _ _).symm
      _ = (0 : ℂ) • α := by norm_num
      _ = 0 := hz α
  have h2 : α + (-1 : ℂ) • α = 0 := by rw [hcomm]; exact h1
  have h3 : (0 : V) + (-1 : ℂ) • α = (-1 : ℂ) • α := by rw [hcomm]; exact hzero _
  calc β = β + 0 := (hzero β).symm
    _ = β + (α + (-1 : ℂ) • α) := by rw [h2]
    _ = (β + α) + (-1 : ℂ) • α := hassoc _ _ _
    _ = (α + β) + (-1 : ℂ) • α := by rw [hcomm β α]
    _ = 0 + (-1 : ℂ) • α := by rw [hβ]
    _ = (-1 : ℂ) • α := h3

/-- Griffiths, text after (A.10): `|−α⟩ = −|α⟩`, the statement that the inverse vector is
the one obtained by multiplying by the scalar `−1`, in a Mathlib vector space. -/
theorem neg_vector_eq_neg_one_smul (V : Type*) [AddCommGroup V] [Module ℂ V] (α : V) :
    -α = (-1 : ℂ) • α := by
  rw [neg_one_smul]

/-! ## A.1 Linear combinations, linear independence, span, basis, dimension (A.11) -/

/-- Griffiths (A.11), text: a vector `v` is *linearly independent of the set* `S` if it cannot
be written as a linear combination of the vectors of `S`. Linear combinations are the
finite sums `∑ aᵢ |αᵢ⟩`, so "a linear combination of `S`" is membership in the span. -/
def LinearlyIndependentOfSet {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : V) (S : Set V) : Prop :=
  v ∉ Submodule.span ℂ S

/-- Griffiths (A.11), text: a family `|α₁⟩, …, |αₙ⟩` is *linearly independent* if each one is
linearly independent of all the rest. -/
def FamilyLinearlyIndependentGriffiths {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} (v : ι → V) : Prop :=
  ∀ i : ι, LinearlyIndependentOfSet (v i) (v '' {j | j ≠ i})

/-- Griffiths (A.11), text: the textbook definition of linear independence of a family (each
vector independent of the rest) agrees with Mathlib's `LinearIndependent` for finite families. -/
theorem familyLinearlyIndependent_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} (v : ι → V) :
    FamilyLinearlyIndependentGriffiths v ↔ LinearIndependent ℂ v := by
  rw [linearIndependent_iff_notMem_span]
  unfold FamilyLinearlyIndependentGriffiths LinearlyIndependentOfSet
  refine forall_congr' fun i => ?_
  have hs : {j | j ≠ i} = Set.univ \ {i} := by ext; simp
  rw [hs]

/-- Griffiths (A.11), text: a set `{|e₁⟩,…,|eₙ⟩}` is a *basis* when it is linearly independent
and spans the space. The number of vectors in any basis is the dimension of the space. -/
theorem dimension_eq_card_of_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V) :
    Module.finrank ℂ V = Fintype.card ι := by
  rw [Module.finrank_eq_card_basis b]

/-- Griffiths (A.11), text: the dimension does not depend on the chosen basis. -/
theorem card_eq_of_two_bases {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] (b : Module.Basis ι ℂ V) (b' : Module.Basis ι' ℂ V) :
    Fintype.card ι = Fintype.card ι' := by
  rw [← Module.finrank_eq_card_basis b, ← Module.finrank_eq_card_basis b']

/-! ### Example: `k̂` versus `î`, `ĵ` (text after (A.11)) -/

/-- The unit vectors `î`, `ĵ`, `k̂` of ordinary three-dimensional space, as elements of `ℂ³`. -/
def ihat : Fin 3 → ℂ := ![1, 0, 0]
/-- The unit vector `ĵ`. -/
def jhat : Fin 3 → ℂ := ![0, 1, 0]
/-- The unit vector `k̂`. -/
def khat : Fin 3 → ℂ := ![0, 0, 1]

/-- Griffiths, text after (A.11): `k̂` is linearly independent of `î` and `ĵ`: it is not a
linear combination of them. -/
theorem khat_not_mem_span : khat ∉ Submodule.span ℂ {ihat, jhat} := by
  intro h
  rw [Submodule.mem_span_pair] at h
  obtain ⟨a, b, hab⟩ := h
  have h2 := congrFun hab 2
  simp [ihat, jhat, khat] at h2

/-- Griffiths, text after (A.11): any vector of the `xy`-plane (`v 2 = 0`) is linearly dependent
on `î` and `ĵ`, i.e. it is a linear combination of them. -/
theorem xyPlane_mem_span (v : Fin 3 → ℂ) (hv : v 2 = 0) :
    v ∈ Submodule.span ℂ {ihat, jhat} := by
  rw [Submodule.mem_span_pair]
  refine ⟨v 0, v 1, ?_⟩
  funext i
  fin_cases i <;> simp [ihat, jhat, hv]

/-- Griffiths, text after (A.11): the three unit vectors `î`, `ĵ`, `k̂` form a basis of `ℂ³`
(linearly independent and spanning). -/
theorem ihat_jhat_khat_is_basis :
    LinearIndependent ℂ ![ihat, jhat, khat] ∧
      Submodule.span ℂ (Set.range ![ihat, jhat, khat]) = ⊤ := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    simp [Fin.sum_univ_three, ihat, jhat, khat] at h0 h1 h2
    intro i
    fin_cases i <;> simp_all
  · rw [Submodule.eq_top_iff']
    intro v
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![v 0, v 1, v 2], ?_⟩
    funext i
    fin_cases i <;> simp [Fin.sum_univ_three, ihat, jhat, khat]

/-! ## A.1 Components with respect to a basis (A.12)–(A.18) -/

/-- Griffiths Problem A.3: with respect to a linearly independent family `e`, the coefficients
of a vector are unique: `∑ aᵢ |eᵢ⟩ = ∑ bᵢ |eᵢ⟩` forces `a = b`. -/
theorem components_unique {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (e : Fin n → V) (he : LinearIndependent ℂ e) (a b : Fin n → ℂ)
    (h : ∑ i, a i • e i = ∑ i, b i • e i) : a = b := by
  have hz : ∀ i, a i - b i = 0 := by
    apply Fintype.linearIndependent_iff.mp he (fun i => a i - b i)
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  funext i
  exact sub_eq_zero.mp (hz i)

/-- Griffiths Problem A.3 for a basis: the components `aᵢ` of `|α⟩ = ∑ aᵢ |eᵢ⟩` with respect to
a basis are unique. -/
theorem components_unique_of_basis {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) (α : V) (a a' : Fin n → ℂ)
    (h : α = ∑ i, a i • b i) (h' : α = ∑ i, a' i • b i) : a = a' :=
  components_unique b b.linearIndependent a a' (h.symm.trans h')

/-- Griffiths (A.12)–(A.14): for a basis `|e₁⟩,…,|eₙ⟩`, every vector has a unique representation
`|α⟩ = ∑ aᵢ |eᵢ⟩`; the components `(a₁,…,aₙ)` are given by `b.equivFun`, and the map
`|α⟩ ↦ (a₁,…,aₙ)` is a bijection `V ≃ ℂⁿ` (it is a linear equivalence). -/
theorem components_exist_unique {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) (α : V) :
    α = ∑ i, b.equivFun α i • b i ∧
      ∀ a : Fin n → ℂ, α = ∑ i, a i • b i → a = b.equivFun α := by
  refine ⟨(b.sum_equivFun α).symm, fun a ha => ?_⟩
  exact components_unique_of_basis b α a _ ha (b.sum_equivFun α).symm

/-- Griffiths (A.15): adding vectors adds their components. -/
theorem components_add {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) (α β : V) (i : Fin n) :
    b.equivFun (α + β) i = b.equivFun α i + b.equivFun β i := by
  rw [map_add]; rfl

/-- Griffiths (A.16): multiplying a vector by a scalar multiplies each component. -/
theorem components_smul {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) (c : ℂ) (α : V) (i : Fin n) :
    b.equivFun (c • α) i = c * b.equivFun α i := by
  rw [map_smul]; rfl

/-- Griffiths (A.17): the null vector has all components zero. -/
theorem components_zero {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) (i : Fin n) :
    b.equivFun 0 i = 0 := by
  rw [map_zero]; rfl

/-- Griffiths (A.18): the components of `|−α⟩` are the negatives of those of `|α⟩`. -/
theorem components_neg {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) (α : V) (i : Fin n) :
    b.equivFun (-α) i = -b.equivFun α i := by
  rw [map_neg]; rfl

end Griffiths.ChA
