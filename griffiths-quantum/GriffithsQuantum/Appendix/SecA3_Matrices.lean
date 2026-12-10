import Mathlib

/-!
# Griffiths Appendix A.3: Matrices

Formalisation of Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.),
Appendix A.3 "Matrices" (book pp. 468–473), together with Problems A.8–A.13.

Contents of the section text:
* linear transformations (A.29) and their matrices with respect to a basis (A.30)–(A.35):
  expansion in the basis, component transformation `a'ᵢ = Σⱼ Tᵢⱼ aⱼ`, the bijection
  `T̂ ↔ (T₁₁, …, Tₙₙ)` (A.34), and `Tᵢⱼ = ⟨eᵢ|T̂|eⱼ⟩` in an orthonormal basis (A.35);
* sums and products of transformations, `(ŜT̂)` ↔ matrix product (A.37)–(A.40);
* column/row matrices and `a' = T a` (A.41)–(A.43);
* transpose, symmetric/antisymmetric (A.44)–(A.45), complex conjugate, real/imaginary
  (A.46)–(A.47), hermitian conjugate, hermitian/skew-hermitian (A.48)–(A.49), the inner
  product `⟨α|β⟩ = a†b` (A.50), the commutator (A.51), the transpose and hermitian conjugate
  of a product (A.52)–(A.53), identity matrix (A.54)–(A.55), inverse (A.56), the cofactor
  formula for the inverse (A.57), inverse of a product (A.58), unitary matrices (A.59),
  preservation of inner products (A.60).

Conventions. The book's matrices `Tᵢⱼ` are `LinearMap.toMatrix e e T i j` (Mathlib's
convention `toMatrix_apply : toMatrix e e T i j = e.repr (T (e j)) i`). Column matrices
`a` are `Matrix (Fin n) (Fin 1) ℂ` (`colMat`). Book's `a†b` is `(colMat a)ᴴ * colMat b`.
The inverse relation (A.56) is `IsInverseBook`. Unitary (A.59) is `IsUnitaryBook`, i.e.
`U†U = UU† = 1`; orthogonal (footnote 13) is `IsOrthogonalBook`.

Declarations that concern the Problems are placed in `namespace Griffiths.ChA.ProblemA_N`.
-/

noncomputable section

open scoped Matrix ComplexConjugate InnerProductSpace

namespace Griffiths.ChA

/-! ## Column and row matrices, and the book's basic definitions -/

/-- Griffiths Eq. (A.41): the components `a₁, …, aₙ` written as an `n × 1` column matrix. -/
def colMat {n : ℕ} (a : Fin n → ℂ) : Matrix (Fin n) (Fin 1) ℂ := fun i _ => a i

/-- Griffiths Eq. (A.43): the row matrix `ã = (a₁ a₂ … aₙ)`, the transpose of `colMat a`. -/
def rowMat {n : ℕ} (a : Fin n → ℂ) : Matrix (Fin 1) (Fin n) ℂ := fun _ i => a i

/-- Griffiths Eq. (A.56): `B` is the inverse of `A`, `B A = A B = 1`. -/
def IsInverseBook {α : Type*} [Semiring α] {n : ℕ} (A B : Matrix (Fin n) (Fin n) α) : Prop :=
  B * A = 1 ∧ A * B = 1

/-- Griffiths Eq. (A.45): `T` is symmetric, `T̃ = T`. -/
def IsSymmetricBook {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : Prop := Tᵀ = T

/-- Griffiths Eq. (A.45): `T` is antisymmetric, `T̃ = -T`. -/
def IsAntisymmetricBook {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : Prop := Tᵀ = -T

/-- Griffiths Eq. (A.46): the complex conjugate matrix `T*`, element by element. -/
def conjMat {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  T.map (starRingEnd ℂ)

/-- Griffiths Eq. (A.47): `T` is real, `T* = T`. -/
def IsRealBook {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : Prop := conjMat T = T

/-- Griffiths Eq. (A.47): `T` is imaginary, `T* = -T`. -/
def IsImaginaryBook {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : Prop := conjMat T = -T

/-- Griffiths Eq. (A.49): `T` is skew hermitian, `T† = -T`. -/
def IsSkewHermitianBook {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : Prop := Tᴴ = -T

/-- Griffiths Eq. (A.51): the commutator `[S, T] = ST - TS`. -/
def commM {α : Type*} [Ring α] {n : ℕ} (S T : Matrix (Fin n) (Fin n) α) :
    Matrix (Fin n) (Fin n) α :=
  S * T - T * S

/-- Griffiths Eq. (A.59): `U` is unitary, `U† = U⁻¹` (the hermitian conjugate is the inverse). -/
def IsUnitaryBook {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Prop := IsInverseBook U Uᴴ

/-- Griffiths footnote 13: a real unitary matrix `O` is orthogonal, `Õ = O⁻¹`. -/
def IsOrthogonalBook {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) : Prop := IsInverseBook O Oᵀ

/-! ## Linear transformations and their matrices (Eqs. A.29–A.40) -/

section Transformations

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Griffiths Eq. (A.29): a linear transformation satisfies
`T̂ (a|α⟩ + b|β⟩) = a T̂|α⟩ + b T̂|β⟩`. -/
theorem A29_linear (T : V →ₗ[ℂ] V) (a b : ℂ) (α β : V) :
    T (a • α + b • β) = a • T α + b • T β := by
  rw [map_add, map_smul, map_smul]

variable {n : ℕ} (e : Module.Basis (Fin n) ℂ V)

/-- Griffiths Eq. (A.30): `T̂|eⱼ⟩ = Σᵢ Tᵢⱼ |eᵢ⟩`, where `Tᵢⱼ = (toMatrix e e T) i j`. -/
theorem A30_expansion (T : V →ₗ[ℂ] V) (j : Fin n) :
    T (e j) = ∑ i, LinearMap.toMatrix e e T i j • e i := by
  refine Eq.trans (e.sum_repr (T (e j))).symm ?_
  simp [LinearMap.toMatrix_apply]

/-- Griffiths Eqs. (A.31)–(A.33): if `|α⟩ = Σⱼ aⱼ|eⱼ⟩` then the components of `T̂|α⟩`
are `a'ᵢ = Σⱼ Tᵢⱼ aⱼ`. -/
theorem A33_components (T : V →ₗ[ℂ] V) (α : V) (i : Fin n) :
    e.repr (T α) i = ∑ j, LinearMap.toMatrix e e T i j * e.repr α j := by
  rw [← LinearMap.toMatrix_mulVec_repr e e T α]
  rfl

/-- Griffiths Eq. (A.34): the map `T̂ ↦ (Tᵢⱼ)` is a bijection between linear transformations
and `n × n` arrays, so `T̂ ↔ (T₁₁, T₁₂, …, Tₙₙ)`. -/
theorem A34_bijective :
    Function.Bijective (fun T : V →ₗ[ℂ] V => LinearMap.toMatrix e e T) :=
  (LinearMap.toMatrix e e).bijective

/-- Griffiths Eq. (A.38): the matrix of `Ŝ + T̂` is the sum of the matrices, `U = S + T`. -/
theorem A38_add (S T : V →ₗ[ℂ] V) :
    LinearMap.toMatrix e e (S + T) = LinearMap.toMatrix e e S + LinearMap.toMatrix e e T :=
  map_add (LinearMap.toMatrix e e) S T

/-- Griffiths Eq. (A.40): the matrix of the product `ŜT̂` is the matrix product,
`Uᵢₖ = Σⱼ Sᵢⱼ Tⱼₖ` (here `ŜT̂ = S ∘ T`). -/
theorem A40_product (S T : V →ₗ[ℂ] V) (i k : Fin n) :
    LinearMap.toMatrix e e (S ∘ₗ T) i k =
      ∑ j, LinearMap.toMatrix e e S i j * LinearMap.toMatrix e e T j k := by
  rw [LinearMap.toMatrix_comp e e e S T, Matrix.mul_apply]

/-- Griffiths Eq. (A.40), matrix form: `U = S T`. -/
theorem A40_product_matrix (S T : V →ₗ[ℂ] V) :
    LinearMap.toMatrix e e (S ∘ₗ T) = LinearMap.toMatrix e e S * LinearMap.toMatrix e e T :=
  LinearMap.toMatrix_comp e e e S T

end Transformations

/-- Griffiths Eq. (A.42): the transformation rule `a' = T a` for column matrices,
`a'ᵢ = Σⱼ Tᵢⱼ aⱼ`. -/
theorem A42_matrix_vector {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℂ) :
    colMat (fun i => ∑ j, T i j * a j) = T * colMat a := by
  ext i k
  simp [colMat, Matrix.mul_apply]

/-- Griffiths Eq. (A.43): the transpose of a column matrix is a row matrix. -/
theorem A43_transpose_column {n : ℕ} (a : Fin n → ℂ) : (colMat a)ᵀ = rowMat a := rfl

/-- Griffiths Eq. (A.44): the transpose reflects the elements in the main diagonal,
`(T̃)ᵢⱼ = Tⱼᵢ`. -/
theorem A44_transpose_apply {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    Tᵀ i j = T j i := rfl

/-- Griffiths Eq. (A.46): the conjugate matrix has entries `(T*)ᵢⱼ = (Tᵢⱼ)*`. -/
theorem A46_conj_apply {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    conjMat T i j = (starRingEnd ℂ) (T i j) := rfl

/-- Griffiths Eq. (A.47): `T` is real (`T* = T`) iff all its elements are real. -/
theorem A47_real_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    IsRealBook T ↔ ∀ i j, (T i j).im = 0 := by
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) j
    simp only [conjMat, Matrix.map_apply] at hij
    exact Complex.conj_eq_iff_im.mp hij
  · intro h
    ext i j
    simp only [conjMat, Matrix.map_apply]
    exact Complex.conj_eq_iff_im.mpr (h i j)

/-- Griffiths Eq. (A.47): `T` is imaginary (`T* = -T`) iff all its elements are imaginary,
i.e. have zero real part. -/
theorem A47_imag_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    IsImaginaryBook T ↔ ∀ i j, (T i j).re = 0 := by
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) j
    simp only [conjMat, Matrix.map_apply, Matrix.neg_apply] at hij
    have h2 := congrArg Complex.re hij
    rw [Complex.conj_re, Complex.neg_re] at h2
    linarith
  · intro h
    ext i j
    simp only [conjMat, Matrix.map_apply, Matrix.neg_apply]
    apply Complex.ext
    · rw [Complex.conj_re, Complex.neg_re]
      linarith [h i j]
    · rw [Complex.conj_im, Complex.neg_im]

/-- Griffiths Eq. (A.48): the hermitian conjugate is the transpose conjugate,
`T† ≡ T̃* = (Tᵀ)*`. -/
theorem A48_dagger {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    Tᴴ = (Tᵀ).map (starRingEnd ℂ) := by
  ext i j
  simp [Matrix.conjTranspose_apply]

/-- Griffiths Eqs. (A.45)–(A.48) (remark after A.48): applying transpose, complex conjugation,
or hermitian conjugation twice returns the original matrix. -/
theorem A48_involutions {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    Tᵀᵀ = T ∧ conjMat (conjMat T) = T ∧ Tᴴᴴ = T := by
  refine ⟨Matrix.transpose_transpose T, ?_, Matrix.conjTranspose_conjTranspose T⟩
  ext i j
  simp [conjMat]

/-- Griffiths Eq. (A.50): the inner product of two vectors, expressed in an orthonormal
basis of the Hilbert space, is `⟨α|β⟩ = a†b` (the `1 × 1` matrix `(colMat a)ᴴ * colMat b`),
where `aᵢ = ⟨eᵢ|α⟩` and `bᵢ = ⟨eᵢ|β⟩` are the components. -/
theorem A50_inner_as_matrix {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis (Fin n) ℂ E) (α β : E) :
    ⟪α, β⟫_ℂ = ((colMat (fun i => b.repr α i))ᴴ * colMat (fun i => b.repr β i)) 0 0 := by
  rw [Matrix.mul_apply, ← b.sum_inner_mul_inner α β]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm α (b i)]
  simp [colMat, OrthonormalBasis.repr_apply_apply]

/-- Griffiths Eq. (A.51): the commutator `[S, T] = ST - TS` is the Lie bracket of the
(associative) matrix ring. -/
theorem A51_commutator_lie {n : ℕ} (S T : Matrix (Fin n) (Fin n) ℂ) :
    commM S T = ⁅S, T⁆ :=
  (Ring.lie_def S T).symm

/-- Griffiths Eq. (A.51): the commutator is antisymmetric, `[S, T] = -[T, S]`. -/
theorem A51_commutator_antisymm {n : ℕ} (S T : Matrix (Fin n) (Fin n) ℂ) :
    commM S T = -commM T S := by
  unfold commM
  rw [neg_sub]

/-- Griffiths Eq. (A.52): the transpose of a product is the product of the transposes in
reverse order, `(ST)~ = T̃ S̃`. -/
theorem A52_transpose_mul {n : ℕ} (S T : Matrix (Fin n) (Fin n) ℂ) :
    (S * T)ᵀ = Tᵀ * Sᵀ := by
  rw [Matrix.transpose_mul]

/-- Griffiths Eq. (A.53): the hermitian conjugate of a product is `(ST)† = T† S†`. -/
theorem A53_dagger_mul {n : ℕ} (S T : Matrix (Fin n) (Fin n) ℂ) :
    (S * T)ᴴ = Tᴴ * Sᴴ := by
  rw [Matrix.conjTranspose_mul]

/-- Griffiths Eq. (A.55): the identity matrix has `Iᵢⱼ = δᵢⱼ`. -/
theorem A55_identity_apply {n : ℕ} (i j : Fin n) :
    (1 : Matrix (Fin n) (Fin n) ℂ) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

/-- Griffiths footnote 11: a left inverse equals a right inverse. If `A T = 1` and `T B = 1`
then `A = B`. -/
theorem A56_left_eq_right {n : ℕ} (A T B : Matrix (Fin n) (Fin n) ℂ) (hAT : A * T = 1)
    (hTB : T * B = 1) : A = B := by
  calc A = A * (T * B) := by rw [hTB, mul_one]
    _ = (A * T) * B := (mul_assoc A T B).symm
    _ = B := by rw [hAT, one_mul]

/-- Griffiths Eq. (A.57), existence part: a square matrix has an inverse (in the sense of
Eq. (A.56)) if and only if its determinant is nonzero. -/
theorem A57_exists_inverse_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    (∃ S, IsInverseBook T S) ↔ T.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, isUnit_iff_exists]
  constructor
  · rintro ⟨S, h1, h2⟩
    exact ⟨S, h2, h1⟩
  · rintro ⟨S, h1, h2⟩
    exact ⟨S, h2, h1⟩

/-- Griffiths Eq. (A.57), formula part: if `det T ≠ 0` then
`T⁻¹ = (1/det T) C̃`, where `C̃` is the adjugate (the transposed cofactor matrix, whose
`(i,j)` entry is `(-1)^(i+j)` times the minor obtained by erasing row `j` and column `i`). -/
theorem A57_inverse_formula {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.det ≠ 0) :
    IsInverseBook T ((T.det)⁻¹ • T.adjugate) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hT, one_smul]
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hT, one_smul]

/-- Griffiths Eq. (A.58): the inverse of a product is the product of the inverses in reverse
order, `(ST)⁻¹ = T⁻¹ S⁻¹`. -/
theorem A58_inverse_product {α : Type*} [Semiring α] {n : ℕ}
    (S S' T T' : Matrix (Fin n) (Fin n) α) (hS : IsInverseBook S S')
    (hT : IsInverseBook T T') : IsInverseBook (S * T) (T' * S') := by
  obtain ⟨hS1, hS2⟩ := hS
  obtain ⟨hT1, hT2⟩ := hT
  constructor
  · calc T' * S' * (S * T) = T' * ((S' * S) * T) := by simp only [mul_assoc]
      _ = 1 := by rw [hS1, one_mul, hT1]
  · calc S * T * (T' * S') = S * ((T * T') * S') := by simp only [mul_assoc]
      _ = 1 := by rw [hT2, one_mul, hS2]

/-- Griffiths Eq. (A.59): a matrix is unitary, `U† = U⁻¹`. -/
theorem A59_unitary_def {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    IsUnitaryBook U ↔ Uᴴ * U = 1 ∧ U * Uᴴ = 1 := Iff.rfl

/-- Griffiths Eq. (A.60): a unitary transformation preserves inner products,
`⟨α'|β'⟩ = a†U†Ub = a†b = ⟨α|β⟩` with `a' = U a`, `b' = U b`. -/
theorem A60_unitary_preserves_inner {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : IsUnitaryBook U) (a b : Fin n → ℂ) :
    (U * colMat a)ᴴ * (U * colMat b) = (colMat a)ᴴ * colMat b := by
  unfold IsUnitaryBook IsInverseBook at hU
  obtain ⟨h1, _⟩ := hU
  calc (U * colMat a)ᴴ * (U * colMat b) = (colMat a)ᴴ * (Uᴴ * U) * colMat b := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (colMat a)ᴴ * (1 : Matrix (Fin n) (Fin n) ℂ) * colMat b := by rw [h1]
    _ = (colMat a)ᴴ * colMat b := by rw [Matrix.mul_one]

end Griffiths.ChA
