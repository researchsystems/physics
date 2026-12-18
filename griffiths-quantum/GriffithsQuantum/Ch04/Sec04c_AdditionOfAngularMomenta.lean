import Mathlib

/-!
# Griffiths & Schroeter §4.4.3 "Addition of Angular Momenta" (book pp. 176–180)

Formalises the text of §4.4.3 with mathematical content (Eqs. (4.171)–(4.184), Example 4.5 and the
Clebsch–Gordan examples in the text), together with Problems 4.36–4.41 that appear in this unit.

Conventions.
* Single spin-½ kets are `SpinHalfVec := Fin 2 → ℂ` (index `0 = ↑`, `1 = ↓`); two-particle states
  are `PairVec := Fin 2 → Fin 2 → ℂ`, where `ψ i j` is the amplitude of particle 1 in state `i` and
  particle 2 in state `j`. The product state `|u⟩|v⟩` is `pairProd u v`.
* Spin operators of a single spin-½ particle are `SpinHalfMat` matrices (Eqs. (4.145)–(4.147)).
  `act1 A` acts on particle 1 and `act2 A` on particle 2; the total operator `S = S⁽¹⁾ + S⁽²⁾`
  (Eq. (4.172)) is `totAct`. `totSq` is `S²` and `dot12` is `S⁽¹⁾·S⁽²⁾`.
* All helper definitions live in `Griffiths.Ch4.AddAM`; the book-facing results live in
  `Griffiths.Ch4` and `Griffiths.Ch4.Problem4_N`.
-/

noncomputable section

open Complex Matrix
open scoped ComplexConjugate InnerProductSpace

namespace Griffiths.Ch4.AddAM

/-! ## Single spin-½ and two-particle spin states -/

/-- A single spin-½ ket (Griffiths Eq. (4.139)). -/
abbrev SpinHalfVec := Fin 2 → ℂ

/-- A `2 × 2` complex matrix acting on a single spin-½ ket. -/
abbrev SpinHalfMat := Matrix (Fin 2) (Fin 2) ℂ

/-- A two-particle spin-½ state; `ψ i j` is the amplitude for particle 1 in `i` and particle 2 in `j`
(index `0` = spin up, `1` = spin down). -/
abbrev PairVec := Fin 2 → Fin 2 → ℂ

/-- Spin up, `χ₊ = (1, 0)ᵀ` (Griffiths Eq. (4.140)). -/
def upKet : SpinHalfVec := ![1, 0]

/-- Spin down, `χ₋ = (0, 1)ᵀ` (Griffiths Eq. (4.141)). -/
def downKet : SpinHalfVec := ![0, 1]

/-- The product state `|u⟩|v⟩` of two single-particle states. -/
def pairProd (u v : SpinHalfVec) : PairVec := fun i j => u i * v j

/-- `|↑↑⟩`. -/
def pUU : PairVec := pairProd upKet upKet
/-- `|↑↓⟩`. -/
def pUD : PairVec := pairProd upKet downKet
/-- `|↓↑⟩`. -/
def pDU : PairVec := pairProd downKet upKet
/-- `|↓↓⟩`. -/
def pDD : PairVec := pairProd downKet downKet

/-- The number `1/√2`, as a complex number. -/
def invSqrtTwo : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

/-- `(1/√2)² = 1/2`, used for the normalisation of the triplet and singlet (Griffiths Eqs. (4.175)–(4.176)). -/
lemma invSqrtTwo_sq : invSqrtTwo ^ 2 = 1 / 2 := by
  have h : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  unfold invSqrtTwo
  rw [← Complex.ofReal_pow, h]; norm_num

/-- `2/√2 = √2`, which fixes the coefficient in `S₋|1 0⟩ = √2 ħ |1 −1⟩` (Griffiths Problem 4.37(a)). -/
lemma invSqrtTwo_mul_two : invSqrtTwo * 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : Real.sqrt 2 ≠ 0 := by positivity
  have h : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    field_simp
    linarith [h2]
  unfold invSqrtTwo
  exact_mod_cast h

/-- The triplet state `|1 0⟩ = (|↑↓⟩ + |↓↑⟩)/√2` (Griffiths Eq. (4.175)). -/
def triplet0 : PairVec := invSqrtTwo • (pUD + pDU)

/-- The singlet state `|0 0⟩ = (|↑↓⟩ − |↓↑⟩)/√2` (Griffiths Eq. (4.176)). -/
def singlet : PairVec := invSqrtTwo • (pUD - pDU)

/-! ## Spin matrices for one spin-½ particle (Griffiths Eqs. (4.145)–(4.147), (4.146)) -/

/-- `S_x = (ħ/2) σ_x`. -/
def sxM (ħ : ℝ) : SpinHalfMat := !![0, (ħ : ℂ) / 2; (ħ : ℂ) / 2, 0]

/-- `S_y = (ħ/2) σ_y`. -/
def syM (ħ : ℝ) : SpinHalfMat := !![0, -(I * (ħ : ℂ)) / 2; (I * (ħ : ℂ)) / 2, 0]

/-- `S_z = (ħ/2) σ_z`. -/
def szM (ħ : ℝ) : SpinHalfMat := !![(ħ : ℂ) / 2, 0; 0, -((ħ : ℂ) / 2)]

/-- Raising operator `S₊ = S_x + i S_y` (Griffiths Eq. (4.146)). -/
def spM (ħ : ℝ) : SpinHalfMat := !![0, (ħ : ℂ); 0, 0]

/-- Lowering operator `S₋ = S_x − i S_y` (Griffiths Eq. (4.146)). -/
def smM (ħ : ℝ) : SpinHalfMat := !![0, 0; (ħ : ℂ), 0]

/-! ## Actions on two-particle states -/

/-- `S⁽¹⁾`-type action: the operator `A` acts on particle 1, i.e. `(A ⊗ 1) ψ`. -/
def act1 (A : SpinHalfMat) (ψ : PairVec) : PairVec := fun i j => ∑ k, A i k * ψ k j

/-- `S⁽²⁾`-type action: the operator `A` acts on particle 2, i.e. `(1 ⊗ A) ψ`. -/
def act2 (A : SpinHalfMat) (ψ : PairVec) : PairVec := fun i j => ∑ l, A j l * ψ i l

/-- Total spin component `S_k = S_k⁽¹⁾ + S_k⁽²⁾` (Griffiths Eq. (4.172)) acting on `ψ`. -/
def totAct (A : SpinHalfMat) (ψ : PairVec) : PairVec :=
  fun i j => act1 A ψ i j + act2 A ψ i j

/-- Total spin squared `S² = Σ_k (S_k)²` (Griffiths Eq. (4.177)) acting on `ψ`. -/
def totSq (ħ : ℝ) (ψ : PairVec) : PairVec :=
  totAct (sxM ħ) (totAct (sxM ħ) ψ) + totAct (syM ħ) (totAct (syM ħ) ψ)
    + totAct (szM ħ) (totAct (szM ħ) ψ)

/-- `(S⁽¹⁾)²` acting on `ψ`. -/
def sq1 (ħ : ℝ) (ψ : PairVec) : PairVec :=
  act1 (sxM ħ) (act1 (sxM ħ) ψ) + act1 (syM ħ) (act1 (syM ħ) ψ) + act1 (szM ħ) (act1 (szM ħ) ψ)

/-- `(S⁽²⁾)²` acting on `ψ`. -/
def sq2 (ħ : ℝ) (ψ : PairVec) : PairVec :=
  act2 (sxM ħ) (act2 (sxM ħ) ψ) + act2 (syM ħ) (act2 (syM ħ) ψ) + act2 (szM ħ) (act2 (szM ħ) ψ)

/-- The dot product `S⁽¹⁾·S⁽²⁾` acting on `ψ`. -/
def dot12 (ħ : ℝ) (ψ : PairVec) : PairVec :=
  act1 (sxM ħ) (act2 (sxM ħ) ψ) + act1 (syM ħ) (act2 (syM ħ) ψ)
    + act1 (szM ħ) (act2 (szM ħ) ψ)

/-! ## Algebra of the two-particle spin operators -/

/-- Griffiths Eq. (4.171) (first line), for spin ½: `(S⁽¹⁾)² = (3/4)ħ²` on every two-particle state. -/
theorem sq1_eq (ħ : ℝ) (ψ : PairVec) : sq1 ħ ψ = ((3 / 4 : ℂ) * (ħ : ℂ) ^ 2) • ψ := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq1, act1, sxM, syM, szM, Fin.sum_univ_two, Pi.smul_apply] <;> ring_nf <;>
    (try simp only [Complex.I_sq]) <;> ring

/-- `(S⁽²⁾)² = (3/4)ħ²` on every two-particle state (spin ½ for particle 2). -/
theorem sq2_eq (ħ : ℝ) (ψ : PairVec) : sq2 ħ ψ = ((3 / 4 : ℂ) * (ħ : ℂ) ^ 2) • ψ := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq2, act2, sxM, syM, szM, Fin.sum_univ_two, Pi.smul_apply] <;> ring_nf <;>
    (try simp only [Complex.I_sq]) <;> ring

/-- Griffiths Eq. (4.177): `S² = (S⁽¹⁾)² + (S⁽²⁾)² + 2 S⁽¹⁾·S⁽²⁾` on two-particle states. -/
theorem totSq_expand (ħ : ℝ) (ψ : PairVec) :
    totSq ħ ψ = sq1 ħ ψ + sq2 ħ ψ + (2 : ℂ) • dot12 ħ ψ := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [totSq, totAct, sq1, sq2, dot12, act1, act2, sxM, syM, szM, Fin.sum_univ_two,
      Pi.smul_apply, Pi.add_apply] <;> ring_nf <;>
    (try simp only [Complex.I_sq]) <;> ring

/-- Griffiths Eq. (4.177) in the form used below: `S² ψ = (3/2)ħ² ψ + 2 S⁽¹⁾·S⁽²⁾ ψ`. -/
theorem totSq_eq_dot (ħ : ℝ) (ψ : PairVec) :
    totSq ħ ψ = ((3 / 2 : ℂ) * (ħ : ℂ) ^ 2) • ψ + (2 : ℂ) • dot12 ħ ψ := by
  rw [totSq_expand, sq1_eq, sq2_eq, ← add_smul]
  congr 1
  congr 1
  ring

/-! ## Action of the spin operators on the basis states -/

/-- Griffiths Eq. (4.173)–(4.174) instance: `S_z|↑↑⟩ = ħ|↑↑⟩`. -/
theorem totSz_pUU (ħ : ℝ) : totAct (szM ħ) pUU = (ħ : ℂ) • pUU := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [totAct, act1, act2, szM, pUU, pairProd, upKet, downKet, Fin.sum_univ_two] <;> ring

/-- Griffiths Eq. (4.173)–(4.174) instance: `S_z|↓↓⟩ = −ħ|↓↓⟩`. -/
theorem totSz_pDD (ħ : ℝ) : totAct (szM ħ) pDD = (-(ħ : ℂ)) • pDD := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [totAct, act1, act2, szM, pDD, pairProd, upKet, downKet, Fin.sum_univ_two] <;> ring

/-- `S_z|↑↓⟩ = 0`. -/
theorem totSz_pUD (ħ : ℝ) : totAct (szM ħ) pUD = (0 : ℂ) • pUD := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [totAct, act1, act2, szM, pUD, pairProd, upKet, downKet, Fin.sum_univ_two] <;> ring

/-- `S_z|↓↑⟩ = 0`. -/
theorem totSz_pDU (ħ : ℝ) : totAct (szM ħ) pDU = (0 : ℂ) • pDU := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [totAct, act1, act2, szM, pDU, pairProd, upKet, downKet, Fin.sum_univ_two] <;> ring

/-- Griffiths Eq. (4.175), second line of the calculation before it: the total lowering operator
`S₋ = S₋⁽¹⁾ + S₋⁽²⁾` applied to `|↑↑⟩` gives `ħ(|↓↑⟩ + |↑↓⟩)`. -/
theorem totMinus_pUU (ħ : ℝ) : totAct (smM ħ) pUU = (ħ : ℂ) • (pDU + pUD) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [totAct, act1, act2, smM, pUU, pUD, pDU, pairProd, upKet, downKet, Fin.sum_univ_two] <;> ring

/-- Griffiths Eq. (4.178): `S⁽¹⁾·S⁽²⁾ |1 0⟩ = (ħ²/4)|1 0⟩`. -/
theorem dot12_triplet0 (ħ : ℝ) : dot12 ħ triplet0 = ((ħ : ℂ) ^ 2 / 4) • triplet0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [dot12, act1, act2, sxM, syM, szM, triplet0, pUD, pDU, pairProd, upKet, downKet,
      Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply] <;> ring_nf <;>
    (try simp only [Complex.I_sq]) <;> ring

/-- Griffiths Eq. (4.179): `S⁽¹⁾·S⁽²⁾ |0 0⟩ = −(3ħ²/4)|0 0⟩`. -/
theorem dot12_singlet (ħ : ℝ) : dot12 ħ singlet = (-(3 * (ħ : ℂ) ^ 2 / 4)) • singlet := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [dot12, act1, act2, sxM, syM, szM, singlet, pUD, pDU, pairProd, upKet, downKet,
      Fin.sum_univ_two, Pi.smul_apply, Pi.sub_apply] <;> ring_nf <;>
    (try simp only [Complex.I_sq]) <;> ring

/-- `S⁽¹⁾·S⁽²⁾ |↑↑⟩ = (ħ²/4)|↑↑⟩` (only the `S_z S_z` term contributes). -/
theorem dot12_pUU (ħ : ℝ) : dot12 ħ pUU = ((ħ : ℂ) ^ 2 / 4) • pUU := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [dot12, act1, act2, sxM, syM, szM, pUU, pairProd, upKet, downKet,
      Fin.sum_univ_two, Pi.smul_apply] <;> ring_nf <;>
    (try simp only [Complex.I_sq]) <;> ring

/-- `S⁽¹⁾·S⁽²⁾ |↓↓⟩ = (ħ²/4)|↓↓⟩`. -/
theorem dot12_pDD (ħ : ℝ) : dot12 ħ pDD = ((ħ : ℂ) ^ 2 / 4) • pDD := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [dot12, act1, act2, sxM, syM, szM, pDD, pairProd, upKet, downKet,
      Fin.sum_univ_two, Pi.smul_apply] <;> ring_nf <;>
    (try simp only [Complex.I_sq]) <;> ring

/-- Griffiths Eq. (4.180): `S²|1 0⟩ = 2ħ²|1 0⟩`, so `|1 0⟩` is an eigenstate of `S²` with eigenvalue
`2ħ²` (a triplet state, `s = 1`). -/
theorem totSq_triplet0 (ħ : ℝ) : totSq ħ triplet0 = ((2 : ℂ) * (ħ : ℂ) ^ 2) • triplet0 := by
  rw [totSq_eq_dot, dot12_triplet0, smul_smul, ← add_smul]
  congr 1
  ring

/-- Griffiths Eq. (4.181): `S²|0 0⟩ = 0`, so `|0 0⟩` is the singlet, `s = 0`. -/
theorem totSq_singlet (ħ : ℝ) : totSq ħ singlet = 0 := by
  rw [totSq_eq_dot, dot12_singlet, smul_smul, ← add_smul]
  have h : (3 / 2 : ℂ) * (ħ : ℂ) ^ 2 + 2 * (-(3 * (ħ : ℂ) ^ 2 / 4)) = 0 := by ring
  rw [h, zero_smul]

/-- Griffiths Problem 4.37(c): `|1 1⟩ = |↑↑⟩` is an eigenstate of `S²` with eigenvalue `2ħ²`. -/
theorem totSq_pUU (ħ : ℝ) : totSq ħ pUU = ((2 : ℂ) * (ħ : ℂ) ^ 2) • pUU := by
  rw [totSq_eq_dot, dot12_pUU, smul_smul, ← add_smul]
  congr 1
  ring

/-- Griffiths Problem 4.37(c): `|1 −1⟩ = |↓↓⟩` is an eigenstate of `S²` with eigenvalue `2ħ²`. -/
theorem totSq_pDD (ħ : ℝ) : totSq ħ pDD = ((2 : ℂ) * (ħ : ℂ) ^ 2) • pDD := by
  rw [totSq_eq_dot, dot12_pDD, smul_smul, ← add_smul]
  congr 1
  ring

/-- Griffiths Problem 4.37(a): `S₋|1 0⟩ = √2 ħ |1 −1⟩`. -/
theorem problem4_37a_lower (ħ : ℝ) :
    totAct (smM ħ) triplet0 = ((Real.sqrt 2 : ℂ) * (ħ : ℂ)) • pDD := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [totAct, act1, act2, smM, triplet0, pUD, pDU, pDD, pairProd, upKet, downKet,
      Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply] <;> linear_combination (ħ : ℂ) * invSqrtTwo_mul_two

/-- Griffiths Problem 4.37(b): `S₊|0 0⟩ = 0`. -/
theorem problem4_37b_raise (ħ : ℝ) : totAct (spM ħ) singlet = 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [totAct, act1, act2, spM, singlet, pUD, pDU, pairProd, upKet, downKet,
      Fin.sum_univ_two, Pi.smul_apply, Pi.sub_apply] <;> ring_nf <;>
    (try simp only [Complex.I_sq]) <;> ring

/-- Griffiths Problem 4.37(b): `S₋|0 0⟩ = 0`. -/
theorem problem4_37b_lower (ħ : ℝ) : totAct (smM ħ) singlet = 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [totAct, act1, act2, smM, singlet, pUD, pDU, pairProd, upKet, downKet,
      Fin.sum_univ_two, Pi.smul_apply, Pi.sub_apply] <;> ring_nf <;>
    (try simp only [Complex.I_sq]) <;> ring

/-! ## Abstract algebra of the total angular momentum -/

/-- Griffiths Eqs. (4.173)–(4.174): if `|v⟩` has `S_z⁽¹⁾ v = m₁ħ v` and `S_z⁽²⁾ v = m₂ħ v`, then the
total `S_z = S_z⁽¹⁾ + S_z⁽²⁾` gives `S_z v = (m₁ + m₂)ħ v`, i.e. `m = m₁ + m₂`. -/
theorem composite_Sz {V : Type*} [AddCommGroup V] [Module ℂ V] (S1 S2 : V →ₗ[ℂ] V) (ħ m1 m2 : ℂ)
    (v : V) (h1 : S1 v = (m1 * ħ) • v) (h2 : S2 v = (m2 * ħ) • v) :
    (S1 + S2) v = ((m1 + m2) * ħ) • v := by
  rw [LinearMap.add_apply, h1, h2, ← add_smul]
  ring_nf

/-- Griffiths Eq. (4.171), as a predicate on an abstract two-particle eigenvector: the composite
ket `v = |s₁ s₂ m₁ m₂⟩` satisfies the four eigenvalue equations `(S⁽¹⁾)² v = s₁(s₁+1)ħ² v`,
`(S⁽²⁾)² v = s₂(s₂+1)ħ² v`, `S_z⁽¹⁾ v = m₁ħ v`, `S_z⁽²⁾ v = m₂ħ v`. -/
def CompositeKetEqs {V : Type*} [AddCommGroup V] [Module ℂ V] (ħ s1 s2 m1 m2 : ℝ)
    (S1sq S2sq S1z S2z : V →ₗ[ℂ] V) (v : V) : Prop :=
  S1sq v = ((s1 * (s1 + 1) * ħ ^ 2 : ℝ) : ℂ) • v ∧
  S2sq v = ((s2 * (s2 + 1) * ħ ^ 2 : ℝ) : ℂ) • v ∧
  S1z v = ((m1 * ħ : ℝ) : ℂ) • v ∧
  S2z v = ((m2 * ħ : ℝ) : ℂ) • v

/-- Griffiths Eqs. (4.173)–(4.174) from the eigenvalue equations (4.171): the z-component of the
total spin of `|s₁ s₂ m₁ m₂⟩` is `ħ(m₁ + m₂)`, so `m = m₁ + m₂`. -/
theorem composite_Sz_of_eq4171 {V : Type*} [AddCommGroup V] [Module ℂ V] (ħ s1 s2 m1 m2 : ℝ)
    (S1sq S2sq S1z S2z : V →ₗ[ℂ] V) (v : V)
    (h : CompositeKetEqs ħ s1 s2 m1 m2 S1sq S2sq S1z S2z v) :
    (S1z + S2z) v = (((m1 + m2 : ℝ) * ħ : ℝ) : ℂ) • v := by
  obtain ⟨-, -, h1, h2⟩ := h
  rw [LinearMap.add_apply, h1, h2, ← add_smul]
  congr 1
  push_cast
  ring

/-- Griffiths Eq. (4.177), for an arbitrary ring: if the two particles' operators commute
(`S⁽¹⁾` and `S⁽²⁾` act on different particles), then
`(S⁽¹⁾ + S⁽²⁾)·(S⁽¹⁾ + S⁽²⁾) = S⁽¹⁾·S⁽¹⁾ + S⁽²⁾·S⁽²⁾ + 2 S⁽¹⁾·S⁽²⁾`. -/
theorem sq_sum_expand {R : Type*} [Ring R] (a b : Fin 3 → R) (hab : ∀ i j, Commute (a i) (b j)) :
    (∑ i, (a i + b i) * (a i + b i)) =
      (∑ i, a i * a i) + (∑ i, b i * b i) + (2 : R) * ∑ i, a i * b i := by
  have key : ∀ i, (a i + b i) * (a i + b i) = a i * a i + b i * b i + (a i * b i + a i * b i) := by
    intro i
    have h := (hab i i).eq
    calc (a i + b i) * (a i + b i) = a i * a i + a i * b i + b i * a i + b i * b i := by noncomm_ring
      _ = _ := by rw [← h]; abel
  simp only [key, Finset.sum_add_distrib, Finset.mul_sum, two_mul]

/-! ## Commutators of total spin (Griffiths Problem 4.41) -/

/-- The Levi-Civita symbol `ε_{ijk}` (values in `ℂ`), indices in `Fin 3` (`0 = x`, `1 = y`, `2 = z`). -/
def levi : Fin 3 → Fin 3 → Fin 3 → ℂ :=
  ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
    ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]

/-- Cyclic symmetry `ε_{mkl} = ε_{klm}` of the Levi-Civita symbol (Griffiths Eq. (4.185), Problem 4.41). -/
lemma levi_cyc (m k l : Fin 3) : levi m k l = levi k l m := by
  fin_cases m <;> fin_cases k <;> fin_cases l <;> simp [levi]

/-- The part of `Σ_{i,l} ε_{ikl}(a_i a_l + a_l a_i)` that vanishes by antisymmetry of `ε`. -/
lemma sym_sum_zero {R : Type*} [Ring R] [Algebra ℂ R] (a : Fin 3 → R) (k : Fin 3) :
    ∑ i, ∑ l, levi i k l • (a i * a l + a l * a i) = 0 := by
  fin_cases k <;> simp [Fin.sum_univ_three, levi] <;> abel

/-- One index `i` of the commutator `[S², S_k⁽¹⁾]`: the term coming from `(S⁽¹⁾_i + S⁽²⁾_i)²`
(the commutation of `S⁽¹⁾` with `S⁽²⁾` is used, and `[S_i⁽¹⁾, S_k⁽¹⁾] = κ ε_{ikl} S_l⁽¹⁾`). -/
lemma problem4_41_term {R : Type*} [Ring R] [Algebra ℂ R] (κ : ℂ) (a b : Fin 3 → R)
    (hab : ∀ i j, Commute (a i) (b j))
    (hA : ∀ i j, a i * a j - a j * a i = κ • ∑ l, levi i j l • a l) (i k : Fin 3) :
    (a i + b i) * (a i + b i) * a k - a k * ((a i + b i) * (a i + b i)) =
      κ • ∑ l, levi i k l • (a i * a l + a l * a i + (a l * b i + a l * b i)) := by
  have hbz : Commute (b i) (a k) := (hab k i).symm
  have hbb : Commute (b i * b i) (a k) := hbz.mul_left hbz
  have hyz : b i * a k = a k * b i := hbz.eq
  have hyx : b i * a i = a i * b i := (hab i i).symm.eq
  have hC := hA i k
  have hsq : (a i + b i) * (a i + b i) = a i * a i + b i * b i + (a i * b i + a i * b i) := by
    calc (a i + b i) * (a i + b i) = a i * a i + a i * b i + b i * a i + b i * b i := by noncomm_ring
      _ = _ := by rw [hyx]; abel
  rw [hsq]
  have e1 : a i * a i * a k - a k * (a i * a i) =
      a i * (a i * a k - a k * a i) + (a i * a k - a k * a i) * a i := by noncomm_ring
  have e2 : a i * b i * a k - a k * (a i * b i) = (a i * a k - a k * a i) * b i := by
    have h1 : a i * b i * a k = a i * a k * b i := by
      rw [mul_assoc, hyz, ← mul_assoc]
    rw [h1, sub_mul]
    simp only [mul_assoc]
  have e3 : b i * b i * a k - a k * (b i * b i) = 0 := sub_eq_zero.mpr hbb.eq
  have expand : (a i * a i + b i * b i + (a i * b i + a i * b i)) * a k
      - a k * (a i * a i + b i * b i + (a i * b i + a i * b i)) =
      (a i * a i * a k - a k * (a i * a i)) + (b i * b i * a k - a k * (b i * b i)) +
        ((a i * b i * a k - a k * (a i * b i)) + (a i * b i * a k - a k * (a i * b i))) := by
    noncomm_ring
  rw [expand, e1, e2, e3, hC]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_add,
    Finset.smul_sum, Finset.sum_add_distrib, add_zero]

/-- Griffiths Problem 4.41 (generalised): if the `S⁽¹⁾_i` satisfy `[S_i, S_j] = κ ε_{ijl} S_l`
(for `κ = iħ`) and commute with the `S⁽²⁾_j`, then for the total `S² = (S⁽¹⁾+S⁽²⁾)·(S⁽¹⁾+S⁽²⁾)`,
`[S², S_k⁽¹⁾] = 2κ Σ_{l,m} ε_{klm} S_l⁽¹⁾ S_m⁽²⁾`, i.e. `[S², S⁽¹⁾] = 2iħ (S⁽¹⁾ × S⁽²⁾)` (Eq. 4.185). -/
theorem problem4_41_generic {R : Type*} [Ring R] [Algebra ℂ R] (κ : ℂ) (a b : Fin 3 → R)
    (hab : ∀ i j, Commute (a i) (b j))
    (hA : ∀ i j, a i * a j - a j * a i = κ • ∑ l, levi i j l • a l) (k : Fin 3) :
    (∑ i, (a i + b i) * (a i + b i)) * a k - a k * (∑ i, (a i + b i) * (a i + b i)) =
      (2 * κ) • ∑ l, ∑ m, levi k l m • (a l * b m) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun i _ => problem4_41_term κ a b hab hA i k)]
  rw [← Finset.smul_sum]
  have h0 := sym_sum_zero a k
  simp only [smul_add, Finset.sum_add_distrib] at h0
  have hY : ∑ x, ∑ x_1, levi x k x_1 • (a x_1 * b x) = ∑ l, ∑ m, levi k l m • (a l * b m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    rw [levi_cyc]
  simp only [Finset.sum_add_distrib, smul_add]
  have hX : κ • ∑ x, ∑ x_1, levi x k x_1 • (a x * a x_1) + κ • ∑ x, ∑ x_1, levi x k x_1 • (a x_1 * a x) = 0 := by
    rw [← smul_add, h0, smul_zero]
  rw [hX, zero_add, hY, ← add_smul]
  congr 1
  ring

/-! ## Example 4.5: two spin-½ particles -/

/-- The inner product `⟨ψ|φ⟩ = Σ_{ij} ψ_{ij}* φ_{ij}` on two-particle states. -/
def pairInner (ψ φ : PairVec) : ℂ := ∑ i, ∑ j, conj (ψ i j) * φ i j

/-- The four product states of Example 4.5, in the order `↑↑, ↑↓, ↓↑, ↓↓`. -/
def fourStates : Fin 4 → PairVec := ![pUU, pUD, pDU, pDD]

/-- Griffiths Example 4.5: the four product states `|↑↑⟩, |↑↓⟩, |↓↑⟩, |↓↓⟩` form an orthonormal
basis of the two-particle spin space. -/
theorem example45_orthonormal (a b : Fin 4) :
    pairInner (fourStates a) (fourStates b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pairInner, fourStates, pUU, pUD, pDU, pDD, pairProd, upKet, downKet, Fin.sum_univ_two]

/-- Griffiths Example 4.5 / Eqs. (4.173)–(4.174): `S_z|↑↓⟩ = 0` and `S_z|↓↑⟩ = 0` (so `m = 0`
for both `|1 0⟩` and `|0 0⟩` components). -/
theorem totSz_triplet0 (ħ : ℝ) : totAct (szM ħ) triplet0 = 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [totAct, act1, act2, szM, triplet0, pUD, pDU, pairProd, upKet, downKet,
      Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply] <;> ring_nf <;>
    (try simp only [Complex.I_sq]) <;> ring

/-- Griffiths Eqs. (4.175)–(4.176): `S_z` on the singlet is zero (`m = 0`). -/
theorem totSz_singlet (ħ : ℝ) : totAct (szM ħ) singlet = 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [totAct, act1, act2, szM, singlet, pUD, pDU, pairProd, upKet, downKet,
      Fin.sum_univ_two, Pi.smul_apply, Pi.sub_apply] <;> ring_nf <;>
    (try simp only [Complex.I_sq]) <;> ring

/-! ## Eq. (4.182): allowed total spins -/

/-- The total spins `s` of two angular momenta `s₁, s₂` (with `n₁ = 2s₁`, `n₂ = 2s₂`), recorded as
the doubled values `2s`: `2s ∈ {n₁+n₂, n₁+n₂−2, …, |n₁−n₂|}` (Griffiths Eq. (4.182)). -/
def allowedTwiceSpins (n1 n2 : ℕ) : Finset ℕ :=
  (Finset.range (min n1 n2 + 1)).image (fun k => n1 + n2 - 2 * k)

/-- Membership in the list of Eq. (4.182). -/
theorem mem_allowedTwiceSpins {n1 n2 N : ℕ} :
    N ∈ allowedTwiceSpins n1 n2 ↔ ∃ k, k ≤ min n1 n2 ∧ N = n1 + n2 - 2 * k := by
  simp only [allowedTwiceSpins, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

/-- Griffiths Eq. (4.182): the highest total spin is `s₁ + s₂` (`2s = n₁ + n₂`). -/
theorem eq4182_top (n1 n2 : ℕ) : n1 + n2 ∈ allowedTwiceSpins n1 n2 :=
  mem_allowedTwiceSpins.mpr ⟨0, by omega, by omega⟩

/-- Griffiths Eq. (4.182): the lowest total spin is `|s₁ − s₂|` (`2s = |n₁ − n₂|`). -/
theorem eq4182_bottom (n1 n2 : ℕ) : max n1 n2 - min n1 n2 ∈ allowedTwiceSpins n1 n2 :=
  mem_allowedTwiceSpins.mpr ⟨min n1 n2, le_refl _, by omega⟩

/-- Griffiths Problem 4.38(a): for three spin-½ quarks, `2s ∈ {3, 1}`, i.e. the baryon spins are
`3/2` and `1/2`. (Two quarks give `2s₁₂ ∈ {2, 0}`; then adding a third spin ½ gives `2s ∈ {3, 1}`
from `2s₁₂ = 2` and `{1}` from `2s₁₂ = 0`.) -/
theorem problem4_38a :
    (allowedTwiceSpins 1 1).biUnion (fun N => allowedTwiceSpins N 1) = {3, 1} := by
  decide

/-- Griffiths Problem 4.38(b): a quark–antiquark pair (both spin ½, no orbital angular momentum) has
`2s ∈ {2, 0}`, i.e. meson spins `1` and `0`. -/
theorem problem4_38b : allowedTwiceSpins 1 1 = {2, 0} := by
  decide

/-! ## Problem 4.39: Clebsch–Gordan table for two spin-½ particles -/

/-- The Clebsch–Gordan expansion `|s m⟩ = Σ_{m₁+m₂=m} C |m₁ m₂⟩` for two spin-½ particles, from
Table 4.8 (`1/2 × 1/2`). Index `0 = ↑` (m = +½), `1 = ↓` (m = −½). -/
def cgVec (S M : ℤ) : PairVec := fun i j =>
  if S = 1 ∧ M = 1 then (if i = 0 ∧ j = 0 then 1 else 0)
  else if S = 1 ∧ M = 0 then (if i ≠ j then invSqrtTwo else 0)
  else if S = 1 ∧ M = -1 then (if i = 1 ∧ j = 1 then 1 else 0)
  else if S = 0 ∧ M = 0 then
    (if i = 0 ∧ j = 1 then invSqrtTwo else if i = 1 ∧ j = 0 then -invSqrtTwo else 0)
  else 0

/-- Griffiths Problem 4.39 (Eq. 4.175, `s = 1, m = 1`): `|1 1⟩ = |↑↑⟩`. -/
theorem problem4_39_11 : cgVec 1 1 = pUU := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [cgVec, pUU, pairProd, upKet, downKet]

/-- Griffiths Problem 4.39 (Eq. 4.175, `s = 1, m = 0`): `|1 0⟩ = (|↑↓⟩ + |↓↑⟩)/√2`. -/
theorem problem4_39_10 : cgVec 1 0 = triplet0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [cgVec, triplet0, pUD, pDU, pairProd, upKet, downKet, Pi.smul_apply, Pi.add_apply]

/-- Griffiths Problem 4.39 (Eq. 4.175, `s = 1, m = −1`): `|1 −1⟩ = |↓↓⟩`. -/
theorem problem4_39_1m1 : cgVec 1 (-1) = pDD := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [cgVec, pDD, pairProd, upKet, downKet]

/-- Griffiths Problem 4.39 (Eq. 4.176, `s = 0`): `|0 0⟩ = (|↑↓⟩ − |↓↑⟩)/√2`. -/
theorem problem4_39_00 : cgVec 0 0 = singlet := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [cgVec, singlet, pUD, pDU, pairProd, upKet, downKet, Pi.smul_apply, Pi.sub_apply]

/-- Griffiths Eq. (4.184) for two spin-½ particles (the inverse of Table 4.8): the product states
are combinations of the triplet and singlet, `|↑↓⟩ = (|1 0⟩ + |0 0⟩)/√2`. -/
theorem eq4184_pUD : pUD = invSqrtTwo • (triplet0 + singlet) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [triplet0, singlet, pUD, pDU, pairProd, upKet, downKet, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply] <;>
    first | rfl | linear_combination (-2 : ℂ) * invSqrtTwo_sq | linear_combination (2 : ℂ) * invSqrtTwo_sq

/-- Griffiths Eq. (4.184) for two spin-½ particles: `|↓↑⟩ = (|1 0⟩ − |0 0⟩)/√2`. -/
theorem eq4184_pDU : pDU = invSqrtTwo • (triplet0 - singlet) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [triplet0, singlet, pUD, pDU, pairProd, upKet, downKet, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply] <;>
    first | rfl | linear_combination (-2 : ℂ) * invSqrtTwo_sq | linear_combination (2 : ℂ) * invSqrtTwo_sq

/-! ## Worked CG examples from the text (normalisation and probabilities) -/

/-- Text, §4.4.3: `|3 0⟩ = (1/√5)|2 1⟩|1 −1⟩ + √(3/5)|2 0⟩|1 0⟩ + (1/√5)|2 −1⟩|1 1⟩`; the squared
coefficients (the probabilities for `S_z⁽¹⁾ = ħ, 0, −ħ`) sum to one. -/
theorem cg_example_2x1_normalised :
    (1 / Real.sqrt 5) ^ 2 + (Real.sqrt (3 / 5)) ^ 2 + (1 / Real.sqrt 5) ^ 2 = (1 : ℝ) := by
  rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Text, §4.4.3: the shaded row of the `3/2 × 1` table, `|3/2 1 1/2 0⟩ = √(3/5)|5/2 1/2⟩ +
√(1/15)|3/2 1/2⟩ − √(1/3)|1/2 1/2⟩`; the probabilities `3/5, 1/15, 1/3` sum to one. -/
theorem cg_example_32x1_normalised :
    (Real.sqrt (3 / 5)) ^ 2 + (Real.sqrt (1 / 15)) ^ 2 + (-(Real.sqrt (1 / 3))) ^ 2 = (1 : ℝ) := by
  rw [neg_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Griffiths Problem 4.41, z-component of Eq. (4.185): `[S², S_z⁽¹⁾] = 2iħ (S_x⁽¹⁾ S_y⁽²⁾ − S_y⁽¹⁾ S_x⁽²⁾)`
(indices `0 = x`, `1 = y`, `2 = z`; `κ = iħ`). -/
theorem problem4_41_z {R : Type*} [Ring R] [Algebra ℂ R] (κ : ℂ) (a b : Fin 3 → R)
    (hab : ∀ i j, Commute (a i) (b j))
    (hA : ∀ i j, a i * a j - a j * a i = κ • ∑ l, levi i j l • a l) :
    (∑ i, (a i + b i) * (a i + b i)) * a 2 - a 2 * (∑ i, (a i + b i) * (a i + b i)) =
      (2 * κ) • (a 0 * b 1 - a 1 * b 0) := by
  rw [problem4_41_generic κ a b hab hA 2]
  simp [Fin.sum_univ_three, levi, smul_sub]
  abel

/-! ## Problem 4.36: electron in an oscillating field `B = B₀ cos(ωt) k̂` -/

namespace Problem4_36

/-- The Hamiltonian `H = −γ S·B` (Griffiths §4.4.2) for `B = B₀ cos(ωt) k̂`, with `S = (ħ/2)σ`;
since only `B_z` is nonzero this is `−γ B₀ cos(ωt) S_z`. Problem 4.36(a). -/
def hamiltonian (γ B0 ω ħ t : ℝ) : SpinHalfMat :=
  (-(γ * B0 * Real.cos (ω * t)) : ℂ) • szM ħ

/-- Problem 4.36(a): the Hamiltonian matrix,
`H = [[−γB₀cos(ωt) ħ/2, 0], [0, γB₀cos(ωt) ħ/2]]`. -/
theorem hamiltonian_matrix (γ B0 ω ħ t : ℝ) :
    hamiltonian γ B0 ω ħ t =
      !![-((γ * B0 * Real.cos (ω * t) * ħ / 2 : ℝ) : ℂ), 0;
         0, ((γ * B0 * Real.cos (ω * t) * ħ / 2 : ℝ) : ℂ)] := by
  unfold hamiltonian szM
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> push_cast <;> ring

/-- The phase `α(t) = γB₀ sin(ωt)/(2ω)` appearing in the solution of Problem 4.36(b). -/
def alpha (γ B0 ω t : ℝ) : ℝ := γ * B0 * Real.sin (ω * t) / (2 * ω)

/-- The solution `χ(t) = (e^{iα} χ₊^{(x)}-like phase) …`: explicitly
`χ(t) = (e^{iα(t)}/√2, e^{−iα(t)}/√2)ᵀ` (Problem 4.36(b)). -/
def chi (γ B0 ω t : ℝ) : SpinHalfVec :=
  ![Complex.exp (I * (alpha γ B0 ω t : ℂ)) * invSqrtTwo,
    Complex.exp (-I * (alpha γ B0 ω t : ℂ)) * invSqrtTwo]

/-- The spin-up state along `x`, `χ₊^{(x)} = (1, 1)ᵀ/√2` (Griffiths Eq. (4.150)-type normalisation). -/
def xUp : SpinHalfVec := ![invSqrtTwo, invSqrtTwo]

/-- The spin-down state along `x`, `χ₋^{(x)} = (1, −1)ᵀ/√2`. -/
def xDown : SpinHalfVec := ![invSqrtTwo, -invSqrtTwo]

/-- Problem 4.36(b): the initial condition `χ(0) = χ₊^{(x)}`. -/
theorem chi_zero (γ B0 ω : ℝ) : chi γ B0 ω 0 = xUp := by
  funext k
  fin_cases k <;> simp [chi, xUp, alpha]

/-- Derivative of the phase `α(t) = γB₀ sin(ωt)/(2ω)` of Griffiths Problem 4.36(b). -/
lemma alpha_hasDerivAt (γ B0 ω : ℝ) (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (fun τ => alpha γ B0 ω τ) (γ * B0 * Real.cos (ω * t) / 2) t := by
  have h1 : HasDerivAt (fun τ => Real.sin (ω * τ)) (Real.cos (ω * t) * ω) t := by
    have := ((hasDerivAt_id t).const_mul ω).sin
    simpa using this
  have h2 := (h1.const_mul (γ * B0)).div_const (2 * ω)
  convert h2 using 1
  · funext τ
    unfold alpha
    ring
  · field_simp

/-- Problem 4.36(b): `χ(t)` solves the time-dependent Schrödinger equation
`iħ ∂χ/∂t = H(t) χ` for the Hamiltonian of part (a). Stated componentwise: each component has a
derivative `d` with `iħ d = (H χ)ₖ`. -/
theorem chi_solves_tdse (γ B0 ω ħ t : ℝ) (hω : ω ≠ 0) (k : Fin 2) :
    ∃ d : ℂ, HasDerivAt (fun τ => chi γ B0 ω τ k) d t ∧
      I * (ħ : ℂ) * d = (hamiltonian γ B0 ω ħ t *ᵥ chi γ B0 ω t) k := by
  have hα := alpha_hasDerivAt γ B0 ω hω t
  have hα' := hα.ofReal_comp
  fin_cases k
  · refine ⟨Complex.exp (I * (alpha γ B0 ω t : ℂ)) * (I * ((γ * B0 * Real.cos (ω * t) / 2 : ℝ) : ℂ))
        * invSqrtTwo, ?_, ?_⟩
    · exact (((hα'.const_mul I).cexp).mul_const invSqrtTwo)
    · simp [hamiltonian, szM, chi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
  · refine ⟨Complex.exp (-I * (alpha γ B0 ω t : ℂ)) * (-I * ((γ * B0 * Real.cos (ω * t) / 2 : ℝ) : ℂ))
        * invSqrtTwo, ?_, ?_⟩
    · exact (((hα'.const_mul (-I)).cexp).mul_const invSqrtTwo)
    · simp [hamiltonian, szM, chi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring

/-- The overlap `⟨x|χ⟩ = Σᵢ x̄ᵢ χᵢ` of two single-particle spin states. -/
def pInner (x χ : SpinHalfVec) : ℂ := ∑ i, conj (x i) * χ i

/-- `e^{iy} − e^{−iy} = 2i sin y`, used in the spin-flip probability of Griffiths Problem 4.36(c). -/
lemma exp_pm_I_mul (y : ℝ) :
    Complex.exp (I * (y : ℂ)) - Complex.exp (-I * (y : ℂ)) = 2 * I * (Real.sin y : ℂ) := by
  have e1 : Complex.exp (I * (y : ℂ)) = Complex.cos y + Complex.sin y * I := by
    rw [mul_comm, Complex.exp_mul_I]
  have e2 : Complex.exp (-I * (y : ℂ)) = Complex.cos y - Complex.sin y * I := by
    rw [show -I * (y : ℂ) = ((-y : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [e1, e2, ← Complex.ofReal_sin]
  ring

/-- Problem 4.36(c): the probability of obtaining `S_x = −ħ/2` at time `t` is
`|⟨χ₋^{(x)}|χ(t)⟩|² = sin²(γB₀ sin(ωt)/(2ω))`. -/
theorem problem4_36c (γ B0 ω t : ℝ) :
    Complex.normSq (pInner xDown (chi γ B0 ω t)) = Real.sin (alpha γ B0 ω t) ^ 2 := by
  have hc : conj invSqrtTwo = invSqrtTwo := by
    unfold invSqrtTwo
    exact Complex.conj_ofReal _
  have key := exp_pm_I_mul (alpha γ B0 ω t)
  have hsum : pInner xDown (chi γ B0 ω t) = I * (Real.sin (alpha γ B0 ω t) : ℂ) := by
    unfold pInner xDown chi
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      map_neg, hc]
    linear_combination (invSqrtTwo) ^ 2 * key + 2 * I * (Real.sin (alpha γ B0 ω t) : ℂ) * invSqrtTwo_sq
  rw [hsum, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Problem 4.36(d), first half: complete flip (probability one) of `S_x` occurs at some time
exactly when `π ω ≤ |γ| B₀`; so the minimum field for a complete flip is `B₀ = π ω / |γ|`. -/
theorem problem4_36d (γ B0 ω : ℝ) (hω : 0 < ω) (hB : 0 < B0) :
    (∃ t : ℝ, Real.sin (alpha γ B0 ω t) ^ 2 = 1) ↔ Real.pi * ω ≤ |γ| * B0 := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = γ * B0 / (2 * ω) := ⟨_, rfl⟩
  have hc : ∀ t, alpha γ B0 ω t = c * Real.sin (ω * t) := by
    intro t; rw [hcdef]; unfold alpha; ring
  have habs : |c| = |γ| * B0 / (2 * ω) := by
    rw [hcdef, abs_div, abs_mul, abs_of_pos hB, abs_of_pos (by positivity : (0 : ℝ) < 2 * ω)]
  constructor
  · rintro ⟨t, ht⟩
    have hcos2 : Real.cos (alpha γ B0 ω t) ^ 2 = 0 := by
      have := Real.sin_sq_add_cos_sq (alpha γ B0 ω t)
      linarith
    have hcos : Real.cos (alpha γ B0 ω t) = 0 := (pow_eq_zero_iff two_ne_zero).mp hcos2
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
    have hk1 : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
      have h1 : (1 : ℝ) ≤ |((2 * k + 1 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (by omega)
      push_cast at h1
      exact h1
    have hA : Real.pi / 2 ≤ |alpha γ B0 ω t| := by
      rw [hk, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
      nlinarith [Real.pi_pos]
    have hle : |alpha γ B0 ω t| ≤ |c| := by
      rw [hc t, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg c) (Real.abs_sin_le_one _)
    have hpc : Real.pi / 2 ≤ |γ| * B0 / (2 * ω) := by
      rw [← habs]; linarith
    rw [le_div_iff₀ (by positivity)] at hpc
    nlinarith
  · intro hle
    have hc_abs : Real.pi / 2 ≤ |c| := by
      rw [habs, le_div_iff₀ (by positivity)]
      nlinarith
    have hcne : c ≠ 0 := by
      intro h; rw [h, abs_zero] at hc_abs; linarith [Real.pi_pos]
    obtain ⟨s0, hs0def⟩ : ∃ s0 : ℝ, s0 = Real.pi / (2 * c) := ⟨_, rfl⟩
    have hs0abs : |s0| ≤ 1 := by
      have : |s0| = Real.pi / (2 * |c|) := by
        rw [hs0def, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
      rw [this, div_le_one (by positivity)]
      linarith
    obtain ⟨h1, h2⟩ := abs_le.mp hs0abs
    have hcs : c * s0 = Real.pi / 2 := by
      rw [hs0def]; field_simp
    refine ⟨Real.arcsin s0 / ω, ?_⟩
    have hsin : Real.sin (ω * (Real.arcsin s0 / ω)) = s0 := by
      have : ω * (Real.arcsin s0 / ω) = Real.arcsin s0 := by field_simp
      rw [this, Real.sin_arcsin h1 h2]
    rw [hc, hsin, hcs, Real.sin_pi_div_two]
    norm_num

/-- Problem 4.36(d), second half: the minimum field for a complete flip is `B₀ = π ω / |γ|`
(the set of fields with a complete flip at some time has least element `π ω / |γ|`). -/
theorem problem4_36d_min (γ ω : ℝ) (hγ : γ ≠ 0) (hω : 0 < ω) :
    IsLeast {B : ℝ | 0 < B ∧ ∃ t : ℝ, Real.sin (alpha γ B ω t) ^ 2 = 1}
      (Real.pi * ω / |γ|) := by
  have habs : 0 < |γ| := abs_pos.mpr hγ
  have hpos : 0 < Real.pi * ω / |γ| := div_pos (mul_pos Real.pi_pos hω) habs
  constructor
  · refine ⟨hpos, ?_⟩
    rw [problem4_36d γ (Real.pi * ω / |γ|) ω hω hpos]
    have hid : |γ| * (Real.pi * ω / |γ|) = Real.pi * ω := by field_simp
    exact hid.ge
  · rintro B ⟨hB, t, ht⟩
    have := (problem4_36d γ B ω hω hB).mp ⟨t, ht⟩
    rw [div_le_iff₀ habs]
    linarith

end Problem4_36

/-! ## Problem 4.40: spin 1 ⊗ spin 2 and spin 1 ⊗ spin ½ (Clebsch–Gordan coefficients by hand)

Two-particle states of a spin-1 particle (index `a : Fin 3`, `m₁ = a − 1`) and a particle of spin
`n` (index `b : Fin n`) are functions `Fin 3 → Fin n → ℂ`. The ladder matrices are those of
`ℓ = 1` and of spin 2 (`S₊|m⟩ = ħ√(j(j+1) − m(m+1))|m+1⟩`), written with `x = √2`, `y = √3`
(so `√6 = x y`). -/

namespace Problem4_40

/-- Spin-1 raising operator `L₊` (index `a`, `m = a − 1`), with `x = √2`. -/
def Lp (x : ℂ) (ħ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; x * ħ, 0, 0; 0, x * ħ, 0]

/-- Spin-1 lowering operator `L₋`. -/
def Lm (x : ℂ) (ħ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![0, x * ħ, 0; 0, 0, x * ħ; 0, 0, 0]

/-- Spin-1 `L_z = ħ diag(−1, 0, 1)`. -/
def Lz (ħ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun a => ((a.val : ℂ) - 1) * ħ

/-- Spin-2 raising operator (index `b`, `m = b − 2`), with `x = √2`, `y = √3`. -/
def Sp5 (x y : ℂ) (ħ : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 0, 0, 0, 0; 2 * ħ, 0, 0, 0, 0; 0, x * y * ħ, 0, 0, 0; 0, 0, x * y * ħ, 0, 0;
    0, 0, 0, 2 * ħ, 0]

/-- Spin-2 lowering operator. -/
def Sm5 (x y : ℂ) (ħ : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 2 * ħ, 0, 0, 0; 0, 0, x * y * ħ, 0, 0; 0, 0, 0, x * y * ħ, 0; 0, 0, 0, 0, 2 * ħ;
    0, 0, 0, 0, 0]

/-- Spin-2 `S_z = ħ diag(−2, …, 2)`. -/
def Sz5 (ħ : ℝ) : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal fun b => ((b.val : ℂ) - 2) * ħ

/-- `(A ⊗ B) ψ`: `A` acts on the first (spin-1) factor and `B` on the second. -/
def opLS {n : ℕ} (M : Matrix (Fin 3) (Fin 3) ℂ) (N : Matrix (Fin n) (Fin n) ℂ)
    (ψ : Fin 3 → Fin n → ℂ) : Fin 3 → Fin n → ℂ :=
  fun a b => ∑ a', ∑ b', M a a' * N b b' * ψ a' b'

/-- `J_z ψ = (L_z ⊗ 1 + 1 ⊗ S_z) ψ`. -/
def Jz {n : ℕ} (M : Matrix (Fin 3) (Fin 3) ℂ) (N : Matrix (Fin n) (Fin n) ℂ)
    (ψ : Fin 3 → Fin n → ℂ) : Fin 3 → Fin n → ℂ :=
  fun a b => (∑ a', M a a' * ψ a' b) + ∑ b', N b b' * ψ a b'

/-- `J² ψ = (L² + S²) ψ + 2 L·S ψ` with `L·S = L_z S_z + (L₊S₋ + L₋S₊)/2`
(Griffiths Eqs. (4.177), (4.183)-type total-angular-momentum algebra); `c = L² + S²`. -/
def J2 {n : ℕ} (c : ℂ) (Lpm Lmm Lzm : Matrix (Fin 3) (Fin 3) ℂ)
    (Spm Smm Szm : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin 3 → Fin n → ℂ) : Fin 3 → Fin n → ℂ :=
  fun a b => c * ψ a b + (2 : ℂ) * opLS Lzm Szm ψ a b
    + (opLS Lpm Smm ψ a b + opLS Lmm Spm ψ a b)

/-- The unnormalised state `w = √2 |−1, 2⟩ + 4 |0, 1⟩ + 2√3 |1, 0⟩` (Problem 4.40(a)). -/
def wState (x y : ℂ) : Fin 3 → Fin 5 → ℂ :=
  ![![0, 0, 0, 0, x], ![0, 0, 0, 4, 0], ![0, 0, 2 * y, 0, 0]]

/-- Problem 4.40(a): `J_z w = ħ w` (so `m = 1`). -/
theorem wState_Jz (x y : ℂ) (hx : x * x = 2) (hy : y * y = 3) (ħ : ℝ) :
    Jz (Lz ħ) (Sz5 ħ) (wState x y) = (ħ : ℂ) • wState x y := by
  have hx2 : x ^ 2 = 2 := by rw [sq]; exact hx
  have hy2 : y ^ 2 = 3 := by rw [sq]; exact hy
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [Jz, wState, Lz, Sz5, Fin.sum_univ_three, Fin.sum_univ_five, Matrix.diagonal_apply] <;>
    (try ring_nf) <;> (try simp only [hx2, hy2]) <;> (try ring_nf) <;> (try simp)

/-- Problem 4.40(a): `J² w = 12 ħ² w`, i.e. `w` has total spin `s = 3` (`s(s+1) = 12`). -/
theorem wState_J2 (x y : ℂ) (hx : x * x = 2) (hy : y * y = 3) (ħ : ℝ) :
    J2 (8 * (ħ : ℂ) ^ 2) (Lp x ħ) (Lm x ħ) (Lz ħ) (Sp5 x y ħ) (Sm5 x y ħ) (Sz5 ħ) (wState x y)
      = (12 * (ħ : ℂ) ^ 2) • wState x y := by
  have hx2 : x ^ 2 = 2 := by rw [sq]; exact hx
  have hy2 : y ^ 2 = 3 := by rw [sq]; exact hy
  have hx3 : x ^ 3 = 2 * x := by linear_combination x * hx2
  have hy3 : y ^ 3 = 3 * y := by linear_combination y * hy2
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [J2, opLS, Lp, Lm, Lz, Sp5, Sm5, Sz5, wState, Fin.sum_univ_three, Fin.sum_univ_five,
      Matrix.diagonal_apply] <;>
    (try ring_nf) <;> (try simp only [hx2, hy2, hx3, hy3]) <;> (try ring_nf)

/-- Problem 4.40(a), probabilities: with `|w⟩` normalised by `‖w‖² = 30`, the probabilities of
`S_z⁽²⁾ = 2ħ, ħ, 0` (that is `m₂ = 2, 1, 0`) are `1/15, 8/15, 2/5`. -/
theorem wState_probabilities :
    Complex.normSq (wState ((Real.sqrt 2 : ℝ) : ℂ) ((Real.sqrt 3 : ℝ) : ℂ) 0 4) / 30 = 1 / 15 ∧
    Complex.normSq (wState ((Real.sqrt 2 : ℝ) : ℂ) ((Real.sqrt 3 : ℝ) : ℂ) 1 3) / 30 = 8 / 15 ∧
    Complex.normSq (wState ((Real.sqrt 2 : ℝ) : ℂ) ((Real.sqrt 3 : ℝ) : ℂ) 2 2) / 30 = 2 / 5 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp [wState, Complex.normSq_ofReal, h2]
    norm_num
  · simp [wState, Complex.normSq_apply]
    norm_num
  · simp [wState, Complex.normSq_ofReal]
    nlinarith [h2, h3]

/-- Spin-1 ⊗ spin-½ state `|u₊⟩ ∝ |−1, ↑⟩ + √2 |0, ↓⟩` (unnormalised; `‖u₊‖² = 3`, the `j = 3/2`,
`m = −1/2` state of Problem 4.40(b) up to the factor `√3`). -/
def up40 (x : ℂ) : Fin 3 → Fin 2 → ℂ := ![![1, 0], ![0, x], ![0, 0]]

/-- Spin-1 ⊗ spin-½ state `|u₋⟩ ∝ √2 |−1, ↑⟩ − |0, ↓⟩` (`j = 1/2`, `m = −1/2`). -/
def um40 (x : ℂ) : Fin 3 → Fin 2 → ℂ := ![![x, 0], ![0, -1], ![0, 0]]

/-- The electron state `|m_ℓ = 0⟩ ⊗ |↓⟩` of Problem 4.40(b) (the `ψ₅₁₀` electron with spin down). -/
def v40 : Fin 3 → Fin 2 → ℂ := ![![0, 0], ![0, 1], ![0, 0]]

/-- Problem 4.40(b): `J² = L² + S² + 2L·S` with `L² = 2ħ²` and `S² = (3/4)ħ²` for the electron. -/
def J2e (ħ : ℝ) (x : ℂ) (ψ : Fin 3 → Fin 2 → ℂ) : Fin 3 → Fin 2 → ℂ :=
  J2 (11 / 4 * (ħ : ℂ) ^ 2) (Lp x ħ) (Lm x ħ) (Lz ħ) (spM ħ) (smM ħ) (szM ħ) ψ

/-- Problem 4.40(b): `|u₊⟩` is an eigenstate of `J²` with eigenvalue `(15/4)ħ²` (`j = 3/2`). -/
theorem up40_J2 (x : ℂ) (hx : x * x = 2) (ħ : ℝ) :
    J2e ħ x (up40 x) = (15 / 4 * (ħ : ℂ) ^ 2) • up40 x := by
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [J2e, J2, opLS, Lp, Lm, Lz, spM, smM, szM, up40, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.diagonal_apply] <;>
    (try ring_nf) <;> (try simp only [show x ^ 2 = 2 by rw [sq]; exact hx]) <;> (try ring_nf) <;>
    (try simp)

/-- Problem 4.40(b): `|u₋⟩` is an eigenstate of `J²` with eigenvalue `(3/4)ħ²` (`j = 1/2`). -/
theorem um40_J2 (x : ℂ) (hx : x * x = 2) (ħ : ℝ) :
    J2e ħ x (um40 x) = (3 / 4 * (ħ : ℂ) ^ 2) • um40 x := by
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [J2e, J2, opLS, Lp, Lm, Lz, spM, smM, szM, um40, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.diagonal_apply] <;>
    (try ring_nf) <;> (try simp only [show x ^ 2 = 2 by rw [sq]; exact hx]) <;> (try ring_nf) <;>
    (try simp)

/-- The overlap `⟨u|v⟩ = Σ_{a,s} ū_{as} v_{as}` of two spin-1 ⊗ spin-½ states. -/
def pInner2 (u v : Fin 3 → Fin 2 → ℂ) : ℂ := ∑ a, ∑ s, conj (u a s) * v a s

/-- Problem 4.40(b): the two `m = −1/2` eigenstates `|u₊⟩, |u₋⟩` are orthogonal. -/
theorem up40_um40_orthogonal (x : ℂ) (hx : x = ((Real.sqrt 2 : ℝ) : ℂ)) :
    pInner2 (up40 x) (um40 x) = 0 := by
  subst hx
  simp [pInner2, up40, um40, Fin.sum_univ_three, Fin.sum_univ_two, Complex.conj_ofReal]

/-- Problem 4.40(b): the overlaps of `v = |0,↓⟩` with the eigenstates give the probabilities
`|⟨u₊|v⟩|²/‖u₊‖² = 2/3` (for `j = 3/2`) and `|⟨u₋|v⟩|²/‖u₋‖² = 1/3` (for `j = 1/2`). -/
theorem v40_probabilities :
    Complex.normSq (pInner2 (up40 ((Real.sqrt 2 : ℝ) : ℂ)) v40) /
        (pInner2 (up40 ((Real.sqrt 2 : ℝ) : ℂ)) (up40 ((Real.sqrt 2 : ℝ) : ℂ))).re = 2 / 3 ∧
    Complex.normSq (pInner2 (um40 ((Real.sqrt 2 : ℝ) : ℂ)) v40) /
        (pInner2 (um40 ((Real.sqrt 2 : ℝ) : ℂ)) (um40 ((Real.sqrt 2 : ℝ) : ℂ))).re = 1 / 3 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · simp [pInner2, up40, v40, Fin.sum_univ_three, Fin.sum_univ_two, Complex.conj_ofReal,
      Complex.normSq_ofReal]
    norm_num [h2]
  · simp [pInner2, um40, v40, Fin.sum_univ_three, Fin.sum_univ_two, Complex.conj_ofReal,
      Complex.normSq_ofReal]
    norm_num [h2]

end Problem4_40

end Griffiths.Ch4.AddAM
