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

lemma invSqrtTwo_sq : invSqrtTwo ^ 2 = 1 / 2 := by
  have h : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  unfold invSqrtTwo
  rw [← Complex.ofReal_pow, h]; norm_num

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

end Griffiths.Ch4.AddAM
