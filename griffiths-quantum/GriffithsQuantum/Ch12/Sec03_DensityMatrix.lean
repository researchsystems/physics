import Mathlib

/-!
# Griffiths & Schroeter, Chapter 12, Section 12.3: Mixed States and the Density Matrix

Formalised content (book pp. 455–459, PDF pp. 461–465):

* Pure states: the density matrix `ρ = |Ψ⟩⟨Ψ|` in an orthonormal basis (Eqs. 12.14–12.16),
  its properties `ρ² = ρ`, `ρ† = ρ`, `Tr ρ = 1` and `⟨A⟩ = Tr(ρA)` (Eqs. 12.17–12.20;
  Problem 12.4(a)); the time evolution `iħ dρ/dt = [Ĥ, ρ̂]` (Eq. 12.26; Problem 12.4(b)).
* Example 12.1 (spin up along `x`) and Problem 12.5 (spin down along `y`).
* Mixed states: the ensemble density matrix `ρ = ∑ₖ pₖ |Ψₖ⟩⟨Ψₖ|` (Eqs. 12.27–12.30), its
  properties (Eqs. 12.31–12.33), its time evolution for constant `pₖ` (Eq. 12.34), the failure
  of idempotence (Eq. 12.35) and Example 12.2.
* Problem 12.6: (a) properties of mixed density matrices; (b) `Tr ρ² ≤ 1`, with equality only
  for pure states; (c) `ρ² = ρ` iff `ρ` is pure.
* Problem 12.7: mixture of spin-up-along-`x` (probability 1/3) and spin-down-along-`y`
  (probability 2/3); the density matrix and `⟨S_y⟩`.
* Problem 12.8: the most general spin-½ density matrix, the Bloch vector, purity criterion,
  `Sz` probabilities and the spinor on the equator.
* Subsystems (Eqs. 12.39–12.40): the positron density matrix in the singlet state.

Conventions. The state space is `ι → ℂ` for a finite index type `ι` (an orthonormal basis
`{eᵢ}` is the standard basis `basisVec i = Pi.single i 1`), with the bra-ket
`⟨a|b⟩ = ∑ᵢ aᵢ* bᵢ`, conjugate-linear in the first slot as in Griffiths. Operators are
matrices `Matrix ι ι ℂ` acting by `*ᵥ`; their matrix elements are `Aᵢⱼ = ⟨eᵢ|Â|eⱼ⟩`
(Eq. 12.15). The Core development lives on infinite-dimensional Hilbert spaces, so the
finite-dimensional objects needed here are defined locally in this namespace.
-/

noncomputable section

open Complex Matrix
open scoped ComplexConjugate

namespace Griffiths.Ch12

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bra-ket `⟨a|b⟩ = ∑ᵢ aᵢ* bᵢ` on `ι → ℂ` (conjugate-linear in the first slot). -/
def braket (a b : ι → ℂ) : ℂ := ∑ i, conj (a i) * b i

/-- Standard orthonormal basis vector `|eᵢ⟩` (the `i`-th unit vector). -/
def basisVec (i : ι) : ι → ℂ := Pi.single i 1

/-- Density matrix of the pure state `|Ψ⟩`: `ρᵢⱼ = Ψᵢ Ψⱼ*`
(Griffiths Eqs. 12.14 and 12.16: `ρ̂ ≡ |Ψ⟩⟨Ψ|`, `ρᵢⱼ = ⟨eᵢ|Ψ⟩⟨Ψ|eⱼ⟩`). -/
def pureDM (ψ : ι → ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => ψ i * conj (ψ j)

/-- Normalisation `⟨Ψ|Ψ⟩ = 1`. -/
def Normalized (ψ : ι → ℂ) : Prop := braket ψ ψ = 1

/-- Expectation value `⟨A⟩ = ⟨Ψ|Â Ψ⟩` (Griffiths Eq. 12.13). -/
def expectVec (A : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℂ := braket ψ (A *ᵥ ψ)

/-- Ensemble density matrix `ρ̂ = ∑ₖ pₖ |Ψₖ⟩⟨Ψₖ|` (Griffiths Eq. 12.28), the states being
indexed by a finite type `m`. -/
def mixedDM {m : Type*} [Fintype m] (p : m → ℝ) (ψ : m → ι → ℂ) : Matrix ι ι ℂ :=
  ∑ k, (p k : ℂ) • pureDM (ψ k)

/-- Probabilities: `0 ≤ pₖ ≤ 1` and `∑ₖ pₖ = 1` (Griffiths Eq. 12.30). -/
def IsProbVec {m : Type*} [Fintype m] (p : m → ℝ) : Prop :=
  (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧ ∑ k, p k = 1

/-- A density matrix represents a pure state if it equals `|Ψ⟩⟨Ψ|` for some normalised `Ψ`
(Griffiths §12.3.1). -/
def IsPureDM (ρ : Matrix ι ι ℂ) : Prop := ∃ ψ : ι → ℂ, Normalized ψ ∧ ρ = pureDM ψ

/-! ### Elementary facts about the bra-ket -/

/-- Hermitian symmetry of the bra-ket: `⟨b|a⟩ = ⟨a|b⟩*`. -/
theorem braket_conj (a b : ι → ℂ) : braket b a = conj (braket a b) := by
  unfold braket
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, conj_conj, mul_comm]

/-- `⟨eᵢ|v⟩ = vᵢ` for a standard basis vector. -/
theorem braket_basisVec (i : ι) (v : ι → ℂ) : braket (basisVec i) v = v i := by
  unfold braket basisVec
  simp [Pi.single_apply]

/-- Griffiths Eq. (12.15): the `ij` element of the matrix of `Â` is `⟨eᵢ|Â|eⱼ⟩`. -/
theorem matrix_element_eq_braket (A : Matrix ι ι ℂ) (i j : ι) :
    A i j = braket (basisVec i) (A *ᵥ basisVec j) := by
  rw [braket_basisVec]
  simp [basisVec]

/-! ### Pure states: Eqs. (12.14)–(12.20) and Problem 12.4(a) -/

/-- Griffiths Eq. (12.16): `ρᵢⱼ = ⟨eᵢ|Ψ⟩⟨Ψ|eⱼ⟩` for the pure-state density matrix. -/
theorem pureDM_apply_eq_braket (ψ : ι → ℂ) (i j : ι) :
    pureDM ψ i j = braket (basisVec i) ψ * braket ψ (basisVec j) := by
  have h : braket ψ (basisVec j) = conj (ψ j) := by
    rw [braket_conj, braket_basisVec]
  rw [braket_basisVec, h]
  simp [pureDM]

/-- Griffiths Eq. (12.18): the pure-state density matrix is Hermitian, `ρ† = ρ`
(Problem 12.4(a)). -/
theorem pureDM_isHermitian (ψ : ι → ℂ) : (pureDM ψ).IsHermitian := by
  ext i j
  simp [pureDM, Matrix.conjTranspose_apply]
  ring

/-- Griffiths Eq. (12.19): `Tr ρ = ⟨Ψ|Ψ⟩ = 1` for normalised `Ψ` (Problem 12.4(a)). -/
theorem trace_pureDM (ψ : ι → ℂ) : (pureDM ψ).trace = braket ψ ψ := by
  unfold braket
  simp only [pureDM, Matrix.trace, Matrix.diag, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Griffiths Eq. (12.19), for normalised states: `Tr ρ = 1`. -/
theorem trace_pureDM_of_normalized {ψ : ι → ℂ} (hψ : Normalized ψ) :
    (pureDM ψ).trace = 1 := by
  rw [trace_pureDM]; exact hψ

/-- Griffiths Eq. (12.17): the pure-state density matrix is idempotent, `ρ² = ρ`, for a
normalised state (Problem 12.4(a)). -/
theorem pureDM_mul_self {ψ : ι → ℂ} (hψ : Normalized ψ) :
    pureDM ψ * pureDM ψ = pureDM ψ := by
  have h : ∑ k, conj (ψ k) * ψ k = 1 := hψ
  ext i j
  simp only [Matrix.mul_apply, pureDM, Matrix.of_apply]
  calc ∑ k, ψ i * conj (ψ k) * (ψ k * conj (ψ j))
      = ψ i * conj (ψ j) * ∑ k, conj (ψ k) * ψ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ψ i * conj (ψ j) := by rw [h, mul_one]

/-- Griffiths Eq. (12.20): `⟨A⟩ = Tr(ρ̂ Â)` for the pure-state density matrix
(Problem 12.4(a)). Holds for every vector `Ψ`. -/
theorem trace_pureDM_mul (A : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    (pureDM ψ * A).trace = expectVec A ψ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDM, Matrix.of_apply, expectVec,
    braket, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Time evolution of the pure-state density matrix: Problem 12.4(b) -/

/-- Product rule for a pure-state density-matrix entry `ρᵢⱼ(t) = Ψᵢ(t) Ψⱼ(t)*`. -/
theorem pureDM_hasDerivAt {ψ dψ : ℝ → ι → ℂ}
    (hψ : ∀ i t, HasDerivAt (fun s => ψ s i) (dψ t i) t) (i j : ι) (t : ℝ) :
    HasDerivAt (fun s => pureDM (ψ s) i j)
      (dψ t i * conj (ψ t j) + ψ t i * conj (dψ t j)) t := by
  simp only [pureDM, Matrix.of_apply]
  exact (hψ i t).mul (hψ j t).star

/-- Griffiths Problem 12.4(b), Eq. (12.26): if `iħ dΨ/dt = Ĥ Ψ` with Hermitian `Ĥ`, then the
pure-state density operator `ρ̂ = |Ψ⟩⟨Ψ|` obeys `iħ dρ̂/dt = [Ĥ, ρ̂]`. Stated entrywise
in the standard basis. -/
theorem pureDM_schrodinger {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {ħ : ℝ}
    {ψ dψ : ℝ → ι → ℂ} (hψ : ∀ i t, HasDerivAt (fun s => ψ s i) (dψ t i) t)
    (hS : ∀ t, (I * (ħ : ℂ)) • dψ t = H *ᵥ ψ t) (t : ℝ) (i j : ι) :
    I * (ħ : ℂ) * deriv (fun s => pureDM (ψ s) i j) t = ⁅H, pureDM (ψ t)⁆ i j := by
  rw [(pureDM_hasDerivAt hψ i j t).deriv]
  have hi : ∀ k, I * (ħ : ℂ) * dψ t k = (H *ᵥ ψ t) k := fun k => congrFun (hS t) k
  have hc : I * (ħ : ℂ) * conj (dψ t j) = -conj ((H *ᵥ ψ t) j) := by
    rw [← hi j]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hconjHψ : conj ((H *ᵥ ψ t) j) = ∑ k, H k j * conj (ψ t k) := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show conj (H j k) = H k j from hH.apply k j]
  have hL : I * (ħ : ℂ) * (dψ t i * conj (ψ t j) + ψ t i * conj (dψ t j))
      = (H *ᵥ ψ t) i * conj (ψ t j) + ψ t i * (-conj ((H *ᵥ ψ t) j)) := by
    linear_combination (conj (ψ t j)) * hi i + (ψ t i) * hc
  rw [hL, hconjHψ, Ring.lie_def]
  simp only [Matrix.sub_apply, Matrix.mul_apply, pureDM, Matrix.of_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum, mul_neg]
  rw [← sub_eq_add_neg]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Example 12.1 and Problem 12.5 -/

/-- The number `1/√2` as a complex number. -/
def s2 : ℂ := (Real.sqrt 2 : ℂ)⁻¹

/-- `1/√2` is real, so its complex conjugate is itself. -/
private lemma s2_conj : conj s2 = s2 := by
  simp [s2]

/-- `(1/√2)² = 1/2`. -/
private lemma s2_mul_self : s2 * s2 = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  unfold s2
  rw [← mul_inv, h]
  norm_num


/-- Spin up along `x` in the `z`-basis (Griffiths Eq. 12.22): `|Ψ⟩ = (1/√2, 1/√2)ᵀ`. -/
def spinXUp : Fin 2 → ℂ := fun _ => s2

/-- Spin down along `y` in the `z`-basis (Problem 12.5): `|Ψ⟩ = (1/√2, −i/√2)ᵀ`
(Griffiths Eq. 4.151: `χ₋(y) = (1, −i)/√2`). -/
def spinYDown : Fin 2 → ℂ := ![s2, -I * s2]

/-- Example 12.1 (Griffiths Eqs. 12.22–12.25): the density matrix of spin up along `x` is
`ρ = (1/2) [[1, 1], [1, 1]]`; it is normalised and idempotent. -/
theorem example_12_1 :
    Normalized spinXUp ∧
    pureDM spinXUp = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] ∧
    pureDM spinXUp * pureDM spinXUp = pureDM spinXUp := by
  have hN : Normalized spinXUp := by
    unfold Normalized braket
    simp [spinXUp, s2_conj, s2_mul_self]
  refine ⟨hN, ?_, pureDM_mul_self hN⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pureDM, spinXUp, s2_conj, s2_mul_self]

/-- Problem 12.5: the density matrix of spin down along `y` is `ρ = (1/2) [[1, i], [−i, 1]]`. -/
theorem problem_12_5 :
    Normalized spinYDown ∧
    pureDM spinYDown = !![1 / 2, I / 2; -I / 2, 1 / 2] := by
  have hN : Normalized spinYDown := by
    unfold Normalized braket
    simp only [spinYDown, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_mul, map_neg, Complex.conj_I, s2_conj]
    linear_combination (1 - I ^ 2) * s2_mul_self - (1 / 2 : ℂ) * Complex.I_sq
  refine ⟨hN, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · show s2 * conj s2 = 1 / 2
    rw [s2_conj, s2_mul_self]
  · show s2 * conj (-I * s2) = I / 2
    simp only [map_mul, map_neg, Complex.conj_I, s2_conj]
    linear_combination I * s2_mul_self
  · show (-I * s2) * conj s2 = -I / 2
    simp only [s2_conj]
    linear_combination (-I) * s2_mul_self
  · show (-I * s2) * conj (-I * s2) = 1 / 2
    simp only [map_mul, map_neg, Complex.conj_I, s2_conj]
    linear_combination (-I ^ 2) * s2_mul_self - (1 / 2 : ℂ) * Complex.I_sq

/-! ### Mixed states: Eqs. (12.27)–(12.35) and Problem 12.6(a) -/

section Mixed

variable {m : Type*} [Fintype m]

/-- Griffiths Eq. (12.29): `ρᵢⱼ = ∑ₖ pₖ ⟨eᵢ|Ψₖ⟩⟨Ψₖ|eⱼ⟩`. -/
theorem mixedDM_apply (p : m → ℝ) (ψ : m → ι → ℂ) (i j : ι) :
    mixedDM p ψ i j = ∑ k, (p k : ℂ) * (braket (basisVec i) (ψ k) * braket (ψ k) (basisVec j)) := by
  simp only [mixedDM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureDM_apply_eq_braket]

/-- Griffiths Eq. (12.31) (Problem 12.6(a)): the mixed-state density matrix is Hermitian. -/
theorem mixedDM_isHermitian (p : m → ℝ) (ψ : m → ι → ℂ) : (mixedDM p ψ).IsHermitian := by
  unfold mixedDM Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_smul]
  have h : (pureDM (ψ k))ᴴ = pureDM (ψ k) := pureDM_isHermitian (ψ k)
  rw [h]
  simp

/-- Griffiths Eq. (12.32) (Problem 12.6(a)): `Tr ρ̂ = ∑ₖ pₖ = 1` for normalised members. -/
theorem trace_mixedDM (p : m → ℝ) (ψ : m → ι → ℂ) (hψ : ∀ k, Normalized (ψ k))
    (hp : ∑ k, p k = 1) : (mixedDM p ψ).trace = 1 := by
  have h1 : ∀ k, (pureDM (ψ k)).trace = 1 := fun k => trace_pureDM_of_normalized (hψ k)
  unfold mixedDM
  simp only [Matrix.trace_sum, Matrix.trace_smul, h1, smul_eq_mul, mul_one]
  rw [← Complex.ofReal_sum, hp, Complex.ofReal_one]

/-- Griffiths Eqs. (12.27) and (12.33): the ensemble average `∑ₖ pₖ ⟨Ψₖ|Â|Ψₖ⟩` equals
`Tr(ρ̂ Â)`. -/
theorem trace_mixedDM_mul (p : m → ℝ) (ψ : m → ι → ℂ) (A : Matrix ι ι ℂ) :
    (mixedDM p ψ * A).trace = ∑ k, (p k : ℂ) * expectVec A (ψ k) := by
  unfold mixedDM
  simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    trace_pureDM_mul]

/-- Griffiths Eq. (12.34) (Problem 12.6(a)): if the probabilities are constant (`dpₖ/dt = 0`)
and each member obeys `iħ dΨₖ/dt = ĤΨₖ` with Hermitian `Ĥ`, then `iħ dρ̂/dt = [Ĥ, ρ̂]`. -/
theorem mixedDM_schrodinger {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {ħ : ℝ} (p : m → ℝ)
    {ψ dψ : ℝ → m → ι → ℂ} (hψ : ∀ k i t, HasDerivAt (fun s => ψ s k i) (dψ t k i) t)
    (hS : ∀ k t, (I * (ħ : ℂ)) • dψ t k = H *ᵥ ψ t k) (t : ℝ) (i j : ι) :
    I * (ħ : ℂ) * deriv (fun s => mixedDM p (ψ s) i j) t = ⁅H, mixedDM p (ψ t)⁆ i j := by
  have hfun : (fun s => mixedDM p (ψ s) i j)
      = fun s => ∑ k, (p k : ℂ) * pureDM (ψ s k) i j := by
    funext s
    simp [mixedDM, Matrix.sum_apply]
  have hD : HasDerivAt (fun s => mixedDM p (ψ s) i j)
      (∑ k, (p k : ℂ) * (dψ t k i * conj (ψ t k j) + ψ t k i * conj (dψ t k j))) t := by
    rw [hfun]
    apply HasDerivAt.fun_sum
    intro k _
    exact (pureDM_hasDerivAt (fun i' t' => hψ k i' t') i j t).const_mul (p k : ℂ)
  rw [hD.deriv, Finset.mul_sum]
  have hR : ⁅H, mixedDM p (ψ t)⁆ i j = ∑ k, (p k : ℂ) * ⁅H, pureDM (ψ t k)⁆ i j := by
    simp only [mixedDM, Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hR]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := pureDM_schrodinger hH (fun i' t' => hψ k i' t') (fun t' => hS k t') t i j
  rw [(pureDM_hasDerivAt (fun i' t' => hψ k i' t') i j t).deriv] at hk
  rw [← hk]
  ring

end Mixed

/-! ### Example 12.2 (Griffiths Eqs. 12.36–12.37) -/

/-- Example 12.2: an electron that is spin up or spin down along `z`, each with probability
`1/2`; the states are `e₀` (spin up) and `e₁` (spin down). -/
def ex12_2States : Fin 2 → Fin 2 → ℂ := ![basisVec 0, basisVec 1]

/-- The probabilities `p₁ = p₂ = 1/2` of Example 12.2. -/
def ex12_2Probs : Fin 2 → ℝ := fun _ => 1 / 2

/-- Example 12.2 (Griffiths Eqs. 12.36–12.37): the density matrix of the equal mixture is
`ρ = (1/2) 𝟙`, Hermitian with trace 1, but `ρ² ≠ ρ`, so it is not a pure state (Eq. 12.35). -/
theorem example_12_2 :
    mixedDM ex12_2Probs ex12_2States = !![1 / 2, 0; 0, 1 / 2] ∧
    mixedDM ex12_2Probs ex12_2States * mixedDM ex12_2Probs ex12_2States
      ≠ mixedDM ex12_2Probs ex12_2States := by
  have hM : mixedDM ex12_2Probs ex12_2States = !![1 / 2, 0; 0, 1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mixedDM, pureDM, ex12_2States, ex12_2Probs, basisVec, Fin.sum_univ_two]
  refine ⟨hM, ?_⟩
  rw [hM]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-! ### Purity criteria: Problem 12.6(b) and (c) -/

/-- Trace of a product of two pure-state density matrices: `Tr(|a⟩⟨a| |b⟩⟨b|) = ⟨a|b⟩⟨b|a⟩`. -/
theorem trace_pureDM_mul_pureDM (a b : ι → ℂ) :
    (pureDM a * pureDM b).trace = braket a b * braket b a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDM, Matrix.of_apply, braket]
  rw [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- `⟨v|v⟩` is the real number `∑ᵢ |vᵢ|²`. -/
theorem braket_self_eq (v : ι → ℂ) : braket v v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
  unfold braket
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_conj_mul_self).symm

/-- For normalised `a`, `b` and `c = ⟨a|b⟩`, the residual `v = b − c a` has
`⟨v|v⟩ = 1 − |c|²`. -/
theorem braket_residual {a b : ι → ℂ} (ha : Normalized a) (hb : Normalized b) :
    braket (fun i => b i - braket a b * a i) (fun i => b i - braket a b * a i)
      = 1 - ((Complex.normSq (braket a b) : ℝ) : ℂ) := by
  have ha' : ∑ i, conj (a i) * a i = 1 := ha
  have hb' : ∑ i, conj (b i) * b i = 1 := hb
  set c := braket a b with hc
  have h2 : ∑ i, conj (b i) * a i = conj c := braket_conj a b
  have h3 : ∑ i, conj (a i) * b i = c := rfl
  have key : ∑ i, conj (b i - c * a i) * (b i - c * a i)
      = ∑ i, conj (b i) * b i - c * ∑ i, conj (b i) * a i
        - conj c * ∑ i, conj (a i) * b i + conj c * c * ∑ i, conj (a i) * a i := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_sub, map_mul]
    ring
  have hm : c * conj c = ((Complex.normSq c : ℝ) : ℂ) := Complex.mul_conj c
  show ∑ i, conj (b i - c * a i) * (b i - c * a i) = _
  rw [key, hb', h2, h3, ha']
  linear_combination (-1 : ℂ) * hm

/-- `|⟨a|b⟩|² ≤ 1` for normalised `a`, `b`. -/
theorem normSq_braket_le_one {a b : ι → ℂ} (ha : Normalized a) (hb : Normalized b) :
    Complex.normSq (braket a b) ≤ 1 := by
  have h := braket_residual ha hb
  have hnn : 0 ≤ (braket (fun i => b i - braket a b * a i)
      (fun i => b i - braket a b * a i)).re := by
    rw [braket_self_eq, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  rw [h] at hnn
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hnn
  linarith

/-- Equality in Cauchy–Schwarz for normalised states: if `|⟨a|b⟩|² = 1` then
`b = ⟨a|b⟩ a` componentwise. -/
theorem scalar_of_normSq_eq_one {a b : ι → ℂ} (ha : Normalized a) (hb : Normalized b)
    (h : Complex.normSq (braket a b) = 1) : ∀ i, b i = braket a b * a i := by
  have h0 := braket_residual ha hb
  rw [h, Complex.ofReal_one, sub_self, braket_self_eq] at h0
  have hr : (∑ i, Complex.normSq (b i - braket a b * a i)) = 0 := by exact_mod_cast h0
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).mp hr
  intro i
  have := hz i (Finset.mem_univ i)
  rw [Complex.normSq_eq_zero, sub_eq_zero] at this
  exact this

/-- If `b = c a` componentwise with `c c* = 1`, the two pure-state density matrices agree. -/
theorem pureDM_eq_of_scalar {a b : ι → ℂ} {c : ℂ} (hc : c * conj c = 1)
    (hb : ∀ i, b i = c * a i) : pureDM b = pureDM a := by
  ext i j
  simp only [pureDM, Matrix.of_apply, hb, map_mul]
  linear_combination (a i * conj (a j)) * hc

section Mixed2

variable {m : Type*} [Fintype m]

/-- `∑ₖ ∑ₗ pₖ pₗ = (∑ₖ pₖ)² = 1` for a probability vector. -/
theorem sum_sum_probs (p : m → ℝ) (hp : ∑ k, p k = 1) : ∑ k, ∑ l, p k * p l = 1 := by
  have h := (Finset.sum_mul_sum Finset.univ Finset.univ p p).symm
  rw [hp, one_mul] at h
  exact h

/-- The square of an ensemble density matrix: `ρ² = ∑ₖₗ pₖ pₗ |Ψₖ⟩⟨Ψₖ|Ψₗ⟩⟨Ψₗ|`. -/
theorem mixedDM_mul_eq (p : m → ℝ) (ψ : m → ι → ℂ) :
    (mixedDM p ψ * mixedDM p ψ).trace
      = ∑ k, ∑ l, (p k : ℂ) * (p l : ℂ) * (braket (ψ k) (ψ l) * braket (ψ l) (ψ k)) := by
  unfold mixedDM
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, trace_pureDM_mul_pureDM]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- `Tr ρ²` is the real number `∑ₖₗ pₖ pₗ |⟨Ψₖ|Ψₗ⟩|²` (Problem 12.6(b)). -/
theorem trace_mixedDM_sq (p : m → ℝ) (ψ : m → ι → ℂ) :
    (mixedDM p ψ * mixedDM p ψ).trace
      = ((∑ k, ∑ l, p k * p l * Complex.normSq (braket (ψ k) (ψ l)) : ℝ) : ℂ) := by
  rw [mixedDM_mul_eq]
  push_cast
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [braket_conj (ψ k) (ψ l), Complex.mul_conj]

/-- Griffiths Problem 12.6(b): `Tr ρ² ≤ 1` for a mixed-state density matrix of normalised
members. -/
theorem trace_mixedDM_sq_le_one {p : m → ℝ} {ψ : m → ι → ℂ} (hp : IsProbVec p)
    (hψ : ∀ k, Normalized (ψ k)) :
    ((mixedDM p ψ * mixedDM p ψ).trace).re ≤ 1 := by
  rw [trace_mixedDM_sq, Complex.ofReal_re]
  have h1 := sum_sum_probs p hp.2
  have key : ∑ k, ∑ l, p k * p l * (1 - Complex.normSq (braket (ψ k) (ψ l)))
      = 1 - ∑ k, ∑ l, p k * p l * Complex.normSq (braket (ψ k) (ψ l)) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h1]
  have hnn : 0 ≤ ∑ k, ∑ l, p k * p l * (1 - Complex.normSq (braket (ψ k) (ψ l))) :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (hp.1 k).1 (hp.1 l).1)
        (by linarith [normSq_braket_le_one (hψ k) (hψ l)])
  linarith

/-- Griffiths Problem 12.6(b), equality case: if `Tr ρ² = 1` then `ρ` is a pure state. -/
theorem isPureDM_of_trace_mixedDM_sq_eq_one {p : m → ℝ} {ψ : m → ι → ℂ} (hp : IsProbVec p)
    (hψ : ∀ k, Normalized (ψ k)) (h : ((mixedDM p ψ * mixedDM p ψ).trace).re = 1) :
    IsPureDM (mixedDM p ψ) := by
  rw [trace_mixedDM_sq, Complex.ofReal_re] at h
  have h1 := sum_sum_probs p hp.2
  have key : ∑ k, ∑ l, p k * p l * (1 - Complex.normSq (braket (ψ k) (ψ l)))
      = 0 := by
    have e : ∑ k, ∑ l, p k * p l * (1 - Complex.normSq (braket (ψ k) (ψ l)))
        = 1 - ∑ k, ∑ l, p k * p l * Complex.normSq (braket (ψ k) (ψ l)) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h1]
    rw [e, h, sub_self]
  have hterm : ∀ k l, p k * p l * (1 - Complex.normSq (braket (ψ k) (ψ l))) = 0 := by
    intro k l
    have hnnk : ∀ k, 0 ≤ ∑ l, p k * p l * (1 - Complex.normSq (braket (ψ k) (ψ l))) :=
      fun k => Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (hp.1 k).1 (hp.1 l).1)
          (by linarith [normSq_braket_le_one (hψ k) (hψ l)])
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnnk k)).mp key k
      (Finset.mem_univ k)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      mul_nonneg (mul_nonneg (hp.1 k).1 (hp.1 l).1)
        (by linarith [normSq_braket_le_one (hψ k) (hψ l)]))).mp hk l (Finset.mem_univ l)
  obtain ⟨k0, hk0⟩ : ∃ k0, p k0 ≠ 0 := by
    by_contra hcon
    have hz : ∑ k, p k = 0 := Finset.sum_eq_zero fun k _ => by
      by_contra hne
      exact hcon ⟨k, hne⟩
    rw [hp.2] at hz
    exact one_ne_zero hz
  refine ⟨ψ k0, hψ k0, ?_⟩
  have hmem : ∀ k, (p k : ℂ) • pureDM (ψ k) = (p k : ℂ) • pureDM (ψ k0) := by
    intro k
    by_cases hpk : p k = 0
    · simp [hpk]
    · have hpp : p k0 * p k ≠ 0 := mul_ne_zero hk0 hpk
      have h0 := hterm k0 k
      have hn1 : Complex.normSq (braket (ψ k0) (ψ k)) = 1 := by
        have h2 : 1 - Complex.normSq (braket (ψ k0) (ψ k)) = 0 := by
          rcases mul_eq_zero.mp h0 with h3 | h3
          · exact absurd h3 hpp
          · exact h3
        linarith
      have hb := scalar_of_normSq_eq_one (hψ k0) (hψ k) hn1
      have hc : braket (ψ k0) (ψ k) * conj (braket (ψ k0) (ψ k)) = 1 := by
        rw [Complex.mul_conj, hn1, Complex.ofReal_one]
      rw [pureDM_eq_of_scalar hc hb]
  unfold mixedDM
  rw [Finset.sum_congr rfl fun k _ => hmem k, ← Finset.sum_smul, ← Complex.ofReal_sum, hp.2,
    Complex.ofReal_one, one_smul]

/-- Griffiths Problem 12.6(b): a pure state has `Tr ρ² = 1`. -/
theorem trace_sq_of_isPureDM {ρ : Matrix ι ι ℂ} (h : IsPureDM ρ) :
    (ρ * ρ).trace = 1 := by
  obtain ⟨φ, hφ, rfl⟩ := h
  rw [pureDM_mul_self hφ, trace_pureDM_of_normalized hφ]

/-- Griffiths Problem 12.6(c): `ρ² = ρ` if and only if the mixed-state density matrix
represents a pure state. -/
theorem mixedDM_idempotent_iff_isPureDM {p : m → ℝ} {ψ : m → ι → ℂ} (hp : IsProbVec p)
    (hψ : ∀ k, Normalized (ψ k)) :
    mixedDM p ψ * mixedDM p ψ = mixedDM p ψ ↔ IsPureDM (mixedDM p ψ) := by
  constructor
  · intro h
    apply isPureDM_of_trace_mixedDM_sq_eq_one hp hψ
    have ht : (mixedDM p ψ * mixedDM p ψ).trace = 1 := by
      rw [h]
      exact trace_mixedDM p ψ hψ hp.2
    rw [ht, Complex.one_re]
  · intro h
    obtain ⟨φ, hφ, hM⟩ := h
    rw [hM]
    exact pureDM_mul_self hφ

end Mixed2

/-! ### Problem 12.7: a mixture of spin states -/

/-- Problem 12.7(a) probabilities: spin up along `x` with probability `1/3`, spin down along
`y` with probability `2/3`. -/
def p12_7 : Fin 2 → ℝ := ![1 / 3, 2 / 3]

/-- Problem 12.7(a) states: `spinXUp` and `spinYDown`. -/
def psi12_7 : Fin 2 → Fin 2 → ℂ := ![spinXUp, spinYDown]

/-- Pauli matrix `σₓ`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix `σ_y`. -/
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- Pauli matrix `σ_z`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Problem 12.7(a): the density matrix of the mixture is
`ρ = (1/3)|x+⟩⟨x+| + (2/3)|y−⟩⟨y−| = [[1/2, (1+2i)/6], [(1−2i)/6, 1/2]]`. -/
theorem problem_12_7a :
    mixedDM p12_7 psi12_7 = !![1 / 2, (1 + 2 * I) / 6; (1 - 2 * I) / 6, 1 / 2] := by
  have hx := example_12_1.2.1
  have hy := problem_12_5.2
  unfold mixedDM
  rw [Fin.sum_univ_two]
  simp only [p12_7, psi12_7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [hx, hy]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Problem 12.7(b): `⟨S_y⟩ = Tr(ρ̂ S_y) = −ħ/3` for `S_y = (ħ/2) σ_y`. -/
theorem problem_12_7b (ħ : ℝ) :
    (mixedDM p12_7 psi12_7 * (((ħ : ℂ) / 2) • sigmaY)).trace = -((ħ : ℂ) / 3) := by
  rw [problem_12_7a]
  simp only [Matrix.trace_fin_two, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    sigmaY, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  linear_combination ((ħ : ℂ) / 3) * Complex.I_sq

/-- Problem 12.7(b) (Griffiths Eq. 12.33 form): `⟨S_y⟩` as the ensemble average
`∑ₖ pₖ ⟨Ψₖ|S_y|Ψₖ⟩`, which agrees with `Tr(ρ̂ S_y) = −ħ/3`. -/
theorem problem_12_7b_ensemble (ħ : ℝ) :
    ∑ k, (p12_7 k : ℂ) * expectVec (((ħ : ℂ) / 2) • sigmaY) (psi12_7 k) = -((ħ : ℂ) / 3) := by
  rw [← trace_mixedDM_mul, problem_12_7b]

/-! ### Problem 12.8: the Bloch sphere -/

/-- The Bloch-sphere density matrix `ρ = (1/2)(1 + a·σ)` for a real vector `a = (a₁,a₂,a₃)`
(Griffiths Eq. 12.38; indices `0,1,2` stand for `1,2,3`). -/
def blochMatrix (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (a 0 : ℂ) • sigmaX + (a 1 : ℂ) • sigmaY + (a 2 : ℂ) • sigmaZ)

/-- Entries of Griffiths Eq. (12.38): `ρ = (1/2) [[1 + a₃, a₁ − i a₂], [a₁ + i a₂, 1 − a₃]]`. -/
theorem blochMatrix_entries (a : Fin 3 → ℝ) :
    blochMatrix a = !![(1 + (a 2 : ℂ)) / 2, ((a 0 : ℂ) - I * (a 1 : ℂ)) / 2;
      ((a 0 : ℂ) + I * (a 1 : ℂ)) / 2, (1 - (a 2 : ℂ)) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochMatrix, sigmaX, sigmaY, sigmaZ] <;> ring

/-- Problem 12.8(a): every Hermitian `2×2` matrix of trace 1 is `(1/2)(1 + a·σ)` for some real
`a`. -/
theorem problem_12_8a (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hH : ρ.IsHermitian)
    (ht : ρ.trace = 1) : ∃ a : Fin 3 → ℝ, ρ = blochMatrix a := by
  have h00 : conj (ρ 0 0) = ρ 0 0 := hH.apply 0 0
  have h10 : conj (ρ 0 1) = ρ 1 0 := hH.apply 1 0
  rw [Matrix.trace_fin_two] at ht
  obtain ⟨p, hp⟩ : ∃ p : ℝ, ρ 0 0 = (p : ℂ) := ⟨_, (Complex.conj_eq_iff_re.mp h00).symm⟩
  obtain ⟨x, y, hz⟩ : ∃ x y : ℝ, ρ 0 1 = (x : ℂ) + (y : ℂ) * I :=
    ⟨(ρ 0 1).re, (ρ 0 1).im, (Complex.re_add_im _).symm⟩
  have hq : ρ 1 1 = 1 - (p : ℂ) := by rw [hp] at ht; linear_combination ht
  have h10' : ρ 1 0 = (x : ℂ) - (y : ℂ) * I := by
    rw [← h10, hz]
    simp
    ring
  refine ⟨![2 * x, -2 * y, 2 * p - 1], ?_⟩
  rw [blochMatrix_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hp, hz, hq, h10'] <;> ring

/-- The Bloch matrix is Hermitian. -/
theorem blochMatrix_isHermitian (a : Fin 3 → ℝ) : (blochMatrix a).IsHermitian := by
  rw [blochMatrix_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring

/-- The Bloch matrix has trace 1. -/
theorem blochMatrix_trace (a : Fin 3 → ℝ) : (blochMatrix a).trace = 1 := by
  rw [blochMatrix_entries, Matrix.trace_fin_two]
  simp <;> ring

/-- Problem 12.8(b): `ρ(a)` represents a pure state if and only if `|a| = 1`
(`|a|² = a₁² + a₂² + a₃² = 1`). -/
theorem isPureDM_blochMatrix_iff (a : Fin 3 → ℝ) :
    IsPureDM (blochMatrix a) ↔ a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
  constructor
  · intro h
    have hid : blochMatrix a * blochMatrix a = blochMatrix a := by
      obtain ⟨φ, hφ, hM⟩ := h
      rw [hM]
      exact pureDM_mul_self hφ
    have E := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hid
    simp [blochMatrix_entries, Matrix.mul_apply, Fin.sum_univ_two] at E
    have key : ((a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 - 1 : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination 4 * E + (a 1 : ℂ) ^ 2 * Complex.I_sq
    have := Complex.ofReal_eq_zero.mp key
    linarith
  · intro h
    have ha2 : -1 ≤ a 2 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    by_cases h2 : a 2 = -1
    · have h0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      have h1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      refine ⟨![0, 1], ?_, ?_⟩
      · unfold Normalized braket
        simp [Fin.sum_univ_two]
      · rw [blochMatrix_entries, h0, h1, h2]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [pureDM]
    · have hpos : 0 < 1 + a 2 := lt_of_le_of_ne (by linarith) (fun e => h2 (by linarith))
      set s : ℝ := (Real.sqrt (2 * (1 + a 2)))⁻¹ with hs_def
      have hs : s ^ 2 * (2 * (1 + a 2)) = 1 := by
        rw [hs_def, inv_pow, Real.sq_sqrt (by linarith)]
        field_simp
      have hs' : (s : ℂ) ^ 2 * (2 * (1 + (a 2 : ℂ))) = 1 := by exact_mod_cast hs
      have hc : (a 0 : ℂ) ^ 2 + (a 1 : ℂ) ^ 2 + (a 2 : ℂ) ^ 2 = 1 := by exact_mod_cast h
      refine ⟨![(s : ℂ) * (1 + (a 2 : ℂ)), (s : ℂ) * ((a 0 : ℂ) + I * (a 1 : ℂ))], ?_, ?_⟩
      · unfold Normalized braket
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          map_mul, map_add, map_sub, map_one, Complex.conj_ofReal, Complex.conj_I]
        linear_combination hs' + (s : ℂ) ^ 2 * hc - (s : ℂ) ^ 2 * (a 1 : ℂ) ^ 2 * Complex.I_sq
      · rw [blochMatrix_entries]
        symm
        ext i j
        fin_cases i <;> fin_cases j
        · show (s : ℂ) * (1 + (a 2 : ℂ)) * conj ((s : ℂ) * (1 + (a 2 : ℂ))) = (1 + (a 2 : ℂ)) / 2
          simp only [map_mul, Complex.conj_ofReal, map_add, map_one]
          linear_combination ((1 + (a 2 : ℂ)) / 2) * hs'
        · show (s : ℂ) * (1 + (a 2 : ℂ)) * conj ((s : ℂ) * ((a 0 : ℂ) + I * (a 1 : ℂ)))
            = ((a 0 : ℂ) - I * (a 1 : ℂ)) / 2
          simp only [map_mul, Complex.conj_ofReal, map_add, map_one, Complex.conj_I]
          linear_combination ((a 0 : ℂ) - I * (a 1 : ℂ)) / 2 * hs'
        · show (s : ℂ) * ((a 0 : ℂ) + I * (a 1 : ℂ)) * conj ((s : ℂ) * (1 + (a 2 : ℂ)))
            = ((a 0 : ℂ) + I * (a 1 : ℂ)) / 2
          simp only [map_mul, Complex.conj_ofReal, map_add, map_one]
          linear_combination ((a 0 : ℂ) + I * (a 1 : ℂ)) / 2 * hs'
        · show (s : ℂ) * ((a 0 : ℂ) + I * (a 1 : ℂ)) * conj ((s : ℂ) * ((a 0 : ℂ) + I * (a 1 : ℂ)))
            = (1 - (a 2 : ℂ)) / 2
          simp only [map_mul, Complex.conj_ofReal, map_add, Complex.conj_I]
          linear_combination ((1 - (a 2 : ℂ)) / 2) * hs' + (s : ℂ) ^ 2 * hc
            - (s : ℂ) ^ 2 * (a 1 : ℂ) ^ 2 * Complex.I_sq

/-- Problem 12.8(b): a mixed Bloch vector `|a| < 1` gives a non-pure density matrix. -/
theorem not_isPureDM_blochMatrix_of_lt (a : Fin 3 → ℝ) (h : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 < 1) :
    ¬ IsPureDM (blochMatrix a) := fun hp => by
  rw [isPureDM_blochMatrix_iff] at hp
  linarith

/-- Projector onto spin up along `z`, `|↑⟩⟨↑| = diag(1, 0)`. -/
def upProj : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- Problem 12.8(c): the probability of `Sz = +ħ/2` is `Tr(ρ P₊) = (1 + a₃)/2`. -/
theorem problem_12_8c_general (a : Fin 3 → ℝ) :
    (blochMatrix a * upProj).trace = (1 + (a 2 : ℂ)) / 2 := by
  rw [blochMatrix_entries, upProj, Matrix.trace_fin_two]
  simp <;> ring

/-- Problem 12.8(c): the three cases: north pole `1`, centre `1/2`, south pole `0`. -/
theorem problem_12_8c :
    (blochMatrix ![0, 0, 1] * upProj).trace = 1 ∧
    (blochMatrix ![0, 0, 0] * upProj).trace = 1 / 2 ∧
    (blochMatrix ![0, 0, -1] * upProj).trace = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [problem_12_8c_general]
    simp
  · rw [problem_12_8c_general]
    simp
  · rw [problem_12_8c_general]
    simp

/-- The spinor on the equator of the Bloch sphere at azimuth `φ`:
`χ = (1/√2)(1, e^{iφ})ᵀ` (Problem 12.8(d)). -/
def equatorSpinor (φ : ℝ) : Fin 2 → ℂ :=
  ![s2, s2 * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I)]

/-- Problem 12.8(d): `χ(φ)` is normalised and its density matrix is the Bloch matrix with
`a = (cos φ, sin φ, 0)`, i.e. the pure state with Bloch vector on the equator. -/
theorem problem_12_8d (φ : ℝ) :
    Normalized (equatorSpinor φ) ∧
    pureDM (equatorSpinor φ) = blochMatrix ![Real.cos φ, Real.sin φ, 0] := by
  have hcs : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  have hN : Normalized (equatorSpinor φ) := by
    unfold Normalized braket
    simp only [equatorSpinor, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, s2_conj]
    linear_combination (1 + (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2) * s2_mul_self
      + (1 / 2 : ℂ) * hcs - (s2 ^ 2 * (Real.sin φ : ℂ) ^ 2) * Complex.I_sq
  refine ⟨hN, ?_⟩
  rw [blochMatrix_entries]
  ext i j
  fin_cases i <;> fin_cases j
  · show s2 * conj s2 = (1 + ((![Real.cos φ, Real.sin φ, 0] 2 : ℝ) : ℂ)) / 2
    rw [s2_conj, s2_mul_self]
    simp
  · show s2 * conj (s2 * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I))
        = (((![Real.cos φ, Real.sin φ, 0] 0 : ℝ) : ℂ)
          - I * ((![Real.cos φ, Real.sin φ, 0] 1 : ℝ) : ℂ)) / 2
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, s2_conj]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linear_combination ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I) * s2_mul_self
  · show (s2 * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I)) * conj s2
        = ((Real.cos φ : ℂ) + I * (Real.sin φ : ℂ)) / 2
    rw [s2_conj]
    linear_combination ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I) * s2_mul_self
  · show (s2 * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I))
        * conj (s2 * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I))
        = (1 - ((![Real.cos φ, Real.sin φ, 0] 2 : ℝ) : ℂ)) / 2
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, s2_conj]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Complex.ofReal_zero, sub_zero]
    linear_combination ((Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2) * s2_mul_self
      + (1 / 2 : ℂ) * hcs - (s2 ^ 2 * (Real.sin φ : ℂ) ^ 2) * Complex.I_sq

/-! ### Subsystems: Eqs. (12.39)–(12.40) -/

/-- The singlet state `(|↑↓⟩ − |↓↑⟩)/√2` of an electron/positron pair (Griffiths Eq. 12.39).
The first tensor factor is the electron, the second the positron. -/
def singlet : Fin 2 × Fin 2 → ℂ :=
  fun x => if x = (0, 1) then s2 else if x = (1, 0) then -s2 else 0

/-- Partial trace over the electron (first) factor: the density matrix of the positron
subsystem, `ρ_{jk} = ∑ᵢ ρ_{(i,j),(i,k)}`. -/
def positronDM (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j k => ∑ i : Fin 2, ρ (i, j) (i, k)

/-- Griffiths Eq. (12.39) is normalised. -/
theorem singlet_normalized : Normalized singlet := by
  unfold Normalized braket
  simp [singlet, Fintype.sum_prod_type, Fin.sum_univ_two, s2_conj, s2_mul_self]
  norm_num

/-- Griffiths Eq. (12.40): the positron in the singlet state has density matrix
`ρ = (1/2) 𝟙`, the 50/50 mixture; it coincides with the mixture of Example 12.2, and it is not
a pure state. -/
theorem positronDM_singlet :
    positronDM (pureDM singlet) = !![1 / 2, 0; 0, 1 / 2] ∧
    positronDM (pureDM singlet) = mixedDM ex12_2Probs ex12_2States ∧
    ¬ IsPureDM (positronDM (pureDM singlet)) := by
  have hR : positronDM (pureDM singlet) = !![1 / 2, 0; 0, 1 / 2] := by
    ext j k
    fin_cases j <;> fin_cases k
    · simp [positronDM, pureDM, singlet, Fin.sum_univ_two, s2_conj, s2_mul_self]
    · simp [positronDM, pureDM, singlet, Fin.sum_univ_two, s2_conj, s2_mul_self]
    · simp [positronDM, pureDM, singlet, Fin.sum_univ_two, s2_conj, s2_mul_self]
    · simp [positronDM, pureDM, singlet, Fin.sum_univ_two, s2_conj, s2_mul_self]
  refine ⟨hR, ?_, ?_⟩
  · rw [hR, example_12_2.1]
  · intro h
    have ht := trace_sq_of_isPureDM h
    rw [hR] at ht
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at ht
    norm_num at ht

end Griffiths.Ch12
