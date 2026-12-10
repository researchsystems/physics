import Mathlib

/-!
# Griffiths & Schroeter, Chapter 12, Sections 12.4–12.5: The No-Clone Theorem; Schrödinger's Cat

Formalised content (book pp. 459–463; PDF pp. 465–469):

* Section 12.4. A "quantum Xerox machine" is a linear device `L` on the two-particle space
  `H ⊗ H` with a blank sheet `X ∈ H` such that `L (ψ ⊗ X) = ψ ⊗ ψ` (Eq. 12.41).
  - Eqs. (12.42)–(12.43): such a device can clone two orthonormal states `ψ₁`, `ψ₂`
    (spin up and spin down). We prove that a cloner for the product basis exists
    (a controlled-NOT type permutation of the basis tensors), see `exists_cloner_basis`.
  - Eq. (12.44): by linearity, `L (ψ ⊗ X) = α (ψ₁⊗ψ₁) + β (ψ₂⊗ψ₂)` for `ψ = α ψ₁ + β ψ₂`.
  - Eq. (12.45): the expansion of `ψ ⊗ ψ` (`superposition_tmul`).
  - The no-clone theorem: for orthonormal `ψ₁, ψ₂` and any `α β` with `α β ≠ 0`, the
    device cannot clone `α ψ₁ + β ψ₂` (`no_clone_superposition`). In particular no
    device clones every state (`no_universal_cloner`). The theorem holds for every
    nontrivial superposition, so it applies to the circular polarisation states `|R⟩`, `|L⟩`
    mentioned in the text (`no_clone_circular_example` covers the standard `(|H⟩ ± i|V⟩)/√2`).
* Section 12.5. The cat state `ψ = (1/√2)(ψ_alive + ψ_dead)` (Eq. 12.46) is normalised
  when `ψ_alive`, `ψ_dead` are orthogonal unit vectors, and has equal weights `1/2` for
  the two alternatives (`catState_norm`, `catState_prob`).

Not formalised (discursive, no mathematical claim): the superluminal-signalling
thought experiment with the EPRB apparatus and the million-clone argument (its
mathematical core is the no-clone theorem above), the quantum cryptography story
(its mathematical core is again the no-clone theorem; footnote 26 is the existence
of a cloner for two orthogonal states, which is `exists_cloner_basis`), the
discussion of measurement, decoherence and the cat paradox (Schrödinger's quotation
and the interpretive remarks).

Conventions: `H` is a complex inner product space; `⟪x, y⟫_ℂ` is linear in `y`.
The tensor product is Mathlib's `H ⊗[ℂ] H`; `ψ ⊗ₜ X` is Griffiths' `|ψ⟩|X⟩`.
-/

noncomputable section

open Complex TensorProduct
open scoped InnerProductSpace ComplexConjugate

namespace Griffiths.Ch12

section NoClone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Griffiths Eq. (12.41): the linear device `L` (acting on two-particle states) clones the
state `ψ`, using the blank sheet `X`, if `L (|ψ⟩|X⟩) = |ψ⟩|ψ⟩`. -/
def ClonesState (L : H ⊗[ℂ] H →ₗ[ℂ] H ⊗[ℂ] H) (X ψ : H) : Prop :=
  L (ψ ⊗ₜ[ℂ] X) = ψ ⊗ₜ[ℂ] ψ

/-- Griffiths Eq. (12.41), for every state: a universal quantum Xerox machine. -/
def UniversalCloner (L : H ⊗[ℂ] H →ₗ[ℂ] H ⊗[ℂ] H) (X : H) : Prop :=
  ∀ ψ : H, ClonesState L X ψ

/-- Linearity of the tensor product in its first slot, used in Griffiths Eq. (12.44):
`(α ψ₁ + β ψ₂) ⊗ X = α (ψ₁ ⊗ X) + β (ψ₂ ⊗ X)`. -/
lemma add_smul_tmul_left (α β : ℂ) (a b X : H) :
    (α • a + β • b) ⊗ₜ[ℂ] X = α • (a ⊗ₜ[ℂ] X) + β • (b ⊗ₜ[ℂ] X) := by
  simp [TensorProduct.add_tmul, TensorProduct.smul_tmul']

lemma smul_tmul_smul_eq (c d : ℂ) (a b : H) :
    (c • a) ⊗ₜ[ℂ] (d • b) = (c * d) • (a ⊗ₜ[ℂ] b) := by
  rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]

/-- Griffiths Eq. (12.45): the expansion of `(α ψ₁ + β ψ₂) ⊗ (α ψ₁ + β ψ₂)`
(`ψ ⊗ ψ = α² |ψ₁ψ₁⟩ + β² |ψ₂ψ₂⟩ + αβ [|ψ₁ψ₂⟩ + |ψ₂ψ₁⟩]`). -/
lemma superposition_tmul (α β : ℂ) (a b : H) :
    (α • a + β • b) ⊗ₜ[ℂ] (α • a + β • b)
      = (α ^ 2) • (a ⊗ₜ[ℂ] a) + (β ^ 2) • (b ⊗ₜ[ℂ] b)
        + (α * β) • (a ⊗ₜ[ℂ] b + b ⊗ₜ[ℂ] a) := by
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, smul_tmul_smul_eq]
  module

/-- Griffiths Eq. (12.44): a linear device that clones `ψ₁` and `ψ₂` (Eqs. 12.42–12.43)
outputs, for the superposition `ψ = α ψ₁ + β ψ₂`, the state `α |ψ₁⟩|ψ₁⟩ + β |ψ₂⟩|ψ₂⟩`,
not `|ψ⟩|ψ⟩`. -/
lemma cloner_on_superposition (ψ₁ ψ₂ : H) (L : H ⊗[ℂ] H →ₗ[ℂ] H ⊗[ℂ] H) (X : H)
    (hL₁ : ClonesState L X ψ₁) (hL₂ : ClonesState L X ψ₂) (α β : ℂ) :
    L ((α • ψ₁ + β • ψ₂) ⊗ₜ[ℂ] X) = α • (ψ₁ ⊗ₜ[ℂ] ψ₁) + β • (ψ₂ ⊗ₜ[ℂ] ψ₂) := by
  rw [add_smul_tmul_left, map_add, map_smul, map_smul]
  unfold ClonesState at hL₁ hL₂
  rw [hL₁, hL₂]

/-- The linear functional `a ⊗ b ↦ ⟨ψ₂|a⟩ ⟨ψ₁|b⟩` on `H ⊗ H`; a probe used in the proof of the
no-clone theorem (it detects the cross terms `|ψ₁ψ₂⟩`, `|ψ₂ψ₁⟩`). -/
def probe (ψ₁ ψ₂ : H) : H ⊗[ℂ] H →ₗ[ℂ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun a b : H => ⟪ψ₂, a⟫_ℂ * ⟪ψ₁, b⟫_ℂ)
    (by intros; simp only [inner_add_right]; ring)
    (by intros; simp only [inner_smul_right, smul_eq_mul]; ring)
    (by intros; simp only [inner_add_right]; ring)
    (by intros; simp only [inner_smul_right, smul_eq_mul]; ring))

lemma probe_tmul (ψ₁ ψ₂ a b : H) : probe ψ₁ ψ₂ (a ⊗ₜ[ℂ] b) = ⟪ψ₂, a⟫_ℂ * ⟪ψ₁, b⟫_ℂ := by
  simp [probe]

/-- Griffiths Eqs. (12.41)–(12.45), the no-clone theorem (linear form).
Let `ψ₁, ψ₂` be orthonormal and suppose a linear device `L` clones both of them with blank
sheet `X` (Eqs. 12.42–12.43). Then for any nontrivial superposition `ψ = α ψ₁ + β ψ₂`
(`α β ≠ 0`) the device does not clone `ψ`: `L (ψ ⊗ X) ≠ ψ ⊗ ψ`. -/
theorem no_clone_superposition (ψ₁ ψ₂ : H)
    (h₁₁ : ⟪ψ₁, ψ₁⟫_ℂ = 1) (h₂₂ : ⟪ψ₂, ψ₂⟫_ℂ = 1)
    (h₁₂ : ⟪ψ₁, ψ₂⟫_ℂ = 0) (h₂₁ : ⟪ψ₂, ψ₁⟫_ℂ = 0)
    (L : H ⊗[ℂ] H →ₗ[ℂ] H ⊗[ℂ] H) (X : H)
    (hL₁ : ClonesState L X ψ₁) (hL₂ : ClonesState L X ψ₂)
    (α β : ℂ) (hαβ : α * β ≠ 0) :
    ¬ ClonesState L X (α • ψ₁ + β • ψ₂) := by
  intro h
  have hlin := cloner_on_superposition ψ₁ ψ₂ L X hL₁ hL₂ α β
  unfold ClonesState at h
  have key := congrArg (probe ψ₁ ψ₂) (hlin.symm.trans h)
  simp only [map_add, map_smul, probe_tmul, inner_add_right, inner_smul_right,
    h₁₁, h₂₂, h₁₂, h₂₁, smul_eq_mul] at key
  apply hαβ
  linear_combination -key

/-- Griffiths Eq. (12.41), the claim after Eq. (12.45): no linear device clones every state.
If `ψ₁, ψ₂` are orthonormal, there is no `L`, `X` with `L (ψ ⊗ X) = ψ ⊗ ψ` for all `ψ`. -/
theorem no_universal_cloner (ψ₁ ψ₂ : H)
    (h₁₁ : ⟪ψ₁, ψ₁⟫_ℂ = 1) (h₂₂ : ⟪ψ₂, ψ₂⟫_ℂ = 1)
    (h₁₂ : ⟪ψ₁, ψ₂⟫_ℂ = 0) (h₂₁ : ⟪ψ₂, ψ₁⟫_ℂ = 0)
    (L : H ⊗[ℂ] H →ₗ[ℂ] H ⊗[ℂ] H) (X : H) :
    ¬ UniversalCloner L X := by
  intro hU
  exact no_clone_superposition ψ₁ ψ₂ h₁₁ h₂₂ h₁₂ h₂₁ L X (hU ψ₁) (hU ψ₂) 1 1 (by norm_num)
    (hU _)

end NoClone

/-! ### The qubit: a cloner for the spin-up and spin-down basis (Eqs. 12.42–12.43) -/

/-- Griffiths' two-state space `ℂ²` (spin-½ states), with the standard orthonormal basis. -/
abbrev Qubit : Type := EuclideanSpace ℂ (Fin 2)

/-- Spin up `|↑⟩ = |0⟩`, a state of `ℂ²`. -/
def ket0 : Qubit := EuclideanSpace.single 0 1

/-- Spin down `|↓⟩ = |1⟩`, a state of `ℂ²`. -/
def ket1 : Qubit := EuclideanSpace.single 1 1

lemma inner_ket0_ket0 : ⟪ket0, ket0⟫_ℂ = 1 := by simp [ket0]
lemma inner_ket1_ket1 : ⟪ket1, ket1⟫_ℂ = 1 := by simp [ket1]
lemma inner_ket0_ket1 : ⟪ket0, ket1⟫_ℂ = 0 := by
  simp [ket0, ket1, EuclideanSpace.inner_single_right]
lemma inner_ket1_ket0 : ⟪ket1, ket0⟫_ℂ = 0 := by
  simp [ket0, ket1, EuclideanSpace.inner_single_right]

/-- The product basis `|i⟩ ⊗ |j⟩` of `ℂ² ⊗ ℂ²`. -/
def qbasis : Module.Basis (Fin 2 × Fin 2) ℂ (Qubit ⊗[ℂ] Qubit) :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.tensorProduct (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

/-- A controlled-NOT type device on the product basis: `|i⟩|k⟩ ↦ |i⟩|i ⊕ k⟩`
(addition in `Fin 2`). It is a linear map on `ℂ² ⊗ ℂ²`, given on the basis. -/
def cnotCloner : Qubit ⊗[ℂ] Qubit →ₗ[ℂ] Qubit ⊗[ℂ] Qubit :=
  qbasis.constr ℂ (fun p => qbasis (p.1, p.1 + p.2))

lemma qbasis_apply (i j : Fin 2) : qbasis (i, j) = EuclideanSpace.single i 1 ⊗ₜ[ℂ] EuclideanSpace.single j 1 := by
  simp [qbasis]

lemma ket0_tmul_ket0 : ket0 ⊗ₜ[ℂ] ket0 = qbasis (0, 0) := by
  rw [qbasis_apply]; rfl

lemma ket1_tmul_ket0 : ket1 ⊗ₜ[ℂ] ket0 = qbasis (1, 0) := by
  rw [qbasis_apply]; rfl

lemma ket1_tmul_ket1 : ket1 ⊗ₜ[ℂ] ket1 = qbasis (1, 1) := by
  rw [qbasis_apply]; rfl

/-- Griffiths Eqs. (12.42)–(12.43) (existence): there is a linear device, with blank sheet
`X = |↑⟩`, that clones both spin-up and spin-down electrons: `|↑⟩|↑⟩ ↦ |↑⟩|↑⟩` and
`|↓⟩|↑⟩ ↦ |↓⟩|↓⟩`. The text says "You can make a machine to clone spin-up and spin-down
electrons"; this is the device. -/
theorem exists_cloner_basis :
    ∃ (L : Qubit ⊗[ℂ] Qubit →ₗ[ℂ] Qubit ⊗[ℂ] Qubit) (X : Qubit),
      ClonesState L X ket0 ∧ ClonesState L X ket1 := by
  refine ⟨cnotCloner, ket0, ?_, ?_⟩
  · unfold ClonesState
    rw [ket0_tmul_ket0, cnotCloner, Module.Basis.constr_basis]
    rfl
  · unfold ClonesState
    rw [ket1_tmul_ket0, cnotCloner, Module.Basis.constr_basis]
    rw [ket1_tmul_ket1]
    rfl

/-- The amplitude `1/√2` as a complex number (Griffiths Eqs. (12.46) and the qubit superpositions). -/
def invSqrtTwo : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

/-- Griffiths Eq. (12.44) applied to the cloner of `exists_cloner_basis`: it cannot clone the
superposition `(|↑⟩ + |↓⟩)/√2`, for any device whatsoever that clones `|↑⟩` and `|↓⟩`
with the same blank sheet. -/
theorem no_clone_plus_state (L : Qubit ⊗[ℂ] Qubit →ₗ[ℂ] Qubit ⊗[ℂ] Qubit) (X : Qubit)
    (h₀ : ClonesState L X ket0) (h₁ : ClonesState L X ket1) :
    ¬ ClonesState L X (invSqrtTwo • ket0 + invSqrtTwo • ket1) := by
  refine no_clone_superposition ket0 ket1 inner_ket0_ket0 inner_ket1_ket1
    inner_ket0_ket1 inner_ket1_ket0 L X h₀ h₁ invSqrtTwo invSqrtTwo ?_
  have hne : invSqrtTwo ≠ 0 := by
    unfold invSqrtTwo
    exact_mod_cast (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
  exact mul_ne_zero hne hne

/-- Griffiths Section 12.4, footnote 26 and the circular states `|R⟩`, `|L⟩`: a device that
clones the linearly polarised states `|H⟩ = |↑⟩`, `|V⟩ = |↓⟩` cannot clone the circular
polarisation state `|R⟩ = (|H⟩ + i|V⟩)/√2` (one of the nontrivial combinations the text mentions).
The argument only uses `αβ ≠ 0`, so the sign convention for `|L⟩` is irrelevant. -/
theorem no_clone_circular_example (L : Qubit ⊗[ℂ] Qubit →ₗ[ℂ] Qubit ⊗[ℂ] Qubit) (X : Qubit)
    (h₀ : ClonesState L X ket0) (h₁ : ClonesState L X ket1) :
    ¬ ClonesState L X (invSqrtTwo • ket0 + (Complex.I * invSqrtTwo) • ket1) := by
  refine no_clone_superposition ket0 ket1 inner_ket0_ket0 inner_ket1_ket1
    inner_ket0_ket1 inner_ket1_ket0 L X h₀ h₁ invSqrtTwo (Complex.I * invSqrtTwo) ?_
  have hne : invSqrtTwo ≠ 0 := by
    unfold invSqrtTwo
    exact_mod_cast (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
  exact mul_ne_zero hne (mul_ne_zero Complex.I_ne_zero hne)

/-! ### Section 12.5: Schrödinger's cat (Eq. 12.46) -/

section Cat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma invSqrtTwo_mul_self : invSqrtTwo * invSqrtTwo = 1 / 2 := by
  unfold invSqrtTwo
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma norm_invSqrtTwo : ‖invSqrtTwo‖ = (Real.sqrt 2)⁻¹ := by
  unfold invSqrtTwo
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Griffiths Eq. (12.46): the cat state `ψ = (1/√2)(ψ_alive + ψ_dead)`. -/
def catState (alive dead : H) : H := invSqrtTwo • (alive + dead)

/-- Griffiths Eq. (12.46) is normalised when `ψ_alive`, `ψ_dead` are orthogonal unit vectors. -/
theorem catState_norm (alive dead : H) (ha : ‖alive‖ = 1) (hd : ‖dead‖ = 1)
    (hor : ⟪alive, dead⟫_ℂ = 0) : ‖catState alive dead‖ = 1 := by
  have h2 : ‖alive + dead‖ ^ 2 = 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero alive dead hor, ha, hd]
    norm_num
  have h3 : ‖alive + dead‖ = Real.sqrt 2 := by
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  unfold catState
  rw [norm_smul, norm_invSqrtTwo, h3, inv_mul_cancel₀]
  exact (Real.sqrt_pos.mpr (by norm_num)).ne'

/-- Griffiths Eq. (12.46) and the text's "equal parts of the living and dead cat":
the probability of finding the cat alive, and of finding it dead, is `1/2` each. -/
theorem catState_prob (alive dead : H) (ha : ‖alive‖ = 1) (hd : ‖dead‖ = 1)
    (hor : ⟪alive, dead⟫_ℂ = 0) :
    ‖⟪alive, catState alive dead⟫_ℂ‖ ^ 2 = 1 / 2 ∧
      ‖⟪dead, catState alive dead⟫_ℂ‖ ^ 2 = 1 / 2 := by
  have haa : ⟪alive, alive⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ha]; norm_num
  have hdd : ⟪dead, dead⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hd]; norm_num
  have hda : ⟪dead, alive⟫_ℂ = 0 := inner_eq_zero_symm.mp hor
  constructor
  · unfold catState
    rw [inner_smul_right, inner_add_right, haa, hor, add_zero, norm_mul, norm_invSqrtTwo,
      norm_one, mul_one]
    have : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [this]
  · unfold catState
    rw [inner_smul_right, inner_add_right, hda, hdd, zero_add, norm_mul, norm_invSqrtTwo,
      norm_one, mul_one]
    have : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [this]

end Cat

end Griffiths.Ch12
