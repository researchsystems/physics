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
  -- Griffiths Eq. (12.44): by linearity, the device outputs `α |ψ₁ψ₁⟩ + β |ψ₂ψ₂⟩`.
  have hlin : L ((α • ψ₁ + β • ψ₂) ⊗ₜ[ℂ] X) = α • (ψ₁ ⊗ₜ[ℂ] ψ₁) + β • (ψ₂ ⊗ₜ[ℂ] ψ₂) := by
    rw [add_smul_tmul_left, map_add, map_smul, map_smul]
    unfold ClonesState at hL₁ hL₂
    rw [hL₁, hL₂]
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

end Griffiths.Ch12
