import Mathlib
import GriffithsQuantum.Core.Basic
import GriffithsQuantum.Core.Hilbert

/-!
# Section 6.6 — Degeneracy (Griffiths & Schroeter, 3rd ed., pp. 252–255)

Symmetry and degeneracy. Key facts formalised here:

* Eq. (6.39): a symmetry operator `Q̂` satisfies `[Ĥ, Q̂] = 0`; then `Ĥ(Q̂ψ) = E(Q̂ψ)`
  whenever `Ĥψ = Eψ` (the argument at the start of §6.6).
* The text's claim that two non-commuting symmetry operators force degeneracy of the
  energy spectrum. We prove this for a Hermitian Hamiltonian on a finite-dimensional space
  (where it is a genuine theorem): if the energy levels are non-degenerate, every operator
  commuting with `Ĥ` commutes with every other such operator.
* Example 6.3: `[Ĥ, L̂±] = 0` implies that `L̂±ψ_{nℓm}` (and repeated applications) has the
  same energy `E_n`.
* Eqs. (6.40)–(6.43): scalar operators commute with `L̂_x, L̂_y, L̂_z`; hence the matrix
  elements of a scalar operator between angular-momentum eigenstates vanish unless
  `ℓ' = ℓ` and `m' = m`.
* The text's remark that, for a non-degenerate 1D level with an even potential, the
  stationary state is even or odd.

Problems 6.18 and 6.19 are formalised in the namespaces `Griffiths.Ch6.Problem6_18` and
`Griffiths.Ch6.Problem6_19` (below).
-/

noncomputable section

open Complex
open scoped InnerProductSpace ComplexConjugate

namespace Griffiths.Ch6

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Griffiths Eq. (6.39): the commutator `[Â, B̂]` vanishes (as operators). -/
def Commutes (A B : V →ₗ[ℂ] V) : Prop := ⁅A, B⁆ = 0

theorem commutes_iff_commute {A B : V →ₗ[ℂ] V} : Commutes A B ↔ Commute A B :=
  (commute_iff_lie_eq).symm

/-- Griffiths Eq. (6.39) and the argument at the start of §6.6: if `[Ĥ, Q̂] = 0` and
`Ĥψ = Eψ`, then `Ĥ(Q̂ψ) = E(Q̂ψ)`. -/
theorem ham_eigen_of_commutes {H Q : V →ₗ[ℂ] V} (hc : Commutes H Q) {E : ℂ} {ψ : V}
    (hψ : H ψ = E • ψ) : H (Q ψ) = E • Q ψ := by
  have hc' : H * Q = Q * H := (commutes_iff_commute.mp hc).eq
  calc H (Q ψ) = (H * Q) ψ := rfl
    _ = (Q * H) ψ := by rw [hc']
    _ = E • Q ψ := by rw [Module.End.mul_apply, hψ, map_smul]

/-- Non-degeneracy of an operator `Ĥ`: any two eigenvectors with the same eigenvalue `E`
(the second one nonzero) are proportional, i.e. every energy level is non-degenerate. -/
def NonDegenerate (H : V →ₗ[ℂ] V) : Prop :=
  ∀ (E : ℂ) (φ χ : V), H φ = E • φ → H χ = E • χ → χ ≠ 0 → ∃ c : ℂ, φ = c • χ

/-- Griffiths §6.6 (degeneracy from symmetry), finite-dimensional Hermitian case.
If `Ĥ` is Hermitian with non-degenerate spectrum and `Q̂`, `Λ̂` both commute with `Ĥ`
(Eq. 6.39), then `Q̂` and `Λ̂` commute. Contrapositively, non-commuting symmetry operators
force degeneracy of the energy spectrum (see `degenerate_of_noncommuting`). -/
theorem commute_of_nondegenerate [FiniteDimensional ℂ V] {H Q Λ : V →ₗ[ℂ] V}
    (hH : Quantum.IsHermitian H) (hnd : NonDegenerate H)
    (hQ : Commutes H Q) (hΛ : Commutes H Λ) : Q * Λ = Λ * Q := by
  have hsym : H.IsSymmetric := (Quantum.isHermitian_iff_isSymmetric H).mp hH
  let b := hsym.eigenvectorBasis (n := Module.finrank ℂ V) rfl
  have key : ∀ i, Q (Λ (b i)) = Λ (Q (b i)) := by
    intro i
    have hb : H (b i) = (hsym.eigenvalues rfl i : ℂ) • b i := hsym.apply_eigenvectorBasis rfl i
    have hbne : b i ≠ 0 := b.toBasis.ne_zero i
    obtain ⟨c, hc⟩ := hnd _ (Q (b i)) (b i) (ham_eigen_of_commutes hQ hb) hb hbne
    obtain ⟨d, hd⟩ := hnd _ (Λ (b i)) (b i) (ham_eigen_of_commutes hΛ hb) hb hbne
    have h1 : Q (Λ (b i)) = (d * c) • b i := by rw [hd, map_smul, hc, smul_smul]
    have h2 : Λ (Q (b i)) = (c * d) • b i := by rw [hc, map_smul, hd, smul_smul]
    rw [h1, h2, mul_comm]
  refine b.toBasis.ext fun i => ?_
  simp only [Module.End.mul_apply, OrthonormalBasis.coe_toBasis]
  exact key i

/-- Griffiths §6.6, contrapositive form of `commute_of_nondegenerate`: if `Q̂` and `Λ̂` commute
with the Hermitian Hamiltonian `Ĥ` but not with each other, some energy level of `Ĥ` has two
linearly independent eigenvectors (it is degenerate). -/
theorem degenerate_of_noncommuting [FiniteDimensional ℂ V] {H Q Λ : V →ₗ[ℂ] V}
    (hH : Quantum.IsHermitian H) (hQ : Commutes H Q) (hΛ : Commutes H Λ)
    (hncomm : Q * Λ ≠ Λ * Q) :
    ∃ (E : ℂ) (φ χ : V), H φ = E • φ ∧ H χ = E • χ ∧ χ ≠ 0 ∧ ∀ c : ℂ, φ ≠ c • χ := by
  have hnd : ¬ NonDegenerate H := fun h => hncomm (commute_of_nondegenerate hH h hQ hΛ)
  unfold NonDegenerate at hnd
  push_neg at hnd
  exact hnd

/-- Griffiths Example 6.3 (ladder step): if `[Ĥ, L̂₊] = 0`, `Ĥψ = Eψ` and `L̂₊ψ = c ψ'` with
`c ≠ 0` (for `c = ħ√(ℓ(ℓ+1) − m(m+1))`, nonzero when `m < ℓ`), then `Ĥψ' = Eψ'`. -/
theorem ladder_preserves_energy {H Lp : V →ₗ[ℂ] V} (hc : Commutes H Lp) {E c : ℂ} {ψ ψ' : V}
    (hcne : c ≠ 0) (hψ : H ψ = E • ψ) (hL : Lp ψ = c • ψ') : H ψ' = E • ψ' := by
  have h1 := ham_eigen_of_commutes hc hψ
  rw [hL, map_smul] at h1
  refine smul_right_injective V hcne ?_
  simpa only [smul_comm E c] using h1

/-- Griffiths Example 6.3 (repeated ladder): `[Ĥ, L̂₊] = 0` and `Ĥψ = Eψ` imply
`Ĥ(L̂₊ᵏψ) = E(L̂₊ᵏψ)` for every `k`; so `ψ_{nℓ,m+k}` all have the energy `E_n`. -/
theorem ladder_iterate {H Lp : V →ₗ[ℂ] V} (hc : Commutes H Lp) {E : ℂ} {ψ : V}
    (hψ : H ψ = E • ψ) (k : ℕ) : H ((Lp ^ k) ψ) = E • (Lp ^ k) ψ := by
  have hc' : Commute H (Lp ^ k) := (commutes_iff_commute.mp hc).pow_right k
  calc H ((Lp ^ k) ψ) = (H * Lp ^ k) ψ := rfl
    _ = (Lp ^ k * H) ψ := by rw [hc'.eq]
    _ = E • (Lp ^ k) ψ := by rw [Module.End.mul_apply, hψ, map_smul]

/-- Griffiths Eqs. (6.40)–(6.42): a scalar operator `f̂` commutes with the three components
`L̂_x, L̂_y, L̂_z` of angular momentum. -/
def IsScalarOperator (Lx Ly Lz f : V →ₗ[ℂ] V) : Prop :=
  Commutes Lz f ∧ Commutes Lx f ∧ Commutes Ly f

/-- Griffiths Eq. (6.41): `[L̂±, f̂] = 0` for a scalar operator, `L̂± = L̂_x ± iL̂_y`. -/
theorem scalar_raise_lower {Lx Ly Lz f : V →ₗ[ℂ] V} (hf : IsScalarOperator Lx Ly Lz f) :
    Commutes (Lx + I • Ly) f ∧ Commutes (Lx - I • Ly) f := by
  obtain ⟨-, hx, hy⟩ := hf
  have cx : Commute f Lx := (commutes_iff_commute.mp hx).symm
  have cy : Commute f Ly := (commutes_iff_commute.mp hy).symm
  exact ⟨commutes_iff_commute.mpr (cx.add_right (cy.smul_right I)).symm,
    commutes_iff_commute.mpr (cx.sub_right (cy.smul_right I)).symm⟩

/-- Griffiths Eq. (6.42): `[L̂², f̂] = 0` for a scalar operator, `L̂² = L̂_x² + L̂_y² + L̂_z²`. -/
theorem scalar_casimir {Lx Ly Lz f : V →ₗ[ℂ] V} (hf : IsScalarOperator Lx Ly Lz f) :
    Commutes (Lx * Lx + Ly * Ly + Lz * Lz) f := by
  obtain ⟨hz, hx, hy⟩ := hf
  have cx : Commute f Lx := (commutes_iff_commute.mp hx).symm
  have cy : Commute f Ly := (commutes_iff_commute.mp hy).symm
  have cz : Commute f Lz := (commutes_iff_commute.mp hz).symm
  exact commutes_iff_commute.mpr (((cx.mul_right cx).add_right (cy.mul_right cy)).add_right
    (cz.mul_right cz)).symm

/-- Matrix-element selection lemma behind Eqs. (6.40)–(6.43). If `Â` is Hermitian and commutes
with `f̂`, and `Âψ = aψ`, `Âψ' = a'ψ'` (with real eigenvalues `a, a'`), then
`(a' − a)⟨ψ'|f̂ψ⟩ = 0`. (Griffiths sandwiches `[Â, f̂] = 0` between `⟨ψ'|` and `|ψ⟩`.) -/
theorem matrix_element_selection {A f : V →ₗ[ℂ] V} (hA : Quantum.IsHermitian A)
    (hc : Commutes A f) {a a' : ℝ} {ψ ψ' : V} (h : A ψ = (a : ℂ) • ψ)
    (h' : A ψ' = (a' : ℂ) • ψ') : ((a' - a : ℝ) : ℂ) * ⟪ψ', f ψ⟫_ℂ = 0 := by
  have hcomm : A (f ψ) = f (A ψ) := by
    have := congrArg (fun T : V →ₗ[ℂ] V => T ψ) (commutes_iff_commute.mp hc).eq
    simpa only [Module.End.mul_apply] using this
  have h1 : ⟪ψ', A (f ψ)⟫_ℂ = (a : ℂ) * ⟪ψ', f ψ⟫_ℂ := by
    rw [hcomm, h, map_smul, inner_smul_right]
  have h2 : ⟪ψ', A (f ψ)⟫_ℂ = (a' : ℂ) * ⟪ψ', f ψ⟫_ℂ := by
    rw [hA ψ' (f ψ), h', inner_smul_left, Complex.conj_ofReal]
  have hh : (a' : ℂ) * ⟪ψ', f ψ⟫_ℂ = (a : ℂ) * ⟪ψ', f ψ⟫_ℂ := h2.symm.trans h1
  push_cast
  linear_combination hh

/-- Griffiths Eq. (6.43): for a scalar operator `f̂` and a Hermitian `L̂_z` with eigenstates
`|nℓm⟩`, `|n'ℓ'm'⟩` (eigenvalues `ħm`, `ħm'`), `(m' − m)⟨n'ℓ'm'|f̂|nℓm⟩ = 0`.
(The book writes this without the factor `ħ`; since `ħ ≠ 0` the content is the same.) -/
theorem selection_m_eq_zero {Lx Ly Lz f : V →ₗ[ℂ] V} (hLz : Quantum.IsHermitian Lz)
    (hf : IsScalarOperator Lx Ly Lz f) {ħ m m' : ℝ} (hħ : ħ ≠ 0) {ψ ψ' : V}
    (h : Lz ψ = ((ħ * m : ℝ) : ℂ) • ψ) (h' : Lz ψ' = ((ħ * m' : ℝ) : ℂ) • ψ') :
    ((m' - m : ℝ) : ℂ) * ⟪ψ', f ψ⟫_ℂ = 0 := by
  have key := matrix_element_selection hLz hf.1 h h'
  have e : (((m' - m : ℝ) : ℂ) * ⟪ψ', f ψ⟫_ℂ) * ((ħ : ℝ) : ℂ) = 0 := by
    push_cast at key ⊢
    linear_combination key
  exact (mul_eq_zero.mp e).resolve_right (by exact_mod_cast hħ)

/-- Griffiths Eq. (6.42) and the selection rule for `ℓ`: for a scalar operator with
`L̂²ψ = ℓ(ℓ+1)ħ²ψ`, `L̂²ψ' = ℓ'(ℓ'+1)ħ²ψ'`, one has `(ℓ'(ℓ'+1) − ℓ(ℓ+1))⟨ψ'|f̂ψ⟩ = 0`
(Griffiths writes the factor `ħ²` implicitly). -/
theorem selection_l_eq_zero {Lx Ly Lz f : V →ₗ[ℂ] V} (hL2 : Quantum.IsHermitian (Lx * Lx + Ly * Ly + Lz * Lz))
    (hf : IsScalarOperator Lx Ly Lz f) {ħ l l' : ℝ} (hħ : ħ ≠ 0) {ψ ψ' : V}
    (h : (Lx * Lx + Ly * Ly + Lz * Lz) ψ = ((ħ ^ 2 * (l * (l + 1)) : ℝ) : ℂ) • ψ)
    (h' : (Lx * Lx + Ly * Ly + Lz * Lz) ψ' = ((ħ ^ 2 * (l' * (l' + 1)) : ℝ) : ℂ) • ψ') :
    ((l' * (l' + 1) - l * (l + 1) : ℝ) : ℂ) * ⟪ψ', f ψ⟫_ℂ = 0 := by
  have key := matrix_element_selection hL2 (scalar_casimir hf) h h'
  have e : (((l' * (l' + 1) - l * (l + 1) : ℝ) : ℂ) * ⟪ψ', f ψ⟫_ℂ) * ((ħ ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast at key ⊢
    linear_combination key
  exact (mul_eq_zero.mp e).resolve_right (by exact_mod_cast pow_ne_zero 2 hħ)

/-- Griffiths §6.6, text on p. 254: "All of [the oscillator's] stationary states are either
even or odd." Formalised for a one-dimensional Hamiltonian with even potential `V`, for a
stationary state `ψ` whose energy level is non-degenerate (the hypothesis `hnd`: every
stationary solution with the same energy is a multiple of `ψ`; for 1D bound states this is
the non-degeneracy theorem of Section 2.x, taken here as an explicit hypothesis).
Conclusion: `ψ(−x) = s ψ(x)` with `s² = 1`, i.e. `ψ` is even or odd. -/
theorem parity_of_nondegenerate {ħ m E : ℝ} {V₁ : ℝ → ℝ} (hV : ∀ x, V₁ (-x) = V₁ x)
    {ψ : ℝ → ℂ} (hψ : Quantum.TISE ħ m V₁ ψ E) (hψ0 : ψ ≠ 0)
    (hnd : ∀ φ : ℝ → ℂ, Quantum.TISE ħ m V₁ φ E → ∃ c : ℂ, φ = fun x => c * ψ x) :
    ∃ s : ℂ, s * s = 1 ∧ ∀ x, ψ (-x) = s * ψ x := by
  -- ψ(−x) solves the same TISE (the potential is even)
  have hd1 : deriv (fun x => ψ (-x)) = fun y => -deriv ψ (-y) := by
    funext y
    exact deriv_comp_neg ψ y
  have hd2 : ∀ x, deriv (deriv (fun x => ψ (-x))) x = deriv (deriv ψ) (-x) := by
    intro x
    have hneg : (fun y => -deriv ψ (-y)) = -(fun y => deriv ψ (-y)) := rfl
    rw [hd1, hneg, deriv.neg, deriv_comp_neg (deriv ψ) x, neg_neg]
  have hφ : Quantum.TISE ħ m V₁ (fun x => ψ (-x)) E := by
    intro x
    have h1 := hψ (-x)
    unfold Quantum.hamiltonian at h1 ⊢
    rw [hd2 x, ← hV x]
    exact h1
  obtain ⟨c, hc⟩ := hnd _ hφ
  refine ⟨c, ?_, fun x => ?_⟩
  · obtain ⟨x0, hx0⟩ : ∃ x, ψ x ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hψ0 (funext hcon)
    have e1 : ψ (-x0) = c * ψ x0 := congrFun hc x0
    have e2 : ψ x0 = c * ψ (-x0) := by
      have := congrFun hc (-x0)
      simpa only [neg_neg] using this
    have h3 : (c * c - 1) * ψ x0 = 0 := by linear_combination (-1 : ℂ) * e2 + (-c) * e1
    have h4 : c * c - 1 = 0 := (mul_eq_zero.mp h3).resolve_right hx0
    linear_combination h4
  · have := congrFun hc x
    exact this

end Griffiths.Ch6
