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

/-- Griffiths §6.6 (text, p. 253): with a non-degenerate spectrum, a single symmetry operator
`Q̂` commuting with `Ĥ` maps each eigenstate `ψ` of `Ĥ` into itself, `Q̂ψ = qψ`. -/
theorem nondeg_eigvec_of_commutes {H Q : V →ₗ[ℂ] V} (hnd : NonDegenerate H) (hQ : Commutes H Q)
    {E : ℂ} {ψ : V} (hψ : H ψ = E • ψ) (hψ0 : ψ ≠ 0) : ∃ q : ℂ, Q ψ = q • ψ := by
  obtain ⟨c, hc⟩ := hnd E (Q ψ) ψ (ham_eigen_of_commutes hQ hψ) hψ hψ0
  exact ⟨c, hc⟩

/-- Griffiths §6.6 (text, p. 254): for hydrogen, neglecting spin, the degeneracy is
`n² = Σ_{ℓ=0}^{n−1}(2ℓ+1)` (Eq. 4.85: each `ℓ` contributes its `2ℓ+1` values of `m`). -/
theorem hydrogen_degeneracy (n : ℕ) : ∑ l ∈ Finset.range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Griffiths §6.6 (text, p. 254): "since there are `2ℓ + 1` different values of `m`" —
the integers `m ∈ {−ℓ, …, ℓ}` number `2ℓ + 1`. -/
theorem normal_degeneracy (l : ℕ) : (Finset.Icc (-(l : ℤ)) (l : ℤ)).card = 2 * l + 1 := by
  rw [Int.card_Icc]
  omega

/-! ## Problem 6.18: the free particle in one dimension -/

namespace Problem6_18

/-- Translation operator (Griffiths §6.2): `(T̂(a)ψ)(x) = ψ(x − a)`. -/
def translate (a : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := fun x => f (x - a)

/-- Inversion (parity) operator: `(P̂ψ)(x) = ψ(−x)`. -/
def invert (f : ℝ → ℂ) : ℝ → ℂ := fun x => f (-x)

/-- Griffiths Eq. (3.32): `f_p(x) = A e^{ipx/ħ}`. -/
def fp (ħ p : ℝ) (A : ℂ) : ℝ → ℂ := fun x => A * cexp (I * (p : ℂ) * (x : ℂ) / (ħ : ℂ))

/-- Problem 6.18(a): translations and inversion do not commute (for `a ≠ 0`). Witness:
`f(x) = x`; `P̂T̂(a)f` and `T̂(a)P̂f` differ at `x = 0` (they give `−a` and `a`). -/
theorem translation_parity_noncommute {a : ℝ} (ha : a ≠ 0) :
    ∃ f : ℝ → ℂ, invert (translate a f) ≠ translate a (invert f) := by
  refine ⟨fun x => (x : ℂ), fun h => ha ?_⟩
  have h0 := congrFun h 0
  simp only [invert, translate] at h0
  have h1 : (2 : ℂ) * (a : ℂ) = 0 := by
    push_cast at h0
    linear_combination -h0
  have h2 : (a : ℂ) = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · norm_num at h
    · exact h
  exact_mod_cast h2

/-- Problem 6.18(b): parity maps `f_p` to `f_{−p}`. -/
theorem parity_fp (ħ p : ℝ) (A : ℂ) : invert (fp ħ p A) = fp ħ (-p) A := by
  funext x
  simp only [invert, fp]
  congr 2
  push_cast
  ring

/-- Auxiliary: derivative of `y ↦ A e^{c y}` for complex `c`. -/
theorem hasDerivAt_expo (c A : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => A * cexp (c * (y : ℂ))) (A * (c * cexp (c * (x : ℂ)))) x := by
  have h1 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c x := by
    have := ((hasDerivAt_id' x).ofReal_comp).const_mul c
    simpa using this
  convert (h1.cexp).const_mul A using 1
  ring

/-- Auxiliary: second derivative of `y ↦ A e^{c y}` is `c² A e^{c x}`. -/
theorem deriv_deriv_expo (c A : ℂ) (x : ℝ) :
    deriv (deriv (fun y : ℝ => A * cexp (c * (y : ℂ)))) x = c * c * (A * cexp (c * (x : ℂ))) := by
  have h1 : deriv (fun y : ℝ => A * cexp (c * (y : ℂ))) = fun y : ℝ => (A * c) * cexp (c * (y : ℂ)) := by
    funext y
    rw [(hasDerivAt_expo c A y).deriv]
    ring
  rw [h1, (hasDerivAt_expo c (A * c) x).deriv]
  ring

/-- Griffiths Eq. (3.32) rewritten: `f_p(x) = A e^{(ip/ħ)x}`. -/
theorem fp_eq_expo (ħ p : ℝ) (A : ℂ) :
    fp ħ p A = fun y : ℝ => A * cexp ((I * ((p : ℂ) / (ħ : ℂ))) * (y : ℂ)) := by
  funext y
  simp only [fp]
  congr 2
  ring

/-- Griffiths Eq. (3.32) with `E = p²/2m`: `f_p` solves the free-particle TISE (`ħ, m ≠ 0`). -/
theorem fp_TISE {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (p : ℝ) (A : ℂ) :
    Quantum.TISE ħ m (fun _ => 0) (fp ħ p A) (p ^ 2 / (2 * m)) := by
  intro x
  unfold Quantum.hamiltonian
  rw [fp_eq_expo, deriv_deriv_expo]
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  push_cast
  field_simp
  have hII := Complex.I_mul_I
  linear_combination (-(p : ℂ) ^ 2 * A) * hII

/-- Problem 6.18(b): `P̂ f_p = f_{−p}` is again a stationary state with the same energy
`E = p²/2m = (−p)²/2m` (parity does not change the energy). -/
theorem parity_partner_TISE {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (p : ℝ) (A : ℂ) :
    invert (fp ħ p A) = fp ħ (-p) A ∧
      Quantum.TISE ħ m (fun _ => 0) (invert (fp ħ p A)) (p ^ 2 / (2 * m)) := by
  refine ⟨parity_fp ħ p A, ?_⟩
  rw [parity_fp]
  have := fp_TISE hħ hm (-p) A
  rwa [neg_sq] at this

/-! ### Problem 6.18(c): cosine and sine states -/

/-- Real-trigonometric wave `x ↦ A cos(px/ħ) + B sin(px/ħ)` (complex-valued). -/
def wave (ħ p A B : ℝ) : ℝ → ℂ :=
  fun x => ((A * Real.cos (p * x / ħ) + B * Real.sin (p * x / ħ) : ℝ) : ℂ)

/-- Griffiths Problem 6.18(c): `cos(px/ħ)/√(πħ)` (normalisation constant `1/√(πħ)`). -/
def cosState (ħ p : ℝ) : ℝ → ℂ := wave ħ p (1 / Real.sqrt (Real.pi * ħ)) 0

/-- Griffiths Problem 6.18(c): `sin(px/ħ)/√(πħ)`. -/
def sinState (ħ p : ℝ) : ℝ → ℂ := wave ħ p 0 (1 / Real.sqrt (Real.pi * ħ))

/-- Derivative of the real function `y ↦ A cos(ky) + B sin(ky)`. -/
theorem trig_hasDerivAt (k A B x : ℝ) :
    HasDerivAt (fun y : ℝ => A * Real.cos (k * y) + B * Real.sin (k * y))
      (k * (-A * Real.sin (k * x) + B * Real.cos (k * x))) x := by
  have h1 : HasDerivAt (fun y : ℝ => k * y) k x := by
    simpa using (hasDerivAt_id' x).const_mul k
  have h2 := ((h1.cos).const_mul A).add ((h1.sin).const_mul B)
  convert h2 using 1
  ring

/-- Complex-valued version of `trig_hasDerivAt`. -/
theorem trig_cderiv (k A B x : ℝ) :
    deriv (fun y : ℝ => ((A * Real.cos (k * y) + B * Real.sin (k * y) : ℝ) : ℂ)) x =
      ((k * (-A * Real.sin (k * x) + B * Real.cos (k * x)) : ℝ) : ℂ) :=
  (trig_hasDerivAt k A B x).ofReal_comp.deriv

/-- Second derivative: `ψ'' = −k² ψ` for `ψ = A cos(kx) + B sin(kx)`. -/
theorem trig_deriv_deriv (k A B x : ℝ) :
    deriv (deriv (fun y : ℝ => ((A * Real.cos (k * y) + B * Real.sin (k * y) : ℝ) : ℂ))) x =
      ((-k ^ 2 * (A * Real.cos (k * x) + B * Real.sin (k * x)) : ℝ) : ℂ) := by
  have h1 : deriv (fun y : ℝ => ((A * Real.cos (k * y) + B * Real.sin (k * y) : ℝ) : ℂ)) =
      fun y : ℝ => ((((k * B) * Real.cos (k * y) + (-(k * A)) * Real.sin (k * y)) : ℝ) : ℂ) := by
    funext y
    rw [trig_cderiv]
    congr 1
    ring
  rw [h1, trig_cderiv]
  congr 1
  ring

/-- `wave` written with `k = p/ħ`. -/
theorem wave_eq_k (ħ p A B : ℝ) :
    wave ħ p A B = fun y : ℝ => ((A * Real.cos ((p / ħ) * y) + B * Real.sin ((p / ħ) * y) : ℝ) : ℂ) := by
  funext y
  unfold wave
  rw [show p * y / ħ = (p / ħ) * y by ring]

/-- The waves `A cos(px/ħ) + B sin(px/ħ)` solve the free TISE with `E = p²/2m`. -/
theorem wave_TISE {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (p A B : ℝ) :
    Quantum.TISE ħ m (fun _ => 0) (wave ħ p A B) (p ^ 2 / (2 * m)) := by
  intro x
  unfold Quantum.hamiltonian
  rw [wave_eq_k, trig_deriv_deriv]
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  push_cast
  field_simp

/-- Parity of a wave: `P̂ [A cos(px/ħ) + B sin(px/ħ)] = A cos(px/ħ) − B sin(px/ħ)`. -/
theorem invert_wave (ħ p A B : ℝ) : invert (wave ħ p A B) = wave ħ p A (-B) := by
  funext x
  simp only [invert, wave]
  rw [show p * -x / ħ = -(p * x / ħ) by ring, Real.cos_neg, Real.sin_neg]
  congr 1
  ring

/-- Griffiths Problem 6.18(c): `cos(px/ħ)` is even under parity. -/
theorem cosState_even (ħ p : ℝ) : invert (cosState ħ p) = cosState ħ p := by
  rw [cosState, invert_wave, neg_zero]

/-- Griffiths Problem 6.18(c): `sin(px/ħ)` is odd under parity. -/
theorem sinState_odd (ħ p : ℝ) : invert (sinState ħ p) = fun x => -(sinState ħ p x) := by
  rw [sinState, invert_wave]
  funext x
  simp only [wave, Pi.neg_apply]
  push_cast
  ring

/-- Translation of a wave (addition formulas): `T̂(a)[A cos θ + B sin θ]` with `θ = px/ħ`
equals `(A cos φ − B sin φ) cos θ + (A sin φ + B cos φ) sin θ`, `φ = pa/ħ`. -/
theorem translate_wave (ħ p a A B : ℝ) :
    translate a (wave ħ p A B) = wave ħ p (A * Real.cos (p * a / ħ) - B * Real.sin (p * a / ħ))
      (A * Real.sin (p * a / ħ) + B * Real.cos (p * a / ħ)) := by
  funext x
  simp only [translate, wave]
  rw [show p * (x - a) / ħ = p * x / ħ - p * a / ħ by ring, Real.cos_sub, Real.sin_sub]
  congr 1
  ring

/-- Problem 6.18(c), the degeneracy: for `sin(pa/ħ) ≠ 0` the translated cosine state
`T̂(a)[cos(px/ħ)/√(πħ)]` is a stationary state with the same energy `E = p²/2m` as
`cos(px/ħ)/√(πħ)`, but it is not a multiple of it. So the energy `p²/2m` is degenerate
(these are the two linearly independent eigenfunctions `cos` and `sin` mixed by `T̂(a)`). -/
theorem problem18c_degenerate {ħ m p a : ℝ} (hħ : 0 < ħ) (hm : m ≠ 0) (hp : p ≠ 0)
    (ha : Real.sin (p * a / ħ) ≠ 0) :
    ∃ (E : ℝ) (φ χ : ℝ → ℂ), Quantum.TISE ħ m (fun _ => 0) φ E ∧
      Quantum.TISE ħ m (fun _ => 0) χ E ∧ χ ≠ 0 ∧ ∀ c : ℂ, φ ≠ fun x => c * χ x := by
  have hN : (1 / Real.sqrt (Real.pi * ħ)) ≠ 0 :=
    one_div_ne_zero (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hħ)).ne'
  have hħ0 : ħ ≠ 0 := hħ.ne'
  refine ⟨p ^ 2 / (2 * m), translate a (cosState ħ p), cosState ħ p, ?_, ?_, ?_, ?_⟩
  · rw [cosState, translate_wave]
    exact wave_TISE hħ0 hm p _ _
  · exact wave_TISE hħ0 hm p _ _
  · intro h
    have h0 := congrFun h 0
    simp only [cosState, wave, mul_zero, zero_div, Real.cos_zero, mul_one, zero_mul, add_zero,
      Pi.zero_apply, Complex.ofReal_eq_zero] at h0
    exact hN h0
  · intro c hc
    set N := 1 / Real.sqrt (Real.pi * ħ) with hNdef
    set x0 : ℝ := ħ * Real.pi / (2 * p) with hx0
    have e1 : p * (x0 - a) / ħ = Real.pi / 2 - p * a / ħ := by
      rw [hx0]; field_simp
    have e2 : p * x0 / ħ = Real.pi / 2 := by
      rw [hx0]; field_simp
    have h := congrFun hc x0
    simp only [translate, cosState, wave] at h
    rw [e1, e2, Real.cos_pi_div_two_sub, Real.cos_pi_div_two] at h
    simp only [zero_mul, add_zero, mul_zero, Complex.ofReal_zero, Complex.ofReal_eq_zero] at h
    exact ha ((mul_eq_zero.mp h).resolve_left hN)

end Problem6_18

/-! ## Problem 6.19: raising and lowering operators for a vector operator -/

namespace Problem6_19

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Angular-momentum commutation relations `[L_x,L_y] = iħL_z` (and cyclic). -/
structure IsAngularMomentum (ħ : ℂ) (Lx Ly Lz : V →ₗ[ℂ] V) : Prop where
  xy : ⁅Lx, Ly⁆ = (I * ħ) • Lz
  yz : ⁅Ly, Lz⁆ = (I * ħ) • Lx
  zx : ⁅Lz, Lx⁆ = (I * ħ) • Ly

/-- Griffiths Eq. (6.33): `[L_i, V_j] = iħ Σ_k ε_{ijk} V_k` for a vector operator `V`. -/
structure IsVectorOperator (ħ : ℂ) (Lx Ly Lz Vx Vy Vz : V →ₗ[ℂ] V) : Prop where
  xx : ⁅Lx, Vx⁆ = 0
  xy : ⁅Lx, Vy⁆ = (I * ħ) • Vz
  xz : ⁅Lx, Vz⁆ = (-(I * ħ)) • Vy
  yx : ⁅Ly, Vx⁆ = (-(I * ħ)) • Vz
  yy : ⁅Ly, Vy⁆ = 0
  yz : ⁅Ly, Vz⁆ = (I * ħ) • Vx
  zx : ⁅Lz, Vx⁆ = (I * ħ) • Vy
  zy : ⁅Lz, Vy⁆ = (-(I * ħ)) • Vx
  zz : ⁅Lz, Vz⁆ = 0

/-- `A B = B A + C` from `[A,B] = C`. -/
theorem mul_eq_of_lie {A B C : V →ₗ[ℂ] V} (h : ⁅A, B⁆ = C) : A * B = B * A + C := by
  rw [Ring.lie_def] at h
  calc A * B = (A * B - B * A) + B * A := by abel
    _ = C + B * A := by rw [h]
    _ = B * A + C := add_comm _ _

/-- `[L_x² + L_y² + L_z², X] = Σ_i (L_i [L_i, X] + [L_i, X] L_i)`. -/
theorem lie_sq_sum (A B C X : V →ₗ[ℂ] V) :
    ⁅A * A + B * B + C * C, X⁆ = A * ⁅A, X⁆ + ⁅A, X⁆ * A + (B * ⁅B, X⁆ + ⁅B, X⁆ * B)
      + (C * ⁅C, X⁆ + ⁅C, X⁆ * C) := by
  simp only [Ring.lie_def]
  noncomm_ring

/-- Griffiths Problem 6.19(a): `[L̂_z, V̂₊] = ħV̂₊` (with `V̂₊ = V̂_x + iV̂_y`). -/
theorem lz_raise {ħ : ℂ} {Lx Ly Lz Vx Vy Vz : V →ₗ[ℂ] V} (h : IsVectorOperator ħ Lx Ly Lz Vx Vy Vz) :
    ⁅Lz, Vx + I • Vy⁆ = ħ • (Vx + I • Vy) := by
  have hII : I * I = -1 := Complex.I_mul_I
  have a1 := mul_eq_of_lie h.zx
  have a2 := mul_eq_of_lie h.zy
  rw [Ring.lie_def]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [a1, a2]
  linear_combination (norm := module) hII • ((-ħ) • Vx)

/-- Griffiths Problem 6.19(a): `[L̂_z, V̂₋] = −ħV̂₋`. -/
theorem lz_lower {ħ : ℂ} {Lx Ly Lz Vx Vy Vz : V →ₗ[ℂ] V} (h : IsVectorOperator ħ Lx Ly Lz Vx Vy Vz) :
    ⁅Lz, Vx - I • Vy⁆ = (-ħ) • (Vx - I • Vy) := by
  have hII : I * I = -1 := Complex.I_mul_I
  have a1 := mul_eq_of_lie h.zx
  have a2 := mul_eq_of_lie h.zy
  rw [Ring.lie_def]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  rw [a1, a2]
  linear_combination (norm := module) hII • (ħ • Vx)

/-- `[L̂_x, V̂₊] = −ħV̂_z`. -/
theorem lx_raise {ħ : ℂ} {Lx Ly Lz Vx Vy Vz : V →ₗ[ℂ] V} (h : IsVectorOperator ħ Lx Ly Lz Vx Vy Vz) :
    ⁅Lx, Vx + I • Vy⁆ = (-ħ) • Vz := by
  have hII : I * I = -1 := Complex.I_mul_I
  have a1 := mul_eq_of_lie h.xx
  have a2 := mul_eq_of_lie h.xy
  rw [Ring.lie_def]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [a1, a2]
  linear_combination (norm := module) hII • (ħ • Vz)

/-- `[L̂_y, V̂₊] = −iħV̂_z`. -/
theorem ly_raise {ħ : ℂ} {Lx Ly Lz Vx Vy Vz : V →ₗ[ℂ] V} (h : IsVectorOperator ħ Lx Ly Lz Vx Vy Vz) :
    ⁅Ly, Vx + I • Vy⁆ = (-(I * ħ)) • Vz := by
  have a1 := mul_eq_of_lie h.yx
  have a2 := mul_eq_of_lie h.yy
  rw [Ring.lie_def]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [a1, a2]
  module

/-- `[L̂_x, V̂₋] = ħV̂_z`. -/
theorem lx_lower {ħ : ℂ} {Lx Ly Lz Vx Vy Vz : V →ₗ[ℂ] V} (h : IsVectorOperator ħ Lx Ly Lz Vx Vy Vz) :
    ⁅Lx, Vx - I • Vy⁆ = ħ • Vz := by
  have hII : I * I = -1 := Complex.I_mul_I
  have a1 := mul_eq_of_lie h.xx
  have a2 := mul_eq_of_lie h.xy
  rw [Ring.lie_def]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  rw [a1, a2]
  linear_combination (norm := module) hII • ((-ħ) • Vz)

/-- `[L̂_y, V̂₋] = −iħV̂_z`. -/
theorem ly_lower {ħ : ℂ} {Lx Ly Lz Vx Vy Vz : V →ₗ[ℂ] V} (h : IsVectorOperator ħ Lx Ly Lz Vx Vy Vz) :
    ⁅Ly, Vx - I • Vy⁆ = (-(I * ħ)) • Vz := by
  have a1 := mul_eq_of_lie h.yx
  have a2 := mul_eq_of_lie h.yy
  rw [Ring.lie_def]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  rw [a1, a2]
  module

/-- Griffiths Problem 6.19(a), second identity, upper sign:
`[L̂², V̂₊] = 2ħ²V̂₊ + 2ħV̂₊L̂_z − 2ħV̂_zL̂₊`. -/
theorem lsq_raise {ħ : ℂ} {Lx Ly Lz Vx Vy Vz : V →ₗ[ℂ] V} (h : IsVectorOperator ħ Lx Ly Lz Vx Vy Vz) :
    ⁅Lx * Lx + Ly * Ly + Lz * Lz, Vx + I • Vy⁆ =
      (2 * ħ ^ 2) • (Vx + I • Vy) + (2 * ħ) • ((Vx + I • Vy) * Lz)
        - (2 * ħ) • (Vz * (Lx + I • Ly)) := by
  have hII : I * I = -1 := Complex.I_mul_I
  have e1 := mul_eq_of_lie h.xz
  have e2 := mul_eq_of_lie h.yz
  have e3 := mul_eq_of_lie (lz_raise h)
  rw [lie_sq_sum, lx_raise h, ly_raise h, lz_raise h]
  simp only [mul_smul_comm, smul_mul_assoc]
  rw [e1, e2, e3]
  simp only [mul_add, add_mul, smul_add, smul_sub, sub_mul, mul_sub, smul_smul, mul_smul_comm,
    smul_mul_assoc]
  linear_combination (norm := module) hII • ((-ħ ^ 2) • Vx)

/-- Griffiths Problem 6.19(a), second identity, lower sign:
`[L̂², V̂₋] = 2ħ²V̂₋ − 2ħV̂₋L̂_z + 2ħV̂_zL̂₋`. -/
theorem lsq_lower {ħ : ℂ} {Lx Ly Lz Vx Vy Vz : V →ₗ[ℂ] V} (h : IsVectorOperator ħ Lx Ly Lz Vx Vy Vz) :
    ⁅Lx * Lx + Ly * Ly + Lz * Lz, Vx - I • Vy⁆ =
      (2 * ħ ^ 2) • (Vx - I • Vy) - (2 * ħ) • ((Vx - I • Vy) * Lz)
        + (2 * ħ) • (Vz * (Lx - I • Ly)) := by
  have hII : I * I = -1 := Complex.I_mul_I
  have e1 := mul_eq_of_lie h.xz
  have e2 := mul_eq_of_lie h.yz
  have e3 := mul_eq_of_lie (lz_lower h)
  rw [lie_sq_sum, lx_lower h, ly_lower h, lz_lower h]
  simp only [mul_smul_comm, smul_mul_assoc]
  rw [e1, e2, e3]
  simp only [mul_add, add_mul, smul_add, smul_sub, sub_mul, mul_sub, smul_smul, mul_smul_comm,
    smul_mul_assoc]
  linear_combination (norm := module) hII • ((-ħ ^ 2) • Vx)

/-- Adjoint of the raising operator: `(L̂_x + iL̂_y)† = L̂_x − iL̂_y` for Hermitian `L̂_x, L̂_y`. -/
theorem adj_raise {Lx Ly : V →ₗ[ℂ] V} (hx : Quantum.IsHermitian Lx) (hy : Quantum.IsHermitian Ly)
    (x y : V) : ⟪(Lx + I • Ly) x, y⟫_ℂ = ⟪x, (Lx - I • Ly) y⟫_ℂ := by
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, inner_add_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I, ← hx x y, ← hy x y]
  ring

/-- Griffiths Problem 6.19(b). Let `ψ` be an eigenstate of `L̂²` and `L̂_z` with eigenvalues
`ℓ(ℓ+1)ħ²` and `ℓħ` (so `m_ℓ = ℓ` is the maximal value, which forces `L̂₊ψ = 0`, proved
below from the Hermiticity of `L̂_x, L̂_y`). Then `V̂₊ψ` is an eigenstate of `L̂²` with
eigenvalue `(ℓ+1)(ℓ+2)ħ²` and of `L̂_z` with eigenvalue `(ℓ+1)ħ` (the zero vector
satisfies these equations trivially, so the book's "either zero or eigenstate" is included).
`ħ` is a complex parameter and `ℓ` a complex parameter (the proof is algebraic; physically
both are real). -/
theorem raise_eigen {ħ l : ℂ} {Lx Ly Lz Vx Vy Vz : V →ₗ[ℂ] V}
    (hAM : IsAngularMomentum ħ Lx Ly Lz) (hV : IsVectorOperator ħ Lx Ly Lz Vx Vy Vz)
    (hLx : Quantum.IsHermitian Lx) (hLy : Quantum.IsHermitian Ly) {ψ : V}
    (hL2 : (Lx * Lx + Ly * Ly + Lz * Lz) ψ = (l * (l + 1) * ħ ^ 2) • ψ)
    (hLz : Lz ψ = (l * ħ) • ψ) :
    Lz ((Vx + I • Vy) ψ) = ((l + 1) * ħ) • ((Vx + I • Vy) ψ) ∧
      (Lx * Lx + Ly * Ly + Lz * Lz) ((Vx + I • Vy) ψ) =
        ((l + 1) * (l + 2) * ħ ^ 2) • ((Vx + I • Vy) ψ) := by
  have hII : I * I = -1 := Complex.I_mul_I
  -- L̂₊ψ = 0: since L̂₋L̂₊ = L̂² − L̂_z² − ħL̂_z and ψ has ℓ(ℓ+1), ℓ eigenvalues.
  have hmid : (Lx - I • Ly) * (Lx + I • Ly) = Lx * Lx + Ly * Ly - ħ • Lz := by
    have hc : Lx * Ly - Ly * Lx = (I * ħ) • Lz := by
      rw [← Ring.lie_def]
      exact hAM.xy
    simp only [sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_smul]
    linear_combination (norm := module) I • hc + hII • (-(Ly * Ly) + ħ • Lz)
  have hA : (Lx * Lx + Ly * Ly) ψ = (Lx * Lx + Ly * Ly + Lz * Lz) ψ - (Lz * Lz) ψ := by
    simp only [LinearMap.add_apply, add_sub_cancel_right]
  have hLzLz : (Lz * Lz) ψ = ((l * ħ) * (l * ħ)) • ψ := by
    rw [Module.End.mul_apply, hLz, map_smul, hLz, smul_smul]
  have hzero : (Lx - I • Ly) ((Lx + I • Ly) ψ) = 0 := by
    have h0 : ((Lx - I • Ly) * (Lx + I • Ly)) ψ = 0 := by
      rw [hmid, LinearMap.sub_apply, LinearMap.smul_apply, hA, hL2, hLzLz, hLz]
      module
    exact h0
  have hLp0 : (Lx + I • Ly) ψ = 0 := by
    have hz : ⟪(Lx + I • Ly) ψ, (Lx + I • Ly) ψ⟫_ℂ = 0 := by
      rw [adj_raise hLx hLy ψ ((Lx + I • Ly) ψ), hzero, inner_zero_right]
    exact inner_self_eq_zero.mp hz
  -- L̂_z eigenvalue of V̂₊ψ
  have e3 := mul_eq_of_lie (lz_raise hV)
  have eZ : Lz ((Vx + I • Vy) ψ) = ((l + 1) * ħ) • ((Vx + I • Vy) ψ) := by
    have h1 : Lz ((Vx + I • Vy) ψ) = (Lz * (Vx + I • Vy)) ψ := rfl
    rw [h1, e3, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, hLz, map_smul]
    module
  -- L̂² eigenvalue of V̂₊ψ
  have e4 := mul_eq_of_lie (lsq_raise hV)
  have hLp0s : Lx ψ + I • Ly ψ = 0 := by
    simpa only [LinearMap.add_apply, LinearMap.smul_apply] using hLp0
  have hP : ((Vx + I • Vy) * (Lx * Lx + Ly * Ly + Lz * Lz)) ψ =
      (l * (l + 1) * ħ ^ 2) • ((Vx + I • Vy) ψ) := by
    rw [Module.End.mul_apply, hL2, map_smul]
  have hE : ((2 * ħ ^ 2) • (Vx + I • Vy) + (2 * ħ) • ((Vx + I • Vy) * Lz)
      - (2 * ħ) • (Vz * (Lx + I • Ly))) ψ = (2 * ħ ^ 2 + 2 * ħ ^ 2 * l) • ((Vx + I • Vy) ψ) := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.mul_apply, hLz, hLp0s, map_smul, map_zero, smul_zero, sub_zero]
    module
  have eL2 : (Lx * Lx + Ly * Ly + Lz * Lz) ((Vx + I • Vy) ψ) =
      ((l + 1) * (l + 2) * ħ ^ 2) • ((Vx + I • Vy) ψ) := by
    have h1 : (Lx * Lx + Ly * Ly + Lz * Lz) ((Vx + I • Vy) ψ) =
        ((Lx * Lx + Ly * Ly + Lz * Lz) * (Vx + I • Vy)) ψ := rfl
    have hfull : ((Lx * Lx + Ly * Ly + Lz * Lz) * (Vx + I • Vy)) ψ =
        ((Vx + I • Vy) * (Lx * Lx + Ly * Ly + Lz * Lz)) ψ
          + ((2 * ħ ^ 2) • (Vx + I • Vy) + (2 * ħ) • ((Vx + I • Vy) * Lz)
            - (2 * ħ) • (Vz * (Lx + I • Ly))) ψ := by
      rw [e4]
      rfl
    rw [h1, hfull, hP, hE]
    module
  exact ⟨eZ, eL2⟩

end Problem6_19

end Griffiths.Ch6
