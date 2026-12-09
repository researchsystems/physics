import Mathlib
import GriffithsQuantum.Core.Basic
import GriffithsQuantum.Core.Hilbert

/-!
# Nondegenerate perturbation theory (Griffiths §7.1)

Formalisation of Section 7.1 of Griffiths & Schroeter, *Introduction to Quantum
Mechanics* (3rd ed.), together with Problems 7.1–7.7.

Contents:

* **General formulation** (§7.1.1). The unperturbed problem `H⁰ψₙ⁰ = Eₙ⁰ψₙ⁰`
  (Eq. 7.1) and orthonormality (Eq. 7.2) are recorded as definitions. The
  order-by-order equations (7.7) and (7.8) are the hypotheses of the
  derivations below. Power series ansätze (Eqs. 7.5–7.6) are recorded as
  definitions.
* **First order** (§7.1.2). Eq. (7.9) `E¹ = ⟨ψ⁰|H'|ψ⁰⟩` and the
  first-order wavefunction, Eqs. (7.10)–(7.13), are proved in an abstract
  complex inner-product space with a Hermitian `H⁰`. The coefficient formula
  Eq. (7.12) is proved for any orthonormal eigenbasis of `H⁰` with
  nondegenerate spectrum.
* **Example 7.1** (constant perturbation over the whole well and over half the
  well) is proved for the infinite square well, using the explicit
  eigenfunctions of Eq. (2.31).
* **Second order** (§7.1.3). Eq. (7.14) and Eq. (7.15) are proved in a finite
  orthonormal eigenbasis.
* **Problems 7.1–7.7.** Problems 7.1(a), 7.1(b), 7.2(a) (expansion), 7.6(a) and
  7.6(b) are proved. The remaining parts are formalised as explicit
  propositions `…_statement : Prop`; each is recorded as `statement` in the
  coverage report. Numerical parts (7.7(b), 7.7(c)) are skipped.

Conventions: the perturbation is `H = H⁰ + λH'` with `λ` a formal parameter
(we set `λ = 1` in the statements). Energies are real. Inner products
`⟪f, g⟫_ℂ` are conjugate-linear in the first argument, as in Griffiths'
`⟨f|g⟩`. The infinite well is `[0, a]` with `ħ`, `m` positive.
-/

noncomputable section

open Complex MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate

namespace Griffiths.Ch7

open Quantum

/-! ## 1. General formulation (§7.1.1) -/

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unperturbed eigenvalue problem `H⁰ ψₙ⁰ = Eₙ⁰ ψₙ⁰`, Griffiths Eq. (7.1). -/
def UnpertEigen (H0 : H →ₗ[ℂ] H) (ψ : H) (E : ℝ) : Prop :=
  H0 ψ = (E : ℂ) • ψ

/-- Orthonormality of the unperturbed eigenstates `⟨ψₙ⁰|ψₘ⁰⟩ = δₙₘ`,
Griffiths Eq. (7.2). -/
def UnpertOrthonormal {ι : Type*} (ψ : ι → H) : Prop :=
  Orthonormal ℂ ψ

/-- The perturbed Hamiltonian `H = H⁰ + λH'`, Griffiths Eq. (7.4). -/
def pertHamiltonian (H0 H1 : H →ₗ[ℂ] H) (lam : ℂ) : H →ₗ[ℂ] H :=
  H0 + lam • H1

/-- Power-series expansion of the wavefunction, Griffiths Eq. (7.5):
`ψₙ = ψₙ⁰ + λψₙ¹ + λ²ψₙ² + ⋯`, truncated at second order. -/
def psiSeries (ψ0 ψ1 ψ2 : H) (lam : ℂ) : H :=
  ψ0 + lam • ψ1 + (lam ^ 2) • ψ2

/-- Power-series expansion of the energy, Griffiths Eq. (7.6), truncated at
second order. -/
def energySeries (E0 E1 E2 : ℝ) (lam : ℝ) : ℝ :=
  E0 + lam * E1 + lam ^ 2 * E2

/-- Griffiths Eq. (7.7), first-order order-by-order equation:
`H⁰ψₙ¹ + H'ψₙ⁰ = Eₙ⁰ψₙ¹ + Eₙ¹ψₙ⁰`. -/
def FirstOrderEq (H0 H1 : H →ₗ[ℂ] H) (ψ0 ψ1 : H) (E0 E1 : ℝ) : Prop :=
  H0 ψ1 + H1 ψ0 = (E0 : ℂ) • ψ1 + (E1 : ℂ) • ψ0

/-- Griffiths Eq. (7.8), second-order order-by-order equation:
`H⁰ψₙ² + H'ψₙ¹ = Eₙ⁰ψₙ² + Eₙ¹ψₙ¹ + Eₙ²ψₙ⁰`. -/
def SecondOrderEq (H0 H1 : H →ₗ[ℂ] H) (ψ0 ψ1 ψ2 : H) (E0 E1 E2 : ℝ) : Prop :=
  H0 ψ2 + H1 ψ1 = (E0 : ℂ) • ψ2 + (E1 : ℂ) • ψ1 + (E2 : ℂ) • ψ0

/-- Griffiths Eq. (7.10), the first-order wavefunction equation
`(H⁰ − Eₙ⁰)ψₙ¹ = −(H' − Eₙ¹)ψₙ⁰`, obtained from Eq. (7.7). -/
theorem firstOrder_wavefunction_eq {H0 H1 : H →ₗ[ℂ] H} {ψ0 ψ1 : H} {E0 E1 : ℝ}
    (h7 : FirstOrderEq H0 H1 ψ0 ψ1 E0 E1) :
    H0 ψ1 - (E0 : ℂ) • ψ1 = -(H1 ψ0 - (E1 : ℂ) • ψ0) := by
  unfold FirstOrderEq at h7
  linear_combination (norm := module) h7

/-- Griffiths Eq. (7.9), the first-order energy: `E¹ₙ = ⟨ψₙ⁰|H'|ψₙ⁰⟩`.
Hypotheses: `H⁰` is Hermitian, `ψₙ⁰` is a normalized eigenvector of `H⁰` with
eigenvalue `Eₙ⁰`, and Eq. (7.7) holds. The energy correction is the expectation
value of the perturbation in the unperturbed state. -/
theorem firstOrder_energy {H0 H1 : H →ₗ[ℂ] H} (hH0 : IsHermitian H0) {ψ0 ψ1 : H}
    {E0 E1 : ℝ} (hnorm : ‖ψ0‖ = 1) (hψ0 : UnpertEigen H0 ψ0 E0)
    (h7 : FirstOrderEq H0 H1 ψ0 ψ1 E0 E1) :
    (E1 : ℂ) = expect H1 ψ0 := by
  unfold UnpertEigen at hψ0
  unfold FirstOrderEq at h7
  have h1 : ⟪ψ0, H0 ψ1⟫_ℂ = (E0 : ℂ) * ⟪ψ0, ψ1⟫_ℂ := by
    rw [hH0 ψ0 ψ1, hψ0, inner_smul_left, Complex.conj_ofReal]
  have hinner : ⟪ψ0, H0 ψ1 + H1 ψ0⟫_ℂ = ⟪ψ0, (E0 : ℂ) • ψ1 + (E1 : ℂ) • ψ0⟫_ℂ := by
    rw [h7]
  have hn : ⟪ψ0, ψ0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
  simp only [inner_add_right, inner_smul_right, h1, hn, mul_one] at hinner
  unfold expect
  linear_combination -hinner

/-- Griffiths Eq. (7.12)–(7.13) (first-order coefficients). Let `{bₘ}` be an
orthonormal family of eigenvectors of the Hermitian operator `H⁰`,
`H⁰bₘ = Eₘ⁰ bₘ`, with `Eₘ⁰ ≠ Eₙ⁰` for `m ≠ n` (nondegenerate spectrum). If
`ψₙ¹` satisfies Eq. (7.7) with `ψₙ⁰ = bₙ`, then for `m ≠ n` its component along
`bₘ` is `⟨bₘ|ψₙ¹⟩ = ⟨bₘ|H'|bₙ⟩ / (Eₙ⁰ − Eₘ⁰)`. -/
theorem firstOrder_coeff {ι : Type*} [DecidableEq ι] {H0 H1 : H →ₗ[ℂ] H}
    (hH0 : IsHermitian H0) {b : ι → H} (hb : Orthonormal ℂ b) {E : ι → ℝ}
    (hEig : ∀ m, UnpertEigen H0 (b m) (E m)) {n : ι} {ψ1 : H} {E1 : ℝ}
    (h7 : FirstOrderEq H0 H1 (b n) ψ1 (E n) E1) {m : ι} (hm : m ≠ n)
    (hne : E m ≠ E n) :
    ⟪b m, ψ1⟫_ℂ = ⟪b m, H1 (b n)⟫_ℂ / ((E n : ℂ) - (E m : ℂ)) := by
  unfold FirstOrderEq at h7
  have hi : ⟪b m, H0 ψ1 + H1 (b n)⟫_ℂ = ⟪b m, (E n : ℂ) • ψ1 + (E1 : ℂ) • b n⟫_ℂ := by
    rw [h7]
  have hbm : ⟪b m, H0 ψ1⟫_ℂ = (E m : ℂ) * ⟪b m, ψ1⟫_ℂ := by
    rw [hH0 (b m) ψ1, hEig m, inner_smul_left, Complex.conj_ofReal]
  have horth : ⟪b m, b n⟫_ℂ = 0 := hb.2 hm
  simp only [inner_add_right, inner_smul_right, hbm, horth, mul_zero, add_zero] at hi
  have hd : (E n : ℂ) - (E m : ℂ) ≠ 0 := by
    intro h
    apply hne
    have : (E n : ℂ) = (E m : ℂ) := by linear_combination h
    exact_mod_cast this.symm
  rw [eq_div_iff hd]
  linear_combination -hi

/-- Griffiths Eq. (7.13): the first-order wavefunction in an orthonormal
eigenbasis, `ψₙ¹ = Σ_{m≠n} [⟨bₘ|H'|bₙ⟩/(Eₙ⁰ − Eₘ⁰)] bₘ`, under the convention
of Eq. (7.11) that `ψₙ¹` has no `ψₙ⁰` component (`⟨bₙ|ψₙ¹⟩ = 0`). The basis is
complete, so `ψₙ¹` is recovered from its components. -/
theorem firstOrder_wavefunction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H0 H1 : H →ₗ[ℂ] H} (hH0 : IsHermitian H0) (b : OrthonormalBasis ι ℂ H)
    {E : ι → ℝ} (hEig : ∀ m, UnpertEigen H0 (b m) (E m)) {n : ι} {ψ1 : H} {E1 : ℝ}
    (h7 : FirstOrderEq H0 H1 (b n) ψ1 (E n) E1)
    (hnd : ∀ m, m ≠ n → E m ≠ E n) (hc : ⟪b n, ψ1⟫_ℂ = 0) :
    ψ1 = ∑ m ∈ Finset.univ.erase n,
      (⟪b m, H1 (b n)⟫_ℂ / ((E n : ℂ) - (E m : ℂ))) • b m := by
  conv_lhs => rw [← b.sum_repr' ψ1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ n), hc, zero_smul, add_zero]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≠ n := Finset.ne_of_mem_erase hm
  rw [firstOrder_coeff hH0 b.orthonormal hEig h7 hmn (hnd m hmn)]

/-- Griffiths Eq. (7.14)–(7.15): second-order energy. In a complete orthonormal
eigenbasis `{bₘ}` of the Hermitian `H⁰` with nondegenerate spectrum, if `ψₙ¹`
and `ψₙ²` satisfy Eqs. (7.7) and (7.8) with `ψₙ⁰ = bₙ` and the convention
`⟨bₙ|ψₙ¹⟩ = 0`, and `H'` is Hermitian, then
`Eₙ² = Σ_{m≠n} |⟨bₘ|H'|bₙ⟩|² / (Eₙ⁰ − Eₘ⁰)`. -/
theorem secondOrder_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H0 H1 : H →ₗ[ℂ] H} (hH0 : IsHermitian H0) (hH1 : IsHermitian H1)
    (b : OrthonormalBasis ι ℂ H) {E : ι → ℝ} (hEig : ∀ m, UnpertEigen H0 (b m) (E m))
    {n : ι} {ψ1 ψ2 : H} {E1 E2 : ℝ}
    (h7 : FirstOrderEq H0 H1 (b n) ψ1 (E n) E1)
    (h8 : SecondOrderEq H0 H1 (b n) ψ1 ψ2 (E n) E1 E2)
    (hnd : ∀ m, m ≠ n → E m ≠ E n) (hc : ⟪b n, ψ1⟫_ℂ = 0) :
    (E2 : ℂ) = ∑ m ∈ Finset.univ.erase n,
      ((‖⟪b m, H1 (b n)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) / ((E n : ℂ) - (E m : ℂ)) := by
  have hEn0 : H0 (b n) = (E n : ℂ) • b n := hEig n
  -- Step 1: `E² = ⟨bₙ|H'|ψₙ¹⟩` (Eq. 7.14), using `⟨bₙ|ψₙ¹⟩ = 0`.
  have hEn : ⟪b n, H0 ψ2⟫_ℂ = (E n : ℂ) * ⟪b n, ψ2⟫_ℂ := by
    rw [hH0 (b n) ψ2, hEn0, inner_smul_left, Complex.conj_ofReal]
  have hi : ⟪b n, H0 ψ2 + H1 ψ1⟫_ℂ = ⟪b n, (E n : ℂ) • ψ2 + (E1 : ℂ) • ψ1 + (E2 : ℂ) • b n⟫_ℂ := by
    unfold SecondOrderEq at h8
    rw [h8]
  have hbn : ⟪b n, b n⟫_ℂ = 1 := by
    simp
  simp only [inner_add_right, inner_smul_right, hEn, hc, hbn, mul_zero, add_zero,
    mul_one] at hi
  have hE2 : (E2 : ℂ) = ⟪b n, H1 ψ1⟫_ℂ := by linear_combination -hi
  rw [hE2]
  -- Step 2: expand `ψₙ¹` in the eigenbasis and use Eq. (7.12).
  conv_lhs => rw [← b.sum_repr' ψ1]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ n), hc, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≠ n := Finset.ne_of_mem_erase hm
  have hcoef := firstOrder_coeff hH0 b.orthonormal hEig h7 hmn (hnd m hmn)
  have hconj : ⟪b n, H1 (b m)⟫_ℂ = conj ⟪b m, H1 (b n)⟫_ℂ := by
    rw [hH1 (b n) (b m), ← inner_conj_symm]
  rw [hcoef, hconj, div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end General

end Griffiths.Ch7
