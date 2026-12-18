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
  power-series ansatz (Eqs. 7.5–7.6) is substituted into `(H⁰+λH')ψ = Eψ` and
  the coefficients of like powers of `λ` are extracted (`order_by_order`),
  which gives Eqs. (7.7) and (7.8) and `H⁰ψₙ⁰ = Eₙ⁰ψₙ⁰`.
* **First order** (§7.1.2). Eq. (7.9), the first-order wavefunction equation
  (7.10), the coefficient formula (7.12) and the expansion (7.13) are proved in an
  abstract complex inner-product space with a Hermitian `H⁰`.
* **Example 7.1** (constant perturbation over the whole well, over half the well,
  and the exactness of first order for a constant perturbation, footnote 3) is
  proved for the infinite square well.
* **Second order** (§7.1.3). Eq. (7.14) (proved without any orthogonality
  hypothesis) and Eq. (7.15) are proved in a finite orthonormal eigenbasis.
* **Problems 7.1–7.7.** Proved: 7.1(a), 7.1(b) (with the support statement
  `problem71b_support`), 7.2(a) (first and second order), 7.3(a) (normalization,
  product eigenstates and the symmetric excited state), 7.3(b) (both expectation values),
  7.4(a) (roots of the characteristic polynomial), 7.5(b) (arithmetic only), 7.6(a),
  7.6(b) (completing the square and the shifted spectrum), 7.7(a) (`c₂, c₄, c₆` and the
  vanishing of odd `cₘ ≥ 3`). Statement only: 7.2(b), 7.4(b) (with the hypothesis
  `Eₐ⁰ < E_b⁰`), 7.4(c) (binomial series), 7.5(a). Numerical parts (7.7(b), 7.7(c)) are
  skipped (they ask for a computer).

Conventions: the perturbation is `H = H⁰ + λH'` with `λ` a formal parameter
(we set `λ = 1` in the statements). Energies are real. Inner products
`⟪f, g⟫_ℂ` are conjugate-linear in the first argument, as in Griffiths'
`⟨f|g⟩`. The infinite well is `[0, a]` with `ħ`, `m`, `a` positive where needed. Finite-dimensional sums (Eqs. 7.13, 7.15) are
stated for finite orthonormal eigenbases; the infinite-dimensional case is not formalised.

Modelling convention for the delta-function perturbation (Problems 7.1, 7.5 use
`H' = αδ(x − a/2)`). Matrix elements are taken by the sifting property of `δ`,
`⟨ψₘ|αδ(x−a/2)|ψₙ⟩ = α ψₘ(a/2) ψₙ(a/2)`, which is the definition `deltaME`. The
delta function itself is not modelled as a distribution.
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

/-- The perturbed eigenvalue equation `(H⁰ + λH')ψ = Eψ`, Griffiths Eq. (7.3). -/
def PertEigen (H0 H1 : H →ₗ[ℂ] H) (lam : ℂ) (ψ : H) (E : ℝ) : Prop :=
  pertHamiltonian H0 H1 lam ψ = (E : ℂ) • ψ

/-- Power-series expansion of the wavefunction, Griffiths Eq. (7.5):
`ψₙ = ψₙ⁰ + λψₙ¹ + λ²ψₙ² + ⋯`, truncated at second order. -/
def psiSeries (ψ0 ψ1 ψ2 : H) (lam : ℂ) : H :=
  ψ0 + lam • ψ1 + (lam ^ 2) • ψ2

/-- Griffiths Eq. (7.7), first-order order-by-order equation:
`H⁰ψₙ¹ + H'ψₙ⁰ = Eₙ⁰ψₙ¹ + Eₙ¹ψₙ⁰`. -/
def FirstOrderEq (H0 H1 : H →ₗ[ℂ] H) (ψ0 ψ1 : H) (E0 E1 : ℝ) : Prop :=
  H0 ψ1 + H1 ψ0 = (E0 : ℂ) • ψ1 + (E1 : ℂ) • ψ0

/-- Griffiths Eq. (7.8), second-order order-by-order equation:
`H⁰ψₙ² + H'ψₙ¹ = Eₙ⁰ψₙ² + Eₙ¹ψₙ¹ + Eₙ²ψₙ⁰`. -/
def SecondOrderEq (H0 H1 : H →ₗ[ℂ] H) (ψ0 ψ1 ψ2 : H) (E0 E1 E2 : ℝ) : Prop :=
  H0 ψ2 + H1 ψ1 = (E0 : ℂ) • ψ2 + (E1 : ℂ) • ψ1 + (E2 : ℂ) • ψ0

/-- Residual of Eq. (7.1) (order `λ⁰`). -/
def Res0 (H0 : H →ₗ[ℂ] H) (ψ0 : H) (E0 : ℝ) : H :=
  H0 ψ0 - (E0 : ℂ) • ψ0

/-- Residual of Eq. (7.7) (order `λ¹`). -/
def Res7 (H0 H1 : H →ₗ[ℂ] H) (ψ0 ψ1 : H) (E0 E1 : ℝ) : H :=
  H0 ψ1 + H1 ψ0 - ((E0 : ℂ) • ψ1 + (E1 : ℂ) • ψ0)

/-- Residual of Eq. (7.8) (order `λ²`). -/
def Res8 (H0 H1 : H →ₗ[ℂ] H) (ψ0 ψ1 ψ2 : H) (E0 E1 E2 : ℝ) : H :=
  H0 ψ2 + H1 ψ1 - ((E0 : ℂ) • ψ2 + (E1 : ℂ) • ψ1 + (E2 : ℂ) • ψ0)

/-- Residual of order `λ³`. -/
def Res3 (H1 : H →ₗ[ℂ] H) (ψ1 ψ2 : H) (E1 E2 : ℝ) : H :=
  H1 ψ2 - ((E1 : ℂ) • ψ2 + (E2 : ℂ) • ψ1)

/-- Residual of order `λ⁴`. -/
def Res4 (ψ2 : H) (E2 : ℝ) : H :=
  -((E2 : ℂ) • ψ2)

/-- Substituting the truncated series (7.5)–(7.6) into `(H⁰+λH')ψ = Eψ` gives a
polynomial in `λ` whose coefficients are the residuals of Eqs. (7.1), (7.7), (7.8)
and the two higher orders. This is the algebra behind "collecting like powers of
`λ`" in the text. -/
theorem series_residual (H0 H1 : H →ₗ[ℂ] H) (ψ0 ψ1 ψ2 : H) (E0 E1 E2 : ℝ) (lam : ℂ) :
    pertHamiltonian H0 H1 lam (psiSeries ψ0 ψ1 ψ2 lam)
        - ((E0 : ℂ) + lam * E1 + lam ^ 2 * E2) • psiSeries ψ0 ψ1 ψ2 lam
      = Res0 H0 ψ0 E0 + lam • Res7 H0 H1 ψ0 ψ1 E0 E1
        + lam ^ 2 • Res8 H0 H1 ψ0 ψ1 ψ2 E0 E1 E2
        + lam ^ 3 • Res3 H1 ψ1 ψ2 E1 E2 + lam ^ 4 • Res4 ψ2 E2 := by
  unfold pertHamiltonian psiSeries Res0 Res7 Res8 Res3 Res4
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  module

/-- Griffiths Eqs. (7.1), (7.7), (7.8) (order-by-order equations). If the truncated
series (7.5)–(7.6) solves the perturbed eigenvalue equation (7.3) for every value of
`λ`, then the coefficients of like powers of `λ` vanish: `H⁰ψₙ⁰ = Eₙ⁰ψₙ⁰`, Eq. (7.7)
and Eq. (7.8). The proof extracts the five coefficients from the values at
`λ = 0,1,2,3,4` by inverting the Vandermonde matrix (footnote 1 of the text: the
coefficients of like powers are equal). -/
theorem order_by_order {H0 H1 : H →ₗ[ℂ] H} {ψ0 ψ1 ψ2 : H} {E0 E1 E2 : ℝ}
    (h : ∀ lam : ℂ, pertHamiltonian H0 H1 lam (psiSeries ψ0 ψ1 ψ2 lam)
        = ((E0 : ℂ) + lam * E1 + lam ^ 2 * E2) • psiSeries ψ0 ψ1 ψ2 lam) :
    UnpertEigen H0 ψ0 E0 ∧ FirstOrderEq H0 H1 ψ0 ψ1 E0 E1
      ∧ SecondOrderEq H0 H1 ψ0 ψ1 ψ2 E0 E1 E2 := by
  have e : ∀ lam : ℂ, Res0 H0 ψ0 E0 + lam • Res7 H0 H1 ψ0 ψ1 E0 E1
      + lam ^ 2 • Res8 H0 H1 ψ0 ψ1 ψ2 E0 E1 E2 + lam ^ 3 • Res3 H1 ψ1 ψ2 E1 E2
      + lam ^ 4 • Res4 ψ2 E2 = 0 := by
    intro lam
    rw [← series_residual, h lam, sub_self]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  have r0 : Res0 H0 ψ0 E0 = 0 := by
    linear_combination (norm := module) e0
  have r7 : Res7 H0 H1 ψ0 ψ1 E0 E1 = 0 := by
    linear_combination (norm := module) (-25 / 12 : ℂ) • e0 + (4 : ℂ) • e1
      + (-3 : ℂ) • e2 + (4 / 3 : ℂ) • e3 + (-1 / 4 : ℂ) • e4
  have r8 : Res8 H0 H1 ψ0 ψ1 ψ2 E0 E1 E2 = 0 := by
    linear_combination (norm := module) (35 / 24 : ℂ) • e0 + (-13 / 3 : ℂ) • e1
      + (19 / 4 : ℂ) • e2 + (-7 / 3 : ℂ) • e3 + (11 / 24 : ℂ) • e4
  refine ⟨sub_eq_zero.mp r0, sub_eq_zero.mp r7, sub_eq_zero.mp r8⟩

/-- Griffiths Eq. (7.9), the first-order energy: `E¹ₙ = ⟨ψₙ⁰|H'|ψₙ⁰⟩`.
Hypotheses: `H⁰` is Hermitian, `ψₙ⁰` is a normalized eigenvector of `H⁰` with
eigenvalue `Eₙ⁰`, and Eq. (7.7) holds. -/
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

/-- Griffiths Eq. (7.14), second-order energy in the form before any expansion of
`ψₙ¹`: `Eₙ² = ⟨ψₙ⁰|H'|ψₙ¹⟩ − Eₙ¹⟨ψₙ⁰|ψₙ¹⟩`. Only the normalization and eigen-equation
of `ψₙ⁰` and Eq. (7.8) are used. -/
theorem secondOrder_E2_eq714 {H0 H1 : H →ₗ[ℂ] H} (hH0 : IsHermitian H0) {ψ0 ψ1 ψ2 : H}
    {E0 E1 E2 : ℝ} (hnorm : ‖ψ0‖ = 1) (hψ0 : UnpertEigen H0 ψ0 E0)
    (h8 : SecondOrderEq H0 H1 ψ0 ψ1 ψ2 E0 E1 E2) :
    (E2 : ℂ) = ⟪ψ0, H1 ψ1⟫_ℂ - (E1 : ℂ) * ⟪ψ0, ψ1⟫_ℂ := by
  unfold UnpertEigen at hψ0
  unfold SecondOrderEq at h8
  have h1 : ⟪ψ0, H0 ψ2⟫_ℂ = (E0 : ℂ) * ⟪ψ0, ψ2⟫_ℂ := by
    rw [hH0 ψ0 ψ2, hψ0, inner_smul_left, Complex.conj_ofReal]
  have hi : ⟪ψ0, H0 ψ2 + H1 ψ1⟫_ℂ = ⟪ψ0, (E0 : ℂ) • ψ2 + (E1 : ℂ) • ψ1 + (E2 : ℂ) • ψ0⟫_ℂ := by
    rw [h8]
  have hn : ⟪ψ0, ψ0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
  simp only [inner_add_right, inner_smul_right, h1, hn, mul_one] at hi
  linear_combination -hi

/-- Griffiths Eq. (7.10)–(7.11): the first-order wavefunction equation
`(H⁰ − Eₙ⁰)ψₙ¹ = −(H' − Eₙ¹)ψₙ⁰`, obtained from Eq. (7.7). -/
theorem firstOrder_wavefunction_eq {H0 H1 : H →ₗ[ℂ] H} {ψ0 ψ1 : H} {E0 E1 : ℝ}
    (h7 : FirstOrderEq H0 H1 ψ0 ψ1 E0 E1) :
    H0 ψ1 - (E0 : ℂ) • ψ1 = -(H1 ψ0 - (E1 : ℂ) • ψ0) := by
  unfold FirstOrderEq at h7
  linear_combination (norm := module) h7

/-- Griffiths Eq. (7.12) (first-order coefficients). Let `{bₘ}` be an orthonormal
family of eigenvectors of the Hermitian operator `H⁰`, `H⁰bₘ = Eₘ⁰ bₘ`, with
`Eₘ⁰ ≠ Eₙ⁰` for `m ≠ n` (nondegenerate spectrum). If `ψₙ¹` satisfies Eq. (7.7) with
`ψₙ⁰ = bₙ`, then for `m ≠ n` its component along `bₘ` is
`⟨bₘ|ψₙ¹⟩ = ⟨bₘ|H'|bₙ⟩ / (Eₙ⁰ − Eₘ⁰)`. -/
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

/-- Griffiths Eq. (7.13): the first-order wavefunction in an orthonormal eigenbasis,
`ψₙ¹ = Σ_{m≠n} [⟨bₘ|H'|bₙ⟩/(Eₙ⁰ − Eₘ⁰)] bₘ`, under the convention of Eq. (7.11)
that `ψₙ¹` has no `ψₙ⁰` component (`⟨bₙ|ψₙ¹⟩ = 0`). The basis is complete, so `ψₙ¹` is
recovered from its components. The sum is finite here because `H` is finite
dimensional (the infinite-dimensional case is not formalised). -/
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

/-- Griffiths Eq. (7.15): second-order energy. In a complete orthonormal eigenbasis
`{bₘ}` of the Hermitian `H⁰` with nondegenerate spectrum, if `ψₙ¹` and `ψₙ²` satisfy
Eqs. (7.7) and (7.8) with `ψₙ⁰ = bₙ` and the convention `⟨bₙ|ψₙ¹⟩ = 0`, and `H'` is
Hermitian, then `Eₙ² = Σ_{m≠n} |⟨bₘ|H'|bₙ⟩|² / (Eₙ⁰ − Eₘ⁰)`. -/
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

/-- Griffiths Example 7.1 (footnote 3): for a constant perturbation `H' = V₀` and an
unperturbed eigenvector `H⁰ψ = Eψ`, the perturbed equation is solved exactly with
energy `E + V₀` (all higher corrections vanish). Here `λ = 1`. -/
theorem example71_exact (H0 : H →ₗ[ℂ] H) (V0 : ℝ) {ψ : H} {E : ℝ}
    (h : UnpertEigen H0 ψ E) :
    PertEigen H0 ((V0 : ℂ) • LinearMap.id) 1 ψ (E + V0) := by
  unfold PertEigen pertHamiltonian
  unfold UnpertEigen at h
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, one_smul, h]
  rw [Complex.ofReal_add, add_smul]

end General

/-! ## 2. The infinite square well (Example 7.1, Problems 7.1–7.7) -/

section Well

/-- Unperturbed infinite-well eigenfunction `ψₙ⁰(x) = √(2/a) sin(nπx/a)` on `[0,a]`,
Griffiths Eq. (2.31). -/
def wellPsi (a : ℝ) (n : ℕ) (x : ℝ) : ℝ := Real.sqrt (2 / a) * Real.sin (n * π * x / a)

/-- Unperturbed energies `Eₙ⁰ = n²π²ħ²/(2ma²)`, Griffiths Eq. (2.30). -/
def wellE (ħ mass a : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ 2 * π ^ 2 * ħ ^ 2 / (2 * mass * a ^ 2)

/-- The energy scale `K = π²ħ²/(2ma²)`, so that `Eₙ⁰ = n² K`. -/
def wellK (ħ mass a : ℝ) : ℝ := π ^ 2 * ħ ^ 2 / (2 * mass * a ^ 2)

theorem wellE_eq (ħ mass a : ℝ) (n : ℕ) :
    wellE ħ mass a n = (n : ℝ) ^ 2 * wellK ħ mass a := by
  unfold wellE wellK; ring

theorem wellE_sub (ħ mass a : ℝ) (m : ℕ) :
    wellE ħ mass a 1 - wellE ħ mass a m = (1 - (m : ℝ) ^ 2) * wellK ħ mass a := by
  rw [wellE_eq, wellE_eq]; push_cast; ring

/-- `∫₀^a sin²(nπx/a) dx = a/2` for `n ≥ 1` (used for the normalization in Eq. 2.30). -/
theorem integral_sin_sq_full_well (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (0:ℝ)..a, Real.sin (n * π * x / a) ^ 2 = a / 2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : (n:ℝ) * π / a ≠ 0 :=
    div_ne_zero (mul_ne_zero hn'.ne' Real.pi_pos.ne') ha.ne'
  have hfun : (fun x : ℝ => Real.sin (n * π * x / a) ^ 2)
      = fun x => Real.sin ((n:ℝ) * π / a * x) ^ 2 := by
    funext x; congr 2; ring
  have hca : (n:ℝ) * π / a * a = n * π := by field_simp
  rw [hfun, intervalIntegral.integral_comp_mul_left (fun u : ℝ => Real.sin u ^ 2) hc,
    integral_sin_sq, mul_zero, Real.sin_zero, Real.cos_zero, hca, Real.sin_nat_mul_pi]
  have hc' : (n:ℝ) * π / a ≠ 0 := hc
  rw [smul_eq_mul]
  field_simp
  ring

/-- `∫₀^{a/2} sin²(nπx/a) dx = a/4` for `n ≥ 1` (half the well). -/
theorem integral_sin_sq_half_well (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (0:ℝ)..(a / 2), Real.sin (n * π * x / a) ^ 2 = a / 4 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : (n:ℝ) * π / a ≠ 0 :=
    div_ne_zero (mul_ne_zero hn'.ne' Real.pi_pos.ne') ha.ne'
  have hfun : (fun x : ℝ => Real.sin (n * π * x / a) ^ 2)
      = fun x => Real.sin ((n:ℝ) * π / a * x) ^ 2 := by
    funext x; congr 2; ring
  have hca : (n:ℝ) * π / a * (a / 2) = n * π / 2 := by field_simp
  have hsc : Real.sin (n * π / 2) * Real.cos (n * π / 2) = 0 := by
    have h2 := Real.sin_two_mul (n * π / 2)
    rw [show 2 * ((n:ℝ) * π / 2) = (n:ℝ) * π by ring, Real.sin_nat_mul_pi] at h2
    linarith
  rw [hfun, intervalIntegral.integral_comp_mul_left (fun u : ℝ => Real.sin u ^ 2) hc,
    integral_sin_sq, mul_zero, Real.sin_zero, Real.cos_zero, hca, hsc, smul_eq_mul]
  field_simp
  ring

/-- For the well eigenfunction, `ψₙ⁰(x)·V₀·ψₙ⁰(x) = V₀ (2/a) sin²(nπx/a)`. -/
theorem wellPsi_V_wellPsi (a V0 : ℝ) (ha : 0 < a) (n : ℕ) (x : ℝ) :
    wellPsi a n x * (V0 * wellPsi a n x) = V0 * (2 / a) * Real.sin (n * π * x / a) ^ 2 := by
  have h2 : Real.sqrt (2 / a) * Real.sqrt (2 / a) = 2 / a :=
    Real.mul_self_sqrt (by positivity)
  unfold wellPsi
  linear_combination (V0 * Real.sin (n * π * x / a) ^ 2) * h2

/-- Griffiths Example 7.1 (constant perturbation over the whole well, `H' = V₀`):
the first-order energy correction is `E¹ₙ = ∫₀ᵃ ψₙ⁰ V₀ ψₙ⁰ dx = V₀` for every `n ≥ 1`. -/
theorem example71_full_well (a V0 : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (0:ℝ)..a, wellPsi a n x * (V0 * wellPsi a n x) = V0 := by
  simp only [wellPsi_V_wellPsi a V0 ha n]
  rw [intervalIntegral.integral_const_mul, integral_sin_sq_full_well a ha n hn]
  field_simp

/-- Griffiths Example 7.1 (constant perturbation over half the well, `H' = V₀` on
`[0,a/2]`): `E¹ₙ = (2V₀/a) ∫₀^{a/2} sin²(nπx/a) dx = V₀/2` for every `n ≥ 1`. -/
theorem example71_half_well (a V0 : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (0:ℝ)..(a / 2), wellPsi a n x * (V0 * wellPsi a n x) = V0 / 2 := by
  simp only [wellPsi_V_wellPsi a V0 ha n]
  rw [intervalIntegral.integral_const_mul, integral_sin_sq_half_well a ha n hn]
  field_simp
  ring

/-- Value of `ψₙ⁰(a/2)`: `ψₙ⁰(a/2) = √(2/a) sin(nπ/2)`. -/
theorem wellPsi_half (a : ℝ) (ha : 0 < a) (n : ℕ) :
    wellPsi a n (a / 2) = Real.sqrt (2 / a) * Real.sin (n * π / 2) := by
  unfold wellPsi
  congr 2
  field_simp

/-- `sin²(nπ/2)` is `1` for odd `n` and `0` for even `n`. -/
theorem sin_sq_nat_half (n : ℕ) :
    Real.sin (n * π / 2) ^ 2 = if Odd n then 1 else 0 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : ((k + k : ℕ) : ℝ) * π / 2 = (k:ℝ) * π := by push_cast; ring
    have hn : ¬ Odd (k + k) := Nat.not_odd_iff_even.mpr ⟨k, rfl⟩
    rw [h, Real.sin_nat_mul_pi]
    simp [hn]
  · have h : ((2 * k + 1 : ℕ) : ℝ) * π / 2 = (k:ℝ) * π + π / 2 := by push_cast; ring
    have hodd : Odd (2 * k + 1) := odd_two_mul_add_one k
    rw [h, Real.sin_add_pi_div_two]
    simp only [hodd, if_true]
    have h1 := Real.sin_sq_add_cos_sq ((k:ℝ) * π)
    rw [Real.sin_nat_mul_pi] at h1
    linear_combination h1

/-- `ψₙ⁰(a/2)` as an explicit product: `ψₙ⁰(a/2)` squared is `(2/a) sin²(nπ/2)`. -/
theorem wellPsi_half_sq (a : ℝ) (ha : 0 < a) (n : ℕ) :
    wellPsi a n (a / 2) ^ 2 = 2 / a * Real.sin (n * π / 2) ^ 2 := by
  rw [wellPsi_half a ha, mul_pow, Real.sq_sqrt (by positivity)]

/-- Sifting value of the delta-bump perturbation `H' = α δ(x − a/2)` in the state
`ψₙ⁰`: `⟨ψₙ⁰|H'|ψₙ⁰⟩ = α|ψₙ⁰(a/2)|²` (Griffiths Eq. 7.9 with the sifting property
of δ; see the modelling convention in the module docstring). -/
def deltaBumpE1 (α a : ℝ) (n : ℕ) : ℝ := α * wellPsi a n (a / 2) ^ 2

/-- Griffiths Problem 7.1(a): the first-order energy correction for the delta bump
is `2α/a` for odd `n` and `0` for even `n` (so even levels are not perturbed, since
their wavefunctions vanish at the centre of the well). -/
theorem problem71a (α a : ℝ) (ha : 0 < a) (n : ℕ) :
    deltaBumpE1 α a n = if Odd n then 2 * α / a else 0 := by
  unfold deltaBumpE1
  rw [wellPsi_half_sq a ha, sin_sq_nat_half]
  split_ifs <;> ring

/-- Matrix element `⟨ψₘ⁰|H'|ψₙ⁰⟩ = α ψₘ⁰(a/2) ψₙ⁰(a/2)` for the delta bump (sifting
property). -/
def deltaME (α a : ℝ) (m n : ℕ) : ℝ := α * wellPsi a m (a / 2) * wellPsi a n (a / 2)

/-- The first-order coefficient `cₘ = ⟨ψₘ⁰|H'|ψ₁⁰⟩/(E₁⁰ − Eₘ⁰)` of Griffiths Eq. (7.12)
for the ground state `n = 1` and the delta bump. -/
def deltaCoeff (ħ mass α a : ℝ) (m : ℕ) : ℝ :=
  deltaME α a m 1 / (wellE ħ mass a 1 - wellE ħ mass a m)

/-- `⟨ψₘ⁰|αδ(x−a/2)|ψ₁⁰⟩ = (2α/a) sin(mπ/2)`. -/
theorem deltaME_one (α a : ℝ) (ha : 0 < a) (m : ℕ) :
    deltaME α a m 1 = 2 * α / a * Real.sin (m * π / 2) := by
  unfold deltaME
  rw [wellPsi_half a ha, wellPsi_half a ha, Nat.cast_one, one_mul, Real.sin_pi_div_two]
  have h2 : Real.sqrt (2 / a) * Real.sqrt (2 / a) = 2 / a :=
    Real.mul_self_sqrt (by positivity)
  linear_combination (α * Real.sin (m * π / 2)) * h2

/-- Griffiths Problem 7.1(b): the first three nonzero terms of the first-order
correction to the ground state, `ψ₁¹ = Σ_m cₘ ψₘ⁰`, are `m = 3, 5, 7` with
`c₃ = α/(4aK)`, `c₅ = −α/(12aK)`, `c₇ = α/(24aK)`, where `K = π²ħ²/(2ma²)` (so
`E₁⁰ = K`). All even-`m` coefficients vanish. -/
theorem problem71b (ħ mass α a : ℝ) (ha : 0 < a) (hK : wellK ħ mass a ≠ 0) :
    deltaCoeff ħ mass α a 3 = α / (4 * a * wellK ħ mass a) ∧
    deltaCoeff ħ mass α a 5 = -α / (12 * a * wellK ħ mass a) ∧
    deltaCoeff ħ mass α a 7 = α / (24 * a * wellK ħ mass a) ∧
    ∀ j : ℕ, deltaCoeff ħ mass α a (2 * j) = 0 := by
  have s3 : Real.sin (((3:ℕ):ℝ) * π / 2) = -1 := by
    rw [show ((3:ℕ):ℝ) * π / 2 = π / 2 + π by push_cast; ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have s5 : Real.sin (((5:ℕ):ℝ) * π / 2) = 1 := by
    rw [show ((5:ℕ):ℝ) * π / 2 = π / 2 + 2 * π by push_cast; ring, Real.sin_add_two_pi,
      Real.sin_pi_div_two]
  have s7 : Real.sin (((7:ℕ):ℝ) * π / 2) = -1 := by
    rw [show ((7:ℕ):ℝ) * π / 2 = (π / 2 + π) + 2 * π by push_cast; ring,
      Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold deltaCoeff
    rw [deltaME_one _ _ ha, wellE_sub, s3]
    have : (1 - ((3:ℕ):ℝ) ^ 2) = -8 := by norm_num
    rw [this]
    field_simp
    ring
  · unfold deltaCoeff
    rw [deltaME_one _ _ ha, wellE_sub, s5]
    have : (1 - ((5:ℕ):ℝ) ^ 2) = -24 := by norm_num
    rw [this]
    field_simp
    ring
  · unfold deltaCoeff
    rw [deltaME_one _ _ ha, wellE_sub, s7]
    have : (1 - ((7:ℕ):ℝ) ^ 2) = -48 := by norm_num
    rw [this]
    field_simp
    ring
  · intro j
    unfold deltaCoeff
    rw [deltaME_one _ _ ha, show ((2 * j : ℕ) : ℝ) * π / 2 = (j:ℝ) * π by push_cast; ring,
      Real.sin_nat_mul_pi, mul_zero, zero_div]

/-- Problem 7.1(b), support: among `2 ≤ m ≤ 7` the first-order coefficients of the
ground state are nonzero exactly for `m = 3, 5, 7` (for `α ≠ 0`). This is the
precise content of "the first three nonzero terms are m = 3, 5, 7". -/
theorem problem71b_support (ħ mass α a : ℝ) (ha : 0 < a) (hα : α ≠ 0)
    (hK : wellK ħ mass a ≠ 0) (m : ℕ) (h2 : 2 ≤ m) (h7 : m ≤ 7) :
    deltaCoeff ħ mass α a m ≠ 0 ↔ (m = 3 ∨ m = 5 ∨ m = 7) := by
  obtain ⟨c3, c5, c7, ceven⟩ := problem71b ħ mass α a ha hK
  interval_cases m
  · have h := ceven 1
    norm_num at h
    simp [h]
  · rw [c3]; simp [hα, ha.ne', hK]
  · have h := ceven 2
    norm_num at h
    simp [h]
  · rw [c5]; simp [hα, ha.ne', hK]
  · have h := ceven 3
    norm_num at h
    simp [h]
  · rw [c7]; simp [hα, ha.ne', hK]

/-! ### Orthonormality and overlap integrals of the well eigenfunctions -/

/-- The well eigenfunctions are continuous (used for integrability). -/
theorem wellPsi_continuous (a : ℝ) (n : ℕ) : Continuous (wellPsi a n) := by
  unfold wellPsi; fun_prop

/-- `∫₀^a cos(kπx/a) dx = 0` for a nonzero integer `k`. -/
theorem integral_cos_well (a : ℝ) (ha : 0 < a) (k : ℤ) (hk : k ≠ 0) :
    ∫ x in (0:ℝ)..a, Real.cos (k * π * x / a) = 0 := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hc : (k:ℝ) * π / a ≠ 0 :=
    div_ne_zero (mul_ne_zero hk' Real.pi_pos.ne') ha.ne'
  have hfun : (fun x : ℝ => Real.cos (k * π * x / a))
      = fun x => Real.cos ((k:ℝ) * π / a * x) := by
    funext x; congr 1; ring
  have h1 : (k:ℝ) * π / a * a = (k:ℝ) * π := by field_simp
  rw [hfun, intervalIntegral.integral_comp_mul_left (fun u : ℝ => Real.cos u) hc, integral_cos]
  simp [h1, Real.sin_int_mul_pi]

/-- `∫₀^{a/2} cos(kπx/a) dx = (a/(kπ)) sin(kπ/2)` for a real `k ≠ 0`. -/
theorem integral_cos_half_well (a : ℝ) (ha : 0 < a) (k : ℝ) (hk : k ≠ 0) :
    ∫ x in (0:ℝ)..(a / 2), Real.cos (k * π * x / a) = a / (k * π) * Real.sin (k * π / 2) := by
  have hc : k * π / a ≠ 0 := div_ne_zero (mul_ne_zero hk Real.pi_pos.ne') ha.ne'
  have hfun : (fun x : ℝ => Real.cos (k * π * x / a))
      = fun x => Real.cos ((k * π / a) * x) := by
    funext x; congr 1; ring
  have h1 : k * π / a * (a / 2) = k * π / 2 := by field_simp
  rw [hfun, intervalIntegral.integral_comp_mul_left (fun u : ℝ => Real.cos u) hc, integral_cos]
  rw [h1]
  simp only [mul_zero, Real.sin_zero, sub_zero, smul_eq_mul, inv_div]

/-- Product of two well eigenfunctions as a sum of cosines:
`ψₘ⁰ψₙ⁰ = (1/a)[cos((m−n)πx/a) − cos((m+n)πx/a)]`. -/
theorem wellPsi_mul_wellPsi (a : ℝ) (ha : 0 < a) (m n : ℕ) (x : ℝ) :
    wellPsi a m x * wellPsi a n x
      = 1 / a * (Real.cos (((m:ℝ) - n) * π * x / a) - Real.cos (((m:ℝ) + n) * π * x / a)) := by
  unfold wellPsi
  have h2 : Real.sqrt (2 / a) * Real.sqrt (2 / a) = 2 / a :=
    Real.mul_self_sqrt (by positivity)
  have hA : ((m:ℝ) - n) * π * x / a = (m * π * x / a) - (n * π * x / a) := by ring
  have hB : ((m:ℝ) + n) * π * x / a = (m * π * x / a) + (n * π * x / a) := by ring
  rw [hA, hB, Real.cos_sub, Real.cos_add]
  linear_combination (Real.sin (m * π * x / a) * Real.sin (n * π * x / a)) * h2

/-- Griffiths Eq. (2.33) (orthonormality of the infinite-well eigenfunctions):
`∫₀ᵃ ψₘ⁰ψₙ⁰ dx = δₘₙ` for `m, n ≥ 1`. -/
theorem wellPsi_integral_mul (a : ℝ) (ha : 0 < a) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ x in (0:ℝ)..a, wellPsi a m x * wellPsi a n x = if m = n then 1 else 0 := by
  have hint : ∫ x in (0:ℝ)..a, wellPsi a m x * wellPsi a n x
      = 1 / a * (∫ x in (0:ℝ)..a, Real.cos (((m:ℝ) - n) * π * x / a))
        - 1 / a * (∫ x in (0:ℝ)..a, Real.cos (((m:ℝ) + n) * π * x / a)) := by
    have c1 : Continuous fun x : ℝ => Real.cos (((m:ℝ) - n) * π * x / a) := by fun_prop
    have c2 : Continuous fun x : ℝ => Real.cos (((m:ℝ) + n) * π * x / a) := by fun_prop
    simp only [wellPsi_mul_wellPsi a ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), mul_sub]
  rw [hint]
  by_cases hmn : m = n
  · subst hmn
    have h0 : ∫ x in (0:ℝ)..a, Real.cos (((m:ℝ) - m) * π * x / a) = a := by
      simp
    have h2 := integral_cos_well a ha ((m:ℤ) + m) (by omega)
    push_cast at h2
    rw [h0, h2, if_pos rfl, mul_zero, sub_zero]
    field_simp
  · rw [if_neg hmn]
    have h1 := integral_cos_well a ha ((m:ℤ) - n) (by omega)
    push_cast at h1
    have h2 := integral_cos_well a ha ((m:ℤ) + n) (by omega)
    push_cast at h2
    rw [h1, h2]
    ring

/-- `∫₀ᵃ (ψₙ⁰)² dx = 1` (normalization, Eq. 2.33 with m = n). -/
theorem wellPsi_sq_integral (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (0:ℝ)..a, wellPsi a n x ^ 2 = 1 := by
  simp only [sq]
  rw [wellPsi_integral_mul a ha n n hn hn, if_pos rfl]

/-- Griffiths Eq. (2.33) in the form used for Problem 7.2-type overlaps: the
orthonormality relation for `m, n ≥ 1` (formerly a statement-only placeholder). -/
theorem wellPsi_orthonormal (a : ℝ) (ha : 0 < a) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      ∫ x in (0:ℝ)..a, wellPsi a m x * wellPsi a n x = if m = n then 1 else 0 :=
  fun m n hm hn => wellPsi_integral_mul a ha m n hm hn

/-- Overlap of two well eigenfunctions over the left half of the well:
`∫₀^{a/2} ψₘ⁰ψₙ⁰ dx = (1/a)[ (a/((m−n)π)) sin((m−n)π/2) − (a/((m+n)π)) sin((m+n)π/2) ]`
for `m ≠ ±n`. -/
theorem integral_wellPsi_mul_half (a : ℝ) (ha : 0 < a) (m n : ℕ)
    (hk1 : (m:ℝ) - n ≠ 0) (hk2 : (m:ℝ) + n ≠ 0) :
    ∫ x in (0:ℝ)..(a / 2), wellPsi a m x * wellPsi a n x
      = 1 / a * (a / (((m:ℝ) - n) * π) * Real.sin (((m:ℝ) - n) * π / 2)
          - a / (((m:ℝ) + n) * π) * Real.sin (((m:ℝ) + n) * π / 2)) := by
  have c1 : Continuous fun x : ℝ => Real.cos (((m:ℝ) - n) * π * x / a) := by fun_prop
  have c2 : Continuous fun x : ℝ => Real.cos (((m:ℝ) + n) * π * x / a) := by fun_prop
  simp only [wellPsi_mul_wellPsi a ha]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    integral_cos_half_well a ha _ hk1, integral_cos_half_well a ha _ hk2]

/-- Griffiths Problem 7.7(a): the first-order coefficients for the half-well
perturbation `H' = V₀` on `[0,a/2]`. For `m ≥ 2`,
`∫₀^{a/2} ψₘ⁰ψ₁⁰ dx = (1/π)[sin((m−1)π/2)/(m−1) − sin((m+1)π/2)/(m+1)]`, so
`cₘ = V₀ ∫₀^{a/2} ψₘ⁰ψ₁⁰ dx /(E₁⁰−Eₘ⁰)`. -/
theorem problem77a_coeff (a : ℝ) (ha : 0 < a) (m : ℕ) (hm : 2 ≤ m) :
    ∫ x in (0:ℝ)..(a / 2), wellPsi a m x * wellPsi a 1 x
      = (1 / π) * (Real.sin ((m - 1 : ℝ) * π / 2) / ((m : ℝ) - 1)
            - Real.sin ((m + 1 : ℝ) * π / 2) / ((m : ℝ) + 1)) := by
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hk1 : (m:ℝ) - ((1:ℕ):ℝ) ≠ 0 := by
    rw [Nat.cast_one]; intro h; linarith
  have hk2 : (m:ℝ) + ((1:ℕ):ℝ) ≠ 0 := by
    rw [Nat.cast_one]; intro h; linarith
  rw [integral_wellPsi_mul_half a ha m 1 hk1 hk2, Nat.cast_one]
  have e1 : ((m:ℝ) - 1) ≠ 0 := by intro h; linarith
  have e2 : ((m:ℝ) + 1) ≠ 0 := by intro h; linarith
  field_simp

/-- Problem 7.7(a), the three values needed: `c₂`, `c₄`, `c₆` (the first three
nonzero terms). With `K = π²ħ²/(2ma²)` and `E₁⁰ − Eₘ⁰ = (1 − m²)K`:
`c₂ = −4V₀/(9πK)`, `c₄ = 8V₀/(225πK)`, `c₆ = −12V₀/(1225πK)`. -/
theorem problem77a_c2 (ħ mass V0 a : ℝ) (ha : 0 < a) (hK : wellK ħ mass a ≠ 0) :
    V0 * (∫ x in (0:ℝ)..(a / 2), wellPsi a 2 x * wellPsi a 1 x)
        / (wellE ħ mass a 1 - wellE ħ mass a 2)
      = -(4 * V0) / (9 * π * wellK ħ mass a) := by
  rw [problem77a_coeff a ha 2 le_rfl, wellE_sub]
  have s1 : Real.sin ((((2:ℕ):ℝ) - 1) * π / 2) = 1 := by
    rw [show (((2:ℕ):ℝ) - 1) * π / 2 = π / 2 by push_cast; ring, Real.sin_pi_div_two]
  have s2 : Real.sin ((((2:ℕ):ℝ) + 1) * π / 2) = -1 := by
    rw [show (((2:ℕ):ℝ) + 1) * π / 2 = π / 2 + π by push_cast; ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  rw [s1, s2]
  have hp : π ≠ 0 := Real.pi_ne_zero
  norm_num
  field_simp
  ring

theorem problem77a_c4 (ħ mass V0 a : ℝ) (ha : 0 < a) (hK : wellK ħ mass a ≠ 0) :
    V0 * (∫ x in (0:ℝ)..(a / 2), wellPsi a 4 x * wellPsi a 1 x)
        / (wellE ħ mass a 1 - wellE ħ mass a 4)
      = 8 * V0 / (225 * π * wellK ħ mass a) := by
  rw [problem77a_coeff a ha 4 (by norm_num), wellE_sub]
  have s1 : Real.sin ((((4:ℕ):ℝ) - 1) * π / 2) = -1 := by
    rw [show (((4:ℕ):ℝ) - 1) * π / 2 = π / 2 + π by push_cast; ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have s2 : Real.sin ((((4:ℕ):ℝ) + 1) * π / 2) = 1 := by
    rw [show (((4:ℕ):ℝ) + 1) * π / 2 = π / 2 + 2 * π by push_cast; ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two]
  rw [s1, s2]
  have hp : π ≠ 0 := Real.pi_ne_zero
  norm_num
  field_simp
  ring

theorem problem77a_c6 (ħ mass V0 a : ℝ) (ha : 0 < a) (hK : wellK ħ mass a ≠ 0) :
    V0 * (∫ x in (0:ℝ)..(a / 2), wellPsi a 6 x * wellPsi a 1 x)
        / (wellE ħ mass a 1 - wellE ħ mass a 6)
      = -(12 * V0) / (1225 * π * wellK ħ mass a) := by
  rw [problem77a_coeff a ha 6 (by norm_num), wellE_sub]
  have s1 : Real.sin ((((6:ℕ):ℝ) - 1) * π / 2) = 1 := by
    rw [show (((6:ℕ):ℝ) - 1) * π / 2 = π / 2 + 2 * π by push_cast; ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two]
  have s2 : Real.sin ((((6:ℕ):ℝ) + 1) * π / 2) = -1 := by
    rw [show (((6:ℕ):ℝ) + 1) * π / 2 = (π / 2 + π) + 2 * π by push_cast; ring,
      Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [s1, s2]
  have hp : π ≠ 0 := Real.pi_ne_zero
  norm_num
  field_simp
  ring

/-- Problem 7.7(a), vanishing of the odd coefficients: `∫₀^{a/2} ψ_{2j+1}⁰ψ₁⁰ dx = 0`
for `j ≥ 1`, so `c_m = 0` for all odd `m ≥ 3`. -/
theorem problem77a_odd (a : ℝ) (ha : 0 < a) (j : ℕ) (hj : 1 ≤ j) :
    ∫ x in (0:ℝ)..(a / 2), wellPsi a (2 * j + 1) x * wellPsi a 1 x = 0 := by
  have hm : 2 ≤ 2 * j + 1 := by omega
  rw [problem77a_coeff a ha (2 * j + 1) hm]
  have e1 : (((2 * j + 1 : ℕ) : ℝ) - 1) * π / 2 = (j : ℝ) * π := by push_cast; ring
  have e2 : (((2 * j + 1 : ℕ) : ℝ) + 1) * π / 2 = ((j + 1 : ℕ) : ℝ) * π := by push_cast; ring
  rw [e1, e2, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
  simp

/-- Griffiths Problem 7.3(a) (normalization of the ground state of two bosons):
`∫∫ [ψ₁⁰(x)ψ₁⁰(y)]² dx dy = 1`. -/
theorem problem73a_norm_ground (a : ℝ) (ha : 0 < a) :
    ∫ x in (0:ℝ)..a, ∫ y in (0:ℝ)..a, (wellPsi a 1 x * wellPsi a 1 y) ^ 2 = 1 := by
  have h : ∀ x y : ℝ, (wellPsi a 1 x * wellPsi a 1 y) ^ 2
      = wellPsi a 1 x ^ 2 * wellPsi a 1 y ^ 2 := fun x y => by ring
  simp only [h, intervalIntegral.integral_const_mul, wellPsi_sq_integral a ha 1 le_rfl, mul_one]

/-- Linear combination of three functions inside an interval integral. -/
theorem integral_comb3 (f g h : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (c1 c2 c3 a : ℝ) :
    ∫ y in (0:ℝ)..a, (c1 * f y + c2 * g y + c3 * h y)
      = c1 * (∫ y in (0:ℝ)..a, f y) + c2 * (∫ y in (0:ℝ)..a, g y)
        + c3 * (∫ y in (0:ℝ)..a, h y) := by
  have i1 : IntervalIntegrable (fun y => c1 * f y) MeasureTheory.volume 0 a :=
    (hf.const_mul c1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun y => c2 * g y) MeasureTheory.volume 0 a :=
    (hg.const_mul c2).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun y => c3 * h y) MeasureTheory.volume 0 a :=
    (hh.const_mul c3).intervalIntegrable _ _
  have i12 : IntervalIntegrable (fun y => c1 * f y + c2 * g y) MeasureTheory.volume 0 a :=
    (((hf.const_mul c1).add (hg.const_mul c2)) : Continuous fun y => c1 * f y + c2 * g y).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i12 i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- Linear combination of two functions inside an interval integral. -/
theorem integral_comb2 (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (c1 c2 a : ℝ) :
    ∫ y in (0:ℝ)..a, (c1 * f y + c2 * g y)
      = c1 * (∫ y in (0:ℝ)..a, f y) + c2 * (∫ y in (0:ℝ)..a, g y) := by
  have i1 : IntervalIntegrable (fun y => c1 * f y) MeasureTheory.volume 0 a :=
    (hf.const_mul c1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun y => c2 * g y) MeasureTheory.volume 0 a :=
    (hg.const_mul c2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Griffiths Problem 7.3(a) (normalization of the first excited symmetric state
`[ψ₁⁰(x)ψ₂⁰(y) + ψ₂⁰(x)ψ₁⁰(y)]/√2`): its integral of the square over the box is 1. -/
theorem problem73a_norm_excited (a : ℝ) (ha : 0 < a) :
    ∫ x in (0:ℝ)..a, ∫ y in (0:ℝ)..a,
      ((wellPsi a 1 x * wellPsi a 2 y + wellPsi a 2 x * wellPsi a 1 y) / Real.sqrt 2) ^ 2 = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinner : ∀ x : ℝ, ∫ y in (0:ℝ)..a,
      ((wellPsi a 1 x * wellPsi a 2 y + wellPsi a 2 x * wellPsi a 1 y) / Real.sqrt 2) ^ 2
        = (1 / 2) * wellPsi a 1 x ^ 2 + (1 / 2) * wellPsi a 2 x ^ 2 := by
    intro x
    have h2 : ∀ y : ℝ, ((wellPsi a 1 x * wellPsi a 2 y + wellPsi a 2 x * wellPsi a 1 y)
        / Real.sqrt 2) ^ 2
        = (wellPsi a 1 x ^ 2 * (1 / 2)) * wellPsi a 2 y ^ 2
          + (wellPsi a 2 x ^ 2 * (1 / 2)) * wellPsi a 1 y ^ 2
          + (wellPsi a 1 x * wellPsi a 2 x) * (wellPsi a 1 y * wellPsi a 2 y) := by
      intro y; rw [div_pow, hs]; ring
    simp only [h2]
    rw [integral_comb3 (fun y => wellPsi a 2 y ^ 2) (fun y => wellPsi a 1 y ^ 2)
      (fun y => wellPsi a 1 y * wellPsi a 2 y) ((wellPsi_continuous a 2).pow 2)
      ((wellPsi_continuous a 1).pow 2) ((wellPsi_continuous a 1).mul (wellPsi_continuous a 2)),
      wellPsi_sq_integral a ha 2 (by norm_num), wellPsi_sq_integral a ha 1 le_rfl]
    have hx : ∫ y in (0:ℝ)..a, wellPsi a 1 y * wellPsi a 2 y = 0 := by
      have := wellPsi_integral_mul a ha 1 2 le_rfl (by norm_num)
      simp only [wellPsi, one_mul] at this ⊢
      simpa using this
    rw [hx]
    ring
  simp only [hinner]
  rw [integral_comb2 (fun x => wellPsi a 1 x ^ 2) (fun x => wellPsi a 2 x ^ 2)
    ((wellPsi_continuous a 1).pow 2) ((wellPsi_continuous a 2).pow 2),
    wellPsi_sq_integral a ha 1 le_rfl, wellPsi_sq_integral a ha 2 (by norm_num)]
  ring

/-- Griffiths Problem 7.3(a): the single-particle infinite-well eigenfunction
satisfies `−(ħ²/2m) ψₙ⁰'' = Eₙ⁰ ψₙ⁰` at every point of `ℝ` (the sine solves the
equation everywhere). -/
theorem wellPsi_tise (ħ mass a : ℝ) (ha : 0 < a) (hmass : mass ≠ 0) (n : ℕ) (x : ℝ) :
    -(ħ ^ 2 / (2 * mass)) * deriv (deriv (wellPsi a n)) x
      = wellE ħ mass a n * wellPsi a n x := by
  have hA : ∀ y : ℝ, HasDerivAt (fun z : ℝ => ((n:ℝ) * π / a) * z) ((n:ℝ) * π / a) y :=
    fun y => by simpa using (hasDerivAt_id y).const_mul ((n:ℝ) * π / a)
  have hfun : wellPsi a n = fun y => Real.sqrt (2 / a) * Real.sin (((n:ℝ) * π / a) * y) := by
    funext y; unfold wellPsi; congr 2; ring
  have hd1 : deriv (wellPsi a n)
      = fun y => Real.sqrt (2 / a) * (Real.cos (((n:ℝ) * π / a) * y) * ((n:ℝ) * π / a)) := by
    funext y
    rw [hfun]
    exact (((hA y).sin).const_mul _).deriv
  have hd2 : HasDerivAt (fun y => Real.sqrt (2 / a) * (Real.cos (((n:ℝ) * π / a) * y)
        * ((n:ℝ) * π / a)))
      (Real.sqrt (2 / a) * ((-Real.sin (((n:ℝ) * π / a) * x) * ((n:ℝ) * π / a))
        * ((n:ℝ) * π / a))) x :=
    ((((hA x).cos).mul_const _).const_mul _)
  have hx : wellPsi a n x = Real.sqrt (2 / a) * Real.sin (((n:ℝ) * π / a) * x) := by
    rw [hfun]
  rw [hd1, hd2.deriv, hx]
  unfold wellE
  field_simp

/-- Griffiths Problem 7.3(a): the two-particle product state `ψₘ⁰(x)ψₙ⁰(y)` is an
eigenstate of `H⁰ = h(x) + h(y)` with energy `Eₘ⁰ + Eₙ⁰` (no interaction). This is the
TISE in both variables; it is used to identify the energies `2E₁⁰` and `E₁⁰ + E₂⁰`. -/
theorem problem73a_product_tise (ħ mass a : ℝ) (ha : 0 < a) (hmass : mass ≠ 0) (m n : ℕ)
    (x y : ℝ) :
    -(ħ ^ 2 / (2 * mass)) * (deriv (deriv (wellPsi a m)) x * wellPsi a n y
        + wellPsi a m x * deriv (deriv (wellPsi a n)) y)
      = (wellE ħ mass a m + wellE ħ mass a n) * (wellPsi a m x * wellPsi a n y) := by
  have hm := wellPsi_tise ħ mass a ha hmass m x
  have hn := wellPsi_tise ħ mass a ha hmass n y
  linear_combination (wellPsi a n y) * hm + (wellPsi a m x) * hn


/-- Two-particle product of the first excited symmetric state: the symmetrised state
`[ψ₁⁰(x)ψ₂⁰(y) + ψ₂⁰(x)ψ₁⁰(y)]/√2` is an eigenstate of `H⁰ = h(x) + h(y)` with energy
`E₁⁰ + E₂⁰` (Problem 7.3(a)), obtained by adding the two product TISEs. -/
theorem problem73a_excited_tise (ħ mass a : ℝ) (ha : 0 < a) (hmass : mass ≠ 0) (x y : ℝ) :
    -(ħ ^ 2 / (2 * mass)) * ((deriv (deriv (wellPsi a 1)) x * wellPsi a 2 y
        + wellPsi a 1 x * deriv (deriv (wellPsi a 2)) y)
        + (deriv (deriv (wellPsi a 2)) x * wellPsi a 1 y
        + wellPsi a 2 x * deriv (deriv (wellPsi a 1)) y)) / Real.sqrt 2
      = (wellE ħ mass a 1 + wellE ħ mass a 2)
        * ((wellPsi a 1 x * wellPsi a 2 y + wellPsi a 2 x * wellPsi a 1 y) / Real.sqrt 2) := by
  have h12 := problem73a_product_tise ħ mass a ha hmass 1 2 x y
  have h21 := problem73a_product_tise ħ mass a ha hmass 2 1 x y
  linear_combination (1 / Real.sqrt 2) * h12 + (1 / Real.sqrt 2) * h21

/-- Ground-state two-particle product `ψ₁⁰(x)ψ₁⁰(y)` is an eigenstate of `H⁰` with
energy `2E₁⁰` (Problem 7.3(a)). -/
theorem problem73a_ground_tise (ħ mass a : ℝ) (ha : 0 < a) (hmass : mass ≠ 0) (x y : ℝ) :
    -(ħ ^ 2 / (2 * mass)) * (deriv (deriv (wellPsi a 1)) x * wellPsi a 1 y
        + wellPsi a 1 x * deriv (deriv (wellPsi a 1)) y)
      = (2 * wellE ħ mass a 1) * (wellPsi a 1 x * wellPsi a 1 y) := by
  linear_combination problem73a_product_tise ħ mass a ha hmass 1 1 x y

/-! ### Trigonometric integrals for Problem 7.3(b)

With `t = πx/a`, `ψₙ⁰(x) = √(2/a) sin(n t)`. The two integrals needed are
`∫₀ᵃ (ψ₁⁰)⁴ dx = 3/(2a)` and `∫₀ᵃ (√2 ψ₁⁰ψ₂⁰)² dx = 2/a`, obtained by writing the
integrands as constants plus cosines of `k t` (`k = 2, 4, 6`), each of which integrates
to zero over the well. -/

/-- `∫₀ᵃ cos(k·πx/a) dx = 0` for a nonzero integer `k` (real factor form). -/
theorem integral_cos_gen (a : ℝ) (ha : 0 < a) (k : ℤ) (hk : k ≠ 0) :
    ∫ x in (0:ℝ)..a, Real.cos ((k:ℝ) * (π * x / a)) = 0 := by
  have h := integral_cos_well a ha k hk
  have e : (fun x : ℝ => Real.cos ((k:ℝ) * (π * x / a)))
      = fun x => Real.cos ((k:ℝ) * π * x / a) := by
    funext x; congr 1; ring
  rw [e]; exact h

/-- A constant plus two cosines, integrated over `[0,a]`. -/
theorem integral_const_two_cos (a c0 c1 c2 k1 k2 : ℝ) :
    ∫ x in (0:ℝ)..a, (c0 + c1 * Real.cos (k1 * (π * x / a)) + c2 * Real.cos (k2 * (π * x / a)))
      = c0 * a + c1 * (∫ x in (0:ℝ)..a, Real.cos (k1 * (π * x / a)))
        + c2 * (∫ x in (0:ℝ)..a, Real.cos (k2 * (π * x / a))) := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · simp only [smul_eq_mul, sub_zero]; ring
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

/-- A constant plus three cosines, integrated over `[0,a]`. -/
theorem integral_const_three_cos (a c0 c1 c2 c3 k1 k2 k3 : ℝ) :
    ∫ x in (0:ℝ)..a, (c0 + c1 * Real.cos (k1 * (π * x / a)) + c2 * Real.cos (k2 * (π * x / a))
        + c3 * Real.cos (k3 * (π * x / a)))
      = c0 * a + c1 * (∫ x in (0:ℝ)..a, Real.cos (k1 * (π * x / a)))
        + c2 * (∫ x in (0:ℝ)..a, Real.cos (k2 * (π * x / a)))
        + c3 * (∫ x in (0:ℝ)..a, Real.cos (k3 * (π * x / a))) := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · simp only [smul_eq_mul, sub_zero]; ring
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

/-- `ψₙ⁰(x) = √(2/a) sin(n·πx/a)` for `n : ℕ`. -/
theorem wellPsi_eq_sin (a : ℝ) (n : ℕ) (x : ℝ) :
    wellPsi a n x = Real.sqrt (2 / a) * Real.sin ((n:ℝ) * (π * x / a)) := by
  unfold wellPsi; congr 2; ring

/-- `sin⁴t = 3/8 − ½cos2t + ⅛cos4t`. -/
theorem trig_ground (t : ℝ) :
    Real.sin t ^ 4 = 3 / 8 - 1 / 2 * Real.cos (2 * t) + 1 / 8 * Real.cos (4 * t) := by
  have h1 : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
    rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul]
  rw [h1, Real.cos_two_mul]
  have hs : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq t]
  have e : Real.sin t ^ 4 = (Real.sin t ^ 2) ^ 2 := by ring
  rw [e, hs]; ring

/-- Pointwise form of `(ψ₁⁰)⁴`: `(ψ₁⁰(x))⁴ = (4/a²)[3/8 − ½cos(2πx/a) + ⅛cos(4πx/a)]`. -/
theorem sq_sq_wellPsi_one (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (wellPsi a 1 x ^ 2) ^ 2 = 4 / a ^ 2 * (3 / 8) + 4 / a ^ 2 * (-1 / 2) * Real.cos (2 * (π * x / a))
        + 4 / a ^ 2 * (1 / 8) * Real.cos (4 * (π * x / a)) := by
  have hA : Real.sqrt (2 / a) ^ 2 = 2 / a := Real.sq_sqrt (by positivity)
  have T := trig_ground (π * x / a)
  rw [wellPsi_eq_sin a 1 x, Nat.cast_one, one_mul]
  linear_combination (Real.sqrt (2 / a) ^ 2 + 2 / a) * Real.sin (π * x / a) ^ 4 * hA
    + 4 / a ^ 2 * T

/-- `∫₀ᵃ (ψ₁⁰)⁴ dx = 3/(2a)`. -/
theorem integral_psi1_fourth (a : ℝ) (ha : 0 < a) :
    ∫ x in (0:ℝ)..a, (wellPsi a 1 x ^ 2) ^ 2 = 3 / (2 * a) := by
  simp only [sq_sq_wellPsi_one a ha]
  rw [integral_const_two_cos]
  have c2 := integral_cos_gen a ha 2 (by norm_num)
  have c4 := integral_cos_gen a ha 4 (by norm_num)
  push_cast at c2 c4
  rw [c2, c4]
  field_simp
  ring

/-- `sin²t sin²2t = ¼ − ⅛cos2t − ¼cos4t + ⅛cos6t`. -/
theorem trig_excited (t : ℝ) :
    Real.sin t ^ 2 * Real.sin (2 * t) ^ 2
      = 1 / 4 - 1 / 8 * Real.cos (2 * t) - 1 / 4 * Real.cos (4 * t) + 1 / 8 * Real.cos (6 * t) := by
  rw [show 4 * t = 2 * (2 * t) by ring, show 6 * t = 3 * (2 * t) by ring,
    Real.cos_two_mul (2 * t), Real.cos_three_mul (2 * t), Real.sin_sq (2 * t), Real.sin_sq t,
    Real.cos_two_mul t]
  ring

/-- Pointwise form of `(√2 ψ₁⁰ψ₂⁰)²`:
`= 2/a² − (1/a²)cos(2πx/a) − (2/a²)cos(4πx/a) + (1/a²)cos(6πx/a)`. -/
theorem sq_excited_wellPsi (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (Real.sqrt 2 * wellPsi a 1 x * wellPsi a 2 x) ^ 2
      = 2 / a ^ 2 + (-1 / a ^ 2) * Real.cos (2 * (π * x / a))
        + (-2 / a ^ 2) * Real.cos (4 * (π * x / a))
        + (1 / a ^ 2) * Real.cos (6 * (π * x / a)) := by
  have hA : Real.sqrt (2 / a) ^ 2 = 2 / a := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have T := trig_excited (π * x / a)
  rw [wellPsi_eq_sin a 1 x, wellPsi_eq_sin a 2 x, Nat.cast_one, one_mul,
    show ((2:ℕ):ℝ) * (π * x / a) = 2 * (π * x / a) by norm_num]
  linear_combination (Real.sin (π * x / a) ^ 2 * Real.sin (2 * (π * x / a)) ^ 2
      * (Real.sqrt (2 / a) ^ 2) ^ 2) * h2
    + (2 * (Real.sin (π * x / a) ^ 2 * Real.sin (2 * (π * x / a)) ^ 2)
      * (Real.sqrt (2 / a) ^ 2 + 2 / a)) * hA
    + 8 / a ^ 2 * T

/-- `∫₀ᵃ (√2 ψ₁⁰ψ₂⁰)² dx = 2/a`. -/
theorem integral_excited_sq (a : ℝ) (ha : 0 < a) :
    ∫ x in (0:ℝ)..a, (Real.sqrt 2 * wellPsi a 1 x * wellPsi a 2 x) ^ 2 = 2 / a := by
  simp only [sq_excited_wellPsi a ha]
  rw [integral_const_three_cos]
  have c2 := integral_cos_gen a ha 2 (by norm_num)
  have c4 := integral_cos_gen a ha 4 (by norm_num)
  have c6 := integral_cos_gen a ha 6 (by norm_num)
  push_cast at c2 c4 c6
  rw [c2, c4, c6]
  field_simp
  ring

/-- Griffiths Problem 7.3(b): the expectation value of the interaction
`V = −aV₀δ(x₁−x₂)` in a symmetric two-particle state `Ψ` is
`⟨V⟩ = −aV₀ ∫₀ᵃ |Ψ(x,x)|² dx` (sifting property of `δ`). For the ground state
`Ψ(x,x) = ψ₁⁰(x)²`, and the integral equals `3/(2a)`, so `⟨V⟩ = −3V₀/2`. -/
theorem problem73b_ground (a V0 : ℝ) (ha : 0 < a) :
    -(a * V0) * (∫ x in (0:ℝ)..a, (wellPsi a 1 x ^ 2) ^ 2) = -3 / 2 * V0 := by
  rw [integral_psi1_fourth a ha]
  field_simp

/-- Griffiths Problem 7.3(b): for the first excited symmetric state `Ψ(x,x) = √2 ψ₁⁰(x)ψ₂⁰(x)`
the integral is `2/a`, so `⟨V⟩ = −2V₀`. -/
theorem problem73b_excited (a V0 : ℝ) (ha : 0 < a) :
    -(a * V0) * (∫ x in (0:ℝ)..a, (Real.sqrt 2 * wellPsi a 1 x * wellPsi a 2 x) ^ 2) = -2 * V0 := by
  rw [integral_excited_sq a ha]
  field_simp

/-! ### Problem 7.2: harmonic oscillator with a changed spring constant -/

/-- Exact oscillator energies with spring constant `k(1+ε)`: `ω' = ω√(1+ε)`, so
`Eₙ = (n+½)ħω√(1+ε)` (Problem 7.2(a)). -/
def hoExactE (ħ ω ε : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1 / 2) * ħ * ω * Real.sqrt (1 + ε)

/-- Griffiths Problem 7.2(a), first-order part: `dEₙ/dε` at `ε = 0` equals
`(n+½)ħω/2`. -/
theorem problem72a_first_derivative (ħ ω : ℝ) (n : ℕ) :
    HasDerivAt (fun ε => hoExactE ħ ω ε n) (((n : ℝ) + 1 / 2) * ħ * ω / 2) 0 := by
  unfold hoExactE
  have h2 : HasDerivAt (fun ε : ℝ => Real.sqrt (1 + ε)) (1 / (2 * Real.sqrt (1 + 0))) 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_add 1).sqrt (by norm_num)
  have h3 := h2.const_mul (((n : ℝ) + 1 / 2) * ħ * ω)
  convert h3 using 1
  norm_num
  ring

/-- Griffiths Problem 7.2(a), second-order part: for `|ε| ≤ ½`,
`Eₙ(ε) = Eₙ⁰ + ε(n+½)ħω/2 − ε²(n+½)ħω/8 + O(ε³)`, with the explicit bound
`|remainder| ≤ (|(n+½)ħω|/4)|ε|³`. -/
theorem problem72a_second_order (ħ ω : ℝ) (n : ℕ) (ε : ℝ) (hε : |ε| ≤ 1 / 2) :
    |hoExactE ħ ω ε n - (((n : ℝ) + 1 / 2) * ħ * ω
        + ε * (((n : ℝ) + 1 / 2) * ħ * ω / 2)
        - ε ^ 2 * (((n : ℝ) + 1 / 2) * ħ * ω / 8))|
      ≤ |((n : ℝ) + 1 / 2) * ħ * ω| / 4 * |ε| ^ 3 := by
  have hb := abs_le.mp hε
  have hs2 : Real.sqrt (1 + ε) ^ 2 = 1 + ε := Real.sq_sqrt (by linarith [hb.1])
  have hs0 : 0 ≤ Real.sqrt (1 + ε) := Real.sqrt_nonneg _
  have hs_lb : 7 / 10 ≤ Real.sqrt (1 + ε) := by nlinarith
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hp1 : 1 ≤ Real.sqrt (1 + ε) + (1 + ε / 2 - ε ^ 2 / 8) := by nlinarith
  have hdiff : (Real.sqrt (1 + ε) - (1 + ε / 2 - ε ^ 2 / 8))
      * (Real.sqrt (1 + ε) + (1 + ε / 2 - ε ^ 2 / 8)) = ε ^ 3 / 8 - ε ^ 4 / 64 := by
    linear_combination hs2
  have e1 : |Real.sqrt (1 + ε) - (1 + ε / 2 - ε ^ 2 / 8)|
      * (Real.sqrt (1 + ε) + (1 + ε / 2 - ε ^ 2 / 8))
      = |ε ^ 3 / 8 - ε ^ 4 / 64| := by
    rw [← hdiff, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ Real.sqrt (1 + ε) + (1 + ε / 2 - ε ^ 2 / 8))]
  have e2 : |ε ^ 3 / 8 - ε ^ 4 / 64| ≤ |ε| ^ 3 / 4 := by
    have hf : ε ^ 3 / 8 - ε ^ 4 / 64 = ε ^ 3 * (1 / 8 - ε / 64) := by ring
    rw [hf, abs_mul, abs_pow]
    have hb' : |1 / 8 - ε / 64| ≤ 1 / 4 := by
      rw [abs_le]; constructor <;> linarith
    have h3 : 0 ≤ |ε| ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left hb' h3
    linarith
  have hrem : |Real.sqrt (1 + ε) - (1 + ε / 2 - ε ^ 2 / 8)| ≤ |ε| ^ 3 / 4 := by
    have hnn : 0 ≤ |Real.sqrt (1 + ε) - (1 + ε / 2 - ε ^ 2 / 8)| := abs_nonneg _
    nlinarith
  have key : hoExactE ħ ω ε n - (((n : ℝ) + 1 / 2) * ħ * ω
        + ε * (((n : ℝ) + 1 / 2) * ħ * ω / 2)
        - ε ^ 2 * (((n : ℝ) + 1 / 2) * ħ * ω / 8))
      = ((n : ℝ) + 1 / 2) * ħ * ω
        * (Real.sqrt (1 + ε) - (1 + ε / 2 - ε ^ 2 / 8)) := by
    unfold hoExactE; ring
  rw [key, abs_mul]
  calc |((n : ℝ) + 1 / 2) * ħ * ω| * |Real.sqrt (1 + ε) - (1 + ε / 2 - ε ^ 2 / 8)|
      ≤ |((n : ℝ) + 1 / 2) * ħ * ω| * (|ε| ^ 3 / 4) :=
        mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
    _ = |((n : ℝ) + 1 / 2) * ħ * ω| / 4 * |ε| ^ 3 := by ring

/-- Griffiths Problem 7.2(b) (statement only; proof needs the virial theorem or ladder
operators for the oscillator): with `H' = (ε/2)k x²`, the first-order correction of
Eq. (7.9) is `E¹ₙ = ε(n+½)ħω/2` for every normalized oscillator eigenfunction with
energy `(n+½)ħω`.

Hypotheses (faithfulness fix): the physical constants are positive, and each `ψ n` is
`C²` (the book's eigenfunctions are smooth solutions of the Schrödinger equation).
Without `C²` regularity, `TISE` is satisfied pointwise by non-smooth functions (e.g. a
lobe of the oscillator eigenfunction extended by zero), since Lean's `deriv` is junk
(zero) at kinks; the unrestricted version is false. The normalisation integral equal to
`1` forces integrability, since a non-integrable function gives the junk value `0`. -/
def problem72b_statement (ħ mass ω ε : ℝ) : Prop :=
  0 < ħ → 0 < mass → 0 < ω →
  ∀ ψ : ℕ → ℝ → ℂ, (∀ n : ℕ, ContDiff ℝ 2 (ψ n)) →
    (∀ n : ℕ, TISE ħ mass (fun y => 1 / 2 * mass * ω ^ 2 * y ^ 2) (ψ n)
        (((n : ℝ) + 1 / 2) * ħ * ω) ∧ ∫ x, Complex.normSq (ψ n x) = 1) →
    ∀ n : ℕ, ∫ x, (ε / 2 * mass * ω ^ 2 * x ^ 2) * Complex.normSq (ψ n x)
      = ε * (((n : ℝ) + 1 / 2) * ħ * ω) / 2

/-! ### Problem 7.4: two-level system -/

/-- Mean of the diagonal entries of the two-level matrix `H = H⁰ + λH'`. -/
def twoLevelS (Ea Eb Vaa Vbb lam : ℝ) : ℝ := (Ea + Eb + lam * (Vaa + Vbb)) / 2

/-- Half-splitting of the two-level eigenvalues:
`R = √(((Eₐ − E_b) + λ(Vₐₐ − V_bb))²/4 + λ²|V_ab|²)`. -/
def twoLevelR (Ea Eb Vaa Vbb lam : ℝ) (Vab : ℂ) : ℝ :=
  Real.sqrt (((Ea - Eb + lam * (Vaa - Vbb)) / 2) ^ 2 + lam ^ 2 * ‖Vab‖ ^ 2)

/-- Griffiths Problem 7.4(a): the exact energies of the two-level system are `E± = S ± R`.
Here we prove that each `E = S + sR` with `s² = 1` is a root of the characteristic
polynomial `det(H − E) = (Eₐ + λVₐₐ − E)(E_b + λV_bb − E) − λ²|V_ab|²`. (The statement
that these are all the eigenvalues, i.e. the characteristic polynomial is quadratic, is
immediate and not separately formalised.) -/
theorem problem74a_eigen (Ea Eb Vaa Vbb lam : ℝ) (Vab : ℂ) (s : ℝ) (hs : s ^ 2 = 1) :
    (Ea + lam * Vaa - (twoLevelS Ea Eb Vaa Vbb lam + s * twoLevelR Ea Eb Vaa Vbb lam Vab)) *
      (Eb + lam * Vbb - (twoLevelS Ea Eb Vaa Vbb lam + s * twoLevelR Ea Eb Vaa Vbb lam Vab)) -
      lam ^ 2 * ‖Vab‖ ^ 2 = 0 := by
  have hR : twoLevelR Ea Eb Vaa Vbb lam Vab ^ 2
      = ((Ea - Eb + lam * (Vaa - Vbb)) / 2) ^ 2 + lam ^ 2 * ‖Vab‖ ^ 2 := by
    unfold twoLevelR
    rw [Real.sq_sqrt (by positivity)]
  unfold twoLevelS
  generalize twoLevelR Ea Eb Vaa Vbb lam Vab = R at hR ⊢
  linear_combination (R ^ 2) * hs + hR

/-- Griffiths Problem 7.4(b) (statement only; the proof needs an expansion of the
square root): for `Eₐ⁰ < E_b⁰`, the lower eigenvalue `S − R` satisfies
`Eₐ = Eₐ⁰ + λVₐₐ + λ²|V_ab|²/(Eₐ⁰ − E_b⁰) + O(λ³)`. Stated here as the weaker `o(λ²)`
condition `(E₋(λ) − Eₐ⁰ − λVₐₐ − λ²|V_ab|²/(Eₐ⁰−E_b⁰))/λ² → 0`, which the true `O(λ³)`
expansion implies. The hypothesis `Eₐ⁰ < E_b⁰` is the book's assumption `E_b > E_a`
and is necessary (for `Eₐ⁰ > E_b⁰` the lower root tends to `E_b⁰`). -/
def problem74b_statement (Ea Eb Vaa Vbb : ℝ) (Vab : ℂ) (hab : Ea < Eb) : Prop :=
  Filter.Tendsto
    (fun lam : ℝ => (twoLevelS Ea Eb Vaa Vbb lam - twoLevelR Ea Eb Vaa Vbb lam Vab
        - (Ea + lam * Vaa + lam ^ 2 * ‖Vab‖ ^ 2 / (Ea - Eb))) / lam ^ 2)
    (nhds 0) (nhds 0)

/-- Griffiths Problem 7.4(c) (statement only): the binomial series
`√(1+z) = Σₖ C(½,k) zᵏ` converges to `√(1+z)` for `|z| < 1`. Applied to
`z = 4λ²|V_ab|²/(E_b⁰−E_a⁰)²` this gives convergence of the series of Problem 7.4(b)
when `|λV_ab/(E_b⁰−E_a⁰)| < ½` (only this sufficient condition is recorded). -/
def problem74c_statement : Prop :=
  ∀ z : ℝ, |z| < 1 →
    HasSum (fun k : ℕ => (∏ i ∈ Finset.range k, (1 / 2 - (i : ℝ))) / (k.factorial : ℝ) * z ^ k)
      (Real.sqrt (1 + z))

/-! ### Problem 7.5: delta-function bump in the well -/

/-- Griffiths Problem 7.5(a) (statement only; the sum is evaluated in the book by
telescoping/partial-fraction identities): for odd `n`, the second-order energy of the
delta bump `H' = αδ(x − a/2)` is `Eₙ² = Σ_{m≠n} |⟨ψₘ⁰|H'|ψₙ⁰⟩|²/(Eₙ⁰−Eₘ⁰)`, which equals
`−2m(α/(πħn))²`. The sum is over `m ≥ 1` and uses the sifting matrix elements
`deltaME`. The physical hypotheses `ħ ≠ 0`, `m > 0`, `a > 0` are part of the
proposition (they are needed for `wellE` to be the book's energies). -/
def problem75a_statement (ħ mass α a : ℝ) : Prop :=
  ħ ≠ 0 → 0 < mass → 0 < a →
  ∀ n : ℕ, Odd n →
    (∑' m : ℕ, if 1 ≤ m ∧ m ≠ n then
        deltaME α a m n ^ 2 / (wellE ħ mass a n - wellE ħ mass a m) else 0)
      = -2 * mass * (α / (π * ħ * n)) ^ 2

/-- Griffiths Problem 7.5(b): with `H' = (ε/2)kx² = (εħω/4)(a₊+a₋)²`, the only nonzero
term in Eq. (7.15) for the ground state is `m = 2`, and
`|⟨ψ₂⁰|H'|ψ₀⁰⟩|²/(E₀⁰−E₂⁰) = −ε²ħω/16`, the second-order coefficient of `½ħω√(1+ε)`
(Problem 7.2(a)). Only the final arithmetic is formalised; the matrix element
`⟨ψ₂⁰|H'|ψ₀⁰⟩ = √2εħω/4` is taken from the ladder-operator calculation as input. -/
theorem problem75b_matrix_element (ħ ω ε : ℝ) (hħ : ħ ≠ 0) (hω : ω ≠ 0) :
    (Real.sqrt 2 * (ε * ħ * ω / 4)) ^ 2 / ((1 / 2) * ħ * ω - (5 / 2) * ħ * ω)
      = -(ε ^ 2 * ħ * ω / 16) := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  field_simp
  ring

/-! ### Problem 7.6: charged oscillator in a weak field -/

/-- An odd real function has zero integral over `ℝ` (`g(−x) = −g(x)`). -/
theorem integral_odd_eq_zero (g : ℝ → ℝ) (hg : ∀ x, g (-x) = -g x) :
    ∫ x, g x = 0 := by
  have h := MeasureTheory.integral_neg_eq_self g MeasureTheory.volume
  simp only [hg, MeasureTheory.integral_neg] at h
  linarith

/-- Griffiths Problem 7.6(a), first-order part: for a wavefunction of definite parity,
the first-order energy correction for `H' = −qEx` vanishes (Eq. 7.9). -/
theorem problem76a_first_order_zero (q Ef : ℝ) (ψ : ℝ → ℂ)
    (hpar : (∀ x, ψ (-x) = ψ x) ∨ (∀ x, ψ (-x) = -ψ x)) :
    ∫ x, (-(q * Ef) * x) * Complex.normSq (ψ x) = 0 := by
  apply integral_odd_eq_zero
  intro x
  have h : Complex.normSq (ψ (-x)) = Complex.normSq (ψ x) := by
    rcases hpar with h | h
    · rw [h x]
    · rw [h x, Complex.normSq_neg]
  show (-(q * Ef) * -x) * Complex.normSq (ψ (-x)) = -((-(q * Ef) * x) * Complex.normSq (ψ x))
  rw [h]
  ring

/-- Griffiths Problem 7.6(b): completing the square,
`½mω²x² − qEx = ½mω²(x − c)² − (qE)²/(2mω²)` with `c = qE/(mω²)`. -/
theorem problem76b_complete_square (mass ω q Ef x : ℝ) (hmass : mass ≠ 0) (hω : ω ≠ 0) :
    1 / 2 * mass * ω ^ 2 * x ^ 2 - q * Ef * x
      = 1 / 2 * mass * ω ^ 2 * (x - q * Ef / (mass * ω ^ 2)) ^ 2
        - (q * Ef) ^ 2 / (2 * mass * ω ^ 2) := by
  field_simp
  ring

/-- Griffiths Problem 7.6(b): exact spectrum. If `ψ` solves the oscillator equation with
energy `En`, then `x ↦ ψ(x − c)`, `c = qE/(mω²)`, solves the Schrödinger equation with the
tilted potential `½mω²x² − qEx` and energy `En − (qE)²/(2mω²)`. Hence the exact energies
are `Eₙ = (n+½)ħω − (qE)²/(2mω²)`. -/
theorem problem76b_shifted_tise (ħ mass ω q Ef En : ℝ) (hmass : mass ≠ 0) (hω : ω ≠ 0)
    (ψ : ℝ → ℂ) (hψ : TISE ħ mass (fun y => 1 / 2 * mass * ω ^ 2 * y ^ 2) ψ En) :
    TISE ħ mass (fun x => 1 / 2 * mass * ω ^ 2 * x ^ 2 - q * Ef * x)
      (fun x => ψ (x - q * Ef / (mass * ω ^ 2)))
      (En - (q * Ef) ^ 2 / (2 * mass * ω ^ 2)) := by
  intro x
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = q * Ef / (mass * ω ^ 2) := ⟨_, rfl⟩
  rw [← hc]
  have h1 : deriv (fun y => ψ (y - c)) = fun y => deriv ψ (y - c) := by
    funext y; exact deriv_comp_sub_const (f := ψ) (a := c) (x := y)
  have h2 : deriv (deriv (fun y => ψ (y - c))) x = deriv (deriv ψ) (x - c) := by
    rw [h1]; exact deriv_comp_sub_const (f := deriv ψ) (a := c) (x := x)
  have hψx := hψ (x - c)
  have hV := problem76b_complete_square mass ω q Ef x hmass hω
  rw [← hc] at hV
  simp only [hamiltonian] at hψx ⊢
  rw [h2, hV]
  push_cast at hψx ⊢
  linear_combination hψx

end Well

end Griffiths.Ch7
