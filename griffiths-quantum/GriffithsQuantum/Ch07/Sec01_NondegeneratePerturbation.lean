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

/-! ## 2. The infinite square well (Example 7.1, Problems 7.1–7.7) -/

section Well

/-- Unperturbed infinite-well eigenfunction `ψₙ⁰(x) = √(2/a) sin(nπx/a)` on
`[0,a]`, Griffiths Eq. (2.31). -/
def wellPsi (a : ℝ) (n : ℕ) (x : ℝ) : ℝ := Real.sqrt (2 / a) * Real.sin (n * π * x / a)

/-- Unperturbed energies `Eₙ⁰ = n²π²ħ²/(2ma²)`, Griffiths Eq. (2.23). -/
def wellE (ħ mass a : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ 2 * π ^ 2 * ħ ^ 2 / (2 * mass * a ^ 2)

/-- The energy scale `K = π²ħ²/(2ma²)`, so that `Eₙ⁰ = n² K`. -/
def wellK (ħ mass a : ℝ) : ℝ := π ^ 2 * ħ ^ 2 / (2 * mass * a ^ 2)

theorem wellE_eq (ħ mass a : ℝ) (n : ℕ) :
    wellE ħ mass a n = (n : ℝ) ^ 2 * wellK ħ mass a := by
  unfold wellE wellK; ring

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
the first-order energy correction is `E¹ₙ = ∫₀ᵃ ψₙ⁰ V₀ ψₙ⁰ dx = V₀` for every
`n ≥ 1`. -/
theorem example71_full_well (a V0 : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (0:ℝ)..a, wellPsi a n x * (V0 * wellPsi a n x) = V0 := by
  simp only [wellPsi_V_wellPsi a V0 ha n]
  rw [intervalIntegral.integral_const_mul, integral_sin_sq_full_well a ha n hn]
  field_simp

/-- Griffiths Example 7.1 (constant perturbation over half the well, `H' = V₀`
on `[0,a/2]`): `E¹ₙ = (2V₀/a) ∫₀^{a/2} sin²(nπx/a) dx = V₀/2` for every `n ≥ 1`. -/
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
    rw [h, Real.sin_nat_mul_pi, if_neg (Nat.not_odd_iff_even.mpr ⟨k, rfl⟩)]
    norm_num
  · have h : ((2 * k + 1 : ℕ) : ℝ) * π / 2 = (k:ℝ) * π + π / 2 := by push_cast; ring
    rw [h, Real.sin_add_pi_div_two, if_pos (odd_two_mul_add_one k)]
    have h1 := Real.sin_sq_add_cos_sq ((k:ℝ) * π)
    rw [Real.sin_nat_mul_pi] at h1
    linear_combination h1

/-- Sifting value of the delta-bump perturbation `H' = α δ(x − a/2)` in the
state `ψₙ⁰`: `⟨ψₙ⁰|H'|ψₙ⁰⟩ = α|ψₙ⁰(a/2)|²` (Griffiths Eq. 7.9 with the sifting
property of δ). -/
def deltaBumpE1 (α a : ℝ) (n : ℕ) : ℝ := α * wellPsi a n (a / 2) ^ 2

/-- Griffiths Problem 7.1(a): the first-order energy correction for the delta
bump is `2α/a` for odd `n` and `0` for even `n` (so even levels are not
perturbed, since their wavefunctions vanish at the centre of the well). -/
theorem problem71a (α a : ℝ) (ha : 0 < a) (n : ℕ) :
    deltaBumpE1 α a n = if Odd n then 2 * α / a else 0 := by
  unfold deltaBumpE1
  rw [wellPsi_half a ha, mul_pow, Real.sq_sqrt (by positivity), sin_sq_nat_half]
  split_ifs <;> ring

/-- Matrix element `⟨ψₘ⁰|H'|ψₙ⁰⟩ = α ψₘ⁰(a/2) ψₙ⁰(a/2)` for the delta bump
(sifting property). -/
def deltaME (α a : ℝ) (m n : ℕ) : ℝ := α * wellPsi a m (a / 2) * wellPsi a n (a / 2)

/-- The first-order coefficient `cₘ = ⟨ψₘ⁰|H'|ψ₁⁰⟩/(E₁⁰ − Eₘ⁰)` of Griffiths
Eq. (7.12) for the ground state `n = 1` and the delta bump. -/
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
`c₃ = α/(4aK)`, `c₅ = −α/(12aK)`, `c₇ = α/(24aK)`, where `K = π²ħ²/(2ma²)`
(so `E₁⁰ = K`). All even-`m` coefficients vanish. -/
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
  have hden : ∀ m : ℕ, wellE ħ mass a 1 - wellE ħ mass a m
      = (1 - (m:ℝ) ^ 2) * wellK ħ mass a := by
    intro m; rw [wellE_eq, wellE_eq]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold deltaCoeff
    rw [deltaME_one _ _ ha, hden, s3]
    have : (1 - ((3:ℕ):ℝ) ^ 2) = -8 := by norm_num
    rw [this]
    field_simp
    ring
  · unfold deltaCoeff
    rw [deltaME_one _ _ ha, hden, s5]
    have : (1 - ((5:ℕ):ℝ) ^ 2) = -24 := by norm_num
    rw [this]
    field_simp
    ring
  · unfold deltaCoeff
    rw [deltaME_one _ _ ha, hden, s7]
    have : (1 - ((7:ℕ):ℝ) ^ 2) = -48 := by norm_num
    rw [this]
    field_simp
    ring
  · intro j
    unfold deltaCoeff
    rw [deltaME_one _ _ ha, show ((2 * j : ℕ) : ℝ) * π / 2 = (j:ℝ) * π by push_cast; ring,
      Real.sin_nat_mul_pi, mul_zero, zero_div]

end Well

/-! ## 3. Problem 7.4(a): exact eigenvalues of the two-level system -/

/-- Mean of the diagonal entries of the two-level matrix `H = H⁰ + λH'`
(`H⁰ = diag(Eₐ⁰, E_b⁰)`, `H'_{aa} = Vₐₐ`, `H'_{bb} = V_bb`). -/
def twoLevelS (Ea Eb Vaa Vbb lam : ℝ) : ℝ := (Ea + Eb + lam * (Vaa + Vbb)) / 2

/-- Half-splitting of the two-level eigenvalues:
`R = √(((Eₐ − E_b) + λ(Vₐₐ − V_bb))²/4 + λ²|V_ab|²)`. -/
def twoLevelR (Ea Eb Vaa Vbb lam : ℝ) (Vab : ℂ) : ℝ :=
  Real.sqrt (((Ea - Eb + lam * (Vaa - Vbb)) / 2) ^ 2 + lam ^ 2 * ‖Vab‖ ^ 2)

/-- Griffiths Problem 7.4(a): the exact energies of the two-level system are
`E± = S ± R`. Here we prove that each `E = S + sR` with `s = ±1` is a root of the
characteristic polynomial `det(H − E) = (Eₐ + λVₐₐ − E)(E_b + λV_bb − E) − λ²|V_ab|²`. -/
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

/-! ## 4. Problem 7.6: charged oscillator in a weak field -/

/-- An odd real function has zero integral over `ℝ` (`g(−x) = −g(x)`). -/
theorem integral_odd_eq_zero (g : ℝ → ℝ) (hg : ∀ x, g (-x) = -g x) :
    ∫ x, g x = 0 := by
  have h := MeasureTheory.integral_neg_eq_self g MeasureTheory.volume
  simp only [hg, MeasureTheory.integral_neg] at h
  linarith

/-- Griffiths Problem 7.6(a), first-order part: for a wavefunction of definite
parity (`ψ(−x) = ±ψ(x)`), the first-order energy correction for `H' = −qEx`,
namely `⟨ψ|H'|ψ⟩ = ∫ (−qEx)|ψ(x)|² dx`, vanishes (Eq. 7.9). -/
theorem problem76a_first_order_zero (q E : ℝ) (ψ : ℝ → ℂ)
    (hpar : (∀ x, ψ (-x) = ψ x) ∨ (∀ x, ψ (-x) = -ψ x)) :
    ∫ x, (-(q * E) * x) * Complex.normSq (ψ x) = 0 := by
  apply integral_odd_eq_zero
  intro x
  have h : Complex.normSq (ψ (-x)) = Complex.normSq (ψ x) := by
    rcases hpar with h | h
    · rw [h x]
    · rw [h x, Complex.normSq_neg]
  show (-(q * E) * -x) * Complex.normSq (ψ (-x)) = -((-(q * E) * x) * Complex.normSq (ψ x))
  rw [h]
  ring

/-- Griffiths Problem 7.6(b): completing the square,
`½mω²x² − qEx = ½mω²(x − c)² − (qE)²/(2mω²)` with `c = qE/(mω²)`. -/
theorem problem76b_complete_square (mass ω q E x : ℝ) (hmass : mass ≠ 0) (hω : ω ≠ 0) :
    1 / 2 * mass * ω ^ 2 * x ^ 2 - q * E * x
      = 1 / 2 * mass * ω ^ 2 * (x - q * E / (mass * ω ^ 2)) ^ 2
        - (q * E) ^ 2 / (2 * mass * ω ^ 2) := by
  field_simp
  ring

/-- Griffiths Problem 7.6(b): the exact spectrum. If `ψ` is a solution of the
oscillator equation with energy `E` (potential `½mω²y²`), then the translated
function `x ↦ ψ(x − c)`, `c = qE/(mω²)`, solves the Schrödinger equation with the
tilted potential `½mω²x² − qEx` and energy `E − (qE)²/(2mω²)`. Hence the exact
energies are `Eₙ = (n+½)ħω − (qE)²/(2mω²)`. -/
theorem problem76b_shifted_tise (ħ mass ω q E En : ℝ) (hmass : mass ≠ 0) (hω : ω ≠ 0)
    (ψ : ℝ → ℂ) (hψ : TISE ħ mass (fun y => 1 / 2 * mass * ω ^ 2 * y ^ 2) ψ En) :
    TISE ħ mass (fun x => 1 / 2 * mass * ω ^ 2 * x ^ 2 - q * E * x)
      (fun x => ψ (x - q * E / (mass * ω ^ 2)))
      (En - (q * E) ^ 2 / (2 * mass * ω ^ 2)) := by
  intro x
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = q * E / (mass * ω ^ 2) := ⟨_, rfl⟩
  rw [← hc]
  have h1 : deriv (fun y => ψ (y - c)) = fun y => deriv ψ (y - c) := by
    funext y; exact deriv_comp_sub_const (f := ψ) (a := c) (x := y)
  have h2 : deriv (deriv (fun y => ψ (y - c))) x = deriv (deriv ψ) (x - c) := by
    rw [h1]; exact deriv_comp_sub_const (f := deriv ψ) (a := c) (x := x)
  have hψx := hψ (x - c)
  have hV := problem76b_complete_square mass ω q E x hmass hω
  rw [← hc] at hV
  simp only [hamiltonian] at hψx ⊢
  rw [h2, hV]
  push_cast at hψx ⊢
  linear_combination hψx

/-! ## 5. Problems 7.2, 7.3, 7.4(b,c), 7.5, 7.7 -/

section Rest

/-- Perturbed eigenvalue equation `(H⁰ + λH')ψ = Eψ`, Griffiths Eq. (7.3). -/
def PertEigen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (H0 H1 : H →ₗ[ℂ] H) (lam : ℂ) (ψ : H) (E : ℝ) : Prop :=
  pertHamiltonian H0 H1 lam ψ = (E : ℂ) • ψ

/-- Griffiths Eq. (2.31)/(2.30): the infinite-well eigenfunctions are orthonormal
on `[0,a]` (statement only; the integrals are elementary). -/
def wellOrthonormal_statement (a : ℝ) : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    ∫ x in (0:ℝ)..a, wellPsi a m x * wellPsi a n x = if m = n then 1 else 0

/-- Exact energies of the oscillator with spring constant `k(1+ε)`:
`Eₙ = (n+½)ħω√(1+ε)` (since `√(k(1+ε)/m) = ω√(1+ε)`), Problem 7.2(a). -/
def hoExactE (ħ ω ε : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1 / 2) * ħ * ω * Real.sqrt (1 + ε)

/-- Griffiths Problem 7.2(a), first-order part: `dEₙ/dε` at `ε = 0` equals
`(n+½)ħω/2`, the first-order coefficient of the exact expansion. -/
theorem problem72a_first_derivative (ħ ω : ℝ) (n : ℕ) :
    HasDerivAt (fun ε => hoExactE ħ ω ε n) (((n : ℝ) + 1 / 2) * ħ * ω / 2) 0 := by
  unfold hoExactE
  have h2 : HasDerivAt (fun ε : ℝ => Real.sqrt (1 + ε)) (1 / (2 * Real.sqrt (1 + 0))) 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_add 1).sqrt (by norm_num)
  have h3 := h2.const_mul (((n : ℝ) + 1 / 2) * ħ * ω)
  convert h3 using 1
  norm_num
  ring

/-- Griffiths Problem 7.2(a), second-order part (statement only): the exact
expansion `Eₙ(ε) = Eₙ⁰ + ε(n+½)ħω/2 − ε²(n+½)ħω/8 + O(ε³)`. -/
def problem72a_second_order_statement (ħ ω : ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ ε : ℝ, |ε| ≤ 1 / 2 →
    |hoExactE ħ ω ε n - (((n : ℝ) + 1 / 2) * ħ * ω
        + ε * (((n : ℝ) + 1 / 2) * ħ * ω / 2)
        - ε ^ 2 * (((n : ℝ) + 1 / 2) * ħ * ω / 8))| ≤ C * |ε| ^ 3

/-- Griffiths Problem 7.2(b) (statement only): with `H' = (ε/2)k x²`
(the change in the potential), the first-order correction of Eq. (7.9) is
`E¹ₙ = ε(n+½)ħω/2` for every normalized oscillator eigenfunction of energy
`(n+½)ħω`. -/
def problem72b_statement (ħ mass ω ε : ℝ) : Prop :=
  ∀ ψ : ℕ → ℝ → ℂ,
    (∀ n : ℕ, TISE ħ mass (fun y => 1 / 2 * mass * ω ^ 2 * y ^ 2) (ψ n)
        (((n : ℝ) + 1 / 2) * ħ * ω) ∧ ∫ x, Complex.normSq (ψ n x) = 1) →
    ∀ n : ℕ, ∫ x, (ε / 2 * mass * ω ^ 2 * x ^ 2) * Complex.normSq (ψ n x)
      = ε * (((n : ℝ) + 1 / 2) * ħ * ω) / 2

/-- Matrix element for Problem 7.5(b): with `H' = (ε/2)kx²` written as
`(εħω/4)(a₊ + a₋)²`, the only nonzero term of Eq. (7.15) for the ground state is
`|⟨ψ₂⁰|H'|ψ₀⁰⟩|² / (E₀⁰ − E₂⁰)` with `⟨ψ₂⁰|H'|ψ₀⁰⟩ = √2 εħω/4` and
`E₀⁰ − E₂⁰ = −2ħω`. This equals `−ε²ħω/16`, the second-order coefficient of
`½ħω√(1+ε)` (Problem 7.2(a)). -/
theorem problem75b_matrix_element (ħ ω ε : ℝ) (hħ : ħ ≠ 0) (hω : ω ≠ 0) :
    (Real.sqrt 2 * (ε * ħ * ω / 4)) ^ 2 / ((1 / 2) * ħ * ω - (5 / 2) * ħ * ω)
      = -(ε ^ 2 * ħ * ω / 16) := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  field_simp
  ring

/-- Griffiths Problem 7.3(a) (statement only): the two non-interacting bosons in
the well have ground state `ψ₁⁰(x₁)ψ₁⁰(x₂)` with energy `2E₁⁰`, and the first
excited symmetric state `(ψ₁⁰(x₁)ψ₂⁰(x₂) + ψ₂⁰(x₁)ψ₁⁰(x₂))/√2` with energy
`E₁⁰ + E₂⁰ = 5E₁⁰`. Recorded as the normalization and energy identities. -/
def problem73a_statement (ħ mass a : ℝ) : Prop :=
  (∫ x in (0:ℝ)..a, ∫ y in (0:ℝ)..a,
      (wellPsi a 1 x * wellPsi a 1 y) ^ 2 = 1) ∧
  (∫ x in (0:ℝ)..a, ∫ y in (0:ℝ)..a,
      ((wellPsi a 1 x * wellPsi a 2 y + wellPsi a 2 x * wellPsi a 1 y) / Real.sqrt 2) ^ 2 = 1) ∧
  wellE ħ mass a 1 + wellE ħ mass a 1 = 2 * wellE ħ mass a 1 ∧
  wellE ħ mass a 1 + wellE ħ mass a 2 = 5 * wellE ħ mass a 1

/-- Griffiths Problem 7.3(b) (statement only; the integrals are elementary):
`⟨V⟩ = −aV₀ ∫₀ᵃ |Ψ(x,x)|² dx` for `V = −aV₀δ(x₁−x₂)`. Ground state:
`Ψ(x,x) = ψ₁⁰(x)²`, giving `−3V₀/2`. First excited symmetric state:
`Ψ(x,x) = √2 ψ₁⁰(x)ψ₂⁰(x)`, giving `−2V₀`. -/
def problem73b_statement (a V0 : ℝ) : Prop :=
  -(a * V0) * (∫ x in (0:ℝ)..a, (wellPsi a 1 x ^ 2) ^ 2) = -3 / 2 * V0 ∧
  -(a * V0) * (∫ x in (0:ℝ)..a, (Real.sqrt 2 * wellPsi a 1 x * wellPsi a 2 x) ^ 2) = -2 * V0

/-- Griffiths Problem 7.4(b) (statement only): expanding the lower eigenvalue
`Eₐ(λ) = S − R` to second order gives
`Eₐ(λ) = Eₐ⁰ + λVₐₐ + λ²|V_ab|²/(Eₐ⁰ − E_b⁰) + O(λ³)`, the terms of Eqs. (7.9) and (7.15). -/
def problem74b_statement (Ea Eb Vaa Vbb : ℝ) (Vab : ℂ) : Prop :=
  Filter.Tendsto
    (fun lam : ℝ => (twoLevelS Ea Eb Vaa Vbb lam - twoLevelR Ea Eb Vaa Vbb lam Vab
        - (Ea + lam * Vaa + lam ^ 2 * ‖Vab‖ ^ 2 / (Ea - Eb))) / lam ^ 2)
    (nhds 0) (nhds 0)

/-- Griffiths Problem 7.4(c) (statement only): the binomial series
`√(1+z) = Σₖ C(½,k) zᵏ` converges for `|z| < 1`. With `z = 4λ²|V_ab|²/(E_b⁰−E_a⁰)²`
the series of Problem 7.4(b) converges exactly when `|λV_ab/(E_b⁰−E_a⁰)| < ½`. -/
def problem74c_statement : Prop :=
  ∀ z : ℝ, |z| < 1 →
    HasSum (fun k : ℕ => (∏ i ∈ Finset.range k, (1 / 2 - (i : ℝ))) / (k.factorial : ℝ) * z ^ k)
      (Real.sqrt (1 + z))

/-- Griffiths Problem 7.5(a) (statement only): the second-order energies for the
delta bump, `Eₙ² = Σ_{m≠n} |⟨ψₘ⁰|H'|ψₙ⁰⟩|²/(Eₙ⁰−Eₘ⁰)`, sum to
`−2m(α/(πħn))²` for odd `n`. The sum is over `m ≥ 1`. -/
def problem75a_statement (ħ mass α a : ℝ) : Prop :=
  ∀ n : ℕ, Odd n →
    (∑' m : ℕ, if 1 ≤ m ∧ m ≠ n then
        deltaME α a m n ^ 2 / (wellE ħ mass a n - wellE ħ mass a m) else 0)
      = -2 * mass * (α / (π * ħ * n)) ^ 2

/-- Griffiths Problem 7.7(a) (statement only): for the half-well perturbation
`H' = V₀` on `[0,a/2]`, the first-order correction to the ground state has
coefficients `cₘ = V₀∫₀^{a/2} ψₘ⁰ψ₁⁰ dx/(E₁⁰−Eₘ⁰)`, which for `m ≥ 2` equal
`cₘ = V₀ (1/π) [sin((m−1)π/2)/(m−1) − sin((m+1)π/2)/(m+1)] / (E₁⁰−Eₘ⁰)`
(using `∫₀^{a/2} ψₘ⁰ψ₁⁰ dx = (1/π)[…]`, from `ψₘ⁰ψ₁⁰ = (2/a) sin sin` and
`∫₀^{π/2} sin(mθ) sinθ dθ = ½[…]`). The first three nonzero terms are `m = 3, 5, 7`. -/
def problem77a_statement (ħ mass V0 a : ℝ) : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    V0 * (∫ x in (0:ℝ)..(a / 2), wellPsi a m x * wellPsi a 1 x)
        / (wellE ħ mass a 1 - wellE ħ mass a m)
      = V0 * ((1 / π) * (Real.sin ((m - 1 : ℝ) * π / 2) / ((m : ℝ) - 1)
            - Real.sin ((m + 1 : ℝ) * π / 2) / ((m : ℝ) + 1)))
          / (wellE ħ mass a 1 - wellE ħ mass a m)

end Rest

end Griffiths.Ch7
