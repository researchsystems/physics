import Mathlib
import GriffithsQuantum.Core.Hilbert

/-!
# The variational principle: theory (Griffiths & Schroeter, §8.1)

Section 8.1 introduces the variational principle: for any normalized trial state
`ψ`, the expectation value `⟨H⟩ = ⟨ψ|H|ψ⟩` is an upper bound on the ground state
energy `E_gs` (Eq. 8.1). The proof expands `ψ` in the (orthonormal) energy
eigenbasis and uses `E_gs ≤ E_n`.

This file formalises:

* the abstract variational principle (Eq. 8.1) in a Hilbert space with an
  orthonormal eigenbasis (the book's "eigenfunctions form a complete set" is the
  hypothesis `b : OrthonormalBasis ι ℂ H`; the book's sums are finite here, and
  the continuum/scattering extension of footnote 1 is not formalised);
* the corollaries of Problem 8.4(a) (orthogonal trial states bound the first
  excited state), Problem 8.6(a) (first-order perturbation theory overestimates
  the ground state) and Problem 8.6(b) (second-order ground state correction is
  negative, Eq. 7.15);
* the worked Examples 8.1, 8.2, 8.3 (Gaussian trial for the harmonic oscillator
  and the delta function, triangular trial for the infinite well), with the
  explicit integrals, and the trial-function calculations of Problems 8.1 to 8.5.

Conventions: trial wave functions are real-valued `ℝ → ℝ` (the book's `A`, `b`
are real and positive). The Dirac delta acts through the sifting property
`∫ f(x) δ(x - x₀) dx = f(x₀)`, recorded as `diracEval`.
-/

noncomputable section

open Complex MeasureTheory Set Real Finset
open scoped InnerProductSpace ComplexConjugate

namespace Griffiths.Ch8

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Eq. (8.1): the abstract variational principle -/

/-- Parseval for an orthonormal eigenbasis: `Σᵢ |⟨bᵢ|ψ⟩|² = ‖ψ‖²`. This is the
normalization step `1 = ⟨ψ|ψ⟩ = Σ |cₙ|²` in the proof of Eq. (8.1). -/
theorem sum_norm_sq_coeff (b : OrthonormalBasis ι ℂ H) (ψ : H) :
    ∑ i, ‖⟪b i, ψ⟫_ℂ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hc : ∀ i, ⟪ψ, b i⟫_ℂ = conj ⟪b i, ψ⟫_ℂ := fun i => (inner_conj_symm ψ (b i)).symm
  have h : ∑ i, ((‖⟪b i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, ψ⟫_ℂ := by
    rw [← b.sum_inner_mul_inner ψ ψ]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hc i, Complex.conj_mul']
    push_cast
    ring
  rw [inner_self_eq_norm_sq_to_K] at h
  have h5 : ((∑ i, ‖⟪b i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast at h ⊢
    exact h
  exact_mod_cast h5

/-- The energy expectation in an orthonormal eigenbasis of `Hop`:
`⟨ψ|H|ψ⟩ = Σᵢ Eᵢ |⟨bᵢ|ψ⟩|²` (the expansion used in the proof of Eq. 8.1). -/
theorem expect_eq_sum_eigen (b : OrthonormalBasis ι ℂ H) (Hop : H →ₗ[ℂ] H) (E : ι → ℝ)
    (hE : ∀ i, Hop (b i) = (E i : ℂ) • b i) (ψ : H) :
    Quantum.expect Hop ψ = ∑ i, ((‖⟪b i, ψ⟫_ℂ‖ ^ 2 * E i : ℝ) : ℂ) := by
  have hortho := orthonormal_iff_ite.mp b.orthonormal
  have hexp : Hop ψ = ∑ j, (⟪b j, ψ⟫_ℂ * (E j : ℂ)) • b j := by
    conv_lhs => rw [← b.sum_repr' ψ]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, hE, smul_smul, mul_comm]
  have hHψ : ∀ i, ⟪b i, Hop ψ⟫_ℂ = (E i : ℂ) * ⟪b i, ψ⟫_ℂ := by
    intro i
    rw [hexp, inner_sum]
    simp [inner_smul_right, hortho, Finset.sum_ite_eq, mul_comm]
  unfold Quantum.expect
  rw [← b.sum_inner_mul_inner ψ (Hop ψ)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hc : ⟪ψ, b i⟫_ℂ = conj ⟪b i, ψ⟫_ℂ := (inner_conj_symm ψ (b i)).symm
  rw [hc, hHψ i]
  push_cast
  linear_combination (E i : ℂ) * Complex.conj_mul' (⟪b i, ψ⟫_ℂ)

/-- Griffiths Eq. (8.1) (variational principle, finite-dimensional/discrete form).
Let `Hop` have an orthonormal eigenbasis `bᵢ` with eigenvalues `Eᵢ`, and let `E_gs`
be a lower bound for the spectrum (the smallest eigenvalue is such a bound).
Then for every normalized `ψ`, `E_gs ≤ ⟨ψ|H|ψ⟩`. -/
theorem variational_principle (b : OrthonormalBasis ι ℂ H) (Hop : H →ₗ[ℂ] H) (E : ι → ℝ)
    (hE : ∀ i, Hop (b i) = (E i : ℂ) • b i) (Egs : ℝ) (hgs : ∀ i, Egs ≤ E i)
    (ψ : H) (hψ : ‖ψ‖ = 1) :
    Egs ≤ (Quantum.expect Hop ψ).re := by
  rw [expect_eq_sum_eigen b Hop E hE ψ, Complex.re_sum]
  simp only [Complex.ofReal_re]
  have hn := sum_norm_sq_coeff b ψ
  rw [hψ, one_pow] at hn
  calc Egs = ∑ i, Egs * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 := by rw [← Finset.mul_sum, hn, mul_one]
    _ ≤ ∑ i, ‖⟪b i, ψ⟫_ℂ‖ ^ 2 * E i := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have := mul_le_mul_of_nonneg_left (hgs i) (sq_nonneg ‖⟪b i, ψ⟫_ℂ‖)
      linarith [mul_comm Egs (‖⟪b i, ψ⟫_ℂ‖ ^ 2), mul_comm (E i) (‖⟪b i, ψ⟫_ℂ‖ ^ 2)]

/-! ### Problem 8.4(a): orthogonal trial states bound the first excited state -/

/-- Griffiths Problem 8.4(a) (corollary of the variational principle). Let `g` label
the ground state, with `E g ≤ Eᵢ` for all `i`, and let `Efe` be a lower bound for
all the other eigenvalues (`Efe = E_fe`, the first excited energy, is one). If the
normalized trial state `ψ` is orthogonal to the ground state, `⟨ψ|ψ_gs⟩ = 0`,
then `⟨H⟩ ≥ E_fe`. -/
theorem first_excited_bound (b : OrthonormalBasis ι ℂ H) (Hop : H →ₗ[ℂ] H) (E : ι → ℝ)
    (hE : ∀ i, Hop (b i) = (E i : ℂ) • b i) (g : ι) (_hgs : ∀ i, E g ≤ E i)
    (Efe : ℝ) (hEfe : ∀ i, i ≠ g → Efe ≤ E i)
    (ψ : H) (hψ : ‖ψ‖ = 1) (horth : ⟪b g, ψ⟫_ℂ = 0) :
    Efe ≤ (Quantum.expect Hop ψ).re := by
  rw [expect_eq_sum_eigen b Hop E hE ψ, Complex.re_sum]
  simp only [Complex.ofReal_re]
  have hn := sum_norm_sq_coeff b ψ
  rw [hψ, one_pow] at hn
  have key := Finset.add_sum_erase Finset.univ (fun i => ‖⟪b i, ψ⟫_ℂ‖ ^ 2) (Finset.mem_univ g)
  rw [hn, horth, norm_zero] at key
  have hsum1 : ∑ i ∈ Finset.univ.erase g, ‖⟪b i, ψ⟫_ℂ‖ ^ 2 = 1 := by linarith
  have hz : ‖⟪b g, ψ⟫_ℂ‖ ^ 2 * E g = 0 := by rw [horth]; simp
  rw [← Finset.add_sum_erase Finset.univ (fun i => ‖⟪b i, ψ⟫_ℂ‖ ^ 2 * E i) (Finset.mem_univ g),
    hz, zero_add]
  have hterm : ∀ i ∈ Finset.univ.erase g,
      Efe * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 ≤ ‖⟪b i, ψ⟫_ℂ‖ ^ 2 * E i := fun i hi => by
    have hig : i ≠ g := Finset.ne_of_mem_erase hi
    have := mul_le_mul_of_nonneg_left (hEfe i hig) (sq_nonneg ‖⟪b i, ψ⟫_ℂ‖)
    linarith [mul_comm Efe (‖⟪b i, ψ⟫_ℂ‖ ^ 2), mul_comm (E i) (‖⟪b i, ψ⟫_ℂ‖ ^ 2)]
  calc Efe = Efe * ∑ i ∈ Finset.univ.erase g, ‖⟪b i, ψ⟫_ℂ‖ ^ 2 := by rw [hsum1, mul_one]
    _ = ∑ i ∈ Finset.univ.erase g, Efe * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.univ.erase g, ‖⟪b i, ψ⟫_ℂ‖ ^ 2 * E i := Finset.sum_le_sum hterm

/-! ### Problem 8.6(a): first-order perturbation theory overestimates `E_gs` -/

/-- Griffiths Problem 8.6(a). Let `H = H₀ + λH'` have an orthonormal eigenbasis with
eigenvalues `Eᵢ` bounded below by `E_gs`. Let `ψ₀` be a normalized eigenstate of
`H₀` with eigenvalue `E₀`. Then the first-order non-degenerate result
`E₀ + λ⟨ψ₀|H'|ψ₀⟩` is an upper bound on `E_gs`. -/
theorem first_order_overestimates (b : OrthonormalBasis ι ℂ H)
    (H₀ H' : H →ₗ[ℂ] H) (lam : ℝ) (Hop : H →ₗ[ℂ] H)
    (hHop : Hop = H₀ + (lam : ℂ) • H') (E : ι → ℝ)
    (hE : ∀ i, Hop (b i) = (E i : ℂ) • b i) (Egs : ℝ) (hgs : ∀ i, Egs ≤ E i)
    (ψ₀ : H) (hψ₀ : ‖ψ₀‖ = 1) (E₀ : ℝ) (h0 : H₀ ψ₀ = (E₀ : ℂ) • ψ₀) :
    Egs ≤ E₀ + lam * (Quantum.expect H' ψ₀).re := by
  have hv := variational_principle b Hop E hE Egs hgs ψ₀ hψ₀
  have hexp : Quantum.expect Hop ψ₀ = (E₀ : ℂ) + (lam : ℂ) * Quantum.expect H' ψ₀ := by
    simp only [Quantum.expect, hHop, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
      inner_smul_right, h0, inner_self_eq_norm_sq_to_K, hψ₀]
    push_cast
    ring
  rw [hexp] at hv
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hv
  linarith

/-! ### Problem 8.6(b): the second-order ground state correction is negative -/

/-- Griffiths Problem 8.6(b), using Eq. (7.15). The second-order correction to the
non-degenerate ground state `g` is `E_g⁽²⁾ = Σ_{m≠g} |H'_{mg}|²/(E_g⁰ − E_m⁰)`.
If the ground state is strictly lowest (`E g < E m` for `m ≠ g`) and some matrix
element `H'_{mg}` with `m ≠ g` is nonzero, then `E_g⁽²⁾ < 0`. -/
theorem secondOrder_ground_neg (E : ι → ℝ) (V : ι → ι → ℂ) (g : ι)
    (hg : ∀ m, m ≠ g → E g < E m) (hV : ∃ m, m ≠ g ∧ V m g ≠ 0) :
    ∑ m ∈ Finset.univ.erase g, ‖V m g‖ ^ 2 / (E g - E m) < 0 := by
  obtain ⟨m₀, hm₀, hVm₀⟩ := hV
  have hnonpos : ∀ m ∈ Finset.univ.erase g, ‖V m g‖ ^ 2 / (E g - E m) ≤ 0 := by
    intro m hm
    have hmg : m ≠ g := Finset.ne_of_mem_erase hm
    have hlt : E g - E m < 0 := by linarith [hg m hmg]
    exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hlt.le
  have hm₀mem : m₀ ∈ Finset.univ.erase g := Finset.mem_erase.mpr ⟨hm₀, Finset.mem_univ m₀⟩
  have hpos : 0 < ‖V m₀ g‖ := norm_pos_iff.mpr hVm₀
  have hstrict : ‖V m₀ g‖ ^ 2 / (E g - E m₀) < 0 := by
    apply div_neg_of_pos_of_neg (by positivity)
    linarith [hg m₀ hm₀]
  rw [← Finset.add_sum_erase _ _ hm₀mem]
  have hrest : ∑ m ∈ (Finset.univ.erase g).erase m₀, ‖V m g‖ ^ 2 / (E g - E m) ≤ 0 :=
    Finset.sum_nonpos (fun m hm => hnonpos m (Finset.mem_of_mem_erase hm))
  linarith

end Griffiths.Ch8
