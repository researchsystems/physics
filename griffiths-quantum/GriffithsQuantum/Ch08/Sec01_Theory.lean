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

/-! ### Gaussian integrals (helpers for Examples 8.1, 8.2 and Problems 8.1, 8.4, 8.5) -/

/-- Half-line Gaussian moment: `∫₀^∞ xⁿ e^{-cx²} dx = c^{-(n+1)/2} Γ((n+1)/2)/2`. -/
theorem gauss_half_moment (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0:ℝ), x ^ n * Real.exp (-c * x ^ 2)
      = c ^ (-((n:ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((n:ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n:ℝ)) (b := c) two_pos
    (by have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith) hc
  simpa only [Real.rpow_natCast, Real.rpow_two] using h

/-- An even function integrates over `ℝ` to twice its half-line integral. -/
theorem integral_real_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) :
    ∫ x, f x = 2 * ∫ x in Ioi (0:ℝ), f x := by
  have h : ∫ x, f x = ∫ x, f |x| := by
    congr 1
    funext x
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, hf]
  rw [h]
  exact integral_comp_abs

theorem gamma_three_halves : Real.Gamma (3/2 : ℝ) = Real.sqrt π / 2 := by
  have h : (3/2 : ℝ) = 1/2 + 1 := by norm_num
  rw [h, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

theorem gamma_five_halves : Real.Gamma (5/2 : ℝ) = 3 * Real.sqrt π / 4 := by
  have h : (5/2 : ℝ) = 3/2 + 1 := by norm_num
  rw [h, Real.Gamma_add_one (by norm_num), gamma_three_halves]
  ring

/-- Griffiths Eq. (2.xx)-type Gaussian moment `∫ x² e^{-cx²} dx = (1/2c)√(π/c)`
(used in Example 8.1 and Problem 8.4(b)). -/
theorem gauss_second_moment {c : ℝ} (hc : 0 < c) :
    ∫ x, x ^ 2 * Real.exp (-c * x ^ 2) = (1 / (2 * c)) * Real.sqrt (π / c) := by
  have hev : ∀ x : ℝ, (-x) ^ 2 * Real.exp (-c * (-x) ^ 2) = x ^ 2 * Real.exp (-c * x ^ 2) := by
    intro x; simp
  rw [integral_real_of_even (f := fun x : ℝ => x ^ 2 * Real.exp (-c * x ^ 2)) hev,
    gauss_half_moment 2 hc]
  have hg : Real.Gamma ((((2:ℕ):ℝ)+1)/2) = Real.sqrt π / 2 := by
    rw [show (((2:ℕ):ℝ)+1)/2 = 3/2 by norm_num]; exact gamma_three_halves
  rw [hg]
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ c = s ^ 2 :=
    ⟨Real.sqrt c, Real.sqrt_pos.2 hc, (Real.sq_sqrt hc.le).symm⟩
  have hpow : ∀ r : ℝ, (s ^ 2) ^ r = s ^ (2 * r) := by
    intro r; rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]; norm_num
  rw [hpow, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hs.le]
  rw [show 2 * (-(((2:ℕ):ℝ)+1)/2) = ((-3 : ℤ) : ℝ) by push_cast; norm_num, Real.rpow_intCast]
  simp only [zpow_neg, zpow_ofNat]
  field_simp

/-- Gaussian fourth moment `∫ x⁴ e^{-cx²} dx = (3/4c²)√(π/c)`. -/
theorem gauss_fourth_moment {c : ℝ} (hc : 0 < c) :
    ∫ x, x ^ 4 * Real.exp (-c * x ^ 2) = (3 / (4 * c ^ 2)) * Real.sqrt (π / c) := by
  have hev : ∀ x : ℝ, (-x) ^ 4 * Real.exp (-c * (-x) ^ 2) = x ^ 4 * Real.exp (-c * x ^ 2) := by
    intro x; simp only [neg_sq, Even.neg_pow (by decide : Even 4)]
  rw [integral_real_of_even (f := fun x : ℝ => x ^ 4 * Real.exp (-c * x ^ 2)) hev,
    gauss_half_moment 4 hc]
  have hg : Real.Gamma ((((4:ℕ):ℝ)+1)/2) = 3 * Real.sqrt π / 4 := by
    rw [show (((4:ℕ):ℝ)+1)/2 = 5/2 by norm_num]; exact gamma_five_halves
  rw [hg]
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ c = s ^ 2 :=
    ⟨Real.sqrt c, Real.sqrt_pos.2 hc, (Real.sq_sqrt hc.le).symm⟩
  have hpow : ∀ r : ℝ, (s ^ 2) ^ r = s ^ (2 * r) := by
    intro r; rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]; norm_num
  rw [hpow, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hs.le]
  rw [show 2 * (-(((4:ℕ):ℝ)+1)/2) = ((-5 : ℤ) : ℝ) by push_cast; norm_num, Real.rpow_intCast]
  simp only [zpow_neg, zpow_ofNat]
  field_simp

/-- `∫ |x| e^{-cx²} dx = 1/c` (used in Problem 8.1(a)). -/
theorem gauss_abs_moment {c : ℝ} (hc : 0 < c) :
    ∫ x, |x| * Real.exp (-c * x ^ 2) = 1 / c := by
  have hev : ∀ x : ℝ, |-x| * Real.exp (-c * (-x) ^ 2) = |x| * Real.exp (-c * x ^ 2) := by
    intro x; simp
  rw [integral_real_of_even (f := fun x : ℝ => |x| * Real.exp (-c * x ^ 2)) hev]
  have h1 : ∫ x in Ioi (0:ℝ), |x| * Real.exp (-c * x ^ 2)
      = ∫ x in Ioi (0:ℝ), x ^ 1 * Real.exp (-c * x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp [abs_of_pos (show (0:ℝ) < x from hx)]
  rw [h1, gauss_half_moment 1 hc]
  have hg : Real.Gamma ((((1:ℕ):ℝ)+1)/2) = 1 := by
    rw [show (((1:ℕ):ℝ)+1)/2 = 1 by norm_num]; exact Real.Gamma_one
  rw [hg]
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ c = s ^ 2 :=
    ⟨Real.sqrt c, Real.sqrt_pos.2 hc, (Real.sq_sqrt hc.le).symm⟩
  have hpow : ∀ r : ℝ, (s ^ 2) ^ r = s ^ (2 * r) := by
    intro r; rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]; norm_num
  rw [hpow]
  rw [show 2 * (-(((1:ℕ):ℝ)+1)/2) = ((-2 : ℤ) : ℝ) by push_cast; norm_num, Real.rpow_intCast]
  simp only [zpow_neg, zpow_ofNat]
  field_simp

/-- Odd integrands integrate to zero over `ℝ`: `∫ x e^{-cx²} dx = 0`. -/
theorem gauss_odd_zero (c : ℝ) : ∫ x, x * Real.exp (-c * x ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x * Real.exp (-c * x ^ 2)) volume
  beta_reduce at h
  have h2 : ∫ x, (-x) * Real.exp (-c * (-x) ^ 2) = -∫ x, x * Real.exp (-c * x ^ 2) := by
    rw [← integral_neg]
    congr 1
    funext x
    rw [neg_sq]
    ring
  linarith

theorem integrable_sq_gauss {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-c * x ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq hc (s := 2) (by norm_num)
  simpa only [Real.rpow_two] using this

theorem integrable_fourth_gauss {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => x ^ 4 * Real.exp (-c * x ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq hc (s := 4) (by norm_num)
  simpa using this

theorem integrable_abs_gauss {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => |x| * Real.exp (-c * x ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq hc (s := 1) (by norm_num)
  simpa using this.abs

/-! ### Example 8.1: gaussian trial function for the harmonic oscillator -/

/-- Griffiths Eq. (8.2): the gaussian trial wave function `ψ(x) = A e^{-bx²}`. -/
def gaussTrial (A b : ℝ) : ℝ → ℝ := fun x => A * Real.exp (-b * x ^ 2)

/-- The first derivative of the gaussian trial function: `ψ' = -2bx ψ`. -/
theorem gaussTrial_hasDerivAt (A b x : ℝ) :
    HasDerivAt (gaussTrial A b) (-(2 * b * x) * gaussTrial A b x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -b * x ^ 2) (-b * (2 * x)) x := by
    have := (hasDerivAt_pow 2 x).const_mul (-b)
    convert this using 1
    norm_num
  have h2 := (h1.exp).const_mul A
  have e : -(2 * b * x) * gaussTrial A b x = A * (Real.exp (-b * x ^ 2) * (-b * (2 * x))) := by
    unfold gaussTrial
    ring
  rw [e]
  exact h2

/-- Griffiths Example 8.1: `ψ'' = (4b²x² − 2b) ψ` for the gaussian trial function. -/
theorem gaussTrial_deriv_deriv (A b x : ℝ) :
    deriv (deriv (gaussTrial A b)) x = (4 * b ^ 2 * x ^ 2 - 2 * b) * gaussTrial A b x := by
  have hfun : deriv (gaussTrial A b) = fun x => -(2 * b * x) * gaussTrial A b x :=
    funext (fun y => (gaussTrial_hasDerivAt A b y).deriv)
  rw [hfun]
  have hf : HasDerivAt (fun x : ℝ => -(2 * b * x)) (-(2 * b)) x := by
    have h := ((hasDerivAt_id x).const_mul (2 * b)).neg
    simp only [mul_one, id] at h
    exact h
  have hm := hf.mul (gaussTrial_hasDerivAt A b x)
  show deriv ((fun x : ℝ => -(2 * b * x)) * gaussTrial A b) x = _
  rw [hm.deriv]
  ring

/-- Pointwise identity `ψ(x)² = A² e^{-2bx²}`. -/
theorem gaussTrial_sq (A b x : ℝ) :
    gaussTrial A b x * gaussTrial A b x = A ^ 2 * Real.exp (-(2 * b) * x ^ 2) := by
  unfold gaussTrial
  rw [show A * Real.exp (-b * x ^ 2) * (A * Real.exp (-b * x ^ 2))
      = A ^ 2 * (Real.exp (-b * x ^ 2) * Real.exp (-b * x ^ 2)) by ring, ← Real.exp_add]
  congr 2
  ring

/-- The normalization integral `∫ψ² dx = A² √(π/2b)`. -/
theorem gaussTrial_norm (A b : ℝ) :
    ∫ x, gaussTrial A b x * gaussTrial A b x = A ^ 2 * Real.sqrt (π / (2 * b)) := by
  simp_rw [gaussTrial_sq]
  rw [integral_const_mul, integral_gaussian]

/-- Griffiths Eq. (8.3): normalization of the gaussian trial function fixes
`A = (2b/π)^{1/4}` (for `A > 0`). -/
theorem example81_normalization (b A : ℝ) (hb : 0 < b) (hA : 0 < A) :
    ∫ x, gaussTrial A b x * gaussTrial A b x = 1 ↔ A = (2 * b / π) ^ ((1:ℝ) / 4) := by
  rw [gaussTrial_norm A b]
  have hq0 : 0 < π / (2 * b) := by positivity
  have hs2 : (Real.sqrt (π / (2 * b))) ^ 2 = π / (2 * b) := Real.sq_sqrt hq0.le
  have ht : 0 < (2 * b / π) ^ ((1:ℝ) / 4) := by positivity
  have ht4 : ((2 * b / π) ^ ((1:ℝ) / 4)) ^ 4 = 2 * b / π := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  constructor
  · intro h
    have h4 : A ^ 4 = ((2 * b / π) ^ ((1:ℝ) / 4)) ^ 4 := by
      rw [ht4]
      have e : (A ^ 2 * Real.sqrt (π / (2 * b))) ^ 2 = A ^ 4 * (π / (2 * b)) := by
        rw [mul_pow, hs2]; ring
      have h1 : A ^ 4 * (π / (2 * b)) = 1 := by rw [← e, h]; norm_num
      field_simp at h1 ⊢
      linarith
    exact (pow_left_inj₀ hA.le ht.le (n := 4) (by norm_num)).mp h4
  · intro h
    have hA4 : A ^ 4 = 2 * b / π := by rw [h, ht4]
    have hy2 : (A ^ 2 * Real.sqrt (π / (2 * b))) ^ 2 = 1 := by
      have e : (A ^ 2 * Real.sqrt (π / (2 * b))) ^ 2 = A ^ 4 * (π / (2 * b)) := by
        rw [mul_pow, hs2]; ring
      rw [e, hA4]
      field_simp
    have hy : 0 ≤ A ^ 2 * Real.sqrt (π / (2 * b)) := by positivity
    exact (pow_left_inj₀ hy zero_le_one (n := 2) (by norm_num)).mp (by rw [hy2]; norm_num)

/-- Griffiths Eq. (8.5)-type kinetic expectation value `⟨T⟩ = -(ħ²/2m)∫ψ ψ'' dx`
for a real trial function `ψ`. -/
def kineticExp (ħ m : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  ∫ x, ψ x * (-(ħ ^ 2 / (2 * m)) * deriv (deriv ψ) x)

/-- Potential energy expectation value `⟨V⟩ = ∫ V(x) ψ(x)² dx`. -/
def potentialExp (V : ℝ → ℝ) (ψ : ℝ → ℝ) : ℝ :=
  ∫ x, ψ x * (V x * ψ x)

/-- Griffiths Eq. (8.5): `⟨T⟩ = ħ²b/2m` for the normalized gaussian trial function. -/
theorem example81_kinetic (ħ m b A : ℝ) (hb : 0 < b)
    (hN : ∫ x, gaussTrial A b x * gaussTrial A b x = 1) :
    kineticExp ħ m (gaussTrial A b) = ħ ^ 2 * b / (2 * m) := by
  rw [gaussTrial_norm A b] at hN
  have h2b : (0:ℝ) < 2 * b := by positivity
  have hf : ∀ x, gaussTrial A b x * (-(ħ ^ 2 / (2 * m)) * deriv (deriv (gaussTrial A b)) x)
      = -(ħ ^ 2 / (2 * m)) * (4 * b ^ 2 * (A ^ 2 * (x ^ 2 * Real.exp (-(2 * b) * x ^ 2)))
        - 2 * b * (A ^ 2 * Real.exp (-(2 * b) * x ^ 2))) := by
    intro x
    rw [gaussTrial_deriv_deriv]
    linear_combination (-(ħ ^ 2 / (2 * m)) * (4 * b ^ 2 * x ^ 2 - 2 * b)) * gaussTrial_sq A b x
  unfold kineticExp
  simp_rw [hf]
  have i1 : Integrable (fun x : ℝ => 4 * b ^ 2 * (A ^ 2 * (x ^ 2 * Real.exp (-(2 * b) * x ^ 2)))) :=
    ((integrable_sq_gauss h2b).const_mul (A ^ 2)).const_mul (4 * b ^ 2)
  have i2 : Integrable (fun x : ℝ => 2 * b * (A ^ 2 * Real.exp (-(2 * b) * x ^ 2))) :=
    ((integrable_exp_neg_mul_sq h2b).const_mul (A ^ 2)).const_mul (2 * b)
  rw [integral_const_mul, integral_sub i1 i2, integral_const_mul, integral_const_mul]
  simp only [integral_const_mul]
  rw [gauss_second_moment h2b, integral_gaussian]
  have key : 4 * b ^ 2 * (A ^ 2 * ((1 / (2 * (2 * b))) * Real.sqrt (π / (2 * b))))
      = b * (A ^ 2 * Real.sqrt (π / (2 * b))) := by
    field_simp
    ring
  rw [key]
  linear_combination (ħ ^ 2 / (2 * m)) * b * hN

/-- Griffiths Eq. (8.6), potential part: `⟨V⟩ = mω²/8b` for `V = ½mω²x²`. -/
theorem example81_potential (m ω b A : ℝ) (hb : 0 < b)
    (hN : ∫ x, gaussTrial A b x * gaussTrial A b x = 1) :
    potentialExp (fun x => 1 / 2 * m * ω ^ 2 * x ^ 2) (gaussTrial A b) = m * ω ^ 2 / (8 * b) := by
  rw [gaussTrial_norm A b] at hN
  have h2b : (0:ℝ) < 2 * b := by positivity
  unfold potentialExp
  have hf : ∀ x, gaussTrial A b x * ((fun x : ℝ => 1 / 2 * m * ω ^ 2 * x ^ 2) x * gaussTrial A b x)
      = (1 / 2 * m * ω ^ 2) * (A ^ 2 * (x ^ 2 * Real.exp (-(2 * b) * x ^ 2))) := by
    intro x
    show gaussTrial A b x * (1 / 2 * m * ω ^ 2 * x ^ 2 * gaussTrial A b x) = _
    linear_combination (1 / 2 * m * ω ^ 2 * x ^ 2) * gaussTrial_sq A b x
  simp_rw [hf]
  rw [integral_const_mul, integral_const_mul, gauss_second_moment h2b]
  linear_combination (m * ω ^ 2 / (8 * b)) * hN

/-- Griffiths Eq. (8.6): the gaussian trial energy `⟨H⟩ = ħ²b/2m + mω²/8b`. -/
theorem example81_energy (ħ m ω b A : ℝ) (hb : 0 < b)
    (hN : ∫ x, gaussTrial A b x * gaussTrial A b x = 1) :
    kineticExp ħ m (gaussTrial A b)
      + potentialExp (fun x => 1 / 2 * m * ω ^ 2 * x ^ 2) (gaussTrial A b)
      = ħ ^ 2 * b / (2 * m) + m * ω ^ 2 / (8 * b) := by
  rw [example81_kinetic ħ m b A hb hN, example81_potential m ω b A hb hN]

/-- Griffiths Eq. (8.7): the minimization of `⟨H⟩(b)`. The trial energy satisfies
`⟨H⟩(b) = ħω/2 + (ħb − mω/2)²/(2mb)`, so it is minimized at `b = mω/2ħ`, where
`⟨H⟩_min = ħω/2`, the exact ground state energy (Eq. 2.62). -/
theorem example81_minimum (ħ m ω b : ℝ) (hm : 0 < m) (hb : 0 < b) :
    ħ ^ 2 * b / (2 * m) + m * ω ^ 2 / (8 * b)
      = ħ * ω / 2 + (ħ * b - m * ω / 2) ^ 2 / (2 * m * b) := by
  field_simp
  ring

theorem example81_min_value (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    ħ ^ 2 * (m * ω / (2 * ħ)) / (2 * m) + m * ω ^ 2 / (8 * (m * ω / (2 * ħ)))
      = ħ * ω / 2 := by
  field_simp
  ring

/-! ### Example 8.2: gaussian trial function for the delta-function potential -/

/-- Sifting property of the Dirac delta, `∫ f(x) δ(x − x₀) dx = f(x₀)`, used in the book
to evaluate `⟨V⟩` for `V = −αδ(x)`. The delta function is not a function, so only this
evaluation rule is recorded. -/
def diracEval (f : ℝ → ℝ) (x₀ : ℝ) : ℝ := f x₀

/-- `⟨V⟩ = −α ∫ ψ(x)² δ(x) dx = −α ψ(0)²` for the potential `V(x) = −αδ(x)`. -/
def deltaExp (α : ℝ) (ψ : ℝ → ℝ) : ℝ := -α * diracEval (fun x => ψ x * ψ x) 0

/-- Griffiths Eq. (8.8) (potential part): for a normalized gaussian trial function,
`A² = √(2b/π)`, hence `⟨V⟩ = −α√(2b/π)`. -/
theorem example82_potential (α b A : ℝ) (hb : 0 < b)
    (hN : ∫ x, gaussTrial A b x * gaussTrial A b x = 1) :
    deltaExp α (gaussTrial A b) = -α * Real.sqrt (2 * b / π) := by
  rw [gaussTrial_norm A b] at hN
  have hS : Real.sqrt (2 * b / π) * Real.sqrt (π / (2 * b)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show 2 * b / π * (π / (2 * b)) = 1 by field_simp]
    exact Real.sqrt_one
  have hS0 : Real.sqrt (π / (2 * b)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hA2 : A ^ 2 = Real.sqrt (2 * b / π) := mul_right_cancel₀ hS0 (hN.trans hS.symm)
  have h0 : gaussTrial A b 0 * gaussTrial A b 0 = A ^ 2 := by
    rw [gaussTrial_sq]; simp
  unfold deltaExp diracEval
  show -α * (gaussTrial A b 0 * gaussTrial A b 0) = _
  rw [h0, hA2]

/-- Griffiths Eq. (8.8): `⟨H⟩ = ħ²b/2m − α√(2b/π)` for the gaussian trial function
and the delta-function potential. -/
theorem example82_energy (ħ m α b A : ℝ) (hb : 0 < b)
    (hN : ∫ x, gaussTrial A b x * gaussTrial A b x = 1) :
    kineticExp ħ m (gaussTrial A b) + deltaExp α (gaussTrial A b)
      = ħ ^ 2 * b / (2 * m) - α * Real.sqrt (2 * b / π) := by
  rw [example81_kinetic ħ m b A hb hN, example82_potential α b A hb hN]
  ring

/-- Elementary minimum of a quadratic `c t² − d t` with `c > 0`: its least value is
`−d²/4c`, attained at `t = d/2c`. -/
theorem quad_min (c d t : ℝ) (hc : 0 < c) : -(d ^ 2 / (4 * c)) ≤ c * t ^ 2 - d * t := by
  have hid : c * t ^ 2 - d * t + d ^ 2 / (4 * c) = c * (t - d / (2 * c)) ^ 2 := by
    field_simp
    ring
  have h := mul_nonneg hc.le (sq_nonneg (t - d / (2 * c)))
  linarith

/-- Griffiths Eq. (8.9), lower bound: for every `b > 0`,
`⟨H⟩(b) = ħ²b/2m − α√(2b/π) ≥ −mα²/(πħ²)`. -/
theorem example82_bound (ħ m α b : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hb : 0 < b) :
    -(m * α ^ 2 / (π * ħ ^ 2)) ≤ ħ ^ 2 * b / (2 * m) - α * Real.sqrt (2 * b / π) := by
  have hk : Real.sqrt (2 * b / π) = Real.sqrt (2 / π) * Real.sqrt b := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have hb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have hk2 : Real.sqrt (2 / π) ^ 2 = 2 / π := Real.sq_sqrt (by positivity)
  have hc : 0 < ħ ^ 2 / (2 * m) := by positivity
  have hq := quad_min (ħ ^ 2 / (2 * m)) (α * Real.sqrt (2 / π)) (Real.sqrt b) hc
  have hval : (α * Real.sqrt (2 / π)) ^ 2 / (4 * (ħ ^ 2 / (2 * m))) = m * α ^ 2 / (π * ħ ^ 2) := by
    rw [mul_pow, hk2]
    field_simp
    ring
  have e : ħ ^ 2 * b / (2 * m) - α * Real.sqrt (2 * b / π)
      = ħ ^ 2 / (2 * m) * Real.sqrt b ^ 2 - α * Real.sqrt (2 / π) * Real.sqrt b := by
    rw [hk, hb2]
    ring
  rw [hval] at hq
  rw [e]
  linarith

/-- The minimizing width of Griffiths Eq. (8.9): `b* = 2m²α²/(πħ⁴)`, at which
`⟨H⟩_min = −mα²/(πħ²)`. -/
theorem example82_min_value (ħ m α : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hα : 0 < α) :
    ħ ^ 2 * (2 * m ^ 2 * α ^ 2 / (π * ħ ^ 4)) / (2 * m)
      - α * Real.sqrt (2 * (2 * m ^ 2 * α ^ 2 / (π * ħ ^ 4)) / π)
      = -(m * α ^ 2 / (π * ħ ^ 2)) := by
  have hk2 : Real.sqrt (2 / π) ^ 2 = 2 / π := Real.sq_sqrt (by positivity)
  have hk0 : 0 ≤ Real.sqrt (2 / π) := Real.sqrt_nonneg _
  have hsplit : ∀ c : ℝ, 0 ≤ c → Real.sqrt (2 * c / π) = Real.sqrt (2 / π) * Real.sqrt c := by
    intro c hc
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [hsplit (2 * m ^ 2 * α ^ 2 / (π * ħ ^ 4)) (by positivity)]
  generalize Real.sqrt (2 / π) = k at hk2 hk0 ⊢
  have hsq : Real.sqrt (2 * m ^ 2 * α ^ 2 / (π * ħ ^ 4)) = m * α * k / ħ ^ 2 := by
    rw [show 2 * m ^ 2 * α ^ 2 / (π * ħ ^ 4) = (m * α * k / ħ ^ 2) ^ 2 by
      rw [div_pow, mul_pow, mul_pow, hk2]
      field_simp]
    exact Real.sqrt_sq (div_nonneg (mul_nonneg (mul_nonneg hm.le hα.le) hk0) (by positivity))
  rw [hsq]
  have e1 : ħ ^ 2 * (2 * m ^ 2 * α ^ 2 / (π * ħ ^ 4)) / (2 * m)
      = m * α ^ 2 * (2 / π) / (2 * ħ ^ 2) := by
    field_simp
  have e2 : α * (k * (m * α * k / ħ ^ 2)) = m * α ^ 2 * k ^ 2 / ħ ^ 2 := by
    field_simp
  rw [e1, e2, hk2]
  field_simp
  ring

/-- The exact ground state energy `−mα²/2ħ²` lies below the trial bound `−mα²/πħ²`
(Griffiths Example 8.2, "somewhat higher than E_gs, since π > 2"). -/
theorem example82_exact_below (ħ m α : ℝ) (hħ : 0 < ħ) (hm : 0 < m) :
    -(m * α ^ 2 / (2 * ħ ^ 2)) ≤ -(m * α ^ 2 / (π * ħ ^ 2)) := by
  have hpi : 2 ≤ π := by linarith [Real.pi_gt_three]
  have h1 : m * α ^ 2 / (π * ħ ^ 2) ≤ m * α ^ 2 / (2 * ħ ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg ħ])
  linarith

/-! ### Example 8.3: triangular trial function for the infinite square well -/

/-- Griffiths Eq. (8.10): the triangular trial wave function for the infinite square well
of width `a`: `ψ = Ax` on `[0, a/2]`, `ψ = A(a − x)` on `[a/2, a]`, and `0` otherwise. -/
def triangleTrial (A a x : ℝ) : ℝ :=
  if x ≤ a / 2 then (if 0 ≤ x then A * x else 0) else (if x ≤ a then A * (a - x) else 0)

theorem triangleTrial_left {A a x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ a / 2) :
    triangleTrial A a x = A * x := by
  unfold triangleTrial
  rw [if_pos h1, if_pos h0]

theorem triangleTrial_mid {A a x : ℝ} (h1 : a / 2 ≤ x) (h2 : x ≤ a) :
    triangleTrial A a x = A * (a - x) := by
  unfold triangleTrial
  by_cases hx : x ≤ a / 2
  · have hxe : x = a / 2 := le_antisymm hx h1
    rw [if_pos hx, if_pos (show 0 ≤ x by linarith)]
    rw [hxe]
    ring
  · rw [if_neg hx, if_pos h2]

theorem triangleTrial_zero (A a : ℝ) (ha : 0 < a) : triangleTrial A a 0 = 0 := by
  rw [triangleTrial_left le_rfl (by linarith)]
  ring

theorem triangleTrial_half (A a : ℝ) (ha : 0 < a) : triangleTrial A a (a / 2) = A * (a / 2) :=
  triangleTrial_left (by linarith) le_rfl

theorem triangleTrial_end (A a : ℝ) (ha : 0 < a) : triangleTrial A a a = 0 := by
  rw [triangleTrial_mid (by linarith) le_rfl]
  ring

/-- Transfer integrability along an equality of functions on `uIcc p q`. -/
theorem intervalIntegrable_of_eqOn {f g : ℝ → ℝ} {p q : ℝ} (hf : IntervalIntegrable f volume p q)
    (h : ∀ x ∈ Set.uIcc p q, g x = f x) : IntervalIntegrable g volume p q := by
  apply hf.congr_ae
  exact ae_restrict_of_forall_mem measurableSet_uIoc
    (fun x hx => (h x (Set.uIoc_subset_uIcc hx)).symm)

/-- Griffiths Eq. (8.11): `∫₀ᵃ ψ² dx = |A|² a³/12` for the triangular trial function
(the wave function vanishes outside the well). -/
theorem triangle_norm (A a : ℝ) (ha : 0 < a) :
    ∫ x in (0:ℝ)..a, triangleTrial A a x ^ 2 = A ^ 2 * a ^ 3 / 12 := by
  have c1 : Continuous fun x : ℝ => (A * x) ^ 2 := by fun_prop
  have c2 : Continuous fun x : ℝ => A ^ 2 * (a - x) ^ 2 := by fun_prop
  have i1 : IntervalIntegrable (fun x => triangleTrial A a x ^ 2) volume 0 (a / 2) := by
    apply intervalIntegrable_of_eqOn (c1.intervalIntegrable 0 (a / 2))
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [triangleTrial_left hx.1 hx.2]
  have i2 : IntervalIntegrable (fun x => triangleTrial A a x ^ 2) volume (a / 2) a := by
    apply intervalIntegrable_of_eqOn (c2.intervalIntegrable (a / 2) a)
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [triangleTrial_mid hx.1 hx.2]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have e1 : ∫ x in (0:ℝ)..a / 2, triangleTrial A a x ^ 2 = ∫ x in (0:ℝ)..a / 2, (A * x) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp only
    rw [triangleTrial_left hx.1 hx.2]
  have e2 : ∫ x in (a / 2)..a, triangleTrial A a x ^ 2
      = ∫ x in (a / 2)..a, A ^ 2 * (a - x) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp only
    rw [triangleTrial_mid hx.1 hx.2]
    ring
  rw [e1, e2]
  have f1 : ∫ x in (0:ℝ)..a / 2, (A * x) ^ 2 = A ^ 2 * (a / 2) ^ 3 / 3 := by
    simp only [mul_pow]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  have f2 : ∫ x in (a / 2)..a, A ^ 2 * (a - x) ^ 2 = A ^ 2 * (a / 2) ^ 3 / 3 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
      (fun y : ℝ => y ^ 2) a, integral_pow]
    ring_nf
  rw [f1, f2]
  ring

/-- Griffiths Eq. (8.11): the normalization `∫ψ² = 1` fixes `A = (2/a)√(3/a)`
(`A = 2√3 / a^{3/2}`). -/
theorem example83_normalization (a A : ℝ) (ha : 0 < a) (hA : 0 < A) :
    ∫ x in (0:ℝ)..a, triangleTrial A a x ^ 2 = 1 ↔ A = 2 / a * Real.sqrt (3 / a) := by
  rw [triangle_norm A a ha]
  have hs : Real.sqrt (3 / a) ^ 2 = 3 / a := Real.sq_sqrt (by positivity)
  have hB : 0 < 2 / a * Real.sqrt (3 / a) := by positivity
  constructor
  · intro h
    apply (pow_left_inj₀ hA.le hB.le (n := 2) (by norm_num)).mp
    rw [mul_pow, div_pow, hs]
    field_simp
    field_simp at h
    linarith
  · intro h
    rw [h, mul_pow, div_pow, hs]
    field_simp
    ring

/-- The derivative of the triangular trial function on `(0, a/2)`: `ψ' = A`. -/
theorem triangleTrial_hasDerivAt_left {A a x : ℝ} (h0 : 0 < x) (h1 : x < a / 2) :
    HasDerivAt (triangleTrial A a) A x := by
  have hev : triangleTrial A a =ᶠ[nhds x] fun y => A * y := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    exact triangleTrial_left hy.1.le hy.2.le
  have h : HasDerivAt (fun y => A * y) A x := by
    simpa using (hasDerivAt_id x).const_mul A
  exact h.congr_of_eventuallyEq hev

/-- The derivative of the triangular trial function on `(a/2, a)`: `ψ' = −A`. -/
theorem triangleTrial_hasDerivAt_right {A a x : ℝ} (h0 : a / 2 < x) (h1 : x < a) :
    HasDerivAt (triangleTrial A a) (-A) x := by
  have hev : triangleTrial A a =ᶠ[nhds x] fun y => A * (a - y) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    exact triangleTrial_mid hy.1.le hy.2.le
  have h : HasDerivAt (fun y => A * (a - y)) (-A) x := by
    simpa using ((hasDerivAt_id x).const_sub a).const_mul A
  exact h.congr_of_eventuallyEq hev

/-- The step function `ψ'` of Figure 8.2: `A` on `[0, a/2)` and `−A` on `(a/2, a]`. -/
def triangleSlope (A a x : ℝ) : ℝ := if x < a / 2 then A else -A

/-- Figure 8.2: away from the kinks at `0`, `a/2`, `a`, the derivative of the triangular
trial function is the step function `triangleSlope`. -/
theorem triangleTrial_hasDerivAt_slope {A a x : ℝ} (h0 : 0 < x) (h1 : x < a)
    (hne : x ≠ a / 2) : HasDerivAt (triangleTrial A a) (triangleSlope A a x) x := by
  unfold triangleSlope
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h]
    exact triangleTrial_hasDerivAt_left h0 h
  · rw [if_neg (not_lt.2 h.le)]
    exact triangleTrial_hasDerivAt_right h h1

/-- Griffiths Eq. (8.14): `⟨T⟩ = (ħ²/2m) ∫ |ψ'|² dx = (ħ²/2m) A² a` for the
triangular trial function. -/
theorem triangle_kinetic (ħ m A a : ℝ) (ha : 0 < a) :
    ħ ^ 2 / (2 * m) * ∫ x in (0:ℝ)..a, triangleSlope A a x ^ 2 = ħ ^ 2 / (2 * m) * A ^ 2 * a := by
  have hsq : ∀ x, triangleSlope A a x ^ 2 = A ^ 2 := by
    intro x
    unfold triangleSlope
    split_ifs <;> ring
  simp_rw [hsq]
  rw [intervalIntegral.integral_const]
  simp
  ring

/-- Griffiths Eq. (8.14) with the normalization of Eq. (8.11): `⟨T⟩ = 6ħ²/(ma²)`. -/
theorem example83_kinetic (ħ m a A : ℝ) (ha : 0 < a) (hm : 0 < m)
    (hN : ∫ x in (0:ℝ)..a, triangleTrial A a x ^ 2 = 1) :
    ħ ^ 2 / (2 * m) * ∫ x in (0:ℝ)..a, triangleSlope A a x ^ 2 = 6 * ħ ^ 2 / (m * a ^ 2) := by
  rw [triangle_kinetic ħ m A a ha]
  rw [triangle_norm A a ha] at hN
  have hA2 : A ^ 2 = 12 / a ^ 3 := by
    field_simp
    field_simp at hN
    linarith
  rw [hA2]
  field_simp
  ring

/-- Griffiths Eq. (8.13): the jump form of `⟨H⟩ = −(ħ²/2m) ∫ ψ ψ'' dx` with
`ψ'' = Aδ(x) − 2Aδ(x − a/2) + Aδ(x − a)` (Eq. 8.12), evaluated by the sifting property. -/
def triangleJumpEnergy (ħ m A a : ℝ) : ℝ :=
  -(ħ ^ 2 / (2 * m)) * (A * diracEval (triangleTrial A a) 0
    - 2 * A * diracEval (triangleTrial A a) (a / 2) + A * diracEval (triangleTrial A a) a)

/-- Griffiths Eq. (8.13): the delta-function evaluation gives `(ħ²/2m) A² a`, i.e.
`6ħ²/(ma²)` for the normalized triangle. -/
theorem example83_jump_energy (ħ m A a : ℝ) (ha : 0 < a) :
    triangleJumpEnergy ħ m A a = ħ ^ 2 / (2 * m) * A ^ 2 * a := by
  unfold triangleJumpEnergy diracEval
  rw [triangleTrial_zero A a ha, triangleTrial_half A a ha, triangleTrial_end A a ha]
  ring

/-- Griffiths Eq. (8.12) (weak form): for a twice-differentiable test function `f` with
continuous second derivative `f2`, `∫ ψ f'' dx = A f(0) − 2A f(a/2) + A f(a)`; i.e.
`ψ'' = Aδ(x) − 2Aδ(x − a/2) + Aδ(x − a)` in the distributional sense. -/
theorem triangle_second_derivative_weak (A a : ℝ) (ha : 0 < a) (f f1 f2 : ℝ → ℝ)
    (hf1 : ∀ x, HasDerivAt f (f1 x) x) (hf2 : ∀ x, HasDerivAt f1 (f2 x) x)
    (hf2c : Continuous f2) :
    ∫ x in (0:ℝ)..a, triangleTrial A a x * f2 x
      = A * f 0 - 2 * A * f (a / 2) + A * f a := by
  have hf1c : Continuous f1 := continuous_iff_continuousAt.2 (fun x => (hf2 x).continuousAt)
  have i1 : IntervalIntegrable (fun x => triangleTrial A a x * f2 x) volume 0 (a / 2) := by
    apply intervalIntegrable_of_eqOn ((by fun_prop : Continuous fun x : ℝ => A * x * f2 x).intervalIntegrable 0 (a / 2))
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [triangleTrial_left hx.1 hx.2]
  have i2 : IntervalIntegrable (fun x => triangleTrial A a x * f2 x) volume (a / 2) a := by
    apply intervalIntegrable_of_eqOn ((by fun_prop : Continuous fun x : ℝ => A * (a - x) * f2 x).intervalIntegrable (a / 2) a)
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [triangleTrial_mid hx.1 hx.2]
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have e1 : ∫ x in (0:ℝ)..a / 2, triangleTrial A a x * f2 x
      = ∫ x in (0:ℝ)..a / 2, A * x * f2 x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp only
    rw [triangleTrial_left hx.1 hx.2]
  have e2 : ∫ x in (a / 2)..a, triangleTrial A a x * f2 x
      = ∫ x in (a / 2)..a, A * (a - x) * f2 x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp only
    rw [triangleTrial_mid hx.1 hx.2]
  rw [e1, e2]
  have p1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := a / 2)
    (u := fun x => A * x) (v := f1) (u' := fun _ => A) (v' := f2)
    (fun x _ => by simpa using (hasDerivAt_id x).const_mul A) (fun x _ => hf2 x)
    intervalIntegrable_const (hf2c.intervalIntegrable _ _)
  have p2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a / 2) (b := a)
    (u := fun x => A * (a - x)) (v := f1) (u' := fun _ => -A) (v' := f2)
    (fun x _ => by simpa using ((hasDerivAt_id x).const_sub a).const_mul A) (fun x _ => hf2 x)
    intervalIntegrable_const (hf2c.intervalIntegrable _ _)
  beta_reduce at p1 p2
  have q1 : ∫ x in (0:ℝ)..a / 2, A * f1 x = A * (f (a / 2) - f 0) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hf1 x) (hf1c.intervalIntegrable _ _)]
  have q2 : ∫ x in (a / 2)..a, -A * f1 x = -A * (f a - f (a / 2)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hf1 x) (hf1c.intervalIntegrable _ _)]
  rw [p1, p2, q1, q2]
  ring

/-- Griffiths Example 8.3: the triangular bound `6ħ²/(ma²)` lies above the exact ground
state energy `E_gs = π²ħ²/(2ma²)` (Eq. 2.30), since `12 > π²`. -/
theorem example83_exact_below (ħ m a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    π ^ 2 * ħ ^ 2 / (2 * m * a ^ 2) ≤ 6 * ħ ^ 2 / (m * a ^ 2) := by
  have hpi : π ^ 2 ≤ 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hden : 0 < m * a ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  nlinarith [sq_nonneg ħ, mul_nonneg (sq_nonneg ħ) (sub_nonneg.2 hpi)]

/-! ### Problem 8.1: gaussian trial functions for `V = α|x|` and `V = αx⁴` -/

/-- Helper: `√(π/2b) · √(2b/π) = 1` for `b > 0`. -/
theorem sqrt_pi_div_mul_sqrt_inv (b : ℝ) (hb : 0 < b) :
    Real.sqrt (π / (2 * b)) * Real.sqrt (2 * b / π) = 1 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hb0 : b ≠ 0 := hb.ne'
  rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ π / (2 * b))]
  rw [show π / (2 * b) * (2 * b / π) = 1 by field_simp]
  simp

/-- Griffiths Eq. (8.3) in closed form: a normalized gaussian trial function has
`A² = √(2b/π)`. -/
theorem gaussTrial_sq_coeff (A b : ℝ) (hb : 0 < b)
    (hN : ∫ x, gaussTrial A b x * gaussTrial A b x = 1) :
    A ^ 2 = Real.sqrt (2 * b / π) := by
  rw [gaussTrial_norm A b] at hN
  calc A ^ 2 = A ^ 2 * (Real.sqrt (π / (2 * b)) * Real.sqrt (2 * b / π)) := by
        rw [sqrt_pi_div_mul_sqrt_inv b hb, mul_one]
    _ = (A ^ 2 * Real.sqrt (π / (2 * b))) * Real.sqrt (2 * b / π) := by ring
    _ = Real.sqrt (2 * b / π) := by rw [hN, one_mul]

/-- Existence of a positive normalized gaussian trial function of width parameter `b`. -/
theorem exists_normalized_gaussTrial (b : ℝ) (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∫ x, gaussTrial A b x * gaussTrial A b x = 1 := by
  refine ⟨Real.sqrt (Real.sqrt (2 * b / π)), ?_, ?_⟩
  · have h : 0 < 2 * b / π := by positivity
    exact Real.sqrt_pos.2 (Real.sqrt_pos.2 h)
  · rw [gaussTrial_norm, Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact (mul_comm _ _).trans (sqrt_pi_div_mul_sqrt_inv b hb)

/-- Griffiths Problem 8.1(a): for the gaussian trial function and `V = α|x|`,
`⟨V⟩ = α A²/(2b)` (the integral `∫|x| e^{-2bx²} dx = 1/(2b)`). -/
theorem problem81a_potential (α b A : ℝ) (hb : 0 < b) :
    potentialExp (fun x => α * |x|) (gaussTrial A b) = α * A ^ 2 / (2 * b) := by
  unfold potentialExp
  have hf : ∀ x, gaussTrial A b x * ((fun x : ℝ => α * |x|) x * gaussTrial A b x)
      = (α * A ^ 2) * (|x| * Real.exp (-(2 * b) * x ^ 2)) := by
    intro x
    have h := gaussTrial_sq A b x
    show gaussTrial A b x * (α * |x| * gaussTrial A b x) = _
    linear_combination (α * |x|) * h
  simp_rw [hf]
  rw [integral_const_mul, gauss_abs_moment (by positivity : (0:ℝ) < 2 * b)]
  ring

/-- Griffiths Problem 8.1(b): for a normalized gaussian trial function and `V = αx⁴`,
`⟨V⟩ = 3α/(16b²)` (from `∫x⁴e^{-2bx²} dx = 3√(π/2b)/(16b²)` and Eq. (8.3)). -/
theorem problem81b_potential (α b A : ℝ) (hb : 0 < b)
    (hN : ∫ x, gaussTrial A b x * gaussTrial A b x = 1) :
    potentialExp (fun x => α * x ^ 4) (gaussTrial A b) = 3 * α / (16 * b ^ 2) := by
  rw [gaussTrial_norm A b] at hN
  unfold potentialExp
  have hf : ∀ x, gaussTrial A b x * ((fun x : ℝ => α * x ^ 4) x * gaussTrial A b x)
      = (α * A ^ 2) * (x ^ 4 * Real.exp (-(2 * b) * x ^ 2)) := by
    intro x
    have h := gaussTrial_sq A b x
    show gaussTrial A b x * (α * x ^ 4 * gaussTrial A b x) = _
    linear_combination (α * x ^ 4) * h
  simp_rw [hf]
  rw [integral_const_mul, gauss_fourth_moment (by positivity : (0:ℝ) < 2 * b)]
  linear_combination (3 * α / (16 * b ^ 2)) * hN

/-- `√(2t²/π) = t√(2/π)` for `t > 0`. -/
theorem sqrt_two_mul_sq_div_pi (t : ℝ) (ht : 0 < t) :
    Real.sqrt (2 * t ^ 2 / π) = t * Real.sqrt (2 / π) := by
  rw [show 2 * t ^ 2 / π = t ^ 2 * (2 / π) by ring, Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq ht.le]

/-- Problem 8.1(a) trial energy in the variable `t = √b`, `b = t²`:
`⟨H⟩ = (ħ²/2m) t² + (α√(2/π)/2)/t`. -/
theorem problem81a_energy_t (ħ m α t : ℝ) (hm : 0 < m) (ht : 0 < t) :
    ħ ^ 2 * t ^ 2 / (2 * m) + α * Real.sqrt (2 * t ^ 2 / π) / (2 * t ^ 2)
      = ħ ^ 2 / (2 * m) * t ^ 2 + (α * Real.sqrt (2 / π) / 2) / t := by
  rw [sqrt_two_mul_sq_div_pi t ht]
  have hm0 : m ≠ 0 := hm.ne'
  have ht0 : t ≠ 0 := ht.ne'
  field_simp

/-- Elementary minimum: for `c, s, t > 0` and `d = 2cs³`, `c t² + d/t ≥ 3c s²`, with
equality at `t = s`. (AM-GM-type step behind Problem 8.1(a).) -/
theorem cube_min (c d s t : ℝ) (hc : 0 < c) (hs : 0 < s) (ht : 0 < t)
    (hd : d = 2 * c * s ^ 3) :
    3 * c * s ^ 2 ≤ c * t ^ 2 + d / t := by
  rw [hd, ← sub_nonneg]
  have key : c * t ^ 2 + 2 * c * s ^ 3 / t - 3 * c * s ^ 2
      = c * (t - s) ^ 2 * (t + 2 * s) / t := by
    field_simp
    ring
  rw [key]
  positivity

/-- Elementary minimum for Problem 8.1(b): for `c, s, b > 0` and `e = cs³/2`,
`c b + e/b² ≥ (3/2) c s`. -/
theorem quart_min (c e s b : ℝ) (hc : 0 < c) (hs : 0 < s) (hb : 0 < b)
    (he : e = c * s ^ 3 / 2) :
    3 / 2 * c * s ≤ c * b + e / b ^ 2 := by
  rw [he, ← sub_nonneg]
  have key : c * b + c * s ^ 3 / 2 / b ^ 2 - 3 / 2 * c * s
      = c * (b - s) ^ 2 * (b + s / 2) / b ^ 2 := by
    field_simp
    ring
  rw [key]
  positivity

/-- Positive real cube root: for `q > 0` there is `s > 0` with `s³ = q`. -/
theorem exists_cube_root_pos (q : ℝ) (hq : 0 < q) : ∃ s : ℝ, 0 < s ∧ s ^ 3 = q := by
  refine ⟨q ^ ((1:ℝ) / 3), by positivity, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
  norm_num

/-- Griffiths Problem 8.1(a) (linear potential `V = α|x|`, gaussian trial function).
For every normalized gaussian trial function the energy is at least `E*`, where
`E*³ = 27ħ²α²/(16πm)`, and `E*` is attained. Combined with Eq. (8.1) this gives the
best gaussian upper bound `E_gs ≤ E*`, i.e. `E* ≈ 0.8129 (ħ²α²/m)^{1/3}`. -/
theorem problem81a_min (ħ m α : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hα : 0 < α) :
    ∃ Emin : ℝ, 0 < Emin ∧ Emin ^ 3 = 27 * ħ ^ 2 * α ^ 2 / (16 * π * m) ∧
      (∀ b A : ℝ, 0 < b → ∫ x, gaussTrial A b x * gaussTrial A b x = 1 →
          Emin ≤ kineticExp ħ m (gaussTrial A b)
            + potentialExp (fun x => α * |x|) (gaussTrial A b)) ∧
      ∃ b A : ℝ, 0 < b ∧ ∫ x, gaussTrial A b x * gaussTrial A b x = 1 ∧
          kineticExp ħ m (gaussTrial A b)
            + potentialExp (fun x => α * |x|) (gaussTrial A b) = Emin := by
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = ħ ^ 2 / (2 * m) := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = α * Real.sqrt (2 / π) / 2 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; positivity
  have hc0 : c ≠ 0 := hc.ne'
  have hd : 0 < d := by
    have : 0 < Real.sqrt (2 / π) := Real.sqrt_pos.2 (by positivity)
    rw [hd_def]; positivity
  have hK2 : Real.sqrt (2 / π) ^ 2 = 2 / π := Real.sq_sqrt (by positivity)
  have hd2 : d ^ 2 = α ^ 2 / (2 * π) := by
    rw [hd_def, div_pow, mul_pow, hK2]
    field_simp
  obtain ⟨s, hs, hs3⟩ := exists_cube_root_pos (d / (2 * c)) (by positivity)
  have hds : d = 2 * c * s ^ 3 := by
    rw [hs3]; field_simp
  refine ⟨3 * c * s ^ 2, by positivity, ?_, ?_, ?_⟩
  · have h1 : (3 * c * s ^ 2) ^ 3 = 27 * c ^ 3 * (s ^ 3) ^ 2 := by ring
    rw [h1, hs3, div_pow, hd2, hc_def]
    field_simp
    ring
  · intro b A hb hN
    obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ b = t ^ 2 :=
      ⟨Real.sqrt b, Real.sqrt_pos.2 hb, (Real.sq_sqrt hb.le).symm⟩
    have hA := gaussTrial_sq_coeff A (t ^ 2) hb hN
    rw [example81_kinetic ħ m (t ^ 2) A hb hN,
      problem81a_potential α (t ^ 2) A (by positivity), hA,
      problem81a_energy_t ħ m α t hm ht, ← hc_def, ← hd_def]
    exact cube_min c d s t hc hs ht hds
  · obtain ⟨A, hA0, hN⟩ := exists_normalized_gaussTrial (s ^ 2) (by positivity)
    refine ⟨s ^ 2, A, by positivity, hN, ?_⟩
    have hA := gaussTrial_sq_coeff A (s ^ 2) (by positivity) hN
    rw [example81_kinetic ħ m (s ^ 2) A (by positivity) hN,
      problem81a_potential α (s ^ 2) A (by positivity), hA,
      problem81a_energy_t ħ m α s hm hs, ← hc_def, ← hd_def, hds]
    field_simp
    ring

/-- Griffiths Problem 8.1(b) (quartic potential `V = αx⁴`, gaussian trial function).
For every normalized gaussian trial function the energy is at least `E*` with
`E*³ = 81ħ⁴α/(256m²)`, i.e. `E* = (3/4)^{4/3}(ħ⁴α/m²)^{1/3} ≈ 0.6813 (ħ⁴α/m²)^{1/3}`,
and `E*` is attained. -/
theorem problem81b_min (ħ m α : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hα : 0 < α) :
    ∃ Emin : ℝ, 0 < Emin ∧ Emin ^ 3 = 81 * ħ ^ 4 * α / (256 * m ^ 2) ∧
      (∀ b A : ℝ, 0 < b → ∫ x, gaussTrial A b x * gaussTrial A b x = 1 →
          Emin ≤ kineticExp ħ m (gaussTrial A b)
            + potentialExp (fun x => α * x ^ 4) (gaussTrial A b)) ∧
      ∃ b A : ℝ, 0 < b ∧ ∫ x, gaussTrial A b x * gaussTrial A b x = 1 ∧
          kineticExp ħ m (gaussTrial A b)
            + potentialExp (fun x => α * x ^ 4) (gaussTrial A b) = Emin := by
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = ħ ^ 2 / (2 * m) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; positivity
  have hc0 : c ≠ 0 := hc.ne'
  obtain ⟨s, hs, hs3⟩ := exists_cube_root_pos (2 * (3 * α / 16) / c) (by positivity)
  have he : 3 * α / 16 = c * s ^ 3 / 2 := by
    rw [hs3]; field_simp
  have hk : ∀ b : ℝ, ħ ^ 2 * b / (2 * m) = c * b := fun b => by rw [hc_def]; ring
  refine ⟨3 / 2 * c * s, by positivity, ?_, ?_, ?_⟩
  · have h1 : (3 / 2 * c * s) ^ 3 = 27 / 8 * c ^ 3 * s ^ 3 := by ring
    rw [h1, hs3, hc_def]
    field_simp
    ring
  · intro b A hb hN
    rw [example81_kinetic ħ m b A hb hN, problem81b_potential α b A hb hN, hk b]
    have hq := quart_min c (3 * α / 16) s b hc hs hb he
    have h2 : 3 * α / (16 * b ^ 2) = (3 * α / 16) / b ^ 2 := by ring
    rw [h2]
    linarith
  · obtain ⟨A, hA0, hN⟩ := exists_normalized_gaussTrial s hs
    refine ⟨s, A, hs, hN, ?_⟩
    rw [example81_kinetic ħ m s A hs hN, problem81b_potential α s A hs hN, hk s]
    have h2 : 3 * α / (16 * s ^ 2) = c * s / 2 := by
      rw [show 3 * α / (16 * s ^ 2) = (3 * α / 16) / s ^ 2 by ring, he]
      field_simp
    rw [h2]
    ring

/-! ### Problem 8.4(b): odd gaussian trial function for the first excited state -/

/-- The odd trial wave function `ψ(x) = A x e^{-bx²}` of Griffiths Problem 8.4(b). -/
def oddTrial (A b : ℝ) : ℝ → ℝ := fun x => A * x * Real.exp (-b * x ^ 2)

/-- First derivative of `A x e^{-bx²}`: `ψ' = A(1 − 2bx²) e^{-bx²}`. -/
theorem oddTrial_hasDerivAt (A b x : ℝ) :
    HasDerivAt (oddTrial A b) (A * (1 - 2 * b * x ^ 2) * Real.exp (-b * x ^ 2)) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-b * y ^ 2))
      (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
    have h1 : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-b * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-b)
    exact h1.exp
  have h2 : HasDerivAt (fun y : ℝ => A * y) A x := by
    simpa using (hasDerivAt_id x).const_mul A
  have h3 := h2.mul he
  unfold oddTrial
  convert h3 using 1
  ring

/-- Second derivative of `A x e^{-bx²}`: `ψ'' = A(4b²x³ − 6bx) e^{-bx²}`. -/
theorem oddTrial_deriv_deriv (A b x : ℝ) :
    deriv (deriv (oddTrial A b)) x = A * (4 * b ^ 2 * x ^ 3 - 6 * b * x) * Real.exp (-b * x ^ 2) := by
  have hfun : deriv (oddTrial A b) = fun y => A * (1 - 2 * b * y ^ 2) * Real.exp (-b * y ^ 2) :=
    funext (fun y => (oddTrial_hasDerivAt A b y).deriv)
  rw [hfun]
  have he : HasDerivAt (fun y : ℝ => Real.exp (-b * y ^ 2))
      (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
    have h1 : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-b * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-b)
    exact h1.exp
  have hp : HasDerivAt (fun y : ℝ => A * (1 - 2 * b * y ^ 2)) (A * (-(2 * b * (2 * x)))) x := by
    have h1 : HasDerivAt (fun y : ℝ => 1 - 2 * b * y ^ 2) (-(2 * b * (2 * x))) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (2 * b)).const_sub 1
    exact h1.const_mul A
  refine (hp.mul he).deriv.trans ?_
  ring

/-- Pointwise: `ψ(x)² = A² x² e^{-2bx²}` for the odd trial function. -/
theorem oddTrial_sq (A b x : ℝ) :
    oddTrial A b x * oddTrial A b x = A ^ 2 * (x ^ 2 * Real.exp (-(2 * b) * x ^ 2)) := by
  unfold oddTrial
  rw [show -(2 * b) * x ^ 2 = -b * x ^ 2 + -b * x ^ 2 by ring, Real.exp_add]
  ring

/-- Normalization integral of the odd trial function:
`∫ψ² dx = A² (1/4b)√(π/2b)`. -/
theorem oddTrial_norm_eq (A b : ℝ) (hb : 0 < b) :
    ∫ x, oddTrial A b x * oddTrial A b x
      = A ^ 2 * ((1 / (2 * (2 * b))) * Real.sqrt (π / (2 * b))) := by
  simp_rw [oddTrial_sq]
  rw [integral_const_mul, gauss_second_moment (by positivity : (0:ℝ) < 2 * b)]

/-- Normalization of Problem 8.4(b) in closed form: `A²√(π/2b) = 4b`. -/
theorem oddTrial_amp (A b : ℝ) (hb : 0 < b)
    (hN : ∫ x, oddTrial A b x * oddTrial A b x = 1) :
    A ^ 2 * Real.sqrt (π / (2 * b)) = 4 * b := by
  rw [oddTrial_norm_eq A b hb] at hN
  have hb0 : b ≠ 0 := hb.ne'
  have h4 : 4 * b * (1 / (2 * (2 * b))) = 1 := by
    field_simp
    norm_num
  linear_combination (4 * b) * hN - (A ^ 2 * Real.sqrt (π / (2 * b))) * h4

/-- Existence of a positive normalized odd trial function of width `b`. -/
theorem exists_normalized_oddTrial (b : ℝ) (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∫ x, oddTrial A b x * oddTrial A b x = 1 := by
  have hs : 0 < Real.sqrt (π / (2 * b)) := Real.sqrt_pos.2 (by positivity)
  refine ⟨Real.sqrt (4 * b / Real.sqrt (π / (2 * b))), Real.sqrt_pos.2 (by positivity), ?_⟩
  rw [oddTrial_norm_eq _ b hb, Real.sq_sqrt (by positivity)]
  have hb0 : b ≠ 0 := hb.ne'
  have hs0 : Real.sqrt (π / (2 * b)) ≠ 0 := hs.ne'
  field_simp
  norm_num

/-- Griffiths Problem 8.4(b): kinetic energy of the odd trial function,
`⟨T⟩ = 3ħ²b/(2m)` for the normalized trial function. -/
theorem problem84b_kinetic (ħ m A b : ℝ) (hm : 0 < m) (hb : 0 < b)
    (hN : ∫ x, oddTrial A b x * oddTrial A b x = 1) :
    kineticExp ħ m (oddTrial A b) = 3 * ħ ^ 2 * b / (2 * m) := by
  have hamp := oddTrial_amp A b hb hN
  have h2b : (0:ℝ) < 2 * b := by positivity
  have hE : ∀ x : ℝ, Real.exp (-b * x ^ 2) * Real.exp (-b * x ^ 2)
      = Real.exp (-(2 * b) * x ^ 2) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    ring
  have hpt : ∀ x : ℝ, oddTrial A b x * (-(ħ ^ 2 / (2 * m)) * deriv (deriv (oddTrial A b)) x)
      = (-(ħ ^ 2 / (2 * m)) * A ^ 2) * (4 * b ^ 2 * (x ^ 4 * Real.exp (-(2 * b) * x ^ 2))
          - 6 * b * (x ^ 2 * Real.exp (-(2 * b) * x ^ 2))) := by
    intro x
    rw [oddTrial_deriv_deriv]
    unfold oddTrial
    linear_combination (-(ħ ^ 2 / (2 * m)) * A ^ 2 * (4 * b ^ 2 * x ^ 4 - 6 * b * x ^ 2)) * hE x
  unfold kineticExp
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_sub ((integrable_fourth_gauss h2b).const_mul (4 * b ^ 2))
      ((integrable_sq_gauss h2b).const_mul (6 * b)),
    integral_const_mul, integral_const_mul, gauss_fourth_moment h2b, gauss_second_moment h2b]
  have hb0 : b ≠ 0 := hb.ne'
  have c1 : 4 * b ^ 2 * (3 / (4 * (2 * b) ^ 2)) = 3 / 4 := by
    field_simp
    ring
  have c2 : 6 * b * (1 / (2 * (2 * b))) = 3 / 2 := by
    field_simp
    ring
  linear_combination (-(ħ ^ 2 / (2 * m)) * A ^ 2 * Real.sqrt (π / (2 * b))) * (c1 - c2)
    + (3 * ħ ^ 2 / (8 * m)) * hamp

/-- Griffiths Problem 8.4(b): potential energy `⟨V⟩ = 3mω²/(8b)` for `V = ½mω²x²`
and the normalized odd trial function. -/
theorem problem84b_potential (m ω A b : ℝ) (hb : 0 < b)
    (hN : ∫ x, oddTrial A b x * oddTrial A b x = 1) :
    potentialExp (fun x => 1 / 2 * m * ω ^ 2 * x ^ 2) (oddTrial A b) = 3 * m * ω ^ 2 / (8 * b) := by
  have hamp := oddTrial_amp A b hb hN
  have h2b : (0:ℝ) < 2 * b := by positivity
  unfold potentialExp
  have hf : ∀ x : ℝ, oddTrial A b x * ((fun x : ℝ => 1 / 2 * m * ω ^ 2 * x ^ 2) x * oddTrial A b x)
      = (1 / 2 * m * ω ^ 2) * (A ^ 2 * (x ^ 4 * Real.exp (-(2 * b) * x ^ 2))) := by
    intro x
    have h := oddTrial_sq A b x
    show oddTrial A b x * (1 / 2 * m * ω ^ 2 * x ^ 2 * oddTrial A b x) = _
    linear_combination (1 / 2 * m * ω ^ 2 * x ^ 2) * h
  simp_rw [hf]
  rw [integral_const_mul, integral_const_mul, gauss_fourth_moment h2b]
  have hb0 : b ≠ 0 := hb.ne'
  have c3 : (1 / 2 * m * ω ^ 2) * (3 / (4 * (2 * b) ^ 2)) * (4 * b) = 3 * m * ω ^ 2 / (8 * b) := by
    field_simp
    ring
  linear_combination ((1 / 2 * m * ω ^ 2) * (3 / (4 * (2 * b) ^ 2))) * hamp + c3

/-- Griffiths Problem 8.4(b): the best bound from the odd trial function
`ψ = A x e^{-bx²}` is `⟨H⟩_min = 3ħω/2`, which is the first excited state energy
`E_fe = (3/2)ħω` of the harmonic oscillator (so the bound is exact). The energy is
`⟨H⟩(b) = 3ħ²b/2m + 3mω²/8b = 3ħω/2 + 3(2ħb − mω)²/(8mb)`, minimized at `b = mω/2ħ`.
(Orthogonality to the even ground state follows from parity, as in Problem 8.4(a).) -/
theorem problem84b_min (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    (∀ b A : ℝ, 0 < b → ∫ x, oddTrial A b x * oddTrial A b x = 1 →
        3 / 2 * ħ * ω ≤ kineticExp ħ m (oddTrial A b)
          + potentialExp (fun x => 1 / 2 * m * ω ^ 2 * x ^ 2) (oddTrial A b)) ∧
    ∃ b A : ℝ, 0 < b ∧ ∫ x, oddTrial A b x * oddTrial A b x = 1 ∧
        kineticExp ħ m (oddTrial A b)
          + potentialExp (fun x => 1 / 2 * m * ω ^ 2 * x ^ 2) (oddTrial A b) = 3 / 2 * ħ * ω := by
  constructor
  · intro b A hb hN
    rw [problem84b_kinetic ħ m A b hm hb hN, problem84b_potential m ω A b hb hN]
    have key : 3 * ħ ^ 2 * b / (2 * m) + 3 * m * ω ^ 2 / (8 * b) - 3 / 2 * ħ * ω
        = 3 * (2 * ħ * b - m * ω) ^ 2 / (8 * m * b) := by
      have hb0 : b ≠ 0 := hb.ne'
      have hm0 : m ≠ 0 := hm.ne'
      field_simp
      ring
    have hnn : 0 ≤ 3 * (2 * ħ * b - m * ω) ^ 2 / (8 * m * b) := by positivity
    linarith
  · have hb : 0 < m * ω / (2 * ħ) := by positivity
    obtain ⟨A, hA0, hN⟩ := exists_normalized_oddTrial (m * ω / (2 * ħ)) hb
    refine ⟨m * ω / (2 * ħ), A, hb, hN, ?_⟩
    rw [problem84b_kinetic ħ m A _ hm hb hN, problem84b_potential m ω A _ hb hN]
    have hħ0 : ħ ≠ 0 := hħ.ne'
    have hm0 : m ≠ 0 := hm.ne'
    have hω0 : ω ≠ 0 := hω.ne'
    field_simp
    ring

/-! ### Problem 8.3: centred triangular trial function for the delta-function well -/

/-- Griffiths Problem 8.3 trial function: the triangle `A(a − |x|)` for `|x| ≤ a` and `0`
otherwise, obtained from the triangular function of Eq. (8.10) (base `2a`) by centring it at
the origin: `ψ(x) = triangleTrial A (2a) (x + a)`. -/
def centredTri (A a x : ℝ) : ℝ := triangleTrial A (2 * a) (x + a)

/-- The triangle vanishes to the left of its base. -/
theorem triangleTrial_of_neg {A L y : ℝ} (hL : 0 < L) (hy : y < 0) :
    triangleTrial A L y = 0 := by
  unfold triangleTrial
  have h1 : y ≤ L / 2 := by linarith
  have h2 : ¬ (0 ≤ y) := not_le.2 hy
  rw [if_pos h1, if_neg h2]

/-- The triangle vanishes to the right of its base. -/
theorem triangleTrial_of_gt {A L y : ℝ} (hL : 0 < L) (hy : L < y) :
    triangleTrial A L y = 0 := by
  unfold triangleTrial
  have h1 : ¬ (y ≤ L / 2) := not_le.2 (by linarith)
  have h2 : ¬ (y ≤ L) := not_le.2 hy
  rw [if_neg h1, if_neg h2]

/-- Explicit form of the centred triangular trial function of Problem 8.3. -/
theorem centredTri_eq (A a x : ℝ) (ha : 0 < a) :
    centredTri A a x = if |x| ≤ a then A * (a - |x|) else 0 := by
  unfold centredTri
  by_cases hin : |x| ≤ a
  · rw [if_pos hin]
    rw [abs_le] at hin
    obtain ⟨hl, hr⟩ := hin
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      rw [triangleTrial_mid (A := A) (a := 2 * a) (x := x + a) (by linarith) (by linarith)]
      ring
    · rw [abs_of_nonpos hx]
      rw [triangleTrial_left (A := A) (a := 2 * a) (x := x + a) (by linarith) (by linarith)]
      ring
  · rw [if_neg hin]
    rcases lt_abs.1 (not_le.1 hin) with h | h
    · exact triangleTrial_of_gt (by positivity) (by linarith)
    · exact triangleTrial_of_neg (by positivity) (by linarith)

/-- `ψ(0) = A a` for the centred triangular trial function. -/
theorem centredTri_zero (A a : ℝ) (ha : 0 < a) : centredTri A a 0 = A * a := by
  unfold centredTri
  rw [zero_add, triangleTrial_left (A := A) (a := 2 * a) (x := a) ha.le (by linarith)]

/-- The centred trial function vanishes to the left of `[-a, a]`. -/
theorem centredTri_of_lt {A a x : ℝ} (ha : 0 < a) (hx : x < -a) : centredTri A a x = 0 := by
  unfold centredTri
  exact triangleTrial_of_neg (by positivity) (by linarith)

/-- The centred trial function vanishes to the right of `[-a, a]`. -/
theorem centredTri_of_gt {A a x : ℝ} (ha : 0 < a) (hx : a < x) : centredTri A a x = 0 := by
  unfold centredTri
  exact triangleTrial_of_gt (by positivity) (by linarith)

/-- The integral over `ℝ` of a function vanishing outside `[p, q]` is the interval integral. -/
theorem integral_eq_interval_of_zero_outside (f : ℝ → ℝ) {p q : ℝ} (hpq : p ≤ q)
    (hf : ∀ x, x < p ∨ q < x → f x = 0) :
    ∫ x, f x = ∫ x in p..q, f x := by
  have h : ∀ x, x ∉ Set.Icc p q → f x = 0 := by
    intro x hx
    apply hf
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    exact hx
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h, intervalIntegral.integral_of_le hpq,
    integral_Icc_eq_integral_Ioc]

/-- Normalization of the centred triangle: `∫ ψ² dx = 2A²a³/3`, from Eq. (8.11) with base `2a`. -/
theorem centredTri_norm (A a : ℝ) (ha : 0 < a) :
    ∫ x, centredTri A a x * centredTri A a x = 2 * A ^ 2 * a ^ 3 / 3 := by
  have hsq : ∀ x, centredTri A a x * centredTri A a x = triangleTrial A (2 * a) (x + a) ^ 2 := by
    intro x
    unfold centredTri
    ring
  have hzero : ∀ y : ℝ, (y < 0 ∨ 2 * a < y) → triangleTrial A (2 * a) y ^ 2 = 0 := by
    intro y hy
    rcases hy with h | h
    · simp [triangleTrial_of_neg (by positivity : (0:ℝ) < 2 * a) h]
    · simp [triangleTrial_of_gt (by positivity : (0:ℝ) < 2 * a) h]
  simp_rw [hsq]
  rw [show (∫ x, triangleTrial A (2 * a) (x + a) ^ 2) = ∫ y, triangleTrial A (2 * a) y ^ 2 from
    integral_add_right_eq_self (fun y => triangleTrial A (2 * a) y ^ 2) a]
  rw [show (∫ y, triangleTrial A (2 * a) y ^ 2) = ∫ y in (0:ℝ)..(2 * a), triangleTrial A (2 * a) y ^ 2
    from integral_eq_interval_of_zero_outside (fun y => triangleTrial A (2 * a) y ^ 2)
      (show (0:ℝ) ≤ 2 * a by linarith) hzero]
  rw [triangle_norm A (2 * a) (by positivity)]
  ring

/-- On `(-a, 0)` the centred trial function has slope `A` (Figure 8.2, shifted). -/
theorem centredTri_hasDerivAt_left {A a x : ℝ} (h0 : -a < x) (h1 : x < 0) :
    HasDerivAt (centredTri A a) A x := by
  have h := HasDerivAt.comp_add_const x a
    (triangleTrial_hasDerivAt_left (A := A) (a := 2 * a) (x := x + a)
      (by linarith) (by linarith))
  exact h

/-- On `(0, a)` the centred trial function has slope `−A`. -/
theorem centredTri_hasDerivAt_right {A a x : ℝ} (h0 : 0 < x) (h1 : x < a) :
    HasDerivAt (centredTri A a) (-A) x := by
  have h := HasDerivAt.comp_add_const x a
    (triangleTrial_hasDerivAt_right (A := A) (a := 2 * a) (x := x + a)
      (by linarith) (by linarith))
  exact h

/-- To the left of `[-a, a]` the centred trial function is locally zero. -/
theorem centredTri_hasDerivAt_zero_left {A a x : ℝ} (ha : 0 < a) (hx : x < -a) :
    HasDerivAt (centredTri A a) 0 x := by
  have hev : centredTri A a =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact centredTri_of_lt ha hy
  exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hev

/-- To the right of `[-a, a]` the centred trial function is locally zero. -/
theorem centredTri_hasDerivAt_zero_right {A a x : ℝ} (ha : 0 < a) (hx : a < x) :
    HasDerivAt (centredTri A a) 0 x := by
  have hev : centredTri A a =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact centredTri_of_gt ha hy
  exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hev

/-- Almost everywhere, `(ψ')² = A²` on `(-a, a)` and `0` outside (Figure 8.2). -/
theorem centredTri_deriv_sq_ae (A a : ℝ) (ha : 0 < a) :
    ∀ᵐ x ∂volume, deriv (centredTri A a) x ^ 2
      = Set.indicator (Set.Ioo (-a) a) (fun _ => A ^ 2) x := by
  have hS : volume ({-a, 0, a} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS] with x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  rcases lt_or_gt_of_ne h1 with hl | hl
  · rw [(centredTri_hasDerivAt_zero_left ha hl).deriv,
      Set.indicator_of_notMem (show x ∉ Set.Ioo (-a) a from fun h => by linarith [h.1])]
    all_goals ring
  rcases lt_or_gt_of_ne h2 with hz | hz
  · rw [(centredTri_hasDerivAt_left hl hz).deriv,
      Set.indicator_of_mem (show x ∈ Set.Ioo (-a) a from ⟨hl, by linarith⟩)]
  rcases lt_or_gt_of_ne h3 with hr | hr
  · rw [(centredTri_hasDerivAt_right hz hr).deriv,
      Set.indicator_of_mem (show x ∈ Set.Ioo (-a) a from ⟨by linarith, hr⟩)]
    all_goals ring
  · rw [(centredTri_hasDerivAt_zero_right ha hr).deriv,
      Set.indicator_of_notMem (show x ∉ Set.Ioo (-a) a from fun h => by linarith [h.2])]
    all_goals ring

/-- Griffiths Eq. (8.14) for the centred trial function: `∫ |ψ'|² dx = 2aA²`. -/
theorem centredTri_kinetic_integral (A a : ℝ) (ha : 0 < a) :
    ∫ x, deriv (centredTri A a) x ^ 2 = 2 * a * A ^ 2 := by
  rw [integral_congr_ae (centredTri_deriv_sq_ae A a ha), integral_indicator measurableSet_Ioo,
    setIntegral_const]
  simp only [Measure.real, Real.volume_Ioo, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (show (0:ℝ) ≤ a - -a by linarith)]
  ring

/-- Kinetic energy in the book's first-derivative form (Eq. 8.14):
`⟨T⟩ = (ħ²/2m) ∫ |ψ'|² dx`. -/
def kineticFirst (ħ m : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  ħ ^ 2 / (2 * m) * ∫ x, deriv ψ x ^ 2

/-- Griffiths Problem 8.3: the trial energy for the centred triangle and `V = −αδ(x)`,
`⟨T⟩ + ⟨V⟩ = ħ²aA²/m − αA²a²`, with `A` the (unnormalized) amplitude. -/
theorem problem83_energy (ħ m α A a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    kineticFirst ħ m (centredTri A a) + deltaExp α (centredTri A a)
      = ħ ^ 2 * a * A ^ 2 / m - α * A ^ 2 * a ^ 2 := by
  simp only [kineticFirst, deltaExp, diracEval]
  rw [centredTri_kinetic_integral A a ha, centredTri_zero A a ha]
  have hm0 : m ≠ 0 := hm.ne'
  field_simp
  ring

/-- Griffiths Problem 8.3 (delta-function well, centred triangular trial function): with the
normalization `A² = 3/(2a³)` (from `∫ψ² = 2A²a³/3 = 1`), the trial energy is
`⟨H⟩(a) = 3ħ²/(2ma²) − 3α/(2a)`. -/
theorem problem83_energy_normalized (ħ m α A a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (hN : ∫ x, centredTri A a x * centredTri A a x = 1) :
    kineticFirst ħ m (centredTri A a) + deltaExp α (centredTri A a)
      = 3 * ħ ^ 2 / (2 * m * a ^ 2) - 3 * α / (2 * a) := by
  rw [centredTri_norm A a ha] at hN
  have hA2 : A ^ 2 = 3 / (2 * a ^ 3) := by
    have ha0 : a ≠ 0 := ha.ne'
    field_simp at hN ⊢
    linarith
  rw [problem83_energy ħ m α A a ha hm, hA2]
  have hm0 : m ≠ 0 := hm.ne'
  have ha0 : a ≠ 0 := ha.ne'
  field_simp

/-- Existence of a positive normalized centred trial function of half-width `a`. -/
theorem exists_normalized_centredTri (a : ℝ) (ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧ ∫ x, centredTri A a x * centredTri A a x = 1 := by
  refine ⟨Real.sqrt (3 / (2 * a ^ 3)), Real.sqrt_pos.2 (by positivity), ?_⟩
  rw [centredTri_norm _ a ha, Real.sq_sqrt (by positivity)]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp

/-- Griffiths Problem 8.3: the best bound from the centred triangular trial function is
`⟨H⟩_min = −3mα²/(8ħ²)`, attained at `a = 2ħ²/(mα)`. This lies above the exact ground
state energy `−mα²/(2ħ²)` (Eq. 2.132), as the variational principle requires. -/
theorem problem83_min (ħ m α : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hα : 0 < α) :
    (∀ a A : ℝ, 0 < a → ∫ x, centredTri A a x * centredTri A a x = 1 →
        -(3 * m * α ^ 2 / (8 * ħ ^ 2))
          ≤ kineticFirst ħ m (centredTri A a) + deltaExp α (centredTri A a)) ∧
    ∃ a A : ℝ, 0 < a ∧ ∫ x, centredTri A a x * centredTri A a x = 1 ∧
        kineticFirst ħ m (centredTri A a) + deltaExp α (centredTri A a)
          = -(3 * m * α ^ 2 / (8 * ħ ^ 2)) := by
  have hħ0 : ħ ≠ 0 := hħ.ne'
  have hm0 : m ≠ 0 := hm.ne'
  have hα0 : α ≠ 0 := hα.ne'
  constructor
  · intro a A ha hN
    rw [problem83_energy_normalized ħ m α A a ha hm hN]
    have key : 3 * ħ ^ 2 / (2 * m * a ^ 2) - 3 * α / (2 * a) + 3 * m * α ^ 2 / (8 * ħ ^ 2)
        = 3 * ħ ^ 2 / (2 * m) * (1 / a - m * α / (2 * ħ ^ 2)) ^ 2 := by
      have ha0 : a ≠ 0 := ha.ne'
      field_simp
      ring
    have hnn : 0 ≤ 3 * ħ ^ 2 / (2 * m) * (1 / a - m * α / (2 * ħ ^ 2)) ^ 2 := by positivity
    linarith
  · have ha : 0 < 2 * ħ ^ 2 / (m * α) := by positivity
    obtain ⟨A, _, hN⟩ := exists_normalized_centredTri (2 * ħ ^ 2 / (m * α)) ha
    refine ⟨2 * ħ ^ 2 / (m * α), A, ha, hN, ?_⟩
    rw [problem83_energy_normalized ħ m α A _ ha hm hN]
    field_simp
    ring

/-! ### Problem 8.5: a trial function of our own devising for the bouncing ball -/

/-- Half-line moments: `∫_{(0,∞)} xⁿ e^{-cx} dx = n!/c^{n+1}` (a Gamma-function integral). -/
theorem halfline_moment (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ x in Set.Ioi (0:ℝ), x ^ n * Real.exp (-c * x) = (n.factorial : ℝ) / c ^ (n + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (n:ℝ)) (b := c) one_pos
    (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) hc
  simp only [Real.rpow_one, Real.rpow_natCast, div_one, one_div_one, one_mul, mul_one] at h
  rw [Real.Gamma_nat_eq_factorial, show -((n:ℝ) + 1) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hc.le, Real.rpow_natCast] at h
  rw [h]
  ring

/-- Integrability of `xⁿ e^{-cx}` on `(0, ∞)`. -/
theorem halfline_integrable (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-c * x)) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n:ℝ)) (b := c)
    (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) one_pos hc
  simpa only [Real.rpow_one, Real.rpow_natCast] using h

/-- An integral over `ℝ` of a function vanishing on `(−∞, 0]` is the integral over `(0, ∞)`. -/
theorem integral_eq_Ioi_of_nonpos (f : ℝ → ℝ) (hf : ∀ x, x ≤ 0 → f x = 0) :
    ∫ x, f x = ∫ x in Set.Ioi (0:ℝ), f x := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h : ¬ (0:ℝ) < x := hx
  exact hf x (not_lt.1 h)

/-- The bouncing-ball trial function `ψ(x) = A x e^{-bx}` for `x > 0`, `0` otherwise
(the wall at `x = 0` forces `ψ = 0` there). -/
def wedgeTrial (A b x : ℝ) : ℝ := if 0 < x then A * x * Real.exp (-b * x) else 0

theorem wedgeTrial_of_nonpos {A b x : ℝ} (hx : x ≤ 0) : wedgeTrial A b x = 0 := by
  unfold wedgeTrial
  rw [if_neg (not_lt.2 hx)]

theorem wedgeTrial_of_pos {A b x : ℝ} (hx : 0 < x) :
    wedgeTrial A b x = A * x * Real.exp (-b * x) := by
  unfold wedgeTrial
  rw [if_pos hx]

/-- Derivative of the wedge trial function on `x > 0`: `ψ' = A(1 − bx) e^{-bx}`. -/
theorem wedgeTrial_hasDerivAt_pos (A b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (wedgeTrial A b) (A * (1 - b * x) * Real.exp (-b * x)) x := by
  have hev : wedgeTrial A b =ᶠ[nhds x] fun y => A * y * Real.exp (-b * y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact wedgeTrial_of_pos (show (0:ℝ) < y from hy)
  have h1 : HasDerivAt (fun y : ℝ => A * y) A x := by
    simpa using (hasDerivAt_id x).const_mul A
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-b * y)) (Real.exp (-b * x) * (-b)) x := by
    simpa using ((hasDerivAt_id x).const_mul (-b)).exp
  have h3 := h1.mul h2
  have h4 : HasDerivAt (fun y : ℝ => A * y * Real.exp (-b * y))
      (A * (1 - b * x) * Real.exp (-b * x)) x := by
    convert h3 using 1
    ring
  exact h4.congr_of_eventuallyEq hev

/-- The wedge trial function is locally zero on `x < 0`. -/
theorem wedgeTrial_hasDerivAt_neg (A b : ℝ) {x : ℝ} (hx : x < 0) :
    HasDerivAt (wedgeTrial A b) 0 x := by
  have hev : wedgeTrial A b =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact wedgeTrial_of_nonpos (le_of_lt hy)
  exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hev

/-- Almost everywhere `(ψ')² = A²(1 − bx)² e^{-2bx}` on `(0, ∞)`, and `0` on `(−∞, 0)`. -/
theorem wedgeTrial_deriv_sq_ae (A b : ℝ) :
    ∀ᵐ x ∂volume, deriv (wedgeTrial A b) x ^ 2
      = Set.indicator (Set.Ioi 0) (fun x => A ^ 2 * ((1 - b * x) ^ 2 * Real.exp (-(2 * b) * x))) x := by
  have hS : volume ({0} : Set ℝ) = 0 := measure_singleton 0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS] with x hx
  simp only [Set.mem_singleton_iff] at hx
  rcases lt_or_gt_of_ne hx with hn | hp
  · rw [(wedgeTrial_hasDerivAt_neg A b hn).deriv,
      Set.indicator_of_notMem (show x ∉ Set.Ioi (0:ℝ) from fun (h : 0 < x) => by linarith)]
    all_goals ring
  · rw [(wedgeTrial_hasDerivAt_pos A b hp).deriv,
      Set.indicator_of_mem (show x ∈ Set.Ioi (0:ℝ) from hp)]
    rw [show -(2 * b) * x = -b * x + -b * x by ring, Real.exp_add]
    ring

/-- Griffiths Eq. (8.14)-type kinetic integral for the wedge trial function:
`∫ |ψ'|² dx = A²/(4b)`. -/
theorem wedge_kinetic_integral (A b : ℝ) (hb : 0 < b) :
    ∫ x, deriv (wedgeTrial A b) x ^ 2 = A ^ 2 / (4 * b) := by
  rw [integral_congr_ae (wedgeTrial_deriv_sq_ae A b), integral_indicator measurableSet_Ioi,
    integral_const_mul]
  have h2b : (0:ℝ) < 2 * b := by positivity
  have hdec : ∀ x : ℝ, (1 - b * x) ^ 2 * Real.exp (-(2 * b) * x)
      = x ^ 0 * Real.exp (-(2 * b) * x) - (2 * b) * (x ^ 1 * Real.exp (-(2 * b) * x))
        + b ^ 2 * (x ^ 2 * Real.exp (-(2 * b) * x)) := fun x => by ring
  have I0 : IntegrableOn (fun x : ℝ => x ^ 0 * Real.exp (-(2 * b) * x)) (Set.Ioi 0) :=
    halfline_integrable 0 h2b
  have I1 : IntegrableOn (fun x : ℝ => x ^ 1 * Real.exp (-(2 * b) * x)) (Set.Ioi 0) :=
    halfline_integrable 1 h2b
  have I2 : IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-(2 * b) * x)) (Set.Ioi 0) :=
    halfline_integrable 2 h2b
  have hA : IntegrableOn (fun x : ℝ => x ^ 0 * Real.exp (-(2 * b) * x)
      - (2 * b) * (x ^ 1 * Real.exp (-(2 * b) * x))) (Set.Ioi 0) :=
    I0.sub (I1.const_mul (2 * b))
  have hB : IntegrableOn (fun x : ℝ => b ^ 2 * (x ^ 2 * Real.exp (-(2 * b) * x))) (Set.Ioi 0) :=
    I2.const_mul (b ^ 2)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => hdec x),
    integral_add hA hB, integral_sub I0 (I1.const_mul (2 * b)), integral_const_mul,
    integral_const_mul, halfline_moment 0 h2b, halfline_moment 1 h2b, halfline_moment 2 h2b]
  simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat]
  have hb0 : b ≠ 0 := hb.ne'
  field_simp
  ring

/-- Norm of the wedge trial function: `∫ ψ² dx = A²/(4b³)`. -/
theorem wedge_norm (A b : ℝ) (hb : 0 < b) :
    ∫ x, wedgeTrial A b x * wedgeTrial A b x = A ^ 2 / (4 * b ^ 3) := by
  rw [integral_eq_Ioi_of_nonpos _ (fun x hx => by simp [wedgeTrial_of_nonpos hx])]
  have hpt : ∀ x ∈ Set.Ioi (0:ℝ),
      wedgeTrial A b x * wedgeTrial A b x = A ^ 2 * (x ^ 2 * Real.exp (-(2 * b) * x)) := by
    intro x hx
    rw [wedgeTrial_of_pos (show (0:ℝ) < x from hx)]
    rw [show -(2 * b) * x = -b * x + -b * x by ring, Real.exp_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    halfline_moment 2 (by positivity : (0:ℝ) < 2 * b)]
  simp only [Nat.factorial, Nat.cast_ofNat]
  ring

/-- Potential energy `⟨V⟩ = 3mgA²/(8b⁴)` of the wedge trial function for `V = mgx`. -/
theorem wedge_potential (m g A b : ℝ) (hb : 0 < b) :
    potentialExp (fun x => m * g * x) (wedgeTrial A b) = 3 * m * g * A ^ 2 / (8 * b ^ 4) := by
  unfold potentialExp
  rw [integral_eq_Ioi_of_nonpos _ (fun x hx => by simp [wedgeTrial_of_nonpos hx])]
  have hE : Real.exp (-b * 0) * Real.exp (-b * 0) = 1 := by simp
  have hpt : ∀ x ∈ Set.Ioi (0:ℝ),
      wedgeTrial A b x * ((fun x : ℝ => m * g * x) x * wedgeTrial A b x)
        = (m * g * A ^ 2) * (x ^ 3 * Real.exp (-(2 * b) * x)) := by
    intro x hx
    have hx0 : (0:ℝ) < x := hx
    rw [wedgeTrial_of_pos hx0]
    beta_reduce
    rw [show -(2 * b) * x = -b * x + -b * x by ring, Real.exp_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    halfline_moment 3 (by positivity : (0:ℝ) < 2 * b)]
  simp only [Nat.factorial, Nat.cast_ofNat]
  ring

/-- Griffiths Problem 8.5 energy functional for the wedge trial function: with the
normalization `A² = 4b³` (from `A²/(4b³) = 1`), `⟨H⟩ = ħ²b²/(2m) + 3mg/(2b)`. -/
theorem problem85_energy (ħ m g A b : ℝ) (hm : 0 < m) (hb : 0 < b)
    (hN : ∫ x, wedgeTrial A b x * wedgeTrial A b x = 1) :
    kineticFirst ħ m (wedgeTrial A b) + potentialExp (fun x => m * g * x) (wedgeTrial A b)
      = ħ ^ 2 / (2 * m) * b ^ 2 + 3 * m * g / (2 * b) := by
  rw [wedge_norm A b hb] at hN
  have hb0 : b ≠ 0 := hb.ne'
  have hA2 : A ^ 2 = 4 * b ^ 3 := by
    field_simp at hN
    linarith
  unfold kineticFirst
  rw [wedge_kinetic_integral A b hb, wedge_potential m g A b hb, hA2]
  have hm0 : m ≠ 0 := hm.ne'
  field_simp
  ring

/-- Existence of a positive normalized wedge trial function of width `b`. -/
theorem exists_normalized_wedge (b : ℝ) (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∫ x, wedgeTrial A b x * wedgeTrial A b x = 1 := by
  refine ⟨Real.sqrt (4 * b ^ 3), Real.sqrt_pos.2 (by positivity), ?_⟩
  rw [wedge_norm _ b hb, Real.sq_sqrt (by positivity)]
  have hb0 : b ≠ 0 := hb.ne'
  field_simp

/-- Griffiths Problem 8.5 (bouncing ball `V = mgx` for `x > 0`, own trial function
`ψ = A x e^{-bx}`): the best upper bound from this family is `E* > 0` with
`E*³ = 243ħ²mg²/32`, i.e. `E* = (3/2)^{5/3}(ħ²mg²)^{1/3} ≈ 1.9655 (ħ²mg²)^{1/3}`. Comparing
with the exact answer `E_gs = 2.33811 (mg²ħ²/2)^{1/3}` (Problem 2.59), i.e.
`E_gs³ = 2.33811³ ħ²mg²/2`, the bound is above the exact value, `E_gs ≤ E*`. -/
theorem problem85_bouncing (ħ m g : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hg : 0 < g) :
    ∃ Emin : ℝ, 0 < Emin ∧ Emin ^ 3 = 243 * ħ ^ 2 * m * g ^ 2 / 32 ∧
      (∀ b A : ℝ, 0 < b → ∫ x, wedgeTrial A b x * wedgeTrial A b x = 1 →
          Emin ≤ kineticFirst ħ m (wedgeTrial A b)
            + potentialExp (fun x => m * g * x) (wedgeTrial A b)) ∧
      (∃ b A : ℝ, 0 < b ∧ ∫ x, wedgeTrial A b x * wedgeTrial A b x = 1 ∧
          kineticFirst ħ m (wedgeTrial A b)
            + potentialExp (fun x => m * g * x) (wedgeTrial A b) = Emin) ∧
      (∀ Eex : ℝ, 0 < Eex → Eex ^ 3 = (2.33811:ℝ) ^ 3 * (ħ ^ 2 * m * g ^ 2 / 2) →
          Eex ≤ Emin) := by
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = ħ ^ 2 / (2 * m) := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = 3 * m * g / 2 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; positivity
  have hd : 0 < d := by rw [hd_def]; positivity
  obtain ⟨s, hs, hs3⟩ := exists_cube_root_pos (d / (2 * c)) (by positivity)
  have hds : d = 2 * c * s ^ 3 := by
    rw [hs3]
    field_simp
  have hE : ∀ b A : ℝ, 0 < b → ∫ x, wedgeTrial A b x * wedgeTrial A b x = 1 →
      kineticFirst ħ m (wedgeTrial A b) + potentialExp (fun x => m * g * x) (wedgeTrial A b)
        = c * b ^ 2 + d / b := by
    intro b A hb hN
    rw [problem85_energy ħ m g A b hm hb hN, hc_def, hd_def]
    have hb0 : b ≠ 0 := hb.ne'
    field_simp
  have hcube : (3 * c * s ^ 2) ^ 3 = 243 * ħ ^ 2 * m * g ^ 2 / 32 := by
    have h1 : (3 * c * s ^ 2) ^ 3 = 27 * c ^ 3 * (s ^ 3) ^ 2 := by ring
    rw [h1, hs3, hc_def, hd_def]
    have hm0 : m ≠ 0 := hm.ne'
    field_simp
    ring
  refine ⟨3 * c * s ^ 2, by positivity, hcube, ?_, ?_, ?_⟩
  · intro b A hb hN
    rw [hE b A hb hN]
    exact cube_min c d s b hc hs hb hds
  · obtain ⟨A, _, hN⟩ := exists_normalized_wedge s hs
    refine ⟨s, A, hs, hN, ?_⟩
    rw [hE s A hs hN, hds]
    have hs0 : s ≠ 0 := hs.ne'
    field_simp
    ring
  · intro Eex hEex hex
    have hX : 0 ≤ ħ ^ 2 * m * g ^ 2 := by positivity
    have hnum : (2.33811:ℝ) ^ 3 / 2 ≤ 243 / 32 := by norm_num
    have hle : Eex ^ 3 ≤ (3 * c * s ^ 2) ^ 3 := by
      rw [hex, hcube]
      nlinarith [mul_le_mul_of_nonneg_right hnum hX]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hle

/-! ### Problem 8.2: Lorentzian trial function for the harmonic oscillator -/

/-- Griffiths Problem 8.2 trial wave function `ψ(x) = A/(x² + b²)`. -/
def lorentzTrial (A b x : ℝ) : ℝ := A / (x ^ 2 + b ^ 2)

theorem lorentzDen_ne (b : ℝ) (hb : 0 < b) (x : ℝ) : x ^ 2 + b ^ 2 ≠ 0 := by positivity

/-- `x ↦ 1/(x² + b²)` is integrable on `ℝ` (scaling of `1/(1+x²)`). -/
theorem integrable_inv_sq_add (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : ℝ => 1 / (x ^ 2 + b ^ 2)) := by
  have h := (integrable_inv_one_add_sq.comp_div hb.ne').const_mul ((b ^ 2)⁻¹)
  refine h.congr (Filter.Eventually.of_forall (fun x => ?_))
  show (b ^ 2)⁻¹ * (1 + (x / b) ^ 2)⁻¹ = 1 / (x ^ 2 + b ^ 2)
  have hb0 : b ≠ 0 := hb.ne'
  have hD : x ^ 2 + b ^ 2 ≠ 0 := lorentzDen_ne b hb x
  have hD' : b ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp <;> ring

/-- Pointwise bound `1/(x²+b²)^(m+1) ≤ (b^{2m})⁻¹ · 1/(x²+b²)`. -/
theorem inv_pow_le (b : ℝ) (hb : 0 < b) (m : ℕ) (x : ℝ) :
    1 / (x ^ 2 + b ^ 2) ^ (m + 1) ≤ (b ^ (2 * m))⁻¹ * (1 / (x ^ 2 + b ^ 2)) := by
  have hD : b ^ 2 ≤ x ^ 2 + b ^ 2 := by nlinarith [sq_nonneg x]
  have hDpos : 0 < x ^ 2 + b ^ 2 := by positivity
  have h1 : b ^ (2 * m) ≤ (x ^ 2 + b ^ 2) ^ m := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hD m
  calc 1 / (x ^ 2 + b ^ 2) ^ (m + 1) = 1 / ((x ^ 2 + b ^ 2) ^ m * (x ^ 2 + b ^ 2)) := by
        rw [pow_succ]
    _ ≤ 1 / (b ^ (2 * m) * (x ^ 2 + b ^ 2)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right h1 hDpos.le)
    _ = (b ^ (2 * m))⁻¹ * (1 / (x ^ 2 + b ^ 2)) := by field_simp

/-- `x ↦ 1/(x²+b²)^(m+1)` is integrable on `ℝ`. -/
theorem integrable_inv_pow_succ (b : ℝ) (hb : 0 < b) (m : ℕ) :
    Integrable (fun x : ℝ => 1 / (x ^ 2 + b ^ 2) ^ (m + 1)) := by
  have hc : Continuous fun x : ℝ => x ^ 2 + b ^ 2 := (continuous_pow 2).add continuous_const
  refine Integrable.mono' ((integrable_inv_sq_add b hb).const_mul ((b ^ (2 * m))⁻¹)) ?_
    (Filter.Eventually.of_forall (fun x => ?_))
  · exact (continuous_const.div (hc.pow (m + 1))
      (fun x => pow_ne_zero _ (lorentzDen_ne b hb x))).aestronglyMeasurable
  · show ‖1 / (x ^ 2 + b ^ 2) ^ (m + 1)‖ ≤ (b ^ (2 * m))⁻¹ * (1 / (x ^ 2 + b ^ 2))
    rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (x ^ 2 + b ^ 2) ^ (m + 1))]
    exact inv_pow_le b hb m x

/-- `x ↦ x/(x²+b²)^(k+2)` is integrable on `ℝ` (bounded by `(1/2b)/(x²+b²)^(k+1)`). -/
theorem integrable_x_div_pow (b : ℝ) (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ => x / (x ^ 2 + b ^ 2) ^ (k + 2)) := by
  have hc : Continuous fun x : ℝ => x ^ 2 + b ^ 2 := (continuous_pow 2).add continuous_const
  refine Integrable.mono' ((integrable_inv_pow_succ b hb k).const_mul (1 / (2 * b))) ?_
    (Filter.Eventually.of_forall (fun x => ?_))
  · exact (continuous_id.div (hc.pow (k + 2))
      (fun x => pow_ne_zero _ (lorentzDen_ne b hb x))).aestronglyMeasurable
  · show ‖x / (x ^ 2 + b ^ 2) ^ (k + 2)‖ ≤ 1 / (2 * b) * (1 / (x ^ 2 + b ^ 2) ^ (k + 1))
    have hsplit : (x ^ 2 + b ^ 2) ^ (k + 2) = (x ^ 2 + b ^ 2) ^ (k + 1) * (x ^ 2 + b ^ 2) :=
      pow_succ _ _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < (x ^ 2 + b ^ 2) ^ (k + 2)),
      hsplit]
    have hP : 0 < (x ^ 2 + b ^ 2) ^ (k + 1) := by positivity
    have hD : 0 < x ^ 2 + b ^ 2 := by positivity
    have key : 1 / (2 * b) * (1 / (x ^ 2 + b ^ 2) ^ (k + 1))
        - |x| / ((x ^ 2 + b ^ 2) ^ (k + 1) * (x ^ 2 + b ^ 2))
        = (x ^ 2 + b ^ 2 - 2 * b * |x|) / (2 * b * ((x ^ 2 + b ^ 2) ^ (k + 1) * (x ^ 2 + b ^ 2))) := by
      field_simp
    have hnum : 0 ≤ x ^ 2 + b ^ 2 - 2 * b * |x| := by
      nlinarith [sq_abs x, sq_nonneg (|x| - b)]
    have hfrac : 0 ≤ (x ^ 2 + b ^ 2 - 2 * b * |x|)
        / (2 * b * ((x ^ 2 + b ^ 2) ^ (k + 1) * (x ^ 2 + b ^ 2))) :=
      div_nonneg hnum (by positivity)
    linarith [key, hfrac]

/-- `∫ dx/(x²+b²) = π/b` (base case, via `arctan(x/b)/b`). -/
theorem int_inv_sq_add (b : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, 1 / (x ^ 2 + b ^ 2) = π / b := by
  have hb0 : b ≠ 0 := hb.ne'
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => Real.arctan (y / b) / b) (1 / (x ^ 2 + b ^ 2)) x := by
    intro x
    have h := ((hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id' x).div_const b)).div_const b
    refine h.congr_deriv ?_
    have hD : x ^ 2 + b ^ 2 ≠ 0 := lorentzDen_ne b hb x
    have hD' : b ^ 2 + x ^ 2 ≠ 0 := by positivity
    have hD'' : 1 + (x / b) ^ 2 ≠ 0 := by positivity
    field_simp <;> ring
  have htop : Filter.Tendsto (fun y : ℝ => Real.arctan (y / b) / b) Filter.atTop
      (nhds (π / 2 / b)) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
      (Filter.tendsto_id.atTop_div_const hb)).div_const b
  have hbot : Filter.Tendsto (fun y : ℝ => Real.arctan (y / b) / b) Filter.atBot
      (nhds (-(π / 2) / b)) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).comp
      (Filter.tendsto_id.atBot_div_const hb)).div_const b
  rw [integral_of_hasDerivAt_of_tendsto hderiv (integrable_inv_sq_add b hb) hbot htop]
  ring

/-- Derivative of `x/(2b²(x²+b²)) + arctan(x/b)/(2b³)` equals `1/(x²+b²)²`. -/
theorem hasDerivAt_antideriv_sq (b x : ℝ) (hb : 0 < b) :
    HasDerivAt (fun y : ℝ => y / (2 * b ^ 2 * (y ^ 2 + b ^ 2)) + Real.arctan (y / b) / (2 * b ^ 3))
      (1 / (x ^ 2 + b ^ 2) ^ 2) x := by
  have hb0 : b ≠ 0 := hb.ne'
  have hg : HasDerivAt (fun y : ℝ => 2 * b ^ 2 * (y ^ 2 + b ^ 2)) (2 * b ^ 2 * (2 * x)) x := by
    have := ((hasDerivAt_pow 2 x).add_const (b ^ 2)).const_mul (2 * b ^ 2)
    simpa using this
  have hne : 2 * b ^ 2 * (x ^ 2 + b ^ 2) ≠ 0 := by positivity
  have hr := (hasDerivAt_id' x).div hg hne
  have ha := ((hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id' x).div_const b)).div_const
    (2 * b ^ 3)
  refine (hr.add ha).congr_deriv ?_
  have hD : x ^ 2 + b ^ 2 ≠ 0 := lorentzDen_ne b hb x
  have hD' : b ^ 2 + x ^ 2 ≠ 0 := by positivity
  have hD'' : 1 + (x / b) ^ 2 ≠ 0 := by positivity
  field_simp <;> ring

/-- Limit of `y/(2b²(y²+b²))` at `±∞` is `0`. -/
theorem tendsto_rat_antideriv (b : ℝ) (hb : 0 < b) :
    Filter.Tendsto (fun y : ℝ => y / (2 * b ^ 2 * (y ^ 2 + b ^ 2))) Filter.atTop (nhds 0) := by
  have hT : Filter.Tendsto (fun y : ℝ => y + b ^ 2 / y) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add Filter.tendsto_id
      (Filter.Tendsto.div_atTop tendsto_const_nhds Filter.tendsto_id)
  have hinv : Filter.Tendsto (fun y : ℝ => (2 * b ^ 2)⁻¹ * (y + b ^ 2 / y)⁻¹) Filter.atTop
      (nhds 0) := by
    have h := (hT.inv_tendsto_atTop).const_mul ((2 * b ^ 2)⁻¹)
    rw [mul_zero] at h
    exact h
  refine Filter.Tendsto.congr' ?_ hinv
  refine (Filter.eventually_gt_atTop (0 : ℝ)).mono (fun y hy => ?_)
  have hy0 : y ≠ 0 := hy.ne'
  have hD : y ^ 2 + b ^ 2 ≠ 0 := lorentzDen_ne b hb y
  show (2 * b ^ 2)⁻¹ * (y + b ^ 2 / y)⁻¹ = y / (2 * b ^ 2 * (y ^ 2 + b ^ 2))
  field_simp <;> ring

/-- `∫ dx/(x²+b²)² = π/(2b³)` (via the antiderivative of `hasDerivAt_antideriv_sq`). -/
theorem int_inv_sq_sq (b : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, 1 / (x ^ 2 + b ^ 2) ^ 2 = π / (2 * b ^ 3) := by
  have hf : Integrable (fun x : ℝ => 1 / (x ^ 2 + b ^ 2) ^ 2) := integrable_inv_pow_succ b hb 1
  have hrat_top := tendsto_rat_antideriv b hb
  have hrat_bot : Filter.Tendsto (fun y : ℝ => y / (2 * b ^ 2 * (y ^ 2 + b ^ 2))) Filter.atBot
      (nhds 0) := by
    have h := (hrat_top.comp Filter.tendsto_neg_atBot_atTop).neg
    rw [neg_zero] at h
    refine Filter.Tendsto.congr (fun y => ?_) h
    simp only [Function.comp_apply, neg_sq]
    ring
  have harc_top : Filter.Tendsto (fun y : ℝ => Real.arctan (y / b) / (2 * b ^ 3)) Filter.atTop
      (nhds (π / 2 / (2 * b ^ 3))) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
      (Filter.tendsto_id.atTop_div_const hb)).div_const (2 * b ^ 3)
  have harc_bot : Filter.Tendsto (fun y : ℝ => Real.arctan (y / b) / (2 * b ^ 3)) Filter.atBot
      (nhds (-(π / 2) / (2 * b ^ 3))) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).comp
      (Filter.tendsto_id.atBot_div_const hb)).div_const (2 * b ^ 3)
  rw [integral_of_hasDerivAt_of_tendsto (fun x => hasDerivAt_antideriv_sq b x hb) hf
    (hrat_bot.add harc_bot) (hrat_top.add harc_top)]
  ring

/-- Derivative of `x/(x²+b²)²`: `(1−4)/(x²+b²)² + 4b²/(x²+b²)³`. -/
theorem hasDerivAt_x_div_sq (b x : ℝ) (hb : 0 < b) :
    HasDerivAt (fun y : ℝ => y / (y ^ 2 + b ^ 2) ^ 2)
      ((1 - 4) * (1 / (x ^ 2 + b ^ 2) ^ 2) + (4 * b ^ 2) * (1 / (x ^ 2 + b ^ 2) ^ 3)) x := by
  have hg : HasDerivAt (fun y : ℝ => y ^ 2 + b ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (b ^ 2)
  have hp := hg.pow 2
  have hD : (x ^ 2 + b ^ 2) ^ 2 ≠ 0 := pow_ne_zero _ (lorentzDen_ne b hb x)
  have h := (hasDerivAt_id' x).div hp hD
  refine h.congr_deriv ?_
  have hD' : x ^ 2 + b ^ 2 ≠ 0 := lorentzDen_ne b hb x
  norm_num <;> field_simp <;> ring

/-- Derivative of `x/(x²+b²)³`: `(1−6)/(x²+b²)³ + 6b²/(x²+b²)⁴`. -/
theorem hasDerivAt_x_div_cube (b x : ℝ) (hb : 0 < b) :
    HasDerivAt (fun y : ℝ => y / (y ^ 2 + b ^ 2) ^ 3)
      ((1 - 6) * (1 / (x ^ 2 + b ^ 2) ^ 3) + (6 * b ^ 2) * (1 / (x ^ 2 + b ^ 2) ^ 4)) x := by
  have hg : HasDerivAt (fun y : ℝ => y ^ 2 + b ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (b ^ 2)
  have hp := hg.pow 3
  have hD : (x ^ 2 + b ^ 2) ^ 3 ≠ 0 := pow_ne_zero _ (lorentzDen_ne b hb x)
  have h := (hasDerivAt_id' x).div hp hD
  refine h.congr_deriv ?_
  have hD' : x ^ 2 + b ^ 2 ≠ 0 := lorentzDen_ne b hb x
  norm_num <;> field_simp <;> ring

/-- Recursion `∫ 1/(x²+b²)³ = (3/4b²) ∫ 1/(x²+b²)²` (from `d/dx [x/(x²+b²)²] = 0` integrated). -/
theorem int_inv_cube (b : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, 1 / (x ^ 2 + b ^ 2) ^ 3 = 3 / (4 * b ^ 2) * ∫ x : ℝ, 1 / (x ^ 2 + b ^ 2) ^ 2 := by
  have hf1 : Integrable (fun x : ℝ => (1 - 4) * (1 / (x ^ 2 + b ^ 2) ^ 2)) :=
    (integrable_inv_pow_succ b hb 1).const_mul _
  have hf2 : Integrable (fun x : ℝ => (4 * b ^ 2) * (1 / (x ^ 2 + b ^ 2) ^ 3)) :=
    (integrable_inv_pow_succ b hb 2).const_mul _
  have hsum : Integrable (fun x : ℝ =>
      (1 - 4) * (1 / (x ^ 2 + b ^ 2) ^ 2) + (4 * b ^ 2) * (1 / (x ^ 2 + b ^ 2) ^ 3)) :=
    hf1.add hf2
  have hfx : Integrable (fun x : ℝ => x / (x ^ 2 + b ^ 2) ^ 2) := integrable_x_div_pow b hb 0
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => hasDerivAt_x_div_sq b x hb) hsum hfx
  rw [integral_add hf1 hf2, integral_const_mul, integral_const_mul] at h0
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith

/-- Recursion `∫ 1/(x²+b²)⁴ = (5/6b²) ∫ 1/(x²+b²)³`. -/
theorem int_inv_pow_four (b : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, 1 / (x ^ 2 + b ^ 2) ^ 4 = 5 / (6 * b ^ 2) * ∫ x : ℝ, 1 / (x ^ 2 + b ^ 2) ^ 3 := by
  have hf1 : Integrable (fun x : ℝ => (1 - 6) * (1 / (x ^ 2 + b ^ 2) ^ 3)) :=
    (integrable_inv_pow_succ b hb 2).const_mul _
  have hf2 : Integrable (fun x : ℝ => (6 * b ^ 2) * (1 / (x ^ 2 + b ^ 2) ^ 4)) :=
    (integrable_inv_pow_succ b hb 3).const_mul _
  have hsum : Integrable (fun x : ℝ =>
      (1 - 6) * (1 / (x ^ 2 + b ^ 2) ^ 3) + (6 * b ^ 2) * (1 / (x ^ 2 + b ^ 2) ^ 4)) :=
    hf1.add hf2
  have hfx : Integrable (fun x : ℝ => x / (x ^ 2 + b ^ 2) ^ 3) := integrable_x_div_pow b hb 1
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => hasDerivAt_x_div_cube b x hb) hsum hfx
  rw [integral_add hf1 hf2, integral_const_mul, integral_const_mul] at h0
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith

/-- `∫ 1/(x²+b²)³ = 3π/(8b⁵)`. -/
theorem int_inv_cube_val (b : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, 1 / (x ^ 2 + b ^ 2) ^ 3 = 3 * π / (8 * b ^ 5) := by
  have hb0 : b ≠ 0 := hb.ne'
  rw [int_inv_cube b hb, int_inv_sq_sq b hb]
  field_simp
  ring

/-- `∫ 1/(x²+b²)⁴ = 5π/(16b⁷)`. -/
theorem int_inv_pow_four_val (b : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, 1 / (x ^ 2 + b ^ 2) ^ 4 = 5 * π / (16 * b ^ 7) := by
  have hb0 : b ≠ 0 := hb.ne'
  rw [int_inv_pow_four b hb, int_inv_cube_val b hb]
  field_simp
  ring

/-- Normalization of the Lorentzian trial function: `∫ψ² dx = A² π/(2b³)`. -/
theorem lorentz_norm (A b : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, lorentzTrial A b x * lorentzTrial A b x = A ^ 2 * (π / (2 * b ^ 3)) := by
  have hfun : (fun x : ℝ => lorentzTrial A b x * lorentzTrial A b x)
      = fun x : ℝ => A ^ 2 * (1 / (x ^ 2 + b ^ 2) ^ 2) := by
    funext x
    have hD : x ^ 2 + b ^ 2 ≠ 0 := lorentzDen_ne b hb x
    unfold lorentzTrial
    field_simp <;> ring
  rw [hfun, integral_const_mul, int_inv_sq_sq b hb]

/-- Derivative of the Lorentzian trial function: `ψ' = −2Ax/(x²+b²)²`. -/
theorem lorentz_hasDerivAt (A b x : ℝ) (hb : 0 < b) :
    HasDerivAt (lorentzTrial A b) (-(A * (2 * x)) / (x ^ 2 + b ^ 2) ^ 2) x := by
  have hg : HasDerivAt (fun y : ℝ => y ^ 2 + b ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (b ^ 2)
  have hD : x ^ 2 + b ^ 2 ≠ 0 := lorentzDen_ne b hb x
  have h := (hasDerivAt_const x A).div hg hD
  show HasDerivAt (fun y : ℝ => A / (y ^ 2 + b ^ 2)) _ x
  refine h.congr_deriv ?_
  beta_reduce
  ring

/-- Kinetic integral: `∫ (ψ')² dx = A² π/(4b⁵)`. -/
theorem lorentz_kinetic_integral (A b : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, deriv (lorentzTrial A b) x ^ 2 = A ^ 2 * π / (4 * b ^ 5) := by
  have hfun : (fun x : ℝ => deriv (lorentzTrial A b) x ^ 2)
      = fun x : ℝ => (4 * A ^ 2) * (1 / (x ^ 2 + b ^ 2) ^ 3)
          - (4 * A ^ 2 * b ^ 2) * (1 / (x ^ 2 + b ^ 2) ^ 4) := by
    funext x
    rw [(lorentz_hasDerivAt A b x hb).deriv]
    have hD : x ^ 2 + b ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have h3 : Integrable (fun x : ℝ => (4 * A ^ 2) * (1 / (x ^ 2 + b ^ 2) ^ 3)) :=
    (integrable_inv_pow_succ b hb 2).const_mul _
  have h4 : Integrable (fun x : ℝ => (4 * A ^ 2 * b ^ 2) * (1 / (x ^ 2 + b ^ 2) ^ 4)) :=
    (integrable_inv_pow_succ b hb 3).const_mul _
  rw [hfun, integral_sub h3 h4, integral_const_mul, integral_const_mul, int_inv_cube_val b hb,
    int_inv_pow_four_val b hb]
  have hb0 : b ≠ 0 := hb.ne'
  field_simp
  ring

/-- Potential energy of the Lorentzian trial function for `V = ½mω²x²`:
`⟨V⟩ = ½mω² A² π/(2b)`. -/
theorem lorentz_potential (m ω A b : ℝ) (hb : 0 < b) :
    potentialExp (fun x => 1 / 2 * m * ω ^ 2 * x ^ 2) (lorentzTrial A b)
      = 1 / 2 * m * ω ^ 2 * A ^ 2 * (π / (2 * b)) := by
  have hfun : (fun x : ℝ => lorentzTrial A b x * (1 / 2 * m * ω ^ 2 * x ^ 2 * lorentzTrial A b x))
      = fun x : ℝ => (1 / 2 * m * ω ^ 2 * A ^ 2) * (1 / (x ^ 2 + b ^ 2))
          - (1 / 2 * m * ω ^ 2 * A ^ 2 * b ^ 2) * (1 / (x ^ 2 + b ^ 2) ^ 2) := by
    funext x
    unfold lorentzTrial
    have hD : x ^ 2 + b ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have h1 : Integrable (fun x : ℝ => (1 / 2 * m * ω ^ 2 * A ^ 2) * (1 / (x ^ 2 + b ^ 2))) :=
    (integrable_inv_sq_add b hb).const_mul _
  have h2 : Integrable (fun x : ℝ => (1 / 2 * m * ω ^ 2 * A ^ 2 * b ^ 2) * (1 / (x ^ 2 + b ^ 2) ^ 2)) :=
    (integrable_inv_pow_succ b hb 1).const_mul _
  unfold potentialExp
  show ∫ x : ℝ, lorentzTrial A b x * (1 / 2 * m * ω ^ 2 * x ^ 2 * lorentzTrial A b x) = _
  rw [hfun, integral_sub h1 h2, integral_const_mul, integral_const_mul, int_inv_sq_add b hb,
    int_inv_sq_sq b hb]
  have hb0 : b ≠ 0 := hb.ne'
  field_simp
  ring

/-- Griffiths Problem 8.2: the Lorentzian trial energy with the normalization
`A² = 2b³/π` (from `∫ψ² = A²π/(2b³) = 1`) is `⟨H⟩(b) = ħ²/(4mb²) + mω²b²/2`. -/
theorem problem82_energy (ħ m ω A b : ℝ) (hm : 0 < m) (hb : 0 < b)
    (hN : ∫ x : ℝ, lorentzTrial A b x * lorentzTrial A b x = 1) :
    kineticFirst ħ m (lorentzTrial A b) + potentialExp (fun x => 1 / 2 * m * ω ^ 2 * x ^ 2)
        (lorentzTrial A b)
      = ħ ^ 2 / (4 * m * b ^ 2) + m * ω ^ 2 * b ^ 2 / 2 := by
  rw [lorentz_norm A b hb] at hN
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hb0 : b ≠ 0 := hb.ne'
  have hm0 : m ≠ 0 := hm.ne'
  have hA2 : A ^ 2 = 2 * b ^ 3 / π := by
    rw [eq_div_iff hpi]
    field_simp at hN
    linarith
  unfold kineticFirst
  rw [lorentz_kinetic_integral A b hb, lorentz_potential m ω A b hb, hA2]
  field_simp

/-- Existence of a positive normalized Lorentzian trial function of width `b`. -/
theorem exists_normalized_lorentz (b : ℝ) (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∫ x : ℝ, lorentzTrial A b x * lorentzTrial A b x = 1 := by
  refine ⟨Real.sqrt (2 * b ^ 3 / Real.pi), Real.sqrt_pos.2 (by positivity), ?_⟩
  rw [lorentz_norm _ b hb, Real.sq_sqrt (by positivity)]
  have hb0 : b ≠ 0 := hb.ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp

/-- For a positive energy `E` with `E² = ħ²ω²/2`, the Lorentzian trial family contains
a normalized member whose energy is exactly `E`. -/
theorem problem82_attain (ħ m ω E : ℝ) (hm : 0 < m) (hω : 0 < ω) (hE : 0 < E)
    (hE2 : E ^ 2 = ħ ^ 2 * ω ^ 2 / 2) :
    ∃ b A : ℝ, 0 < b ∧ ∫ x : ℝ, lorentzTrial A b x * lorentzTrial A b x = 1 ∧
      kineticFirst ħ m (lorentzTrial A b)
        + potentialExp (fun x => 1 / 2 * m * ω ^ 2 * x ^ 2) (lorentzTrial A b) = E := by
  have hm0 : m ≠ 0 := hm.ne'
  have hω0 : ω ≠ 0 := hω.ne'
  have hq : 0 < E / (m * ω ^ 2) := by positivity
  have hbpos : 0 < Real.sqrt (E / (m * ω ^ 2)) := Real.sqrt_pos.2 hq
  have hb2 : Real.sqrt (E / (m * ω ^ 2)) ^ 2 = E / (m * ω ^ 2) := Real.sq_sqrt hq.le
  obtain ⟨A, _, hN⟩ := exists_normalized_lorentz _ hbpos
  refine ⟨Real.sqrt (E / (m * ω ^ 2)), A, hbpos, hN, ?_⟩
  rw [problem82_energy ħ m ω A _ hm hbpos hN, hb2]
  have hħ2 : ħ ^ 2 = 2 * E ^ 2 / ω ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hω0), hE2]
    ring
  rw [hħ2]
  field_simp <;> ring

/-- Griffiths Problem 8.2 (harmonic oscillator, Lorentzian trial function `ψ = A/(x²+b²)`):
the best bound from this family is `Emin > 0` with `Emin² = ħ²ω²/2`, i.e.
`Emin = ħω/√2 ≈ 0.707 ħω`, which lies above the exact `E_gs = ħω/2` (Eq. 2.62). -/
theorem problem82_bound (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    ∃ Emin : ℝ, 0 < Emin ∧ Emin ^ 2 = ħ ^ 2 * ω ^ 2 / 2 ∧
      (∀ b A : ℝ, 0 < b → ∫ x : ℝ, lorentzTrial A b x * lorentzTrial A b x = 1 →
          Emin ≤ kineticFirst ħ m (lorentzTrial A b)
            + potentialExp (fun x => 1 / 2 * m * ω ^ 2 * x ^ 2) (lorentzTrial A b)) ∧
      ∃ b A : ℝ, 0 < b ∧ ∫ x : ℝ, lorentzTrial A b x * lorentzTrial A b x = 1 ∧
          kineticFirst ħ m (lorentzTrial A b)
            + potentialExp (fun x => 1 / 2 * m * ω ^ 2 * x ^ 2) (lorentzTrial A b) = Emin := by
  have hħω : 0 < ħ ^ 2 * ω ^ 2 / 2 := by positivity
  have hEpos : 0 < Real.sqrt (ħ ^ 2 * ω ^ 2 / 2) := Real.sqrt_pos.2 hħω
  have hE2 : Real.sqrt (ħ ^ 2 * ω ^ 2 / 2) ^ 2 = ħ ^ 2 * ω ^ 2 / 2 := Real.sq_sqrt hħω.le
  refine ⟨Real.sqrt (ħ ^ 2 * ω ^ 2 / 2), hEpos, hE2, ?_,
    problem82_attain ħ m ω _ hm hω hEpos hE2⟩
  intro b A hb hN
  rw [problem82_energy ħ m ω A b hm hb hN]
  set E := Real.sqrt (ħ ^ 2 * ω ^ 2 / 2) with hEdef
  have hp : 0 < ħ ^ 2 / (4 * m * b ^ 2) := by positivity
  have hq : 0 < m * ω ^ 2 * b ^ 2 / 2 := by positivity
  have hpq : 4 * (ħ ^ 2 / (4 * m * b ^ 2)) * (m * ω ^ 2 * b ^ 2 / 2) = ħ ^ 2 * ω ^ 2 / 2 := by
    have hb0 : b ≠ 0 := hb.ne'
    have hm0 : m ≠ 0 := hm.ne'
    field_simp
  have hsq : E ^ 2 ≤ (ħ ^ 2 / (4 * m * b ^ 2) + m * ω ^ 2 * b ^ 2 / 2) ^ 2 := by
    rw [hE2, ← hpq]
    nlinarith [sq_nonneg (ħ ^ 2 / (4 * m * b ^ 2) - m * ω ^ 2 * b ^ 2 / 2)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

end Griffiths.Ch8
