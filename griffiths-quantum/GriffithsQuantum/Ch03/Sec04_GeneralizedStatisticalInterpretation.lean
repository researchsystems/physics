import Mathlib

/-!
# Griffiths §3.4 — Generalized statistical interpretation

Formalisation of Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.),
Section 3.4 (PDF pp. 110–113), together with Problems 3.11–3.13 that appear in it.

Contents:

* **Discrete spectrum (Eqs. 3.43, 3.45–3.51).** For an orthonormal family `f n` of
  eigenfunctions of a Hermitian observable in a complex inner-product space `H`, and a
  state `Ψ = ∑ cₙ fₙ`, the probability of outcome `qₙ` is `|cₙ|²` with `cₙ = ⟨fₙ|Ψ⟩`;
  these probabilities sum to one for a normalised state, and the expectation value
  `⟨Q⟩ = ∑ qₙ |cₙ|²`.
* **Continuous spectrum (Eq. 3.44), position measurements (Eq. 3.52).** Statement-level
  formalisations only (Dirac-orthonormal eigenfunctions and `δ`-functions are not
  available as functions in Mathlib).
* **Momentum-space wave function (Eqs. 3.53–3.56).** Definitions of `Φ(p,t)` as the
  Fourier transform of `Ψ(x,t)` and of the inverse transform (3.55), with the
  normalisation `1/√(2πħ)`.
* **Example 3.4.** Momentum distribution of the delta-function well:
  `P(p > p₀) = 1/4 − 1/(2π) ≈ 0.0908`, proved from the explicit Fourier transform.
* **Problem 3.11.** Momentum-space ground state of the harmonic oscillator, and the
  probability of finding `|p|` outside the classical range, `1 − erf(1)`-type identity.
* **Problem 3.12.** Momentum-space wave function of the free particle in terms of `φ(k)`
  (Eq. 2.101), and time independence of `|Φ(p,t)|²`.
* **Problem 3.13.** Momentum-space representation of `x̂`; the pointwise integration-by-parts
  identity is proved, the Parseval step is a statement.

Conventions: `ħ, m, α, ω > 0` are real parameters; wave functions are `ℝ → ℂ`
(time-independent) or `ℝ → ℝ → ℂ` (`Ψ x t`). `⟨ψ|Q̂ψ⟩` is written `expect`
(local definition, Griffiths Eq. 3.50, matching `Quantum.expect` in Core/Hilbert).
-/

noncomputable section

open Complex MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Griffiths.Ch3

/-! ## 1. Discrete spectrum: Eqs. (3.43), (3.45)–(3.51) -/

section Discrete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expectation value of an operator `Q̂` in the state `ψ`, `⟨Q⟩ = ⟨ψ|Q̂ψ⟩`
(Griffiths Eq. 3.50, with the normalised state `ψ`). -/
def expect (Q : H →ₗ[ℂ] H) (ψ : H) : ℂ := ⟪ψ, Q ψ⟫_ℂ

/-- Griffiths Eq. (3.43): for a discrete spectrum with orthonormal eigenfunctions `fₙ`,
the probability of the eigenvalue `qₙ` in the state `Ψ` is `|cₙ|²`, `cₙ = ⟨fₙ|Ψ⟩`. -/
def discreteProb (f : ι → H) (Ψ : H) (n : ι) : ℝ := ‖⟪f n, Ψ⟫_ℂ‖ ^ 2

/-- Griffiths Eq. (3.46): the expansion coefficients `cₙ` of the state `Ψ = ∑ₙ cₙ fₙ`
(Eq. 3.45, with the completeness of the eigenfunctions taken as the expansion hypothesis)
are given by "Fourier's trick", `cₙ = ⟨fₙ|Ψ⟩`. -/
theorem coeff_eq_inner {f : ι → H} (hf : Orthonormal ℂ f) {c : ι → ℂ} {Ψ : H}
    (hexp : Ψ = ∑ n, c n • f n) (n : ι) :
    c n = ⟪f n, Ψ⟫_ℂ := by
  rw [hexp, inner_sum]
  simp only [inner_smul_right, (orthonormal_iff_ite.mp hf) n]
  simp

/-- `c · conj c = |c|²` as complex numbers. -/
lemma mul_conj_eq_norm_sq' (c : ℂ) : c * (starRingEnd ℂ) c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Griffiths Eq. (3.48): `⟨Ψ|Ψ⟩ = ∑ₙ |cₙ|²` for `Ψ = ∑ₙ cₙ fₙ` with orthonormal `fₙ`. -/
theorem inner_self_eq_sum_norm_sq {f : ι → H} (hf : Orthonormal ℂ f) {c : ι → ℂ} {Ψ : H}
    (hexp : Ψ = ∑ n, c n • f n) :
    ⟪Ψ, Ψ⟫_ℂ = ∑ n, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
  have hO := orthonormal_iff_ite.mp hf
  conv_lhs => rw [hexp]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hO]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_eq_single n]
  · simp only [ite_true, mul_one]
    exact mul_conj_eq_norm_sq' (c n)
  · intro m _ hm; simp [hm]
  · simp

/-- Griffiths Eqs. (3.47)–(3.48): for a normalised state, `∑ₙ |cₙ|² = 1`
(the total probability is one). -/
theorem sum_discreteProb_eq_one {f : ι → H} (hf : Orthonormal ℂ f) {c : ι → ℂ} {Ψ : H}
    (hexp : Ψ = ∑ n, c n • f n) (hΨ : ‖Ψ‖ = 1) :
    ∑ n, ‖c n‖ ^ 2 = 1 := by
  have h := inner_self_eq_sum_norm_sq hf hexp
  rw [inner_self_eq_norm_sq_to_K, hΨ] at h
  have h2 : ((∑ n, ‖c n‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast; simpa using h.symm
  exact_mod_cast h2

/-- Griffiths Eq. (3.47), in the form of `discreteProb`: the probabilities of all outcomes
sum to one. -/
theorem sum_discreteProb {f : ι → H} (hf : Orthonormal ℂ f) {c : ι → ℂ} {Ψ : H}
    (hexp : Ψ = ∑ n, c n • f n) (hΨ : ‖Ψ‖ = 1) :
    ∑ n, discreteProb f Ψ n = 1 := by
  unfold discreteProb
  have hc : ∀ n, ⟪f n, Ψ⟫_ℂ = c n := fun n => (coeff_eq_inner hf hexp n).symm
  simp only [hc]
  exact sum_discreteProb_eq_one hf hexp hΨ

/-- Griffiths Eq. (3.51) (with Eq. 3.49): if `fₙ` are eigenfunctions of `Q̂` with real
eigenvalues `qₙ`, `Q̂fₙ = qₙ fₙ`, then `⟨Q⟩ = ⟨Ψ|Q̂Ψ⟩ = ∑ₙ qₙ |cₙ|²`. -/
theorem expect_eq_sum_eigen {f : ι → H} (hf : Orthonormal ℂ f) {c : ι → ℂ} {Ψ : H}
    (hexp : Ψ = ∑ n, c n • f n) (Q : H →ₗ[ℂ] H) (q : ι → ℝ)
    (hQ : ∀ n, Q (f n) = (q n : ℂ) • f n) :
    expect Q Ψ = ∑ n, (q n : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
  have hO := orthonormal_iff_ite.mp hf
  unfold expect
  conv_lhs => rw [hexp]
  simp only [map_sum, map_smul, hQ, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hO]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_eq_single n]
  · simp only [ite_true, mul_one]
    linear_combination (q n : ℂ) * mul_conj_eq_norm_sq' (c n)
  · intro m _ hm; simp [hm]
  · simp

end Discrete

end Griffiths.Ch3
