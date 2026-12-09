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

/-! ## 2. Continuous spectrum and position measurements: Eqs. (3.44), (3.52) -/

/-- Griffiths Eq. (3.44) (probability density for a continuous spectrum): the probability of a
result in `[a, b]` is `∫ₐᵇ |c(z)|² dz`. Only the definition is formalised here: the Dirac-
orthonormality of the continuum eigenfunctions `f_z` is a distributional statement and the
Parseval normalisation `∫ |c|² = 1` in the continuum is not formalised (statement level). -/
def continuousProb (c : ℝ → ℂ) (a b : ℝ) : ℝ := ∫ z in a..b, ‖c z‖ ^ 2

/-- Griffiths Eq. (3.44): the continuum probability density `|c(z)|²` is nonnegative. -/
theorem continuousProb_nonneg (c : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ continuousProb c a b :=
  intervalIntegral.integral_nonneg hab fun _ _ => by positivity

/-- Griffiths Eq. (3.52) (statement only). The position coefficient
`c(y) = ⟨g_y|Ψ⟩ = ∫ δ(x − y) Ψ(x,t) dx = Ψ(y,t)` follows from the sifting property of the
Dirac delta. A `δ` is not a function in Mathlib, so the sifting property is stated as the
limit of the normalised Gaussian kernels `δ_ε(u) = exp(−u²/ε²)/(ε√π)` for continuous
integrable `Ψ`. -/
def positionCoeff_statement : Prop :=
  ∀ Ψ : ℝ → ℂ, Continuous Ψ → Integrable Ψ → ∀ y : ℝ,
    Tendsto (fun ε : ℝ => ∫ x : ℝ, ((Real.exp (-((x - y) / ε) ^ 2) / (ε * Real.sqrt Real.pi) : ℝ) : ℂ) * Ψ x)
      (𝓝[>] 0) (𝓝 (Ψ y))

/-! ## 3. Momentum-space wave function: Eqs. (3.53)–(3.56) -/

/-- Griffiths Eq. (3.54): the momentum-space wave function
`Φ(p,t) = (1/√(2πħ)) ∫ e^{-ipx/ħ} Ψ(x,t) dx` (the Fourier transform of `Ψ`; the time
argument is suppressed). The integral is only meaningful for integrable `Ψ`. -/
def momentumWF (ħ : ℝ) (Ψ : ℝ → ℂ) (p : ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ) * ∫ x : ℝ, cexp (-(I * ((p : ℂ) * x / ħ))) * Ψ x

/-- Griffiths Eq. (3.55): the position-space wave function
`Ψ(x,t) = (1/√(2πħ)) ∫ e^{ipx/ħ} Φ(p,t) dp` (inverse Fourier transform). -/
def positionWF (ħ : ℝ) (Φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ) * ∫ p : ℝ, cexp (I * ((p : ℂ) * x / ħ)) * Φ p

/-- Griffiths Eq. (3.56): the probability density for a momentum measurement is `|Φ(p,t)|²`. -/
def momentumDensity (ħ : ℝ) (Ψ : ℝ → ℂ) (p : ℝ) : ℝ := ‖momentumWF ħ Ψ p‖ ^ 2

/-- Griffiths Eq. (2.101): free-particle wave function built from `φ(k)`,
`Ψ(x,t) = (1/√(2π)) ∫ φ(k) e^{i(kx − ħk²t/2m)} dk`. -/
def freeParticleWF (φ : ℝ → ℂ) (ħ m : ℝ) (x t : ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    ∫ k : ℝ, φ k * cexp (I * ((k : ℂ) * x - ħ * (k : ℂ) ^ 2 * t / (2 * m)))

/-- Problem 3.12 (answer): the momentum-space wave function of the free particle,
`Φ(p,t) = (1/√ħ) φ(p/ħ) exp(−i p² t/(2mħ))`. -/
def freeParticleMomentumWF (φ : ℝ → ℂ) (ħ m : ℝ) (p t : ℝ) : ℂ :=
  ((1 / Real.sqrt ħ : ℝ) : ℂ) * φ (p / ħ) * cexp (-(I * ((p : ℂ) ^ 2 * t / (2 * m * ħ))))

/-- Problem 3.12, time independence: `|Φ(p,t)|² = |φ(p/ħ)|²/ħ` for every `t`, so
`|Φ(p,t)|²` does not depend on time for the free particle. -/
theorem freeParticle_momentumDensity_eq (φ : ℝ → ℂ) {ħ m : ℝ} (hħ : 0 < ħ) (p t : ℝ) :
    ‖freeParticleMomentumWF φ ħ m p t‖ ^ 2 = ‖φ (p / ħ)‖ ^ 2 / ħ := by
  unfold freeParticleMomentumWF
  have hphase : ‖cexp (-(I * ((p : ℂ) ^ 2 * t / (2 * m * ħ))))‖ = 1 := by
    have : -(I * ((p : ℂ) ^ 2 * t / (2 * m * ħ))) = ((-(p ^ 2 * t / (2 * m * ħ)) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hc : ‖((1 / Real.sqrt ħ : ℝ) : ℂ)‖ ^ 2 = 1 / ħ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    have hs : Real.sqrt ħ ^ 2 = ħ := Real.sq_sqrt hħ.le
    rw [div_pow, one_pow, hs]
  rw [norm_mul, norm_mul, hphase, mul_one, mul_pow, hc]
  ring

/-- Problem 3.12 (inverse transform): with `Φ(p,t) = (1/√ħ) φ(p/ħ) e^{−ip²t/2mħ}`, the
inverse transform (3.55) reproduces the free-particle wave function (2.101):
`Ψ(x,t) = (1/√(2πħ)) ∫ e^{ipx/ħ} Φ(p,t) dp = (1/√(2π)) ∫ φ(k) e^{i(kx − ħk²t/2m)} dk`. -/
theorem freeParticle_positionWF_eq (φ : ℝ → ℂ) {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (x t : ℝ) :
    positionWF ħ (fun p => freeParticleMomentumWF φ ħ m p t) x = freeParticleWF φ ħ m x t := by
  have hħ0 : ħ ≠ 0 := hħ.ne'
  have hm0 : m ≠ 0 := hm.ne'
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ0
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
  unfold positionWF freeParticleMomentumWF freeParticleWF
  beta_reduce
  -- substitution p = ħ k in the momentum integral
  have hint := MeasureTheory.Measure.integral_comp_mul_left
    (fun p : ℝ => cexp (I * ((p : ℂ) * x / ħ)) *
      (((1 / Real.sqrt ħ : ℝ) : ℂ) * φ (p / ħ) * cexp (-(I * ((p : ℂ) ^ 2 * t / (2 * m * ħ)))))) ħ
  rw [abs_of_pos (inv_pos.mpr hħ), Complex.real_smul] at hint
  have hL : ∫ p : ℝ, cexp (I * ((p : ℂ) * x / ħ)) *
      (((1 / Real.sqrt ħ : ℝ) : ℂ) * φ (p / ħ) * cexp (-(I * ((p : ℂ) ^ 2 * t / (2 * m * ħ)))))
      = ħ * ∫ k : ℝ, cexp (I * (((ħ * k : ℝ) : ℂ) * x / ħ)) *
      (((1 / Real.sqrt ħ : ℝ) : ℂ) * φ (ħ * k / ħ) *
        cexp (-(I * (((ħ * k : ℝ) : ℂ) ^ 2 * t / (2 * m * ħ))))) := by
    rw [hint, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hħ0, Complex.ofReal_one, one_mul]
  -- pointwise identity of the integrands
  have hpt : ∀ k : ℝ, cexp (I * (((ħ * k : ℝ) : ℂ) * x / ħ)) *
      (((1 / Real.sqrt ħ : ℝ) : ℂ) * φ (ħ * k / ħ) *
        cexp (-(I * (((ħ * k : ℝ) : ℂ) ^ 2 * t / (2 * m * ħ)))))
      = ((1 / Real.sqrt ħ : ℝ) : ℂ) * (φ k * cexp (I * ((k : ℂ) * x - ħ * (k : ℂ) ^ 2 * t / (2 * m)))) := by
    intro k
    have e : I * (((ħ * k : ℝ) : ℂ) * x / ħ) + -(I * (((ħ * k : ℝ) : ℂ) ^ 2 * t / (2 * m * ħ)))
        = I * ((k : ℂ) * x - ħ * (k : ℂ) ^ 2 * t / (2 * m)) := by
      push_cast
      field_simp
      ring
    rw [mul_div_cancel_left₀ k hħ0]
    calc _ = ((1 / Real.sqrt ħ : ℝ) : ℂ) * φ k *
          (cexp (I * (((ħ * k : ℝ) : ℂ) * x / ħ)) *
            cexp (-(I * (((ħ * k : ℝ) : ℂ) ^ 2 * t / (2 * m * ħ))))) := by ring
      _ = _ := by rw [← Complex.exp_add, e]; ring
  -- real constant
  have hconst : (1 / Real.sqrt (2 * Real.pi * ħ)) * ħ * (1 / Real.sqrt ħ)
      = 1 / Real.sqrt (2 * Real.pi) := by
    have hs : Real.sqrt (2 * Real.pi * ħ) = Real.sqrt (2 * Real.pi) * Real.sqrt ħ :=
      Real.sqrt_mul (by positivity) ħ
    have hħs : Real.sqrt ħ * Real.sqrt ħ = ħ := Real.mul_self_sqrt hħ.le
    have hpos : 0 < Real.sqrt ħ := Real.sqrt_pos.mpr hħ
    have hpos2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [hs]
    generalize Real.sqrt ħ = b at hħs hpos ⊢
    subst hħs
    field_simp
  have hconstC : ((1 / Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ) * ħ * ((1 / Real.sqrt ħ : ℝ) : ℂ)
      = ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    exact_mod_cast hconst
  rw [hL]
  have hfun : ∫ k : ℝ, cexp (I * (((ħ * k : ℝ) : ℂ) * x / ħ)) *
      (((1 / Real.sqrt ħ : ℝ) : ℂ) * φ (ħ * k / ħ) *
        cexp (-(I * (((ħ * k : ℝ) : ℂ) ^ 2 * t / (2 * m * ħ)))))
      = ∫ k : ℝ, ((1 / Real.sqrt ħ : ℝ) : ℂ) * (φ k * cexp (I * ((k : ℂ) * x - ħ * (k : ℂ) ^ 2 * t / (2 * m)))) :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [hfun, integral_const_mul]
  linear_combination (∫ k : ℝ, φ k * cexp (I * ((k : ℂ) * x - ħ * (k : ℂ) ^ 2 * t / (2 * m)))) * hconstC

/-- Griffiths Eq. (3.54) for the free particle (statement only). If `φ` is continuous and
integrable and the free-particle wave function `Ψ(·,t)` is integrable, then its momentum-space
transform (3.54) equals `Φ(p,t)` of Problem 3.12 for every `p`. (The proof needs Fourier
inversion for integrable functions, `MeasureTheory.Integrable.fourier_inversion`, plus the
rescaling in `freeParticle_positionWF_eq`.) -/
def freeParticle_momentumWF_statement : Prop :=
  ∀ (φ : ℝ → ℂ) (ħ m : ℝ), 0 < ħ → 0 < m → Continuous φ → Integrable φ →
    ∀ t : ℝ, Integrable (fun x => freeParticleWF φ ħ m x t) →
      ∀ p : ℝ, momentumWF ħ (fun x => freeParticleWF φ ħ m x t) p =
        freeParticleMomentumWF φ ħ m p t

end Griffiths.Ch3
