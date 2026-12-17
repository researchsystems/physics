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
  `⟨Q⟩ = ∑ qₙ |cₙ|²`. **Caveat:** all of these are proved for a finite index type `ι`
  (finite sums); the countably infinite spectrum of the book (e.g. the oscillator) is not
  formalised here (it would need a Hilbert basis and `tsum`). Completeness (3.45) is the
  hypothesis `hexp`.
* **Continuous spectrum (Eq. 3.44), position measurements (Eq. 3.52).** Eq. (3.44) is the
  definition of the probability density plus its nonnegativity; its Dirac-orthonormality and
  normalisation are not formalised. The sifting form of Eq. (3.52) is proved
  (`positionCoeff_holds`) via a Gaussian approximate identity.
* **Momentum-space wave function (Eqs. 3.53–3.56).** Definitions of `Φ(p,t)` as the
  Fourier transform of `Ψ(x,t)` and of the inverse transform (3.55), with the
  normalisation `1/√(2πħ)`; Eq. (3.53) is proved; Eq. (3.56) is the definition `|Φ|²`.
* **Example 3.4.** Momentum distribution of the delta-function well:
  `P(p > p₀) = 1/4 − 1/(2π) ≈ 0.0908`, proved from the explicit Fourier transform.
* **Problem 3.11.** Momentum-space ground state `(1/(πmωħ))^{1/4} e^{−p²/(2mħω)}`,
  its normalisation, and the probability of a momentum outside the classical range
  `|p| ≤ √(mħω)`, which equals `(2/√π)∫₁^∞ e^{−u²} du = erfc(1) ≈ 0.16` (the numerical value is
  a statement only).
* **Problem 3.12.** Momentum-space wave function of the free particle in terms of `φ(k)`
  (Eq. 2.101), and time independence of `|Φ(p,t)|²`.
* **Problem 3.13.** In momentum space `x̂ ↔ iħ ∂/∂p` (differentiation under the integral) and
  `p̂ ↔ p` (integration by parts). Hence `⟨x⟩ = ∫ Φ* (iħ ∂ₚ) Φ dp` and `⟨p⟩ = ∫ Φ* p Φ dp`. The
  Parseval step is the **hypothesis** `plancherel_statement` (not proved). Eq. (3.58) is
  formalised only for `Q = x` and `Q = p`.
* **Eq. (3.53)** (the momentum-space coefficient as a Fourier-trick integral, proved) and the
  Fourier pair (3.54)–(3.55) (`fourierPair_statement`, statement only).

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

/-- Griffiths Eq. (3.52). The position coefficient
`c(y) = ⟨g_y|Ψ⟩ = ∫ δ(x − y) Ψ(x,t) dx = Ψ(y,t)` follows from the sifting property of the
Dirac delta. A `δ` is not a function in Mathlib, so the sifting property is stated as the
limit of the normalised Gaussian kernels `δ_ε(u) = exp(−u²/ε²)/(ε√π)` (which integrate to one)
for continuous integrable `Ψ`; this is the approximate-identity form of the sifting property. -/
def positionCoeff_statement : Prop :=
  ∀ Ψ : ℝ → ℂ, Continuous Ψ → Integrable Ψ → ∀ y : ℝ,
    Tendsto (fun ε : ℝ => ∫ x : ℝ, ((Real.exp (-((x - y) / ε) ^ 2) / (ε * Real.sqrt Real.pi) : ℝ) : ℂ) * Ψ x)
      (𝓝[>] 0) (𝓝 (Ψ y))

/-- Griffiths Eq. (3.52): proof of `positionCoeff_statement`. The Gaussian kernel with
`c = 1/(π²ε²)` is the normalised Gaussian `(πc)^{1/2} e^{−π²c u²}` of Mathlib's Fourier-inversion
approximate identity `Real.tendsto_integral_gaussian_smul'`, which applies to every integrable
`Ψ` continuous at `y`. -/
theorem positionCoeff_holds : positionCoeff_statement := by
  intro Ψ hΨc hΨi y
  have key := Real.tendsto_integral_gaussian_smul' (V := ℝ) (f := Ψ) hΨi (v := y) hΨc.continuousAt
  have hA : Tendsto (fun ε : ℝ => Real.pi ^ 2 * ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ => Real.pi ^ 2 * ε ^ 2) := by fun_prop
      have h0 : Tendsto (fun ε : ℝ => Real.pi ^ 2 * ε ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using hc.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos (pow_pos Real.pi_pos 2) (pow_pos hε 2)
  have hc : Tendsto (fun ε : ℝ => (Real.pi ^ 2 * ε ^ 2)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    hA.inv_tendsto_nhdsGT_zero
  refine (key.comp hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  simp only [Function.comp_def]
  congr 1
  funext x
  simp only [Module.finrank_self, Nat.cast_one, smul_eq_mul]
  have hpos : 0 ≤ Real.pi * (Real.pi ^ 2 * ε ^ 2)⁻¹ := by positivity
  have hsqrt : Real.pi * (Real.pi ^ 2 * ε ^ 2)⁻¹ = (1 / (ε * Real.sqrt Real.pi)) ^ 2 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    field_simp
  have hP : ((Real.pi : ℂ) * (((Real.pi ^ 2 * ε ^ 2)⁻¹ : ℝ) : ℂ)) ^ ((1 : ℂ) / 2)
      = ((1 / (ε * Real.sqrt Real.pi) : ℝ) : ℂ) := by
    have e : ((Real.pi : ℂ) * (((Real.pi ^ 2 * ε ^ 2)⁻¹ : ℝ) : ℂ))
        = (((Real.pi * (Real.pi ^ 2 * ε ^ 2)⁻¹ : ℝ)) : ℂ) := by push_cast; ring
    rw [e, show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hpos,
      ← Real.sqrt_eq_rpow, hsqrt, Real.sqrt_sq (by positivity)]
  have hE : -(Real.pi : ℂ) ^ 2 * (((Real.pi ^ 2 * ε ^ 2)⁻¹ : ℝ) : ℂ) * ((‖y - x‖ : ℝ) : ℂ) ^ 2
      = ((-((x - y) / ε) ^ 2 : ℝ) : ℂ) := by
    have habs : ((|y - x| : ℝ) : ℂ) ^ 2 = (((x - y) ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, sq_abs]; push_cast; ring
    rw [Real.norm_eq_abs, habs]
    push_cast
    field_simp
  have hR : ((Real.exp (-((x - y) / ε) ^ 2) / (ε * Real.sqrt Real.pi) : ℝ) : ℂ)
      = ((1 / (ε * Real.sqrt Real.pi) : ℝ) : ℂ) * cexp ((-((x - y) / ε) ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hR, ← hE, ← hP]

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

/-- Griffiths Eq. (3.54) for the free particle (statement only; NOT proved). If `φ` is continuous and
integrable and the free-particle wave function `Ψ(·,t)` is integrable, then its momentum-space
transform (3.54) equals `Φ(p,t)` of Problem 3.12 for every `p`. This is the central claim of
Problem 3.12. The proof needs Fourier inversion (`Continuous.fourier_fourierInv_eq`, which
additionally needs integrability of the transform of `φ(k)e^{-iħk²t/2m}`) together with L¹
uniqueness of the Fourier transform, which is not available in Mathlib in usable form, plus the
rescaling in `freeParticle_positionWF_eq`. The inverse direction is proved there. -/
def freeParticle_momentumWF_statement : Prop :=
  ∀ (φ : ℝ → ℂ) (ħ m : ℝ), 0 < ħ → 0 < m → Continuous φ → Integrable φ →
    ∀ t : ℝ, Integrable (fun x => freeParticleWF φ ħ m x t) →
      ∀ p : ℝ, momentumWF ħ (fun x => freeParticleWF φ ħ m x t) p =
        freeParticleMomentumWF φ ħ m p t


/-! ## 4. Example 3.4 (delta-function well) and the tail integral -/

section DeltaWell

/-- Griffiths Eq. (2.132) (bound-state energy of the delta well `V = −αδ(x)`):
`E = −mα²/(2ħ²)`. -/
def deltaEnergy (ħ m α : ℝ) : ℝ := -(m * α ^ 2) / (2 * ħ ^ 2)

/-- Griffiths Example 3.4: the bound state of the delta well (Eq. 2.132),
`Ψ(x,t) = (√(mα)/ħ) e^{−mα|x|/ħ²} e^{−iEt/ħ}`. -/
def deltaWellWF (ħ m α : ℝ) (x t : ℝ) : ℂ :=
  ((Real.sqrt (m * α) / ħ : ℝ) : ℂ) * ((Real.exp (-(m * α * |x|) / ħ ^ 2) : ℝ) : ℂ) *
    cexp (-(I * ((deltaEnergy ħ m α * t / ħ : ℝ) : ℂ)))

/-- The Fourier integral of a two-sided exponential:
`∫ e^{−iqx} e^{−κ|x|} dx = 2κ/(κ² + q²)` for `κ > 0`. -/
lemma fourier_exp_abs (κ q : ℝ) (hκ : 0 < κ) :
    ∫ x : ℝ, cexp (-(I * ((q : ℂ) * x))) * ((Real.exp (-κ * |x|) : ℝ) : ℂ)
      = ((2 * κ / (κ ^ 2 + q ^ 2) : ℝ) : ℂ) := by
  set F : ℝ → ℂ := fun x => cexp (-(I * ((q : ℂ) * x))) * ((Real.exp (-κ * |x|) : ℝ) : ℂ)
    with hF
  have hFpos : EqOn F (fun x : ℝ => cexp (((-κ : ℝ) - I * q : ℂ) * x)) (Ioi 0) := by
    intro x hx
    simp only [hF, Set.mem_Ioi] at hx ⊢
    rw [abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hFneg : EqOn (fun x : ℝ => F (-x)) (fun x : ℝ => cexp (((-κ : ℝ) + I * q : ℂ) * x))
      (Ioi 0) := by
    intro x hx
    simp only [hF, Set.mem_Ioi] at hx ⊢
    rw [abs_neg, abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hre : ((-κ : ℝ) - I * q : ℂ).re < 0 := by simp; linarith
  have hre' : ((-κ : ℝ) + I * q : ℂ).re < 0 := by simp; linarith
  have hIoi : ∫ x in Ioi (0 : ℝ), F x = -1 / (((-κ : ℝ) - I * q : ℂ)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hFpos,
      integral_exp_mul_complex_Ioi hre 0]
    simp
  have hIic : ∫ x in Iic (0 : ℝ), F x = -1 / (((-κ : ℝ) + I * q : ℂ)) := by
    have h := integral_comp_neg_Ioi (0 : ℝ) F
    simp only [neg_zero] at h
    rw [← h, setIntegral_congr_fun measurableSet_Ioi hFneg,
      integral_exp_mul_complex_Ioi hre' 0]
    simp
  have hIntIoi : IntegrableOn F (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hre 0).congr_fun hFpos.symm measurableSet_Ioi
  have hIntIic : IntegrableOn F (Iic 0) := by
    refine Integrable.mono' (g := fun x : ℝ => Real.exp (κ * x))
      (integrableOn_exp_mul_Iic hκ 0) ?_ ?_
    · exact (by fun_prop : Continuous F).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun x hx => ?_)
      have hx' : x ≤ 0 := hx
      have hnorm : ‖F x‖ = Real.exp (κ * x) := by
        simp [hF, Complex.norm_exp, abs_of_nonpos hx']
      exact hnorm.le
  have hsplit : ∫ x : ℝ, F x = (∫ x in Iic (0 : ℝ), F x) + ∫ x in Ioi (0 : ℝ), F x :=
    (intervalIntegral.integral_Iic_add_Ioi hIntIic hIntIoi).symm
  rw [hsplit, hIic, hIoi]
  have hA : (-(κ : ℂ) + I * q) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hB : (-(κ : ℂ) - I * q) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hAB : (-(κ : ℂ) + I * q) * (-(κ : ℂ) - I * q) = (κ : ℂ) ^ 2 + (q : ℂ) ^ 2 := by
    linear_combination (-(q : ℂ) ^ 2) * Complex.I_sq
  push_cast
  rw [div_add_div _ _ hA hB, hAB]
  congr 1
  ring

/-- The tail integral of the Lorentzian-squared density:
`∫_{p₀}^∞ (2/π) p₀³/(p²+p₀²)² dp = 1/4 − 1/(2π)` (Example 3.4). -/
lemma tail_integral (p0 : ℝ) (hp0 : 0 < p0) :
    ∫ p in Ioi p0, (2 / Real.pi) * p0 ^ 3 / (p ^ 2 + p0 ^ 2) ^ 2 = 1 / 4 - 1 / (2 * Real.pi) := by
  set F : ℝ → ℝ := fun p => (1 / Real.pi) * (p * p0 / (p ^ 2 + p0 ^ 2) + Real.arctan (p / p0))
    with hF
  have hD : ∀ p : ℝ, HasDerivAt F ((2 / Real.pi) * p0 ^ 3 / (p ^ 2 + p0 ^ 2) ^ 2) p := by
    intro p
    have hden : p ^ 2 + p0 ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun p : ℝ => p * p0 / (p ^ 2 + p0 ^ 2))
        ((1 * p0 * (p ^ 2 + p0 ^ 2) - p * p0 * (2 * p)) / (p ^ 2 + p0 ^ 2) ^ 2) p := by
      have hn : HasDerivAt (fun p : ℝ => p * p0) (1 * p0) p := (hasDerivAt_id p).mul_const p0
      have hd : HasDerivAt (fun p : ℝ => p ^ 2 + p0 ^ 2) (2 * p) p := by
        simpa using ((hasDerivAt_pow 2 p).add_const (p0 ^ 2))
      exact hn.div hd hden
    have h2 : HasDerivAt (fun p : ℝ => Real.arctan (p / p0)) (1 / (1 + (p / p0) ^ 2) * (1 / p0)) p := by
      have := ((hasDerivAt_id p).div_const p0).arctan
      simpa using this
    have := ((h1.add h2).const_mul (1 / Real.pi))
    convert this using 1
    have hp0' : p0 ≠ 0 := hp0.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hcont : ∀ p : ℝ, 0 ≤ (2 / Real.pi) * p0 ^ 3 / (p ^ 2 + p0 ^ 2) ^ 2 := fun p => by positivity
  have hlim1 : Tendsto (fun p : ℝ => p * p0 / (p ^ 2 + p0 ^ 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_inv_atTop_zero.const_mul p0)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      rw [show p0 * p⁻¹ = p0 / p by ring, div_le_div_iff₀ (by positivity) hp]
      nlinarith [sq_nonneg p, hp0, mul_pos hp0 hp]
  have hlim2 : Tendsto (fun p : ℝ => Real.arctan (p / p0)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const hp0)
  have hFlim : Tendsto F atTop (𝓝 (1 / 2)) := by
    have := ((hlim1.add hlim2).const_mul (1 / Real.pi))
    convert this using 2
    field_simp
    simp
  have hIntegral := integral_Ioi_of_hasDerivAt_of_tendsto
    (f := F) (f' := fun p => (2 / Real.pi) * p0 ^ 3 / (p ^ 2 + p0 ^ 2) ^ 2) (a := p0) (m := 1 / 2)
    (hD p0).continuousAt.continuousWithinAt (fun p _ => hD p)
    (integrableOn_Ioi_deriv_of_nonneg (hD p0).continuousAt.continuousWithinAt
      (fun p _ => hD p) (fun p _ => hcont p) hFlim) hFlim
  rw [hIntegral]
  have hF0 : F p0 = 1 / (2 * Real.pi) + 1 / 4 := by
    simp only [hF]
    rw [div_self hp0.ne', show p0 ^ 2 + p0 ^ 2 = 2 * p0 ^ 2 by ring]
    have : p0 * p0 / (2 * p0 ^ 2) = 1 / 2 := by rw [div_eq_iff (by positivity)]; ring
    rw [this, Real.arctan_one]
    field_simp
  rw [hF0]
  ring

/-- Griffiths Eq. (3.54) for Example 3.4 (the momentum-space wave function in closed form):
`Φ(p,t) = √(2/π) p₀^{3/2} e^{−iEt/ħ}/(p² + p₀²)` with `p₀ = mα/ħ`. Here `p₀^{3/2}` is written
`p₀ √p₀`. -/
def deltaMomentumWF (ħ m α : ℝ) (p t : ℝ) : ℂ :=
  ((Real.sqrt (2 / Real.pi) * ((m * α / ħ) * Real.sqrt (m * α / ħ)) /
      (p ^ 2 + (m * α / ħ) ^ 2) : ℝ) : ℂ) *
    cexp (-(I * ((deltaEnergy ħ m α * t / ħ : ℝ) : ℂ)))

/-- Real identity behind Example 3.4: the prefactors and the Fourier integral combine to
`√(2/π) p₀^{3/2}/(p² + p₀²)`. -/
lemma key_real (ħ mα p : ℝ) (hħ : 0 < ħ) (hmα : 0 < mα) :
    (1 / Real.sqrt (2 * Real.pi * ħ)) *
      ((Real.sqrt mα / ħ) * (2 * (mα / ħ ^ 2) / ((mα / ħ ^ 2) ^ 2 + (p / ħ) ^ 2)))
    = Real.sqrt (2 / Real.pi) * ((mα / ħ) * Real.sqrt (mα / ħ)) / (p ^ 2 + (mα / ħ) ^ 2) := by
  have hp0pos : 0 < mα / ħ := div_pos hmα hħ
  have h1 : mα / ħ ^ 2 = (mα / ħ) / ħ := by field_simp
  have hmα' : mα = (mα / ħ) * ħ := by field_simp
  have hsq : Real.sqrt mα = Real.sqrt (mα / ħ) * Real.sqrt ħ := by
    rw [← Real.sqrt_mul hp0pos.le ħ]
    exact congrArg Real.sqrt hmα'
  rw [h1, hsq]
  generalize hp0 : mα / ħ = p0 at hp0pos ⊢
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ħ,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
  have hs : Real.sqrt ħ * Real.sqrt ħ = ħ := Real.mul_self_sqrt hħ.le
  have hr : Real.sqrt p0 * Real.sqrt p0 = p0 := Real.mul_self_sqrt hp0pos.le
  have hc : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hd : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hsp : 0 < Real.sqrt ħ := Real.sqrt_pos.mpr hħ
  have hdp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hcp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  generalize Real.sqrt p0 = r at *
  generalize Real.sqrt ħ = s at *
  generalize Real.sqrt 2 = c at *
  generalize Real.sqrt Real.pi = d at *
  subst hs
  subst hr
  field_simp
  have hc2 : c ^ 2 = 2 := by rw [sq]; exact hc
  rw [hc2]
  ring

/-- Griffiths Example 3.4: the momentum-space wave function of the delta-function bound state. -/
lemma deltaWell_momentumWF (ħ m α : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hα : 0 < α) (p t : ℝ) :
    momentumWF ħ (fun x => deltaWellWF ħ m α x t) p = deltaMomentumWF ħ m α p t := by
  have hmα : 0 < m * α := mul_pos hm hα
  have hκ : 0 < m * α / ħ ^ 2 := by positivity
  unfold momentumWF deltaWellWF deltaMomentumWF
  have hint : ∀ x : ℝ,
      cexp (-(I * ((p : ℂ) * x / ħ))) *
          (((Real.sqrt (m * α) / ħ : ℝ) : ℂ) * ((Real.exp (-(m * α * |x|) / ħ ^ 2) : ℝ) : ℂ) *
            cexp (-(I * ((deltaEnergy ħ m α * t / ħ : ℝ) : ℂ))))
        = (((Real.sqrt (m * α) / ħ : ℝ) : ℂ) * cexp (-(I * ((deltaEnergy ħ m α * t / ħ : ℝ) : ℂ)))) *
          (cexp (-(I * (((p / ħ : ℝ) : ℂ) * x))) * ((Real.exp (-(m * α / ħ ^ 2) * |x|) : ℝ) : ℂ)) := by
    intro x
    have e1 : (p : ℂ) * x / ħ = ((p / ħ : ℝ) : ℂ) * x := by push_cast; ring
    have e2 : -(m * α * |x|) / ħ ^ 2 = -(m * α / ħ ^ 2) * |x| := by ring
    rw [e1, e2]
    ring
  have hI : ∫ x : ℝ, cexp (-(I * ((p : ℂ) * x / ħ))) *
          (((Real.sqrt (m * α) / ħ : ℝ) : ℂ) * ((Real.exp (-(m * α * |x|) / ħ ^ 2) : ℝ) : ℂ) *
            cexp (-(I * ((deltaEnergy ħ m α * t / ħ : ℝ) : ℂ))))
        = (((Real.sqrt (m * α) / ħ : ℝ) : ℂ) * cexp (-(I * ((deltaEnergy ħ m α * t / ħ : ℝ) : ℂ)))) *
          ∫ x : ℝ, cexp (-(I * (((p / ħ : ℝ) : ℂ) * x))) * ((Real.exp (-(m * α / ħ ^ 2) * |x|) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hint)
  rw [hI, fourier_exp_abs (m * α / ħ ^ 2) (p / ħ) hκ]
  have R := key_real ħ (m * α) p hħ hmα
  have R' : ((1 / Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ) *
      (((Real.sqrt (m * α) / ħ : ℝ) : ℂ) * ((2 * (m * α / ħ ^ 2) / ((m * α / ħ ^ 2) ^ 2 + (p / ħ) ^ 2) : ℝ) : ℂ))
      = ((Real.sqrt (2 / Real.pi) * ((m * α / ħ) * Real.sqrt (m * α / ħ)) /
          (p ^ 2 + (m * α / ħ) ^ 2) : ℝ) : ℂ) := by
    exact_mod_cast R
  linear_combination (cexp (-(I * ((deltaEnergy ħ m α * t / ħ : ℝ) : ℂ)))) * R'

/-- Griffiths Example 3.4: the probability that a momentum measurement yields `p > p₀ = mα/ħ`
is `1/4 − 1/(2π) ≈ 0.0908`. -/
theorem deltaWell_probability (ħ m α : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hα : 0 < α) (t : ℝ) :
    ∫ p in Ioi (m * α / ħ), momentumDensity ħ (fun x => deltaWellWF ħ m α x t) p
      = 1 / 4 - 1 / (2 * Real.pi) := by
  have hp0 : 0 < m * α / ħ := div_pos (mul_pos hm hα) hħ
  have hdens : ∀ p : ℝ, momentumDensity ħ (fun x => deltaWellWF ħ m α x t) p
      = (2 / Real.pi) * (m * α / ħ) ^ 3 / (p ^ 2 + (m * α / ħ) ^ 2) ^ 2 := by
    intro p
    unfold momentumDensity
    rw [deltaWell_momentumWF ħ m α hħ hm hα p t]
    unfold deltaMomentumWF
    have hphase : ‖cexp (-(I * ((deltaEnergy ħ m α * t / ħ : ℝ) : ℂ)))‖ = 1 := by
      have : -(I * ((deltaEnergy ħ m α * t / ħ : ℝ) : ℂ))
          = (((-(deltaEnergy ħ m α * t / ħ)) : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [div_pow, mul_pow]
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / Real.pi), Real.sq_sqrt hp0.le]
    ring
  have hset : ∫ p in Ioi (m * α / ħ), momentumDensity ħ (fun x => deltaWellWF ħ m α x t) p
      = ∫ p in Ioi (m * α / ħ), (2 / Real.pi) * (m * α / ħ) ^ 3 / (p ^ 2 + (m * α / ħ) ^ 2) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi (fun p _ => hdens p)
  rw [hset, tail_integral _ hp0]

/-- Numerical value of Example 3.4: `1/4 − 1/(2π)` lies in `(0.09084, 0.09085)`, i.e. `0.0908`. -/
theorem deltaWell_probability_numeric :
    0.09084 < 1 / 4 - 1 / (2 * Real.pi) ∧ 1 / 4 - 1 / (2 * Real.pi) < 0.09085 := by
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have h1 : 1 / (2 * Real.pi) < 1 / (2 * 3.1415) :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have h2 : 1 / (2 * 3.1416) < 1 / (2 * Real.pi) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

end DeltaWell

/-! ## 5. Problem 3.11: harmonic-oscillator ground state in momentum space -/

section Problem3_11

/-- Fourth power of a fourth root: `(√√X)⁴ = X`. -/
lemma sqrt_sqrt_pow_four {X : ℝ} (hX : 0 ≤ X) : (Real.sqrt (Real.sqrt X)) ^ 4 = X := by
  have h1 : (Real.sqrt (Real.sqrt X)) ^ 2 = Real.sqrt X := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2 : (Real.sqrt X) ^ 2 = X := Real.sq_sqrt hX
  calc (Real.sqrt (Real.sqrt X)) ^ 4 = ((Real.sqrt (Real.sqrt X)) ^ 2) ^ 2 := by ring
    _ = X := by rw [h1, h2]

/-- Fourth power of a square root: `(√X)⁴ = X²`. -/
lemma sqrt_pow_four {X : ℝ} (hX : 0 ≤ X) : (Real.sqrt X) ^ 4 = X ^ 2 := by
  have h2 : (Real.sqrt X) ^ 2 = X := Real.sq_sqrt hX
  calc (Real.sqrt X) ^ 4 = ((Real.sqrt X) ^ 2) ^ 2 := by ring
    _ = X ^ 2 := by rw [h2]

/-- Griffiths Problem 3.11: the harmonic-oscillator ground state
`ψ₀(x) = (mω/(πħ))^{1/4} e^{−mωx²/(2ħ)}` (written with `√√` for the fourth root). -/
def hoGroundWF (ħ m ω : ℝ) (x : ℝ) : ℂ :=
  ((Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ))) * Real.exp (-(m * ω * x ^ 2) / (2 * ħ)) : ℝ) : ℂ)

/-- Griffiths Problem 3.11(a) (answer): the momentum-space ground state
`Φ(p) = (1/(πmωħ))^{1/4} e^{−p²/(2mħω)}`. -/
def hoMomentumWF (ħ m ω : ℝ) (p : ℝ) : ℂ :=
  ((Real.sqrt (Real.sqrt (1 / (Real.pi * m * ω * ħ))) * Real.exp (-(p ^ 2) / (2 * m * ω * ħ)) : ℝ) : ℂ)

/-- The constant bookkeeping in Problem 3.11: `(1/√(2πħ))·(mω/(πħ))^{1/4}·√(2πħ/(mω)) = (1/(πmωħ))^{1/4}`. -/
lemma ho_const (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    (1 / Real.sqrt (2 * Real.pi * ħ)) * Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ))) *
        Real.sqrt (2 * Real.pi * ħ / (m * ω))
      = Real.sqrt (Real.sqrt (1 / (Real.pi * m * ω * ħ))) := by
  have hA : 0 < 2 * Real.pi * ħ := by positivity
  have hL : 0 ≤ (1 / Real.sqrt (2 * Real.pi * ħ)) * Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ))) *
        Real.sqrt (2 * Real.pi * ħ / (m * ω)) := by positivity
  have hR : 0 ≤ Real.sqrt (Real.sqrt (1 / (Real.pi * m * ω * ħ))) := by positivity
  rw [← pow_left_inj₀ hL hR (by norm_num : (4 : ℕ) ≠ 0), mul_pow, mul_pow, div_pow, one_pow,
    sqrt_pow_four hA.le, sqrt_sqrt_pow_four (by positivity : (0 : ℝ) ≤ m * ω / (Real.pi * ħ)),
    sqrt_pow_four (by positivity : (0 : ℝ) ≤ 2 * Real.pi * ħ / (m * ω)),
    sqrt_sqrt_pow_four (by positivity : (0 : ℝ) ≤ 1 / (Real.pi * m * ω * ħ))]
  field_simp

/-- The Gaussian Fourier integral behind Problem 3.11(a). -/
lemma ho_fourier_gaussian (ħ m ω p : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    ∫ x : ℝ, cexp (-(I * ((p : ℂ) * x / ħ))) * ((Real.exp (-(m * ω * x ^ 2) / (2 * ħ)) : ℝ) : ℂ)
      = ((Real.sqrt (2 * Real.pi * ħ / (m * ω)) * Real.exp (-(p ^ 2) / (2 * m * ω * ħ)) : ℝ) : ℂ) := by
  have hmω : 0 < m * ω := mul_pos hm hω
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hωC : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hb : (((-(m * ω) / (2 * ħ)) : ℝ) : ℂ).re < 0 := by
    rw [Complex.ofReal_re]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hint : ∀ x : ℝ, cexp (-(I * ((p : ℂ) * x / ħ))) * ((Real.exp (-(m * ω * x ^ 2) / (2 * ħ)) : ℝ) : ℂ)
      = cexp (((-(m * ω) / (2 * ħ)) : ℝ) * (x : ℂ) ^ 2 + (-(I * ((p : ℂ) / ħ))) * (x : ℂ) + 0) := by
    intro x
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [integral_congr_ae (Eventually.of_forall hint), integral_cexp_quadratic hb]
  have h1 : (Real.pi : ℂ) / -(((-(m * ω) / (2 * ħ)) : ℝ) : ℂ)
      = (((2 * Real.pi * ħ / (m * ω)) : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hc2 : (-(I * ((p : ℂ) / ħ))) ^ 2 = -((p : ℂ) / ħ) ^ 2 := by
    rw [neg_sq, mul_pow, I_sq]
    ring
  have h2 : (0 : ℂ) - (-(I * ((p : ℂ) / ħ))) ^ 2 / (4 * (((-(m * ω) / (2 * ħ)) : ℝ) : ℂ))
      = ((-(p ^ 2) / (2 * m * ω * ħ) : ℝ) : ℂ) := by
    rw [hc2]
    push_cast
    field_simp
    ring
  rw [h1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (show (0 : ℝ) ≤ 2 * Real.pi * ħ / (m * ω) by positivity),
    ← Real.sqrt_eq_rpow, h2, Complex.ofReal_mul, Complex.ofReal_exp]

/-- Griffiths Problem 3.11(a): the momentum-space wave function of the harmonic-oscillator
ground state is `Φ(p) = (1/(πmωħ))^{1/4} e^{−p²/(2mħω)}`. -/
theorem hoGround_momentumWF (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (p : ℝ) :
    momentumWF ħ (hoGroundWF ħ m ω) p = hoMomentumWF ħ m ω p := by
  unfold momentumWF hoGroundWF hoMomentumWF
  have hfun : ∀ x : ℝ, cexp (-(I * ((p : ℂ) * x / ħ))) *
      ((Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ))) * Real.exp (-(m * ω * x ^ 2) / (2 * ħ)) : ℝ) : ℂ)
      = ((Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ))) : ℝ) : ℂ) *
        (cexp (-(I * ((p : ℂ) * x / ħ))) * ((Real.exp (-(m * ω * x ^ 2) / (2 * ħ)) : ℝ) : ℂ)) := by
    intro x; push_cast; ring
  rw [integral_congr_ae (Eventually.of_forall hfun), integral_const_mul, ho_fourier_gaussian ħ m ω p hħ hm hω]
  have hR := ho_const ħ m ω hħ hm hω
  have hRC : ((1 / Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ) *
      ((Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ))) : ℝ) : ℂ) *
      ((Real.sqrt (2 * Real.pi * ħ / (m * ω)) : ℝ) : ℂ)
      = ((Real.sqrt (Real.sqrt (1 / (Real.pi * m * ω * ħ))) : ℝ) : ℂ) := by
    exact_mod_cast hR
  have key : ((1 / Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ) *
      (((Real.sqrt (Real.sqrt (m * ω / (Real.pi * ħ))) : ℝ) : ℂ) *
        ((Real.sqrt (2 * Real.pi * ħ / (m * ω)) * Real.exp (-(p ^ 2) / (2 * m * ω * ħ)) : ℝ) : ℂ))
      = ((Real.sqrt (Real.sqrt (1 / (Real.pi * m * ω * ħ))) * Real.exp (-(p ^ 2) / (2 * m * ω * ħ)) : ℝ) : ℂ) := by
    rw [← mul_assoc, ← hR]
    push_cast
    ring
  exact key

/-- The density `|Φ(p)|²` of Problem 3.11: `|Φ(p)|² = (1/(πmωħ))^{1/2} e^{−p²/(mħω)}`. -/
lemma hoDensity (ħ m ω p : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    momentumDensity ħ (hoGroundWF ħ m ω) p
      = Real.sqrt (1 / (Real.pi * m * ω * ħ)) * Real.exp (-(p ^ 2) / (m * ω * ħ)) := by
  unfold momentumDensity
  rw [hoGround_momentumWF ħ m ω hħ hm hω p, hoMomentumWF, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- Problem 3.11: the momentum density is normalised, `∫ |Φ(p)|² dp = 1`. -/
theorem hoDensity_normalized (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    ∫ p : ℝ, momentumDensity ħ (hoGroundWF ħ m ω) p = 1 := by
  have hd : ∀ p : ℝ, momentumDensity ħ (hoGroundWF ħ m ω) p
      = Real.sqrt (1 / (Real.pi * m * ω * ħ)) * Real.exp (-(p ^ 2) / (m * ω * ħ)) :=
    fun p => hoDensity ħ m ω p hħ hm hω
  have hg : (fun p : ℝ => Real.exp (-(p ^ 2) / (m * ω * ħ)))
      = fun p : ℝ => Real.exp (-(1 / (m * ω * ħ)) * p ^ 2) := by
    funext p; congr 1; ring
  simp only [hd]
  rw [integral_const_mul, hg, integral_gaussian, ← Real.sqrt_mul (by positivity)]
  rw [show 1 / (Real.pi * m * ω * ħ) * (Real.pi / (1 / (m * ω * ħ))) = (1 : ℝ) by field_simp]
  simp

/-- Griffiths Problem 3.11(b): the probability of a momentum measurement giving a value
outside the classical range `|p| ≤ √(mħω)` (the classical momentum range at the ground-state
energy `ħω/2`), `P = ∫_{p < −√(mħω)} |Φ|² dp + ∫_{p > √(mħω)} |Φ|² dp`. -/
def hoProbOutside (ħ m ω : ℝ) : ℝ :=
  (∫ p in Iic (-Real.sqrt (m * ħ * ω)), momentumDensity ħ (hoGroundWF ħ m ω) p) +
    ∫ p in Ioi (Real.sqrt (m * ħ * ω)), momentumDensity ħ (hoGroundWF ħ m ω) p

/-- Problem 3.11(b), exact form: `P = (2/√π) ∫_1^∞ e^{−u²} du`, which is `erfc(1)`. -/
theorem hoProbOutside_eq (ħ m ω : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    hoProbOutside ħ m ω = (2 / Real.sqrt Real.pi) * ∫ u in Ioi (1 : ℝ), Real.exp (-u ^ 2) := by
  have hmħω : 0 < m * ħ * ω := by positivity
  have hP0 : 0 < Real.sqrt (m * ħ * ω) := Real.sqrt_pos.mpr hmħω
  have hP0sq : Real.sqrt (m * ħ * ω) ^ 2 = m * ħ * ω := Real.sq_sqrt hmħω.le
  have hd : ∀ p : ℝ, momentumDensity ħ (hoGroundWF ħ m ω) p
      = Real.sqrt (1 / (Real.pi * m * ω * ħ)) * Real.exp (-(p ^ 2) / (m * ω * ħ)) :=
    fun p => hoDensity ħ m ω p hħ hm hω
  have heven : (∫ p in Iic (-Real.sqrt (m * ħ * ω)), momentumDensity ħ (hoGroundWF ħ m ω) p)
      = ∫ p in Ioi (Real.sqrt (m * ħ * ω)), momentumDensity ħ (hoGroundWF ħ m ω) p := by
    rw [← integral_comp_neg_Ioi (Real.sqrt (m * ħ * ω))
      (fun p => momentumDensity ħ (hoGroundWF ħ m ω) p)]
    simp only [hd, neg_sq]
  unfold hoProbOutside
  rw [heven, ← two_mul, show (∫ p in Ioi (Real.sqrt (m * ħ * ω)), momentumDensity ħ (hoGroundWF ħ m ω) p)
      = ∫ p in Ioi (Real.sqrt (m * ħ * ω)),
          Real.sqrt (1 / (Real.pi * m * ω * ħ)) * Real.exp (-(p ^ 2) / (m * ω * ħ)) from
      setIntegral_congr_fun measurableSet_Ioi (fun p _ => hd p), integral_const_mul]
  have hsub := integral_comp_mul_left_Ioi (fun p : ℝ => Real.exp (-(p ^ 2) / (m * ω * ħ)))
    1 hP0
  rw [mul_one] at hsub
  have hgx : ∀ x : ℝ, Real.exp (-((Real.sqrt (m * ħ * ω) * x) ^ 2) / (m * ω * ħ))
      = Real.exp (-x ^ 2) := by
    intro x; congr 1; rw [mul_pow, hP0sq]; field_simp
  simp only [hgx, smul_eq_mul] at hsub
  have hI : ∫ p in Ioi (Real.sqrt (m * ħ * ω)), Real.exp (-(p ^ 2) / (m * ω * ħ))
      = Real.sqrt (m * ħ * ω) * ∫ u in Ioi (1 : ℝ), Real.exp (-u ^ 2) := by
    rw [hsub]; field_simp
  have hKP : Real.sqrt (1 / (Real.pi * m * ω * ħ)) * Real.sqrt (m * ħ * ω)
      = 1 / Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show 1 / (Real.pi * m * ω * ħ) * (m * ħ * ω) = 1 / Real.pi by field_simp]
    simp [one_div, Real.sqrt_inv]
  rw [hI, show 2 * (Real.sqrt (1 / (Real.pi * m * ω * ħ)) *
      (Real.sqrt (m * ħ * ω) * ∫ u in Ioi (1 : ℝ), Real.exp (-u ^ 2)))
      = 2 * ((Real.sqrt (1 / (Real.pi * m * ω * ħ)) * Real.sqrt (m * ħ * ω)) *
        ∫ u in Ioi (1 : ℝ), Real.exp (-u ^ 2)) by ring, hKP]
  ring

/-- Problem 3.11(b), numerical value (statement only): `erfc(1) = (2/√π)∫_1^∞ e^{−u²}du ≈ 0.1573`,
so to two significant digits the probability is `0.16`. Numerical evaluation of the integral is not
formalised. -/
def hoOutside_numeric_statement : Prop :=
  0.157 < (2 / Real.sqrt Real.pi) * (∫ u in Ioi (1 : ℝ), Real.exp (-u ^ 2)) ∧
    (2 / Real.sqrt Real.pi) * (∫ u in Ioi (1 : ℝ), Real.exp (-u ^ 2)) < 0.158

end Problem3_11

/-! ## 6. Problem 3.13: position and momentum operators in momentum space -/

section Problem3_13

/-- `‖e^{−ipx/ħ}‖ = 1` for real `p, x` (the Fourier kernel is unimodular). -/
lemma norm_fourier_kernel (ħ p x : ℝ) :
    ‖cexp (-(I * ((p : ℂ) * x / ħ)))‖ = 1 := by
  have : -(I * ((p : ℂ) * x / ħ)) = (((-(p * x / ħ)) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- Griffiths Eq. (3.53): the coefficient `c(p) = ⟨f_p|Ψ⟩ = ∫ f_p(x)* Ψ(x) dx` with the momentum
eigenfunctions `f_p(x) = (1/√(2πħ)) e^{ipx/ħ}` is the momentum-space wave function (Eq. 3.54). -/
lemma momentum_coeff_eq (ħ : ℝ) (Ψ : ℝ → ℂ) (p : ℝ) :
    ∫ x : ℝ, (starRingEnd ℂ) (((1 / Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ) *
        cexp (I * ((p : ℂ) * x / ħ))) * Ψ x
      = momentumWF ħ Ψ p := by
  unfold momentumWF
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hconj : (starRingEnd ℂ) (cexp (I * ((p : ℂ) * x / ħ))) = cexp (-(I * ((p : ℂ) * x / ħ))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, map_div₀, Complex.conj_I]
  simp only [map_mul, hconj, Complex.conj_ofReal]
  ring

/-- Derivative of the momentum-space wave function: `∂ₚΦ(p)` is the transform of `−(i x/ħ) Ψ(x)`
(differentiation under the integral in Eq. 3.54; Problem 3.13). -/
lemma hasDerivAt_momentumWF (ħ : ℝ) (hħ : 0 < ħ) (Ψ : ℝ → ℂ) (hΨ : Integrable Ψ)
    (hxΨ : Integrable (fun x : ℝ => (x : ℂ) * Ψ x)) (p : ℝ) :
    HasDerivAt (momentumWF ħ Ψ)
      (momentumWF ħ (fun x : ℝ => (-(I * ((x : ℂ) / ħ))) * Ψ x) p) p := by
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hlin : ∀ x q : ℝ, HasDerivAt (fun q : ℝ => -(I * ((q : ℂ) * x / ħ)))
      (-(I * ((x : ℂ) / ħ))) q := by
    intro x q
    have h := ((((hasDerivAt_id' q).ofReal_comp).mul_const (x : ℂ)).div_const (ħ : ℂ)).const_mul I
      |>.neg
    convert h using 1
    simp
  have hderiv : ∀ x q : ℝ, HasDerivAt (fun q : ℝ => cexp (-(I * ((q : ℂ) * x / ħ))) * Ψ x)
      (cexp (-(I * ((q : ℂ) * x / ħ))) * ((-(I * ((x : ℂ) / ħ))) * Ψ x)) q := by
    intro x q
    have h := ((hlin x q).cexp).mul_const (Ψ x)
    convert h using 1
    ring
  have hmeas : ∀ q : ℝ, AEStronglyMeasurable
      (fun x : ℝ => cexp (-(I * ((q : ℂ) * x / ħ))) * Ψ x) volume := by
    intro q
    exact ((by fun_prop : Continuous fun x : ℝ => cexp (-(I * ((q : ℂ) * x / ħ)))).aestronglyMeasurable).mul
      hΨ.aestronglyMeasurable
  have hmeas' : ∀ q : ℝ, AEStronglyMeasurable
      (fun x : ℝ => cexp (-(I * ((q : ℂ) * x / ħ))) * ((-(I * ((x : ℂ) / ħ))) * Ψ x)) volume := by
    intro q
    exact ((by fun_prop : Continuous fun x : ℝ => cexp (-(I * ((q : ℂ) * x / ħ)))).aestronglyMeasurable).mul
      (((by fun_prop : Continuous fun x : ℝ => (-(I * ((x : ℂ) / ħ)))).aestronglyMeasurable).mul
        hΨ.aestronglyMeasurable)
  have hint : ∀ q : ℝ, Integrable (fun x : ℝ => cexp (-(I * ((q : ℂ) * x / ħ))) * Ψ x) := by
    intro q
    refine Integrable.mono' hΨ.norm (hmeas q) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_fourier_kernel ħ q x, one_mul]
  have hbd : ∀ (q : ℝ) (x : ℝ), ‖cexp (-(I * ((q : ℂ) * x / ħ))) * ((-(I * ((x : ℂ) / ħ))) * Ψ x)‖
      ≤ ‖(x : ℂ) * Ψ x‖ / ħ := by
    intro q x
    apply le_of_eq
    rw [norm_mul, norm_fourier_kernel ħ q x, one_mul]
    simp only [norm_mul, norm_neg, norm_div, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hħ]
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := p) (s := univ)
    (F := fun (q : ℝ) (x : ℝ) => cexp (-(I * ((q : ℂ) * x / ħ))) * Ψ x)
    (F' := fun (q : ℝ) (x : ℝ) => cexp (-(I * ((q : ℂ) * x / ħ))) * ((-(I * ((x : ℂ) / ħ))) * Ψ x))
    (bound := fun x : ℝ => ‖(x : ℂ) * Ψ x‖ / ħ) univ_mem
    (Eventually.of_forall fun q => hmeas q) (hint p) (hmeas' p)
    (Eventually.of_forall fun x q _ => hbd q x) (hxΨ.norm.div_const ħ)
    (Eventually.of_forall fun x q _ => hderiv x q)
  obtain ⟨_, hd⟩ := hmain
  have hC := hd.const_mul ((1 / Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)
  unfold momentumWF
  exact hC

/-- Problem 3.13 (hint): in momentum space `x̂` acts as `iħ ∂/∂p`, i.e. `iħ ∂ₚΦ = FT(xΨ)`. -/
theorem I_hbar_deriv_momentumWF (ħ : ℝ) (hħ : 0 < ħ) (Ψ : ℝ → ℂ) (hΨ : Integrable Ψ)
    (hxΨ : Integrable (fun x : ℝ => (x : ℂ) * Ψ x)) (p : ℝ) :
    (I * (ħ : ℂ)) * deriv (momentumWF ħ Ψ) p = momentumWF ħ (fun x : ℝ => (x : ℂ) * Ψ x) p := by
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  rw [(hasDerivAt_momentumWF ħ hħ Ψ hΨ hxΨ p).deriv]
  unfold momentumWF
  beta_reduce
  have hk : ∀ x : ℝ, (I * (ħ : ℂ)) * ((-(I * ((x : ℂ) / ħ))) * Ψ x) = (x : ℂ) * Ψ x := by
    intro x
    have : (I * (ħ : ℂ)) * (-(I * ((x : ℂ) / ħ))) = (x : ℂ) := by
      field_simp
      ring_nf
      rw [I_sq]
      ring
    linear_combination Ψ x * this
  have hfun : ∀ x : ℝ, (I * (ħ : ℂ)) * (cexp (-(I * ((p : ℂ) * x / ħ))) *
      ((-(I * ((x : ℂ) / ħ))) * Ψ x)) = cexp (-(I * ((p : ℂ) * x / ħ))) * ((x : ℂ) * Ψ x) := by
    intro x
    rw [← hk x]
    ring
  have hfin : (I * (ħ : ℂ)) * ∫ x : ℝ, cexp (-(I * ((p : ℂ) * x / ħ))) *
      ((-(I * ((x : ℂ) / ħ))) * Ψ x) = ∫ x : ℝ, cexp (-(I * ((p : ℂ) * x / ħ))) * ((x : ℂ) * Ψ x) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hfun)
  rw [mul_left_comm, hfin]

/-- Plancherel's theorem for the momentum-space transform (3.54) with the normalisation
`1/√(2πħ)`, as cited in the text after Eq. (3.55) and used in Problem 3.13:
`⟨Φ_f|Φ_g⟩ = ⟨f|g⟩` for integrable, square-integrable `f, g`, for `ħ > 0`.
This is recorded as a proposition and used as a hypothesis (NOT proved here; Mathlib's
Fourier–Plancherel theorem is stated with a different normalisation and is not converted).
The positivity hypothesis `0 < ħ` is part of the statement (for `ħ ≤ 0` the normalisation
`1/√(2πħ)` is not meaningful). -/
def plancherel_statement (ħ : ℝ) : Prop :=
  0 < ħ → ∀ f g : ℝ → ℂ, Integrable f → Integrable g → MemLp f 2 → MemLp g 2 →
    ∫ p : ℝ, (starRingEnd ℂ) (momentumWF ħ f p) * momentumWF ħ g p
      = ∫ x : ℝ, (starRingEnd ℂ) (f x) * g x

/-- Problem 3.13, `⟨x⟩ = ∫ Φ* (iħ ∂/∂p) Φ dp`: the expectation value of position computed in
momentum space. The Parseval step is the hypothesis `hPl` (Plancherel, see `plancherel_statement`);
the rest is proved. -/
theorem expect_x_momentum (ħ : ℝ) (hħ : 0 < ħ) (Ψ : ℝ → ℂ) (hΨ : Integrable Ψ)
    (hxΨ : Integrable (fun x : ℝ => (x : ℂ) * Ψ x)) (hL2 : MemLp Ψ 2)
    (hxL2 : MemLp (fun x : ℝ => (x : ℂ) * Ψ x) 2) (hPl : plancherel_statement ħ) :
    ∫ x : ℝ, (starRingEnd ℂ) (Ψ x) * ((x : ℂ) * Ψ x)
      = ∫ p : ℝ, (starRingEnd ℂ) (momentumWF ħ Ψ p) * ((I * (ħ : ℂ)) * deriv (momentumWF ħ Ψ) p) := by
  rw [← hPl hħ Ψ (fun x : ℝ => (x : ℂ) * Ψ x) hΨ hxΨ hL2 hxL2]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  rw [I_hbar_deriv_momentumWF ħ hħ Ψ hΨ hxΨ p]

/-- Derivative of the momentum wave function of `ψ'`: the transform of `−iħ ψ'` is `p Φ`
(integration by parts in Eq. 3.54; the momentum operator is multiplication by `p`). -/
theorem momentumWF_deriv_op (ħ : ℝ) (hħ : 0 < ħ) (Ψ Ψ' : ℝ → ℂ) (hΨ : Integrable Ψ)
    (hΨ' : Integrable Ψ') (hd : ∀ x : ℝ, HasDerivAt Ψ (Ψ' x) x) (p : ℝ) :
    momentumWF ħ (fun x : ℝ => (-(I * (ħ : ℂ))) * Ψ' x) p = (p : ℂ) * momentumWF ħ Ψ p := by
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => cexp (-(I * ((p : ℂ) * y / ħ))))
      (cexp (-(I * ((p : ℂ) * x / ħ))) * (-(I * ((p : ℂ) / ħ)))) x := by
    intro x
    have h := ((((hasDerivAt_id' x).ofReal_comp).const_mul (p : ℂ)).div_const (ħ : ℂ)).const_mul I
      |>.neg |>.cexp
    convert h using 1
    simp only [Pi.neg_apply, Complex.ofReal_one, mul_one]
  have hmeas : ∀ q : ℝ, AEStronglyMeasurable
      (fun x : ℝ => cexp (-(I * ((q : ℂ) * x / ħ)))) volume := fun q =>
    (by fun_prop : Continuous fun x : ℝ => cexp (-(I * ((q : ℂ) * x / ħ)))).aestronglyMeasurable
  have hbdd : ∀ q : ℝ, ∀ x : ℝ, ‖cexp (-(I * ((q : ℂ) * x / ħ)))‖ = 1 := fun q x =>
    norm_fourier_kernel ħ q x
  have hint : ∀ g : ℝ → ℂ, Integrable g → AEStronglyMeasurable g volume →
      Integrable (fun x : ℝ => cexp (-(I * ((p : ℂ) * x / ħ))) * g x) := by
    intro g hg hgm
    refine Integrable.mono' hg.norm ((hmeas p).mul hgm) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, hbdd p x, one_mul]
  have hΨm : AEStronglyMeasurable Ψ volume := hΨ.aestronglyMeasurable
  have hΨ'm : AEStronglyMeasurable Ψ' volume := hΨ'.aestronglyMeasurable
  have hIBP := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun y : ℝ => cexp (-(I * ((p : ℂ) * y / ħ))))
    (v := Ψ) (u' := fun x : ℝ => cexp (-(I * ((p : ℂ) * x / ħ))) * (-(I * ((p : ℂ) / ħ))))
    (v' := Ψ') (fun x _ => hu x) (fun x _ => hd x)
    (hint Ψ' hΨ' hΨ'm)
    (((hint Ψ hΨ hΨm).const_mul (-(I * ((p : ℂ) / ħ)))).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring))
    (hint Ψ hΨ hΨm)
  beta_reduce at hIBP
  have e1 : ∫ x : ℝ, cexp (-(I * ((p : ℂ) * x / ħ))) * ((-(I * (ħ : ℂ))) * Ψ' x)
      = (-(I * (ħ : ℂ))) * ∫ x : ℝ, cexp (-(I * ((p : ℂ) * x / ħ))) * Ψ' x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have e3 : ∫ x : ℝ, cexp (-(I * ((p : ℂ) * x / ħ))) * (-(I * ((p : ℂ) / ħ))) * Ψ x
      = (-(I * ((p : ℂ) / ħ))) * ∫ x : ℝ, cexp (-(I * ((p : ℂ) * x / ħ))) * Ψ x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  unfold momentumWF
  rw [e1, hIBP, e3]
  have hII : (I * (ħ : ℂ)) * (I * ((p : ℂ) / ħ)) = -(p : ℂ) := by
    field_simp
    ring_nf
    simp [I_sq]
  linear_combination (-(((1 / Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ) *
    (∫ x : ℝ, cexp (-(I * ((p : ℂ) * x / ħ))) * Ψ x))) * hII

/-- Problem 3.13 / Eq. (3.58), momentum-space form of `⟨p⟩`: `⟨p⟩ = ∫ Ψ* (−iħ ∂ₓΨ) dx = ∫ Φ* p Φ dp`.
The Parseval step is the hypothesis `hPl`. -/
theorem expect_p_momentum (ħ : ℝ) (hħ : 0 < ħ) (Ψ Ψ' : ℝ → ℂ) (hΨ : Integrable Ψ)
    (hΨ' : Integrable Ψ') (hd : ∀ x : ℝ, HasDerivAt Ψ (Ψ' x) x) (hL2 : MemLp Ψ 2)
    (hΨ'L2 : MemLp Ψ' 2) (hPl : plancherel_statement ħ) :
    ∫ x : ℝ, (starRingEnd ℂ) (Ψ x) * ((-(I * (ħ : ℂ))) * Ψ' x)
      = ∫ p : ℝ, (starRingEnd ℂ) (momentumWF ħ Ψ p) * ((p : ℂ) * momentumWF ħ Ψ p) := by
  have hgI : Integrable (fun x : ℝ => (-(I * (ħ : ℂ))) * Ψ' x) := hΨ'.const_mul _
  have hgL2 : MemLp (fun x : ℝ => (-(I * (ħ : ℂ))) * Ψ' x) 2 := hΨ'L2.const_mul _
  have h := hPl hħ Ψ (fun x : ℝ => (-(I * (ħ : ℂ))) * Ψ' x) hΨ hgI hL2 hgL2
  beta_reduce at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [momentumWF_deriv_op ħ hħ Ψ Ψ' hΨ hΨ' hd p]

end Problem3_13

/-- Griffiths Eqs. (3.54)–(3.55) (statement only, for `ħ > 0`): the momentum-space transform (3.54)
and the position-space inverse transform (3.55) are mutually inverse, for continuous integrable `Ψ`
whose transform is integrable (Fourier inversion). The proof would use
`MeasureTheory.Integrable.fourierInv_fourier_eq` after the rescaling `p = ħk`; not formalised here. -/
def fourierPair_statement (ħ : ℝ) : Prop :=
  0 < ħ → ∀ Ψ : ℝ → ℂ, Continuous Ψ → Integrable Ψ → Integrable (fun p : ℝ => momentumWF ħ Ψ p) →
    ∀ x : ℝ, positionWF ħ (momentumWF ħ Ψ) x = Ψ x

end Griffiths.Ch3
