import Mathlib

/-!
# The abstract formalism (Griffiths Chapter 3)

States live in a complex inner product space `H` (Mathlib's inner product
`⟪f, g⟫_ℂ` is conjugate-linear in the first slot, matching Griffiths'
`⟨f|g⟩`). Observables are linear operators `H →ₗ[ℂ] H`.

Griffiths works with unbounded operators on `L²` with domains left implicit;
here operators are defined on all of `H`, which is the standard simplification
for the algebraic results of Chapter 3.
-/

noncomputable section

open Complex
open scoped InnerProductSpace ComplexConjugate

namespace Quantum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A Hermitian operator: `⟨f|Q̂g⟩ = ⟨Q̂f|g⟩` for all `f, g`
(Griffiths Eq. 3.17). -/
def IsHermitian (Q : H →ₗ[ℂ] H) : Prop := ∀ f g : H, ⟪f, Q g⟫_ℂ = ⟪Q f, g⟫_ℂ

/-- Griffiths' notion of Hermitian coincides with Mathlib's
`LinearMap.IsSymmetric`. -/
theorem isHermitian_iff_isSymmetric (Q : H →ₗ[ℂ] H) : IsHermitian Q ↔ Q.IsSymmetric := by
  constructor
  · intro h x y
    exact (h x y).symm
  · intro h f g
    exact (h f g).symm

/-- Expectation value `⟨Q⟩ = ⟨Ψ|Q̂Ψ⟩` (Griffiths Eq. 3.21 / 3.114). -/
def expect (Q : H →ₗ[ℂ] H) (ψ : H) : ℂ := ⟪ψ, Q ψ⟫_ℂ

/-- Expectation values of Hermitian operators are real (Griffiths Eq. 3.16,
§3.2.1). -/
theorem expect_im_eq_zero {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) (ψ : H) :
    (expect Q ψ).im = 0 := by
  have h1 : ⟪ψ, Q ψ⟫_ℂ = ⟪Q ψ, ψ⟫_ℂ := hQ ψ ψ
  have h2 : (starRingEnd ℂ) ⟪ψ, Q ψ⟫_ℂ = ⟪ψ, Q ψ⟫_ℂ :=
    (inner_conj_symm (Q ψ) ψ).trans h1.symm
  exact Complex.conj_eq_iff_im.mp h2

/-- The deviation `(Q̂ − ⟨Q⟩) Ψ`. -/
def deviation (Q : H →ₗ[ℂ] H) (ψ : H) : H := Q ψ - expect Q ψ • ψ

/-- The variance `σ_Q² = ⟨(Q̂ − ⟨Q⟩)Ψ | (Q̂ − ⟨Q⟩)Ψ⟩` (Griffiths Eq. 3.60). -/
def variance (Q : H →ₗ[ℂ] H) (ψ : H) : ℝ := ‖deviation Q ψ‖ ^ 2

/-- The standard deviation `σ_Q`. -/
def stdDev (Q : H →ₗ[ℂ] H) (ψ : H) : ℝ := Real.sqrt (variance Q ψ)

/-- For a Hermitian operator and normalized state, `σ_Q² = ⟨Q²⟩ − ⟨Q⟩²`
(Griffiths Eq. 1.19 in the abstract setting, Problem 3.?). -/
theorem variance_eq {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) {ψ : H} (hψ : ‖ψ‖ = 1) :
    variance Q ψ = (expect (Q * Q) ψ).re - (expect Q ψ).re ^ 2 := by
  have hc : (expect Q ψ).im = 0 := expect_im_eq_zero hQ ψ
  have hcC : expect Q ψ = (((expect Q ψ).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hc])
  obtain ⟨r, hr⟩ : ∃ r : ℝ, expect Q ψ = (r : ℂ) := ⟨_, hcC⟩
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  have hQQ : expect (Q * Q) ψ = ⟪Q ψ, Q ψ⟫_ℂ := by
    unfold expect
    exact hQ ψ (Q ψ)
  have hQψ : ⟪Q ψ, ψ⟫_ℂ = (r : ℂ) := (hQ ψ ψ).symm.trans hr
  have h0 : ⟪ψ, Q ψ⟫_ℂ = (r : ℂ) := hr
  have hn : ∀ x : H, ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := fun x => by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  unfold variance deviation
  rw [hn, hQQ, hr]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hψψ, hQψ, h0]
  simp [Complex.sub_re, Complex.mul_re]
  ring

/-- Determinate states: a normalized state has zero variance in `Q` iff it is an
eigenvector of `Q` with eigenvalue `⟨Q⟩` (Griffiths §3.2.2, Eq. 3.29). -/
theorem variance_eq_zero_iff {Q : H →ₗ[ℂ] H} (ψ : H) :
    variance Q ψ = 0 ↔ Q ψ = expect Q ψ • ψ := by
  unfold variance deviation
  rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero, sub_eq_zero]

/-- The eigenvalues of a Hermitian operator are real (Griffiths §3.3.1,
Theorem 1). -/
theorem eigenvalue_real {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) {f : H} {q : ℂ} (hf : f ≠ 0)
    (h : Q f = q • f) : q.im = 0 := by
  have h1 : ⟪f, Q f⟫_ℂ = ⟪Q f, f⟫_ℂ := hQ f f
  rw [h, inner_smul_right, inner_smul_left] at h1
  have hff : ⟪f, f⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hf
  have hq : q = (starRingEnd ℂ) q := mul_right_cancel₀ hff h1
  have him := congrArg Complex.im hq
  rw [Complex.conj_im] at him
  linarith

/-- Eigenfunctions of a Hermitian operator belonging to distinct eigenvalues are
orthogonal (Griffiths §3.3.1, Theorem 2). -/
theorem eigenvectors_orthogonal {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) {f g : H} {q q' : ℂ}
    (hf : Q f = q • f) (hg : Q g = q' • g) (hq : q.im = 0) (hne : q ≠ q') :
    ⟪f, g⟫_ℂ = 0 := by
  have h1 : ⟪f, Q g⟫_ℂ = ⟪Q f, g⟫_ℂ := hQ f g
  rw [hg, inner_smul_right, hf, inner_smul_left] at h1
  have hc : (starRingEnd ℂ) q = q := Complex.conj_eq_iff_im.mpr hq
  rw [hc] at h1
  have hsub : (q' - q) * ⟪f, g⟫_ℂ = 0 := by linear_combination h1
  have hne' : q' - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  exact (mul_eq_zero.mp hsub).resolve_left hne'

/-- Helper: the real part of `⟨[Â, B̂]⟩` vanishes for Hermitian `Â, B̂`, since the
commutator of Hermitian operators is skew-Hermitian. -/
private lemma expect_commutator_re_eq_zero {A B : H →ₗ[ℂ] H} (hA : IsHermitian A)
    (hB : IsHermitian B) (ψ : H) : (expect ⁅A, B⁆ ψ).re = 0 := by
  have hconj : (starRingEnd ℂ) (expect ⁅A, B⁆ ψ) = -expect ⁅A, B⁆ ψ := by
    have h1 : expect ⁅A, B⁆ ψ = ⟪A ψ, B ψ⟫_ℂ - ⟪B ψ, A ψ⟫_ℂ := by
      rw [expect, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        inner_sub_right, hA ψ (B ψ), hB ψ (A ψ)]
    rw [h1, map_sub, inner_conj_symm, inner_conj_symm, neg_sub]
  have := congrArg Complex.re hconj
  simp only [Complex.conj_re, Complex.neg_re] at this
  linarith

/-- The quantity `⟨[Â, B̂]⟩ / (2i)` is real for Hermitian `Â, B̂`
(Griffiths §3.5.1, footnote to Eq. 3.62). -/
theorem expect_commutator_div_two_I_im {A B : H →ₗ[ℂ] H} (hA : IsHermitian A)
    (hB : IsHermitian B) (ψ : H) : (expect ⁅A, B⁆ ψ / (2 * I)).im = 0 := by
  have hre := expect_commutator_re_eq_zero hA hB ψ
  simp [Complex.div_im, hre]

/-- Helper: with `f = (Â − ⟨A⟩)Ψ` and `g = (B̂ − ⟨B⟩)Ψ`, the difference
`⟨f|g⟩ − ⟨g|f⟩` equals `⟨[Â, B̂]⟩`. -/
private lemma dev_inner_sub_conj {A B : H →ₗ[ℂ] H} (hA : IsHermitian A) (hB : IsHermitian B)
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    ⟪deviation A ψ, deviation B ψ⟫_ℂ - (starRingEnd ℂ) ⟪deviation A ψ, deviation B ψ⟫_ℂ
      = expect ⁅A, B⁆ ψ := by
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  have hAψ' : ⟪A ψ, ψ⟫_ℂ = expect A ψ := (hA ψ ψ).symm
  have hBψ' : ⟪B ψ, ψ⟫_ℂ = expect B ψ := (hB ψ ψ).symm
  have hcomm : expect ⁅A, B⁆ ψ = ⟪ψ, A (B ψ)⟫_ℂ - ⟪ψ, B (A ψ)⟫_ℂ := by
    rw [expect, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      inner_sub_right]
  have hAB : ⟪ψ, A (B ψ)⟫_ℂ = ⟪A ψ, B ψ⟫_ℂ := hA ψ (B ψ)
  have hBA : ⟪ψ, B (A ψ)⟫_ℂ = ⟪B ψ, A ψ⟫_ℂ := hB ψ (A ψ)
  rw [hcomm, hAB, hBA]
  unfold deviation
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, map_sub,
    map_mul, Complex.conj_conj, inner_conj_symm, hψψ, hAψ', hBψ', mul_one]
  have ha : (starRingEnd ℂ) (expect A ψ) = expect A ψ :=
    Complex.conj_eq_iff_im.mpr (expect_im_eq_zero hA ψ)
  have hb : (starRingEnd ℂ) (expect B ψ) = expect B ψ :=
    Complex.conj_eq_iff_im.mpr (expect_im_eq_zero hB ψ)
  have hψB : ⟪ψ, B ψ⟫_ℂ = expect B ψ := rfl
  simp only [ha, hb, hψB]
  ring

/-- **The generalized uncertainty principle** (Griffiths Eq. 3.62):
`σ_A² σ_B² ≥ ((1/2i) ⟨[Â, B̂]⟩)²`. -/
theorem uncertainty_principle {A B : H →ₗ[ℂ] H} (hA : IsHermitian A) (hB : IsHermitian B)
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    ((expect ⁅A, B⁆ ψ / (2 * I)).re) ^ 2 ≤ variance A ψ * variance B ψ := by
  have hkey := dev_inner_sub_conj hA hB hψ
  have h2I : (2 * I : ℂ) ≠ 0 := by simp
  have hc : expect ⁅A, B⁆ ψ / (2 * I)
      = (((⟪deviation A ψ, deviation B ψ⟫_ℂ).im : ℝ) : ℂ) := by
    rw [← hkey, Complex.sub_conj, div_eq_iff h2I]
    push_cast
    ring
  rw [hc, Complex.ofReal_re]
  have h1 : |(⟪deviation A ψ, deviation B ψ⟫_ℂ).im|
      ≤ ‖deviation A ψ‖ * ‖deviation B ψ‖ :=
    (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 : (⟪deviation A ψ, deviation B ψ⟫_ℂ).im ^ 2
      ≤ (‖deviation A ψ‖ * ‖deviation B ψ‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [mul_pow] at h2
  unfold variance
  exact h2

/-- **Heisenberg's uncertainty principle** (Griffiths Eqs. 1.40, 3.63): if
`[x̂, p̂] = iħ` then `σ_x σ_p ≥ ħ/2`. -/
theorem heisenberg_uncertainty {X P : H →ₗ[ℂ] H} (hX : IsHermitian X) (hP : IsHermitian P)
    {ħ : ℝ} (hħ : 0 ≤ ħ) (hcomm : ⁅X, P⁆ = (I * ħ) • (1 : H →ₗ[ℂ] H)) {ψ : H} (hψ : ‖ψ‖ = 1) :
    ħ / 2 ≤ stdDev X ψ * stdDev P ψ := by
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  have hexp : expect ⁅X, P⁆ ψ = I * (ħ : ℂ) := by
    unfold expect
    rw [hcomm, LinearMap.smul_apply, one_apply_eq_self, inner_smul_right, hψψ, mul_one]
  have hre : (expect ⁅X, P⁆ ψ / (2 * I)).re = ħ / 2 := by
    rw [hexp]
    have h : I * (ħ : ℂ) / (2 * I) = ((ħ / 2 : ℝ) : ℂ) := by
      field_simp
      push_cast
      ring
    rw [h, Complex.ofReal_re]
  have hkey := uncertainty_principle hX hP hψ
  rw [hre] at hkey
  have hvX : 0 ≤ variance X ψ := by unfold variance; positivity
  have hvP : 0 ≤ variance P ψ := by unfold variance; positivity
  have hsq : (ħ / 2) ^ 2 ≤ variance X ψ * variance P ψ := hkey
  unfold stdDev
  rw [← Real.sqrt_mul hvX]
  apply Real.le_sqrt_of_sq_le
  exact hsq

end Quantum
