import Mathlib

/-!
# Griffiths & Schroeter, Chapter 12, Section 12.2: Bell's Theorem (Afterword)

Formalised content (book pp. 449–453, PDF pp. 455–461):

* **Quantum prediction for the EPRB experiment.** The electron–positron pair is in the
  singlet state `(|↑↓⟩ − |↓↑⟩)/√2`; the average product of spin measurements along unit
  vectors `a`, `b` (spin in units of ħ/2) is the expectation value of `(σ·a) ⊗ (σ·b)`.
  We prove `P(a,b) = −a·b` (Eq. 12.4, the Griffiths Problem 4.59 result), and hence
  `P(a,a) = −1` (Eq. 12.2) and `P(a,−a) = +1` (Eq. 12.3).
* **Local hidden variable theory.** With hidden variable `ℓ` (a measure space `(Λ, μ)`,
  density `ρ` with `∫ ρ dμ = 1`), detector outcomes `A(a,ℓ)`, `B(b,ℓ)` taking values `±1`
  (Eq. 12.5), perfect anticorrelation for aligned detectors (Eq. 12.6), and the average
  `P(a,b) = ∫ ρ A B dℓ` (Eq. 12.7), we derive Eqs. (12.8)–(12.12), the Bell inequality
  `|P(a,b) − P(a,c)| ≤ 1 + P(b,c)`.
* The numerical counterexample of the text (Figure 12.3: `P(a,b) = 0`, `P(a,c) = P(b,c) = −0.707`)
  violates the inequality (`0.707 ≰ 0.293`).
* **Problem 12.3** (deterministic classical "baseball" hidden variable model): part (a)
  (`A·B = −sign[cos φ cos(φ−η)]`), part (b) (uniform average gives `2|η|/π − 1`), part (c)
  (the agreement set with `−cos η` is `η ∈ {0, ±π/2, ±π}`), and part (d) (the
  inequality reduces to the triangle inequality for angles on the sphere).

Vectors are `EuclideanSpace ℝ (Fin 3)`; `a i` is the i-th Cartesian component.
Spin Pauli matrices and the singlet are written explicitly in the `ℂ²` basis `{|↑⟩, |↓⟩}`.
-/

noncomputable section

open Complex MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Griffiths.Ch12

/-- Three-dimensional real vectors (unit vectors `a`, `b`, `c` of Bell's theorem). -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-! ## Quantum prediction (Eqs. 12.2–12.4) -/

/-- The operator `σ·a = a_x σ_x + a_y σ_y + a_z σ_z` on the spin-½ space `ℂ²`
(Pauli matrices in the basis `{|↑⟩, |↓⟩}`). This is the spin component along `a`,
in units of `ħ/2`. -/
def sigmaDot (a : Vec3) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a 2 : ℂ), (a 0 : ℂ) - (a 1 : ℂ) * I; (a 0 : ℂ) + (a 1 : ℂ) * I, -(a 2 : ℂ)]

/-- Coefficients of the singlet state `(|↑↓⟩ − |↓↑⟩)/√2` in the product basis
`|i⟩⊗|j⟩` (row `i` = electron spin, column `j` = positron spin). -/
def singletCoef : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ); -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), 0]

/-- Quantum expectation `⟨ψ| (σ·a)⊗(σ·b) |ψ⟩` in the singlet state `ψ`, written out
in components: `(Mψ)_{ij} = ∑_{k,l} (σ·a)_{ik} (σ·b)_{jl} ψ_{kl}`. This is the
average of the product of the two spin measurements, `P(a,b)` of Griffiths Eq. (12.4). -/
def spinCorrelation (a b : Vec3) : ℂ :=
  ∑ i, ∑ j, conj (singletCoef i j) * ∑ k, ∑ l, sigmaDot a i k * sigmaDot b j l * singletCoef k l

/-- The quantum prediction `P(a,b) = −a·b` (Griffiths Eq. (12.4)), as a real number. -/
def qmP (a b : Vec3) : ℝ := -(inner ℝ a b)

/-- Griffiths Eq. (12.4) (see also Problem 4.59): for the singlet state the average of
the product of spin measurements along `a` and `b` is `−a·b`. Proved for all real
vectors `a`, `b` (the statement holds without normalisation). -/
theorem spinCorrelation_eq_qmP (a b : Vec3) : spinCorrelation a b = (qmP a b : ℂ) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp [spinCorrelation, qmP, sigmaDot, singletCoef, PiLp.inner_apply, Fin.sum_univ_two,
    Fin.sum_univ_three]
  apply Complex.ext <;> simp <;> ring_nf <;> simp [h2] <;> ring

/-- Griffiths Eq. (12.2): if the detectors are parallel, `P(a,a) = −1`. -/
theorem qmP_self_of_unit {a : Vec3} (ha : ‖a‖ = 1) : qmP a a = -1 := by
  have h := real_inner_self_eq_norm_sq a
  rw [ha] at h
  unfold qmP
  rw [show inner ℝ a a = 1 by linarith]

/-- Griffiths Eq. (12.2) in the form of the singlet expectation value. -/
theorem spinCorrelation_self_of_unit {a : Vec3} (ha : ‖a‖ = 1) :
    spinCorrelation a a = -1 := by
  rw [spinCorrelation_eq_qmP, qmP_self_of_unit ha]
  norm_num

/-- Griffiths Eq. (12.3): if the detectors are anti-parallel (`b = −a`), `P(a,−a) = +1`. -/
theorem qmP_neg_self_of_unit {a : Vec3} (ha : ‖a‖ = 1) : qmP a (-a) = 1 := by
  have h := real_inner_self_eq_norm_sq a
  rw [ha] at h
  unfold qmP
  rw [inner_neg_right, show inner ℝ a a = 1 by linarith]
  norm_num

/-! ## Local hidden variable theory (Eqs. 12.5–12.12) -/

/-- The values `±1` of a single spin measurement (Griffiths Eq. (12.5)). -/
def IsPmOne (x : ℝ) : Prop := x = 1 ∨ x = -1

/-- Griffiths Eq. (12.7): the average of the product of the two measurements,
`P(a,b) = ∫ ρ(ℓ) A(a,ℓ) B(b,ℓ) dℓ`, where `dℓ` is the measure `μ` on the hidden variable
space `Λ` and `ρ` is the probability density of `ℓ` (Eq. 12.7 is taken as the definition). -/
def hvP {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) (ρ : Λ → ℝ)
    (A B : Vec3 → Λ → ℝ) (a b : Vec3) : ℝ :=
  ∫ ℓ, ρ ℓ * A a ℓ * B b ℓ ∂μ

/-- Griffiths Eq. (12.5) as a hypothesis: `A(a,ℓ) = ±1` and `B(b,ℓ) = ±1` for every
orientation and every hidden variable `ℓ`. -/
def LHVOutcomes {Λ : Type*} (A B : Vec3 → Λ → ℝ) : Prop :=
  (∀ a ℓ, IsPmOne (A a ℓ)) ∧ (∀ b ℓ, IsPmOne (B b ℓ))

/-- Griffiths Eq. (12.6) as a hypothesis: for aligned detectors the outcomes are
perfectly anti-correlated, `A(a,ℓ) = −B(a,ℓ)`, regardless of `ℓ`. -/
def LHVAligned {Λ : Type*} (A B : Vec3 → Λ → ℝ) : Prop :=
  ∀ a ℓ, A a ℓ = -B a ℓ

/-- Integrability of `ρ(ℓ) f(ℓ) g(ℓ)` when `ρ ≥ 0` is integrable and `f, g` take only
the values `±1` (measurable). Used for the linearity steps behind Eqs. (12.9)–(12.12). -/
lemma integrable_rho_mul_pmOne {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    {ρ : Λ → ℝ} (hρ0 : ∀ ℓ, 0 ≤ ρ ℓ) (hρ : Integrable ρ μ) {f g : Λ → ℝ}
    (hf : ∀ ℓ, IsPmOne (f ℓ)) (hg : ∀ ℓ, IsPmOne (g ℓ))
    (hfm : Measurable f) (hgm : Measurable g) :
    Integrable (fun ℓ => ρ ℓ * f ℓ * g ℓ) μ := by
  refine hρ.mono' ?_ ?_
  · exact (hρ.aestronglyMeasurable.mul hfm.aestronglyMeasurable).mul hgm.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun ℓ => ?_)
    have hf' : |f ℓ| = 1 := by rcases hf ℓ with h | h <;> simp [h]
    have hg' : |g ℓ| = 1 := by rcases hg ℓ with h | h <;> simp [h]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 ℓ), hf', hg', mul_one, le_refl]

/-- Griffiths Eq. (12.8): using `A(a,ℓ) = −B(a,ℓ)` (Eq. 12.6),
`P(a,b) = −∫ ρ(ℓ) A(a,ℓ) A(b,ℓ) dℓ`. -/
theorem hvP_eq_neg_integral {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) (ρ : Λ → ℝ)
    {A B : Vec3 → Λ → ℝ} (hAB : LHVAligned A B) (a b : Vec3) :
    hvP μ ρ A B a b = -∫ ℓ, ρ ℓ * A a ℓ * A b ℓ ∂μ := by
  unfold hvP
  rw [← integral_neg]
  congr 1
  ext ℓ
  have h := hAB b ℓ
  rw [show B b ℓ = -A b ℓ by linarith]
  ring

/-- Griffiths Eq. (12.9): `P(a,b) − P(a,c) = −∫ ρ [A(a)A(b) − A(a)A(c)] dℓ`. -/
theorem hvP_sub_eq {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) {ρ : Λ → ℝ}
    (hρ0 : ∀ ℓ, 0 ≤ ρ ℓ) (hρ : Integrable ρ μ)
    {A B : Vec3 → Λ → ℝ} (hA : ∀ a ℓ, IsPmOne (A a ℓ)) (hAm : ∀ a, Measurable (A a))
    (hAB : LHVAligned A B) (a b c : Vec3) :
    hvP μ ρ A B a b - hvP μ ρ A B a c
      = -∫ ℓ, ρ ℓ * (A a ℓ * A b ℓ - A a ℓ * A c ℓ) ∂μ := by
  rw [hvP_eq_neg_integral μ ρ hAB a b, hvP_eq_neg_integral μ ρ hAB a c]
  have h1 := integrable_rho_mul_pmOne μ hρ0 hρ (hA a) (hA b) (hAm a) (hAm b)
  have h2 := integrable_rho_mul_pmOne μ hρ0 hρ (hA a) (hA c) (hAm a) (hAm c)
  have h3 : ∫ ℓ, ρ ℓ * (A a ℓ * A b ℓ - A a ℓ * A c ℓ) ∂μ
      = ∫ ℓ, ρ ℓ * A a ℓ * A b ℓ ∂μ - ∫ ℓ, ρ ℓ * A a ℓ * A c ℓ ∂μ := by
    rw [← integral_sub h1 h2]
    congr 1
    ext ℓ
    ring
  rw [h3]
  ring

/-- Griffiths Eq. (12.10): `P(a,b) − P(a,c) = −∫ ρ [1 − A(b)A(c)] A(a)A(b) dℓ`
(uses `A(b,ℓ)² = 1`, Eq. 12.5). -/
theorem hvP_sub_eq_factored {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) {ρ : Λ → ℝ}
    (hρ0 : ∀ ℓ, 0 ≤ ρ ℓ) (hρ : Integrable ρ μ)
    {A B : Vec3 → Λ → ℝ} (hA : ∀ a ℓ, IsPmOne (A a ℓ)) (hAm : ∀ a, Measurable (A a))
    (hAB : LHVAligned A B) (a b c : Vec3) :
    hvP μ ρ A B a b - hvP μ ρ A B a c
      = -∫ ℓ, ρ ℓ * (1 - A b ℓ * A c ℓ) * A a ℓ * A b ℓ ∂μ := by
  rw [hvP_sub_eq μ hρ0 hρ hA hAm hAB a b c]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun ℓ => ?_)
  have hb2 : A b ℓ * A b ℓ = 1 := by
    rcases hA b ℓ with h | h <;> rw [h] <;> norm_num
  linear_combination (ρ ℓ * A a ℓ * A c ℓ) * hb2

/-- Griffiths Eq. (12.11): `|P(a,b) − P(a,c)| ≤ ∫ ρ(ℓ) [1 − A(b,ℓ)A(c,ℓ)] dℓ`. -/
theorem abs_hvP_sub_le {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) {ρ : Λ → ℝ}
    (hρ0 : ∀ ℓ, 0 ≤ ρ ℓ) (hρ : Integrable ρ μ)
    {A B : Vec3 → Λ → ℝ} (hA : ∀ a ℓ, IsPmOne (A a ℓ)) (hAm : ∀ a, Measurable (A a))
    (hAB : LHVAligned A B) (a b c : Vec3) :
    |hvP μ ρ A B a b - hvP μ ρ A B a c|
      ≤ ∫ ℓ, ρ ℓ * (1 - A b ℓ * A c ℓ) ∂μ := by
  rw [hvP_sub_eq_factored μ hρ0 hρ hA hAm hAB a b c, abs_neg, ← Real.norm_eq_abs]
  have hint : Integrable (fun ℓ => ρ ℓ * (1 - A b ℓ * A c ℓ)) μ := by
    have h := hρ.sub (integrable_rho_mul_pmOne μ hρ0 hρ (hA b) (hA c) (hAm b) (hAm c))
    refine h.congr (Filter.Eventually.of_forall (fun ℓ => ?_))
    simp only [Pi.sub_apply]
    ring
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun ℓ => norm_nonneg _)) hint
    (Filter.Eventually.of_forall (fun ℓ => ?_))
  have hb : IsPmOne (A b ℓ) := hA b ℓ
  have hc : IsPmOne (A c ℓ) := hA c ℓ
  have ha : IsPmOne (A a ℓ) := hA a ℓ
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    simp only [ha, hb, hc] <;> norm_num [Real.norm_eq_abs, abs_of_nonneg (hρ0 ℓ)]

/-- Griffiths Eq. (12.12) (the Bell inequality): for any local hidden variable theory
satisfying Eqs. (12.5)–(12.6) with normalised density `∫ ρ dℓ = 1`,
`|P(a,b) − P(a,c)| ≤ 1 + P(b,c)`. -/
theorem bell_inequality {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) {ρ : Λ → ℝ}
    (hρ0 : ∀ ℓ, 0 ≤ ρ ℓ) (hρ : Integrable ρ μ) (hnorm : ∫ ℓ, ρ ℓ ∂μ = 1)
    {A B : Vec3 → Λ → ℝ} (hA : ∀ a ℓ, IsPmOne (A a ℓ)) (hAm : ∀ a, Measurable (A a))
    (hAB : LHVAligned A B) (a b c : Vec3) :
    |hvP μ ρ A B a b - hvP μ ρ A B a c| ≤ 1 + hvP μ ρ A B b c := by
  have h11 := abs_hvP_sub_le μ hρ0 hρ hA hAm hAB a b c
  have hint : Integrable (fun ℓ => ρ ℓ * (1 - A b ℓ * A c ℓ)) μ := by
    have h := hρ.sub (integrable_rho_mul_pmOne μ hρ0 hρ (hA b) (hA c) (hAm b) (hAm c))
    refine h.congr (Filter.Eventually.of_forall (fun ℓ => ?_))
    simp only [Pi.sub_apply]
    ring
  have h2 : ∫ ℓ, ρ ℓ * (1 - A b ℓ * A c ℓ) ∂μ = 1 + hvP μ ρ A B b c := by
    rw [hvP_eq_neg_integral μ ρ hAB b c]
    have e : ∀ ℓ, ρ ℓ * (1 - A b ℓ * A c ℓ) = ρ ℓ - ρ ℓ * A b ℓ * A c ℓ := fun ℓ => by ring
    simp_rw [e]
    rw [integral_sub hρ (integrable_rho_mul_pmOne μ hρ0 hρ (hA b) (hA c) (hAm b) (hAm c)), hnorm]
    ring
  linarith

end Griffiths.Ch12
