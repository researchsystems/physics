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

/-- Coordinates of the real inner product on `ℝ³`. -/
lemma inner3 (u v : Vec3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- Multiplicativity of the real sign function `Real.sign`. -/
lemma rsign_mul (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy <;>
    simp [hx, hy, Real.sign_of_pos, Real.sign_of_neg, mul_pos_of_neg_of_neg,
      mul_neg_of_neg_of_pos, mul_neg_of_pos_of_neg]

/-- `Real.sign` is measurable. -/
lemma measurable_rsign : Measurable Real.sign := by
  have h : Real.sign = fun r : ℝ => if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    funext r
    unfold Real.sign
    split_ifs <;> rfl
  rw [h]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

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

/-! ## Figure 12.3: a quantum violation of Bell's inequality (text of Section 12.2) -/

/-- Unit vectors of Figure 12.3: `a = x̂`, `b = ŷ`, and `c` at `45°` to both (in their plane). -/
def figA : Vec3 := WithLp.toLp 2 ![1, 0, 0]
def figB : Vec3 := WithLp.toLp 2 ![0, 1, 0]
def figC : Vec3 := WithLp.toLp 2 ![Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0]

/-- Griffiths Figure 12.3 and the text after Eq. (12.12): quantum mechanics gives
`P(a,b) = 0`, `P(a,c) = P(b,c) = −0.707 (= −√2/2)`, and then
`|P(a,b) − P(a,c)| > 1 + P(b,c)`, i.e. Bell's inequality is violated. -/
theorem fig12_3_violation :
    qmP figA figB = 0 ∧ qmP figA figC = -(Real.sqrt 2 / 2) ∧
      qmP figB figC = -(Real.sqrt 2 / 2) ∧
      1 + qmP figB figC < |qmP figA figB - qmP figA figC| := by
  have h1 : qmP figA figB = 0 := by
    unfold qmP; rw [inner3]; simp [figA, figB]
  have h2 : qmP figA figC = -(Real.sqrt 2 / 2) := by
    unfold qmP; rw [inner3]; simp [figA, figC]
  have h3 : qmP figB figC = -(Real.sqrt 2 / 2) := by
    unfold qmP; rw [inner3]; simp [figB, figC]
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h2, h3]
  have hs : 1 < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have habs : |(0:ℝ) - -(Real.sqrt 2 / 2)| = Real.sqrt 2 / 2 := by
    rw [zero_sub, neg_neg, abs_of_pos (by positivity)]
  rw [habs]
  linarith

end Griffiths.Ch12

/-! ## Problem 12.3 (a classical "baseball" hidden-variable model) -/

namespace Griffiths.Ch12.Problem12_3

open Real

/-- Spin direction `S` of the classical baseball with polar angle `θ` and azimuth `φ`
(hidden variable `λ = (θ, φ)`, Figure 12.5). -/
def spinDir (θ φ : ℝ) : Vec3 :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Detector direction `a = x̂` (Figure 12.5). -/
def dirA : Vec3 := WithLp.toLp 2 ![1, 0, 0]

/-- Detector direction `b` in the `x`–`y` plane, at angle `η` from `a` (Figure 12.5). -/
def dirB (η : ℝ) : Vec3 := WithLp.toLp 2 ![Real.cos η, Real.sin η, 0]

/-- Outcome of the electron detector, `A ≡ sign(a·S_a)` (Problem 12.3). -/
def bbA (θ φ : ℝ) : ℝ := Real.sign (inner ℝ dirA (spinDir θ φ))

/-- Outcome of the positron detector, `B ≡ sign(b·S_b)` with `S_b = −S_a` (Problem 12.3). -/
def bbB (η θ φ : ℝ) : ℝ := Real.sign (inner ℝ (dirB η) (-(spinDir θ φ)))

/-- Griffiths Problem 12.3(a): with `a` along `x̂` and `b` in the `x`–`y` plane at angle `η`,
`A(a,λ) B(b,λ) = −sign[cos φ cos(φ − η)]`. Valid for every `φ` when `sin θ ≠ 0`
(at `sin θ = 0`, i.e. `S` along `±ẑ`, `A = B = 0`; this is a measure-zero set of `λ`). -/
theorem part_a (η θ φ : ℝ) (hθ : Real.sin θ ≠ 0) :
    bbA θ φ * bbB η θ φ = -Real.sign (Real.cos φ * Real.cos (φ - η)) := by
  have hA : inner ℝ dirA (spinDir θ φ) = Real.sin θ * Real.cos φ := by
    rw [inner3]; simp [dirA, spinDir]
  have hB : inner ℝ (dirB η) (-(spinDir θ φ)) = -(Real.sin θ * Real.cos (φ - η)) := by
    rw [inner3, Real.cos_sub]; simp [dirB, spinDir] <;> ring
  have hs : Real.sign (Real.sin θ) * Real.sign (Real.sin θ) = 1 := by
    rcases lt_or_gt_of_ne hθ with h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  unfold bbA bbB
  rw [hA, hB, Real.sign_neg, rsign_mul, rsign_mul, rsign_mul]
  linear_combination (-(Real.sign (Real.cos φ) * Real.sign (Real.cos (φ - η)))) * hs

/-- Uniform distribution of the baseball's spin direction over the unit sphere, in the
coordinates `(θ, φ)`: density `sin θ / (4π)` with respect to `dθ dφ` (Problem 12.3(b),
"launched in any direction"). -/
def sphereDensity (θ : ℝ) : ℝ := Real.sin θ / (4 * π)

/-- Average over the sphere, `∫₀^π dθ ∫₀^{2π} dφ  sin θ/(4π) · f(θ,φ)`. -/
def sphereAvg (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, sphereDensity θ * f θ φ

/-- The sphere density is normalised: `∫ dΩ sin θ/(4π) = 1`. -/
theorem sphereDensity_normalised :
    ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, sphereDensity θ = 1 := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have h : ∀ θ, ∫ φ in (0:ℝ)..2 * π, sphereDensity θ = Real.sin θ / 2 := by
    intro θ
    rw [intervalIntegral.integral_const, smul_eq_mul, sphereDensity]
    field_simp
    ring
  simp only [h]
  rw [intervalIntegral.integral_div, integral_sin, Real.cos_zero, Real.cos_pi]
  norm_num


/-! ### Problem 12.3(b): the uniform average -/

/-- The product `sign(cos φ)·sign(cos(φ−η))`, which is `−A(a,λ)B(b,λ)` by part (a). -/
def sgnCos (η φ : ℝ) : ℝ := Real.sign (Real.cos φ) * Real.sign (Real.cos (φ - η))

/-- `G(η) = ∫₀^{2π} sign(cos φ) sign(cos(φ−η)) dφ`. -/
def Gint (η : ℝ) : ℝ := ∫ φ in (0:ℝ)..2 * π, sgnCos η φ

/-- The integrand `sgnCos η` is bounded and measurable, hence interval integrable. -/
lemma sgnCos_intervalIntegrable (η a b : ℝ) :
    IntervalIntegrable (sgnCos η) volume a b := by
  unfold sgnCos
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1:ℝ)) intervalIntegrable_const ?_ ?_
  · exact ((measurable_rsign.comp Real.continuous_cos.measurable).mul
      (measurable_rsign.comp
        ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).measurable))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun φ => ?_)
    have h1 : |Real.sign (Real.cos φ)| ≤ 1 := by
      rcases Real.sign_apply_eq (Real.cos φ) with h | h | h <;> simp [h]
    have h2 : |Real.sign (Real.cos (φ - η))| ≤ 1 := by
      rcases Real.sign_apply_eq (Real.cos (φ - η)) with h | h | h <;> simp [h]
    simp only [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (Real.sign (Real.cos φ)), abs_nonneg (Real.sign (Real.cos (φ - η)))]

/-- An integral of a function that is constant `c` on the open interval `(a,b)` (for
`a ≤ b`): the endpoints are a null set and do not matter. -/
lemma integral_piece {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : ∀ x ∈ Set.Ioo a b, f x = c) :
    ∫ x in a..b, f x = c * (b - a) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  · rw [intervalIntegral.integral_congr_ae (g := fun _ => c)]
    · simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    · rw [MeasureTheory.ae_iff]
      refine measure_mono_null ?_ (measure_singleton b)
      intro x hx
      simp only [Set.mem_setOf_eq, not_imp] at hx
      obtain ⟨hxI, hfx⟩ := hx
      rw [Set.uIoc_of_le h.le] at hxI
      rw [Set.mem_singleton_iff]
      by_contra hxb
      exact hfx (hc x ⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩)

/-- Piecewise evaluation of `G(η)` for `0 ≤ η ≤ π/2`: the integrand is `+1, −1, +1, −1, +1`
on the five arcs `(0,π/2)`, `(π/2,η+π/2)`, `(η+π/2,3π/2)`, `(3π/2,η+3π/2)`, `(η+3π/2,2π)`. -/
lemma Gint_small (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ π / 2) : Gint η = 2 * π - 4 * η := by
  have hπ := Real.pi_pos
  have hI := sgnCos_intervalIntegrable η
  have P1 : ∀ x ∈ Set.Ioo (0:ℝ) (π / 2), sgnCos η x = 1 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    unfold sgnCos
    have c1 : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx2⟩
    have c2 : 0 < Real.cos (x - η) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [Real.sign_of_pos c1, Real.sign_of_pos c2]; norm_num
  have P2 : ∀ x ∈ Set.Ioo (π / 2) (η + π / 2), sgnCos η x = -1 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    unfold sgnCos
    have c1 : Real.cos x < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hx1 (by linarith)
    have c2 : 0 < Real.cos (x - η) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [Real.sign_of_neg c1, Real.sign_of_pos c2]; norm_num
  have P3 : ∀ x ∈ Set.Ioo (η + π / 2) (3 * π / 2), sgnCos η x = 1 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    unfold sgnCos
    have c1 : Real.cos x < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have c2 : Real.cos (x - η) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    rw [Real.sign_of_neg c1, Real.sign_of_neg c2]; norm_num
  have P4 : ∀ x ∈ Set.Ioo (3 * π / 2) (η + 3 * π / 2), sgnCos η x = -1 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    unfold sgnCos
    have e1 : Real.cos x = Real.cos (x - 2 * π) := (Real.cos_sub_two_pi x).symm
    have c1 : 0 < Real.cos x := by
      rw [e1]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have c2 : Real.cos (x - η) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    rw [Real.sign_of_pos c1, Real.sign_of_neg c2]; norm_num
  have P5 : ∀ x ∈ Set.Ioo (η + 3 * π / 2) (2 * π), sgnCos η x = 1 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    unfold sgnCos
    have e1 : Real.cos x = Real.cos (x - 2 * π) := (Real.cos_sub_two_pi x).symm
    have e2 : Real.cos (x - η) = Real.cos (x - η - 2 * π) := (Real.cos_sub_two_pi (x - η)).symm
    have c1 : 0 < Real.cos x := by
      rw [e1]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have c2 : 0 < Real.cos (x - η) := by
      rw [e2]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [Real.sign_of_pos c1, Real.sign_of_pos c2]; norm_num
  have e4 := intervalIntegral.integral_add_adjacent_intervals
    (hI 0 (η + 3 * π / 2)) (hI (η + 3 * π / 2) (2 * π))
  have e3 := intervalIntegral.integral_add_adjacent_intervals
    (hI 0 (3 * π / 2)) (hI (3 * π / 2) (η + 3 * π / 2))
  have e2 := intervalIntegral.integral_add_adjacent_intervals
    (hI 0 (η + π / 2)) (hI (η + π / 2) (3 * π / 2))
  have e1 := intervalIntegral.integral_add_adjacent_intervals
    (hI 0 (π / 2)) (hI (π / 2) (η + π / 2))
  unfold Gint
  rw [← e4, ← e3, ← e2, ← e1]
  rw [integral_piece (by linarith) P1, integral_piece (by linarith) P2,
    integral_piece (by linarith) P3, integral_piece (by linarith) P4,
    integral_piece (by linarith) P5]
  ring

/-- Periodicity and the reflection `η ↦ −η`: `G(−η) = G(η)`. -/
lemma Gint_neg (η : ℝ) : Gint (-η) = Gint η := by
  have hper : Function.Periodic (sgnCos (-η)) (2 * π) := by
    intro x
    unfold sgnCos
    rw [show x + 2 * π - -η = (x - -η) + 2 * π by ring, Real.cos_add_two_pi, Real.cos_add_two_pi]
  have e1 : ∫ φ in (0:ℝ)..2 * π, sgnCos η φ = ∫ φ in (0:ℝ)..2 * π, sgnCos (-η) (-φ) := by
    apply intervalIntegral.integral_congr
    intro φ _
    show sgnCos η φ = sgnCos (-η) (-φ)
    unfold sgnCos
    rw [show -φ - -η = -(φ - η) by ring, Real.cos_neg, Real.cos_neg]
  have e2 : ∫ φ in (0:ℝ)..2 * π, sgnCos (-η) (-φ)
      = ∫ φ in (-(2 * π))..(-0), sgnCos (-η) φ :=
    intervalIntegral.integral_comp_neg (sgnCos (-η))
  have h := hper.intervalIntegral_add_eq (-(2 * π)) 0
  have h' : ∫ x in (-(2 * π))..(-0), sgnCos (-η) x = ∫ x in (0:ℝ)..2 * π, sgnCos (-η) x := by
    simpa using h
  unfold Gint
  rw [e1, e2, h']

/-- Reflection `η ↦ π − η`: `G(π−η) = −G(η)`. -/
lemma Gint_pi_sub (η : ℝ) : Gint (π - η) = -Gint η := by
  have e : ∀ φ, sgnCos (π - η) φ = -(sgnCos (-η) φ) := by
    intro φ
    unfold sgnCos
    rw [show φ - (π - η) = (φ - -η) - π by ring, Real.cos_sub_pi, Real.sign_neg]
    ring
  have h : Gint (π - η) = -Gint (-η) := by
    unfold Gint
    simp only [e, intervalIntegral.integral_neg]
  rw [h, Gint_neg]

/-- `G(η) = 2π − 4η` for `0 ≤ η ≤ π`. -/
lemma Gint_formula_of_le (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ π) : Gint η = 2 * π - 4 * η := by
  rcases le_total η (π / 2) with h | h
  · exact Gint_small η h0 h
  · have h2 := Gint_pi_sub (π - η)
    rw [show π - (π - η) = η by ring, Gint_small (π - η) (by linarith) (by linarith)] at h2
    linarith

/-- `G(η) = 2π − 4|η|` for `|η| ≤ π`. -/
lemma Gint_eq_of_abs_le (η : ℝ) (h : |η| ≤ π) : Gint η = 2 * π - 4 * |η| := by
  rcases le_total 0 η with h0 | h0
  · rw [abs_of_nonneg h0]
    exact Gint_formula_of_le η h0 (abs_le.mp h).2
  · have hb := abs_le.mp h
    have h2 := Gint_formula_of_le (-η) (by linarith) (by linarith)
    rw [Gint_neg] at h2
    rw [abs_of_nonpos h0]
    linarith

/-- Griffiths Problem 12.3(b): with the baseballs launched uniformly over all directions,
the average of the product of outcomes is `P(a,b) = 2|η|/π − 1` for `|η| ≤ π`. -/
theorem part_b (η : ℝ) (hη : |η| ≤ π) :
    sphereAvg (fun θ φ => bbA θ φ * bbB η θ φ) = 2 * |η| / π - 1 := by
  have hpi := Real.pi_pos
  have hinner : ∀ θ, ∫ φ in (0:ℝ)..2 * π, sphereDensity θ * (bbA θ φ * bbB η θ φ)
      = sphereDensity θ * (-Gint η) := by
    intro θ
    by_cases hs : Real.sin θ = 0
    · simp [sphereDensity, hs]
    · have hpt : ∀ φ, bbA θ φ * bbB η θ φ = -sgnCos η φ := by
        intro φ
        rw [part_a η θ φ hs, sgnCos, rsign_mul]
      simp only [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, Gint]
  have hsum : sphereAvg (fun θ φ => bbA θ φ * bbB η θ φ)
      = ∫ θ in (0:ℝ)..π, sphereDensity θ * (-Gint η) := by
    unfold sphereAvg
    simp only [hinner]
  rw [hsum]
  have hrw : ∀ θ, sphereDensity θ * (-Gint η) = (-Gint η / (4 * π)) * Real.sin θ := by
    intro θ
    unfold sphereDensity
    ring
  simp only [hrw]
  rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi,
    Gint_eq_of_abs_le η hη]
  field_simp
  ring


/-! ### Problem 12.3(c): agreement with the quantum prediction -/

/-- The quantum prediction for `a = x̂`, `b = dirB η`: `P(a,b) = −a·b = −cos η` (Eq. 12.4). -/
theorem qmP_dirA_dirB (η : ℝ) : qmP dirA (dirB η) = -Real.cos η := by
  unfold qmP
  rw [inner3]
  simp [dirA, dirB]

/-- Strict Jordan-type bound: `cos z > 1 − 2z/π` for `0 < z < π/2`. -/
lemma jordan_strict {z : ℝ} (h0 : 0 < z) (h1 : z < π / 2) : 1 - 2 * z / π < Real.cos z := by
  have hπ := Real.pi_pos
  have h := Real.mul_lt_sin (x := π / 2 - z) (by linarith) (by linarith)
  rw [Real.sin_pi_div_two_sub] at h
  have e : 2 / π * (π / 2 - z) = 1 - 2 * z / π := by
    field_simp
  have e' : 2 * z / π = 2 / π * z := by ring
  linarith

/-- Solutions of `2x/π − 1 = −cos x` on `[0, π]`: exactly `x = 0, π/2, π`. -/
lemma agree_key (x : ℝ) (h0 : 0 ≤ x) (hπ' : x ≤ π) :
    2 * x / π - 1 = -Real.cos x ↔ x = 0 ∨ x = π / 2 ∨ x = π := by
  have hπ := Real.pi_pos
  constructor
  · intro h
    rcases lt_trichotomy x (π / 2) with hlt | heq | hgt
    · rcases eq_or_lt_of_le h0 with h0' | hpos
      · exact Or.inl h0'.symm
      · exfalso
        have hj := jordan_strict hpos hlt
        linarith
    · exact Or.inr (Or.inl heq)
    · rcases eq_or_lt_of_le hπ' with hpi | hlt'
      · exact Or.inr (Or.inr hpi)
      · exfalso
        have hy := jordan_strict (z := π - x) (by linarith) (by linarith)
        have hc : Real.cos (π - x) = -Real.cos x := Real.cos_pi_sub x
        rw [hc] at hy
        have e : 2 * (π - x) / π = 2 - 2 * x / π := by
          field_simp
        linarith
  · rintro (rfl | rfl | rfl)
    · norm_num
    · have e : 2 * (π / 2) / π = 1 := by field_simp
      norm_num [e]
    · norm_num [Real.pi_ne_zero]

/-- Griffiths Problem 12.3(c) (the agreement set; the sketch of the graph is not formalised):
the hidden-variable prediction `2|η|/π − 1` agrees with the quantum prediction `−cos η` for
`|η| ≤ π` exactly when `η ∈ {0, ±π/2, ±π}`. -/
theorem part_c (η : ℝ) (hη : |η| ≤ π) :
    2 * |η| / π - 1 = -Real.cos η ↔
      η = 0 ∨ η = π / 2 ∨ η = -(π / 2) ∨ η = π ∨ η = -π := by
  have hπ := Real.pi_pos
  rw [← Real.cos_abs η, agree_key |η| (abs_nonneg η) hη]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (abs_eq_zero.mp h)
    · rcases (abs_eq (show (0:ℝ) ≤ π / 2 by linarith)).mp h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
    · rcases (abs_eq (show (0:ℝ) ≤ π by linarith)).mp h with h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  · rintro (h | h | h | h | h)
    · exact Or.inl (by rw [h, abs_zero])
    · exact Or.inr (Or.inl (by rw [h, abs_of_pos (show (0:ℝ) < π / 2 by linarith)]))
    · exact Or.inr (Or.inl (by
        rw [h, abs_neg, abs_of_pos (show (0:ℝ) < π / 2 by linarith)]))
    · exact Or.inr (Or.inr (by rw [h, abs_of_pos (show (0:ℝ) < π by linarith)]))
    · exact Or.inr (Or.inr (by
        rw [h, abs_neg, abs_of_pos (show (0:ℝ) < π by linarith)]))

/-! ### Problem 12.3(d): the Bell inequality is the triangle inequality on the sphere -/

/-- The hidden-variable prediction written in terms of the angle `∠(a,b)` between the unit
vectors: `P(a,b) = 2∠(a,b)/π − 1` (Problem 12.3(b) with `|η| = ∠(a,b)`). -/
def hvAnglePred (a b : Vec3) : ℝ := 2 * InnerProductGeometry.angle a b / π - 1

/-- Griffiths Problem 12.3(d): for any three vectors (in particular unit vectors `a`, `b`, `c`
on the sphere), the Bell inequality `|P(a,b) − P(a,c)| ≤ 1 + P(b,c)` holds for the
hidden-variable prediction of part (b). It reduces to the triangle inequality for the
angular distance `∠` on the sphere, `∠(a,c) ≤ ∠(a,b) + ∠(b,c)`. -/
theorem part_d (a b c : Vec3) :
    |hvAnglePred a b - hvAnglePred a c| ≤ 1 + hvAnglePred b c := by
  have hπ := Real.pi_pos
  have h1 := InnerProductGeometry.angle_le_angle_add_angle a b c
  have h2 := InnerProductGeometry.angle_le_angle_add_angle a c b
  rw [InnerProductGeometry.angle_comm c b] at h2
  have hk0 : (0:ℝ) ≤ 2 / π := by positivity
  have e : ∀ x : ℝ, 2 * x / π = 2 / π * x := fun x => by ring
  have m1 := mul_le_mul_of_nonneg_left h1 hk0
  have m2 := mul_le_mul_of_nonneg_left h2 hk0
  rw [mul_add] at m1 m2
  unfold hvAnglePred
  simp only [e]
  rw [abs_le]
  constructor <;> linarith

end Griffiths.Ch12.Problem12_3
