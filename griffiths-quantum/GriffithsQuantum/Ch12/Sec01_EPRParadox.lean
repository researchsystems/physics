import Mathlib

/-!
# Griffiths & Schroeter, Chapter 12, Section 12.1: The EPR Paradox (Afterword)

Formalised content (book pp. 447–448):

* Bohm's version of the EPR experiment: the pion (spin zero) decays into an electron
  and a positron in the singlet configuration `(|↑↓⟩ − |↓↑⟩)/√2`, Eq. (12.1).
  We record its coefficients in the product basis `{|↑⟩, |↓⟩} ⊗ {|↑⟩, |↓⟩}`, prove
  normalisation, anticorrelation (opposite spins, each combination with probability 1/2),
  and that it is not a product state (it is entangled).
* Problem 12.1 (entangled states): `α|φa⟩|φb⟩ + β|φb⟩|φa⟩` with `α ≠ 0`, `β ≠ 0`
  is not a product `|ψr⟩|ψs⟩` for any one-particle states. Proved in the abstract
  tensor product `H ⊗ H` of an inner product space `H` containing an orthonormal pair.
* Problem 12.2 (Einstein's boxes): a particle in the ground state of an infinite square
  well `[0, a]`, with a partition at `a/2`. The probability of being in each half is `1/2`;
  after a "yes" measurement in `B₁ = [0, a/2)` the wave function is `√2 ψ₁` on `B₁` and
  vanishes on `B₂`. Part (a) asks for Einstein's interpretation, which is discursive and
  is not formalised.

Everything in the EPR section is a claim about states; there are no Dirac deltas and no
numerical parts.
-/

noncomputable section

open Complex
open scoped InnerProductSpace ComplexConjugate TensorProduct

namespace Griffiths.Ch12

/-! ### The amplitude `1/√2` -/

/-- The real number `1/√2`, viewed as a complex number (the amplitude in Griffiths Eq. (12.1)). -/
def amp : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma sqrt2_inv_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma amp_mul_amp : amp * amp = 1 / 2 := by
  unfold amp
  rw [← Complex.ofReal_mul, sqrt2_inv_mul_self]
  norm_num

lemma norm_amp_sq : ‖amp‖ ^ 2 = 1 / 2 := by
  unfold amp
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### Griffiths Eq. (12.1): the singlet state -/

/-- Griffiths Eq. (12.1): the coefficients of the singlet state `(|↑↓⟩ − |↓↑⟩)/√2` in the
product basis. The index `0` denotes spin up and `1` spin down; the entry `(i, j)` is the
coefficient of `|i⟩₁ ⊗ |j⟩₂` (electron ⊗ positron). -/
def singletCoeff : Fin 2 → Fin 2 → ℂ := ![![0, amp], ![-amp, 0]]

/-- Griffiths Eq. (12.1) is normalised: `Σᵢⱼ |cᵢⱼ|² = 1`. -/
theorem singlet_normalized : ∑ i, ∑ j, ‖singletCoeff i j‖ ^ 2 = 1 := by
  norm_num [singletCoeff, Fin.sum_univ_two, norm_neg, norm_amp_sq]

/-- Griffiths Eq. (12.1), anticorrelation (text after Eq. (12.1)): the components
`|↑↑⟩` and `|↓↓⟩` have zero amplitude, and each of the two opposite-spin combinations
`|↑↓⟩`, `|↓↑⟩` occurs with probability `1/2`. -/
theorem singlet_anticorrelated :
    singletCoeff 0 0 = 0 ∧ singletCoeff 1 1 = 0 ∧
      ‖singletCoeff 0 1‖ ^ 2 = 1 / 2 ∧ ‖singletCoeff 1 0‖ ^ 2 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [singletCoeff]
  · simp [singletCoeff]
  · norm_num [singletCoeff, norm_amp_sq]
  · norm_num [singletCoeff, norm_amp_sq, norm_neg]

/-- Griffiths Eq. (12.1), text after it: if the electron is found spin up, the positron is
certainly spin down. Conditional probability `P(positron ↓ | electron ↑) = 1`. -/
theorem singlet_conditional_up :
    ‖singletCoeff 0 1‖ ^ 2 / (‖singletCoeff 0 0‖ ^ 2 + ‖singletCoeff 0 1‖ ^ 2) = 1 := by
  norm_num [singletCoeff, norm_amp_sq]

/-- Griffiths Eq. (12.1), text after it: if the electron is found spin down, the positron is
certainly spin up. Conditional probability `P(positron ↑ | electron ↓) = 1`. -/
theorem singlet_conditional_down :
    ‖singletCoeff 1 0‖ ^ 2 / (‖singletCoeff 1 1‖ ^ 2 + ‖singletCoeff 1 0‖ ^ 2) = 1 := by
  norm_num [singletCoeff, norm_amp_sq, norm_neg]

/-- A coefficient matrix `c` describes a product state when `c i j = r i * s j` for some
one-particle coefficient vectors `r`, `s`. -/
def IsProductCoeff (c : Fin 2 → Fin 2 → ℂ) : Prop :=
  ∃ r s : Fin 2 → ℂ, ∀ i j, c i j = r i * s j

/-- Griffiths Eq. (12.1) is entangled: the singlet state is not a product of one-particle
states (the text: "the classic example of an entangled state", Problem 12.1). -/
theorem singlet_not_product : ¬ IsProductCoeff singletCoeff := by
  rintro ⟨r, s, h⟩
  have h00 : (0 : ℂ) = r 0 * s 0 := h 0 0
  have h01 : amp = r 0 * s 1 := h 0 1
  have h10 : -amp = r 1 * s 0 := h 1 0
  have h11 : (0 : ℂ) = r 1 * s 1 := h 1 1
  have key : (r 0 * s 1) * (r 1 * s 0) = (r 0 * s 0) * (r 1 * s 1) := by ring
  rw [← h01, ← h10, ← h00, ← h11] at key
  have h2 : amp * amp = 0 := by linear_combination -key
  rw [amp_mul_amp] at h2
  norm_num at h2

/-! ### Problem 12.1: entangled states -/

namespace Problem12_1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The bilinear form `(x, y) ↦ ⟨u|x⟩ ⟨v|y⟩` on `H`. -/
def pairFun (u v : H) : H →ₗ[ℂ] H →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y : H => ⟪u, x⟫_ℂ * ⟪v, y⟫_ℂ)
    (fun m₁ m₂ n => by simp only [inner_add_right]; ring)
    (fun c m n => by simp only [inner_smul_right, smul_eq_mul]; ring)
    (fun m n₁ n₂ => by simp only [inner_add_right]; ring)
    (fun c m n => by simp only [inner_smul_right, smul_eq_mul]; ring)

/-- The linear functional `ψ ⊗ χ ↦ ⟨u|ψ⟩ ⟨v|χ⟩` on the tensor product `H ⊗ H`. -/
def tprodFun (u v : H) : H ⊗[ℂ] H →ₗ[ℂ] ℂ := TensorProduct.lift (pairFun u v)

lemma tprodFun_tmul (u v x y : H) :
    tprodFun u v (x ⊗ₜ[ℂ] y) = ⟪u, x⟫_ℂ * ⟪v, y⟫_ℂ := by
  simp [tprodFun, pairFun]

/-- Griffiths Problem 12.1 (entangled states). Let `⟨φa|φa⟩ = ⟨φb|φb⟩ = 1` and
`⟨φa|φb⟩ = 0`. For `α ≠ 0` and `β ≠ 0`, the two-particle state
`α |φa⟩|φb⟩ + β |φb⟩|φa⟩` is not equal to `|ψ⟩|χ⟩` for any one-particle states `ψ`, `χ`.
The hypotheses are exactly those of the problem; the two-level system is any inner product
space containing the orthonormal pair (this is at least as general). -/
theorem entangled_not_product {φa φb : H} (haa : ⟪φa, φa⟫_ℂ = 1) (hbb : ⟪φb, φb⟫_ℂ = 1)
    (hab : ⟪φa, φb⟫_ℂ = 0) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (ψ χ : H) :
    α • (φa ⊗ₜ[ℂ] φb) + β • (φb ⊗ₜ[ℂ] φa) ≠ ψ ⊗ₜ[ℂ] χ := by
  intro h
  have hba : ⟪φb, φa⟫_ℂ = 0 := inner_eq_zero_symm.mp hab
  have e1 := congrArg (tprodFun φa φb) h
  have e2 := congrArg (tprodFun φb φa) h
  have e3 := congrArg (tprodFun φa φa) h
  simp only [map_add, map_smul, tprodFun_tmul, smul_eq_mul, haa, hbb, hab, hba] at e1 e2 e3
  have hprod : α * β = 0 := by
    linear_combination β * e1 + (⟪φa, ψ⟫_ℂ * ⟪φb, χ⟫_ℂ) * e2
      - (⟪φb, χ⟫_ℂ * ⟪φb, ψ⟫_ℂ) * e3
  exact mul_ne_zero hα hβ hprod

end Problem12_1

/-! ### Problem 12.2: Einstein's boxes -/

namespace Problem12_2

/-- Ground state of the infinite square well `[0, a]`, real-valued
(Griffiths Eq. (2.23) with `n = 1`): `ψ₁(x) = √(2/a) sin(π x / a)`. -/
def gs (a x : ℝ) : ℝ := Real.sqrt (2 / a) * Real.sin (Real.pi * x / a)

/-- Post-measurement wave function after the "yes" answer for `B₁ = [0, a/2)`:
`√2 ψ₁` on `B₁`, zero on `B₂ = [a/2, a]` (Problem 12.2(b)). -/
def postB1 (a x : ℝ) : ℂ :=
  if x < a / 2 then ((Real.sqrt 2 * gs a x : ℝ) : ℂ) else 0

/-- Antiderivative of `gs² = (2/a) sin²(π x/a)`: `x/a − sin(2π x/a)/(2π)`. -/
def antiGs (a x : ℝ) : ℝ := x / a - Real.sin (2 * Real.pi * x / a) / (2 * Real.pi)

lemma gs_sq (a x : ℝ) (ha : 0 < a) :
    gs a x ^ 2 = 2 / a * Real.sin (Real.pi * x / a) ^ 2 := by
  unfold gs
  rw [mul_pow, Real.sq_sqrt (by positivity)]

lemma hasDerivAt_antiGs (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (antiGs a) (gs a x ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => y / a) (1 / a) x := by
    simpa using (hasDerivAt_id x).div_const a
  have h2 : HasDerivAt (fun y : ℝ => Real.sin (2 * Real.pi * y / a))
      (Real.cos (2 * Real.pi * x / a) * (2 * Real.pi * 1 / a)) x := by
    have h := (((hasDerivAt_id x).const_mul (2 * Real.pi)).div_const a).sin
    simpa using h
  have h3 := h1.sub (h2.div_const (2 * Real.pi))
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hθ : 2 * Real.pi * x / a = 2 * (Real.pi * x / a) := by ring
  have hc : Real.cos (2 * Real.pi * x / a) = 1 - 2 * Real.sin (Real.pi * x / a) ^ 2 := by
    rw [hθ, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * x / a)]
  have hfun : antiGs a = fun y : ℝ => y / a - Real.sin (2 * Real.pi * y / a) / (2 * Real.pi) := rfl
  rw [hfun]
  convert h3 using 1
  rw [gs_sq a x ha, hc]
  field_simp
  ring

/-- `∫_c^d (ψ₁)² dx = antiGs(d) − antiGs(c)` for the infinite-well ground state. -/
lemma integral_gs_sq (a : ℝ) (ha : 0 < a) (c d : ℝ) :
    ∫ x in c..d, gs a x ^ 2 = antiGs a d - antiGs a c :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_antiGs a ha x)
    ((by unfold gs; fun_prop : Continuous fun x => gs a x ^ 2).intervalIntegrable c d)

/-- Griffiths Problem 12.2 (text): the particle is equally likely to be found in either half,
`∫_{B₁} |ψ₁|² dx = 1/2` (left half `[0, a/2]` of the ground state). -/
theorem prob_left_half (a : ℝ) (ha : 0 < a) : ∫ x in (0 : ℝ)..(a / 2), gs a x ^ 2 = 1 / 2 := by
  rw [integral_gs_sq a ha]
  have h1 : 2 * Real.pi * (a / 2) / a = Real.pi := by field_simp
  have h2 : (a / 2) / a = 1 / 2 := by field_simp
  simp [antiGs, h1, h2]

/-- Griffiths Problem 12.2 (text): `∫_{B₂} |ψ₁|² dx = 1/2` for the right half `[a/2, a]`. -/
theorem prob_right_half (a : ℝ) (ha : 0 < a) : ∫ x in (a / 2)..a, gs a x ^ 2 = 1 / 2 := by
  rw [integral_gs_sq a ha]
  have h1 : 2 * Real.pi * a / a = 2 * Real.pi := by field_simp
  have h2 : (a / 2) / a = 1 / 2 := by field_simp
  have h4 : 2 * Real.pi * (a / 2) / a = Real.pi := by field_simp
  simp [antiGs, h1, h2, h4, ha.ne']
  norm_num

/-- Griffiths Problem 12.2(b): right after the measurement on `B₁` (answer "yes"), the wave
function vanishes at every point of `B₂ = [a/2, a]`: the particle is not found there. -/
theorem postB1_zero_on_B2 (a x : ℝ) (hx : a / 2 ≤ x) : postB1 a x = 0 := by
  unfold postB1
  rw [ite_eq_right_iff]
  intro h
  exact absurd h (not_lt.mpr hx)

/-- Griffiths Problem 12.2(b): the probability of finding the particle in `B₂` right after the
"yes" measurement on `B₁` is zero, `∫_{B₂} |Ψ|² dx = 0`. -/
theorem prob_B2_zero_after_measurement (a : ℝ) (ha : 0 < a) :
    ∫ x in (a / 2)..a, ‖postB1 a x‖ ^ 2 = 0 := by
  have hle : a / 2 ≤ a := by linarith
  calc ∫ x in (a / 2)..a, ‖postB1 a x‖ ^ 2
      = ∫ _x in (a / 2)..a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hle] at hx
        simp [postB1_zero_on_B2 a x hx.1]
    _ = 0 := by simp

/-- Griffiths Problem 12.2(b): on `B₁`, the post-measurement wave function is `√2 ψ₁`, and
it is normalised: `∫_{B₁} |Ψ|² dx = 1`. -/
theorem postB1_normalized (a : ℝ) (ha : 0 < a) :
    ∫ x in (0 : ℝ)..(a / 2), ‖postB1 a x‖ ^ 2 = 1 := by
  have hn : ∀ x, x < a / 2 → ‖postB1 a x‖ ^ 2 = 2 * gs a x ^ 2 := by
    intro x hx
    unfold postB1
    simp only [hx, ite_true]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (by norm_num)]
  have hae : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), x ≠ a / 2 := by
    rw [MeasureTheory.ae_iff]
    simp
  have hcongr : ∫ x in (0 : ℝ)..(a / 2), ‖postB1 a x‖ ^ 2
      = ∫ x in (0 : ℝ)..(a / 2), 2 * gs a x ^ 2 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with x hx hxI
    rw [Set.uIoc_of_le (by linarith)] at hxI
    exact hn x (lt_of_le_of_ne hxI.2 hx)
  rw [hcongr, intervalIntegral.integral_const_mul, prob_left_half a ha]
  norm_num

end Problem12_2

end Griffiths.Ch12
