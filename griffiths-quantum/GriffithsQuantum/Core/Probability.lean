import Mathlib

/-!
# Probability (Griffiths §1.3)

Discrete distributions over a finite index type and continuous
distributions given by a density on `ℝ`.
-/

noncomputable section

open MeasureTheory

namespace Quantum

namespace Discrete

variable {ι : Type*} [Fintype ι]

/-- Average `⟨f⟩ = Σ f(j) P(j)` (Griffiths Eqs. 1.7, 1.9). -/
def mean (P : ι → ℝ) (f : ι → ℝ) : ℝ := ∑ i, f i * P i

/-- Variance `σ² = ⟨(Δj)²⟩` (Griffiths Eq. 1.11). -/
def variance (P : ι → ℝ) (f : ι → ℝ) : ℝ := ∑ i, (f i - mean P f) ^ 2 * P i

/-- The average deviation from the mean vanishes (Griffiths, display after
Eq. 1.10). -/
theorem mean_deviation_eq_zero {P : ι → ℝ} (hP : ∑ i, P i = 1) (f : ι → ℝ) :
    mean P (fun i => f i - mean P f) = 0 := by
  simp only [mean, sub_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, hP, mul_one, sub_self]

/-- `σ² = ⟨j²⟩ − ⟨j⟩²` (Griffiths Eq. 1.12). -/
theorem variance_eq {P : ι → ℝ} (hP : ∑ i, P i = 1) (f : ι → ℝ) :
    variance P f = mean P (fun i => f i ^ 2) - mean P f ^ 2 := by
  unfold variance mean
  set m := ∑ j, f j * P j with hm
  have h1 : ∀ i, (f i - m) ^ 2 * P i = f i ^ 2 * P i - 2 * m * (f i * P i) + m ^ 2 * P i := by
    intro i; ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP, mul_one]
  rw [← hm]
  ring

/-- The variance of a probability distribution is non-negative, hence
`⟨j²⟩ ≥ ⟨j⟩²` (Griffiths, remark after Eq. 1.12). -/
theorem sq_mean_le_mean_sq {P : ι → ℝ} (hP : ∑ i, P i = 1) (hP0 : ∀ i, 0 ≤ P i)
    (f : ι → ℝ) : mean P f ^ 2 ≤ mean P (fun i => f i ^ 2) := by
  have h := variance_eq hP f
  have hv : 0 ≤ variance P f :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hP0 i))
  linarith

end Discrete

namespace Continuous

/-- Average of `f` with respect to the probability density `ρ`
(Griffiths Eqs. 1.17, 1.18). -/
def mean (ρ : ℝ → ℝ) (f : ℝ → ℝ) : ℝ := ∫ x, f x * ρ x

/-- Variance with respect to the density `ρ` (Griffiths Eq. 1.19). -/
def variance (ρ : ℝ → ℝ) (f : ℝ → ℝ) : ℝ := ∫ x, (f x - mean ρ f) ^ 2 * ρ x

/-- `σ² = ⟨x²⟩ − ⟨x⟩²` for a continuous distribution (Griffiths Eq. 1.19). -/
theorem variance_eq {ρ f : ℝ → ℝ} (hρ : ∫ x, ρ x = 1) (hi0 : Integrable ρ)
    (hi1 : Integrable (fun x => f x * ρ x)) (hi2 : Integrable (fun x => f x ^ 2 * ρ x)) :
    variance ρ f = mean ρ (fun x => f x ^ 2) - mean ρ f ^ 2 := by
  unfold variance mean
  set m := ∫ x, f x * ρ x with hm
  have h1 : ∀ x, (f x - m) ^ 2 * ρ x
      = f x ^ 2 * ρ x - (2 * m) * (f x * ρ x) + m ^ 2 * ρ x := by
    intro x; ring
  simp_rw [h1]
  have hA : Integrable (fun x => f x ^ 2 * ρ x - (2 * m) * (f x * ρ x)) :=
    hi2.sub (hi1.const_mul _)
  have hB : Integrable (fun x => m ^ 2 * ρ x) := hi0.const_mul _
  rw [integral_add hA hB, integral_sub hi2 (hi1.const_mul _), integral_const_mul,
    integral_const_mul, hρ, ← hm]
  ring

end Continuous

end Quantum
