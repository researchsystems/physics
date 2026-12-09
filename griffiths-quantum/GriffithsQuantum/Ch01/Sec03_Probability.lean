import Mathlib
import GriffithsQuantum.Core.Probability

/-!
# Section 1.3 — Probability (Griffiths & Schroeter, *Introduction to Quantum
Mechanics*, 3rd ed., pp. 8–14)

This file formalises the probability theory that the statistical interpretation
of the wave function relies on.

* §1.3.1 *Discrete variables*: a finite room of people with ages `j ∈ ℕ`,
  counts `N(j)`, probabilities `P(j) = N(j)/N` (Eqs. 1.4–1.6), averages
  `⟨f(j)⟩ = ∑ f(j) P(j)` (Eqs. 1.7–1.9), deviations `Δj` (Eq. 1.10), the
  variance `σ² = ⟨(Δj)²⟩` (Eq. 1.11), the identity `σ² = ⟨j²⟩ − ⟨j⟩²`
  (Eq. 1.12) and the inequality `⟨j²⟩ ≥ ⟨j⟩²` (Eq. 1.13).
  The four "Questions" of §1.3.1 are formalised as well.
* §1.3.2 *Continuous variables*: probability densities `ρ(x)` (Eq. 1.14),
  interval probabilities `P_ab = ∫_a^b ρ` (Eq. 1.15), normalization (Eq. 1.16),
  averages (Eqs. 1.17–1.18) and the variance identity (Eq. 1.19).
* Example 1.2: a falling rock; its probability density is `1/(2√(hx))` on
  `[0,h]`, with average `h/3`.
* Problems 1.1, 1.2 and 1.3 (Gaussian distribution), formalised in
  `Griffiths.Ch1.Problem1_1`, `Griffiths.Ch1.Problem1_2`, `Griffiths.Ch1.Problem1_3`.

Infinite sums over ages are `tsum`s over `ℕ`; the distribution of §1.3.1 has
finite support, which is proved explicitly. Integrability and summability
side conditions are stated as hypotheses wherever they are needed.

Figures 1.5–1.7 (histograms and plots) are graphical and are not formalised,
except that the density plotted in Figure 1.7 is the function of Example 1.2.
-/

noncomputable section

open MeasureTheory Set Finset Filter Topology

namespace Griffiths.Ch1

/-! ## §1.3.1 Discrete variables -/

/-- Griffiths p. 8: `roomCount j = N(j)`, the number of people in the room who
are `j` years old (fourteen people: one aged 14, one aged 15, three aged 16,
two aged 22, two aged 24, five aged 25). -/
def roomCount : ℕ → ℕ
  | 14 => 1
  | 15 => 1
  | 16 => 3
  | 22 => 2
  | 24 => 2
  | 25 => 5
  | _ => 0

/-- No one in the room is 26 or older (support of `N(j)` lies in `{14,…,25}`). -/
theorem roomCount_eq_zero_of_ge (j : ℕ) (hj : 26 ≤ j) : roomCount j = 0 := by
  unfold roomCount
  split <;> omega

/-- Griffiths Eq. (1.4): `N = ∑_{j=0}^{∞} N(j)`; here `N = 14`. -/
theorem roomTotal_eq : ∑' j : ℕ, (roomCount j : ℝ) = 14 := by
  rw [tsum_eq_sum (s := range 26) (fun j hj => by
    have : 26 ≤ j := by simpa using hj
    simp [roomCount_eq_zero_of_ge j this])]
  norm_num [Finset.sum_range_succ, roomCount]

/-- Griffiths Eq. (1.5): the probability of age `j`, `P(j) = N(j)/N`, where
`N = ∑ N(j)` is the total number of people (Eq. 1.4). -/
def roomProb (j : ℕ) : ℝ := (roomCount j : ℝ) / ∑' k : ℕ, (roomCount k : ℝ)

/-- The probabilities `P(j)` of Eq. (1.5) explicitly: `P(j) = N(j)/14`. -/
theorem roomProb_eq (j : ℕ) : roomProb j = (roomCount j : ℝ) / 14 := by
  unfold roomProb; rw [roomTotal_eq]

/-- Griffiths Eq. (1.6): `∑_j P(j) = 1`. -/
theorem roomProb_sum : ∑' j : ℕ, roomProb j = 1 := by
  simp only [roomProb_eq]
  rw [tsum_div_const, roomTotal_eq]
  norm_num

/-- Griffiths Eq. (1.9): average of `f(j)` with respect to a distribution `P`,
`⟨f(j)⟩ = ∑_j f(j) P(j)`. -/
def avgN (P : ℕ → ℝ) (f : ℕ → ℝ) : ℝ := ∑' j, f j * P j

/-- Griffiths Eq. (1.7): the average age `⟨j⟩ = ∑_j j P(j)`. -/
def meanN (P : ℕ → ℝ) : ℝ := avgN P (fun j => (j : ℝ))

/-- Griffiths Eq. (1.7), first form: `⟨j⟩ = ∑_j j N(j)/N`. -/
theorem meanN_eq_counts :
    meanN roomProb = ∑' j : ℕ, (j : ℝ) * (roomCount j : ℝ) / 14 := by
  unfold meanN avgN
  congr 1
  ext j
  rw [roomProb_eq]; ring

/-- Griffiths Eq. (1.7), second form, evaluated: `⟨j⟩ = 294/14 = 21` for the room. -/
theorem roomMean : meanN roomProb = 21 := by
  rw [meanN_eq_counts]
  rw [tsum_eq_sum (s := range 26) (fun j hj => by
    have : 26 ≤ j := by simpa using hj
    simp [roomCount_eq_zero_of_ge j this])]
  simp [Finset.sum_range_succ, roomCount]
  norm_num

/-- Griffiths Eq. (1.8): the average of the squares of the ages,
`⟨j²⟩ = ∑_j j² P(j) = 6434/14 = 3217/7`. -/
theorem roomSqMean : avgN roomProb (fun j => (j : ℝ) ^ 2) = 3217 / 7 := by
  unfold avgN
  simp only [roomProb_eq]
  rw [tsum_eq_sum (s := range 26) (fun j hj => by
    have : 26 ≤ j := by simpa using hj
    simp [roomCount_eq_zero_of_ge j this])]
  simp [Finset.sum_range_succ, roomCount]
  norm_num

/-- Griffiths Eq. (1.10): the deviation `Δj = j − ⟨j⟩` (as a function of `j`). -/
def devN (P : ℕ → ℝ) (j : ℕ) : ℝ := (j : ℝ) - meanN P

/-- Griffiths Eq. (1.11): the variance `σ² = ⟨(Δj)²⟩`. -/
def varN (P : ℕ → ℝ) : ℝ := avgN P (fun j => devN P j ^ 2)

/-- Griffiths Eq. (1.11) as a function of the variance: `σ = √(⟨(Δj)²⟩)`. -/
def stdN (P : ℕ → ℝ) : ℝ := Real.sqrt (varN P)

/-- Griffiths Eq. (1.10) (display after it): the average deviation vanishes,
`⟨Δj⟩ = 0`, for a normalised distribution with summable moments. -/
theorem avgN_devN_eq_zero {P : ℕ → ℝ} (hP1 : ∑' j, P j = 1) (hP : Summable P)
    (hjP : Summable (fun j : ℕ => (j : ℝ) * P j)) :
    avgN P (devN P) = 0 := by
  have h : ∀ j : ℕ, devN P j * P j
      = (j : ℝ) * P j - (meanN P) * P j := fun j => by unfold devN; ring
  have hV : avgN P (devN P) = ∑' j : ℕ, devN P j * P j := rfl
  rw [hV]
  simp only [h]
  rw [Summable.tsum_sub hjP (hP.mul_left _), tsum_mul_left, hP1]
  have hμ : ∑' j : ℕ, (j : ℝ) * P j = meanN P := rfl
  rw [hμ]
  ring

/-- Griffiths Eq. (1.12): `σ² = ⟨j²⟩ − ⟨j⟩²`, for a normalised distribution with
summable moments `P`, `jP`, `j²P`. -/
theorem varN_eq {P : ℕ → ℝ} (hP1 : ∑' j, P j = 1) (hP : Summable P)
    (hjP : Summable (fun j : ℕ => (j : ℝ) * P j))
    (hj2P : Summable (fun j : ℕ => (j : ℝ) ^ 2 * P j)) :
    varN P = avgN P (fun j => (j : ℝ) ^ 2) - meanN P ^ 2 := by
  have hμ : meanN P = ∑' k : ℕ, (k : ℝ) * P k := rfl
  have hV : varN P = ∑' j : ℕ, ((j : ℝ) - meanN P) ^ 2 * P j := rfl
  have hA : avgN P (fun j => (j : ℝ) ^ 2) = ∑' j : ℕ, (j : ℝ) ^ 2 * P j := rfl
  rw [hV, hA]
  set μ := meanN P with hμdef
  have h : ∀ j : ℕ, ((j : ℝ) - μ) ^ 2 * P j
      = ((j : ℝ) ^ 2 * P j - (2 * μ) * ((j : ℝ) * P j)) + μ ^ 2 * P j := fun j => by ring
  have hs : Summable (fun j : ℕ => ((j : ℝ) ^ 2 * P j - (2 * μ) * ((j : ℝ) * P j))) :=
    hj2P.sub (hjP.mul_left _)
  simp only [h]
  rw [Summable.tsum_add hs (hP.mul_left _), Summable.tsum_sub hj2P (hjP.mul_left _),
    tsum_mul_left, tsum_mul_left, hP1, ← hμ]
  ring

/-- Griffiths Eq. (1.13): `⟨j²⟩ ≥ ⟨j⟩²`, since `σ² ≥ 0`. -/
theorem meanN_sq_le_avg_sq {P : ℕ → ℝ} (hP0 : ∀ j, 0 ≤ P j) (hP1 : ∑' j, P j = 1)
    (hP : Summable P) (hjP : Summable (fun j : ℕ => (j : ℝ) * P j))
    (hj2P : Summable (fun j : ℕ => (j : ℝ) ^ 2 * P j)) :
    meanN P ^ 2 ≤ avgN P (fun j => (j : ℝ) ^ 2) := by
  have hnn : 0 ≤ varN P := by
    unfold varN avgN
    exact tsum_nonneg fun j => mul_nonneg (sq_nonneg _) (hP0 j)
  rw [varN_eq hP1 hP hjP hj2P] at hnn
  linarith

/-- Griffiths Eq. (1.13), equality case: `⟨j²⟩ = ⟨j⟩²` forces `σ = 0`, so every
age that occurs has the average value `⟨j⟩`. -/
theorem varN_eq_zero_iff_of_pos {P : ℕ → ℝ} (hP0 : ∀ j, 0 ≤ P j)
    (hP : Summable P) (hjP : Summable (fun j : ℕ => (j : ℝ) * P j))
    (hj2P : Summable (fun j : ℕ => (j : ℝ) ^ 2 * P j)) (j : ℕ)
    (hpos : P j ≠ 0) :
    varN P = 0 → (j : ℝ) = meanN P := by
  intro h0
  have hfun : (fun k : ℕ => devN P k ^ 2 * P k)
      = fun k : ℕ => ((k : ℝ) ^ 2 * P k - (2 * meanN P) * ((k : ℝ) * P k))
          + meanN P ^ 2 * P k := by
    funext k; unfold devN; ring
  have hsum : Summable (fun k : ℕ => devN P k ^ 2 * P k) := by
    rw [hfun]
    exact (hj2P.sub (hjP.mul_left _)).add (hP.mul_left _)
  have hnn : ∀ k : ℕ, 0 ≤ devN P k ^ 2 * P k := fun k => mul_nonneg (sq_nonneg _) (hP0 k)
  have hzero : ∑' k : ℕ, devN P k ^ 2 * P k = 0 := h0
  have hterm : devN P j ^ 2 * P j = 0 := by
    have hle : devN P j ^ 2 * P j ≤ ∑' k : ℕ, devN P k ^ 2 * P k :=
      hsum.le_tsum j (fun k _ => hnn k)
    rw [hzero] at hle
    exact le_antisymm hle (hnn j)
  have hdev0 : devN P j = 0 := by
    rcases mul_eq_zero.mp hterm with h | h
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    · exact absurd h hpos
  unfold devN at hdev0
  linarith

/-- Griffiths Eq. (1.6) written as a special case of Eq. (1.9): `⟨1⟩ = ∑ P(j)`. -/
theorem avgN_one (P : ℕ → ℝ) : avgN P (fun _ => 1) = ∑' j, P j := by
  unfold avgN; simp

/-- Summability of `f(j) P(j)` for the room distribution (finite support). -/
theorem summable_roomProb_mul (f : ℕ → ℝ) : Summable (fun j : ℕ => f j * roomProb j) :=
  summable_of_ne_finset_zero (s := range 26) (fun j hj => by
    have : 26 ≤ j := by simpa using hj
    simp [roomProb_eq, roomCount_eq_zero_of_ge j this])

theorem summable_roomProb : Summable roomProb := by
  simpa using summable_roomProb_mul (fun _ => 1)

/-- Griffiths §1.3.1, Question 1: `P(14) = 1/14`, `P(15) = 1/14`, `P(16) = 3/14`, and
the probability of getting 14 or 15 is the sum `1/7`. -/
theorem question1 : roomProb 14 = 1 / 14 ∧ roomProb 15 = 1 / 14 ∧ roomProb 16 = 3 / 14 ∧
    roomProb 14 + roomProb 15 = 1 / 7 := by
  simp only [roomProb_eq, roomCount]
  norm_num

/-- Griffiths §1.3.1, Question 2: the most probable age is `25`, shared by five
people, while at most three people have any other age. -/
theorem question2 : (∀ j : ℕ, j ≠ 25 → roomCount j ≤ 3) ∧ roomProb 25 = 5 / 14 ∧
    ∀ j : ℕ, roomProb j ≤ roomProb 25 := by
  have hle : ∀ j : ℕ, j ≠ 25 → roomCount j ≤ 3 := by
    intro j hj; unfold roomCount; split <;> omega
  refine ⟨hle, ?_, ?_⟩
  · simp [roomProb_eq, roomCount]
  · intro j
    by_cases hj : j = 25
    · rw [hj]
    · have h3 : (roomCount j : ℝ) ≤ 3 := by exact_mod_cast hle j hj
      have h25 : roomProb 25 = 5 / 14 := by simp [roomProb_eq, roomCount]
      rw [h25, roomProb_eq]
      linarith

/-- Griffiths §1.3.1, Question 3: the median age is `23`: seven people are younger
than `23` and seven are older, so the probability of a smaller result equals the
probability of a larger result (each `1/2`). -/
theorem question3 : (∑ j ∈ range 23, roomCount j = 7) ∧
    (∑ j ∈ Ioc 23 26, roomCount j = 7) ∧
    (∑ j ∈ range 23, roomProb j = 1 / 2) ∧ (∑ j ∈ Ioc 23 26, roomProb j = 1 / 2) := by
  have h1 : ∑ j ∈ range 23, roomCount j = 7 := by
    simp [Finset.sum_range_succ, roomCount]
  have h2 : ∑ j ∈ Ioc 23 26, roomCount j = 7 := by
    simp [Finset.sum_Ioc_succ_top, roomCount]
  refine ⟨h1, h2, ?_, ?_⟩
  · simp only [roomProb_eq, ← Finset.sum_div]
    have : ∑ j ∈ range 23, (roomCount j : ℝ) = 7 := by exact_mod_cast h1
    rw [this]; norm_num
  · simp only [roomProb_eq, ← Finset.sum_div]
    have : ∑ j ∈ Ioc 23 26, (roomCount j : ℝ) = 7 := by exact_mod_cast h2
    rw [this]; norm_num

/-- Griffiths §1.3.1, Question 4 (Eq. 1.7): the average age is `294/14 = 21`. -/
theorem question4 : meanN roomProb = 21 := roomMean

/-- Griffiths §1.3.1, Question 5 (Eq. 1.8): `⟨j²⟩ = (14²+15²+3·16²+2·22²+2·24²+5·25²)/14
= 6434/14`. -/
theorem question5 : avgN roomProb (fun j => (j : ℝ) ^ 2) = 6434 / 14 := by
  rw [roomSqMean]; norm_num

/-- Griffiths §1.3.1, "babies" remark after Eq. (1.9): a room with two babies, aged `1`
and `3`, has `⟨j²⟩ = 5` but `⟨j⟩² = 4`. -/
def babyProb (j : ℕ) : ℝ := if j = 1 ∨ j = 3 then 1 / 2 else 0

theorem babies_example :
    avgN babyProb (fun j => (j : ℝ) ^ 2) = 5 ∧ meanN babyProb ^ 2 = 4 := by
  have hz : ∀ j : ℕ, 4 ≤ j → babyProb j = 0 := fun j hj => by
    unfold babyProb; rw [if_neg (by omega)]
  have h1 : avgN babyProb (fun j => (j : ℝ) ^ 2) = 5 := by
    unfold avgN
    rw [tsum_eq_sum (s := range 4) (fun j hj => by
      have : 4 ≤ j := by simpa using hj
      simp [hz j this])]
    norm_num [Finset.sum_range_succ, babyProb]
  have h2 : meanN babyProb = 2 := by
    unfold meanN avgN
    rw [tsum_eq_sum (s := range 4) (fun j hj => by
      have : 4 ≤ j := by simpa using hj
      simp [hz j this])]
    norm_num [Finset.sum_range_succ, babyProb]
  exact ⟨h1, by rw [h2]; norm_num⟩

/-! ## §1.3.2 Continuous variables -/

/-- Griffiths Eq. (1.15): the probability that `x` lies between `a` and `b`,
`P_ab = ∫_a^b ρ(x) dx`. -/
def probInterval (ρ : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ x in a..b, ρ x

/-- Griffiths Eq. (1.14): `ρ(x) dx` is the probability that the individual lies
between `x` and `x + dx` (infinitesimal interval). Formally, for a continuous
density, `P_{x, x+h} / h → ρ(x)` as `h → 0`. -/
theorem probInterval_tendsto (ρ : ℝ → ℝ) (hρ : Continuous ρ) (x : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * probInterval ρ x (x + h)) (𝓝[≠] 0) (𝓝 (ρ x)) := by
  have hF : HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, ρ t) (ρ x) x :=
    (hρ.integral_hasStrictDerivAt 0 x).hasDerivAt
  refine hF.tendsto_slope_zero.congr' ?_
  filter_upwards with h
  simp only [probInterval, smul_eq_mul]
  rw [intervalIntegral.integral_interval_sub_left (hρ.intervalIntegrable 0 (x + h))
    (hρ.intervalIntegrable 0 x)]

/-- Griffiths Eq. (1.15): additivity of interval probabilities, `P_ab + P_bc = P_ac`. -/
theorem probInterval_add (ρ : ℝ → ℝ) (hρ : Continuous ρ) (a b c : ℝ) :
    probInterval ρ a b + probInterval ρ b c = probInterval ρ a c :=
  intervalIntegral.integral_add_adjacent_intervals (hρ.intervalIntegrable _ _)
    (hρ.intervalIntegrable _ _)

/-- Griffiths Eq. (1.15): a non-negative density gives non-negative probabilities. -/
theorem probInterval_nonneg {ρ : ℝ → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ probInterval ρ a b :=
  intervalIntegral.integral_nonneg hab (fun x _ => hρ0 x)

/-- Griffiths Eq. (1.16): the density is normalised, `∫_{-∞}^{+∞} ρ(x) dx = 1`. -/
def IsNormalizedDensity (ρ : ℝ → ℝ) : Prop := ∫ x, ρ x = 1

/-- Griffiths Eq. (1.17): the average position `⟨x⟩ = ∫ x ρ(x) dx`. -/
def avgX (ρ : ℝ → ℝ) : ℝ := Quantum.Continuous.mean ρ (fun x => x)

/-- Griffiths Eq. (1.18): the average of `f(x)`, `⟨f(x)⟩ = ∫ f(x) ρ(x) dx`. -/
theorem avg_eq_integral (ρ f : ℝ → ℝ) :
    Quantum.Continuous.mean ρ f = ∫ x, f x * ρ x := rfl

/-- Griffiths Eq. (1.19): `σ² = ⟨x²⟩ − ⟨x⟩²` for a normalised density with integrable
moments `x ρ` and `x² ρ`. -/
theorem variance_eq_sq_sub {ρ : ℝ → ℝ} (hρ : IsNormalizedDensity ρ)
    (hi1 : Integrable (fun x => x * ρ x)) (hi2 : Integrable (fun x => x ^ 2 * ρ x)) :
    Quantum.Continuous.variance ρ (fun x => x) =
      Quantum.Continuous.mean ρ (fun x => x ^ 2) - Quantum.Continuous.mean ρ (fun x => x) ^ 2 := by
  unfold IsNormalizedDensity at hρ
  have hi0 : Integrable ρ := by
    by_contra h
    rw [integral_undef h] at hρ
    norm_num at hρ
  simp only [Quantum.Continuous.variance, Quantum.Continuous.mean]
  have hpt : ∀ x : ℝ, (x - ∫ y, y * ρ y) ^ 2 * ρ x
      = (x ^ 2 * ρ x - (2 * ∫ y, y * ρ y) * (x * ρ x)) + (∫ y, y * ρ y) ^ 2 * ρ x :=
    fun x => by ring
  simp_rw [hpt]
  have e4 : ∫ x : ℝ, ((x ^ 2 * ρ x - (2 * ∫ y, y * ρ y) * (x * ρ x))
      + (∫ y, y * ρ y) ^ 2 * ρ x)
      = (∫ x : ℝ, (x ^ 2 * ρ x - (2 * ∫ y, y * ρ y) * (x * ρ x)))
        + ∫ x : ℝ, (∫ y, y * ρ y) ^ 2 * ρ x :=
    integral_add (hi2.sub (hi1.const_mul _)) (hi0.const_mul _)
  have e1 : ∫ x : ℝ, (x ^ 2 * ρ x - (2 * ∫ y, y * ρ y) * (x * ρ x))
      = (∫ x : ℝ, x ^ 2 * ρ x) - ∫ x : ℝ, (2 * ∫ y, y * ρ y) * (x * ρ x) :=
    integral_sub hi2 (hi1.const_mul _)
  have e2 : ∫ x : ℝ, (2 * ∫ y, y * ρ y) * (x * ρ x)
      = (2 * ∫ y, y * ρ y) * ∫ x : ℝ, x * ρ x := integral_const_mul _ _
  have e3 : ∫ x : ℝ, (∫ y, y * ρ y) ^ 2 * ρ x = (∫ y, y * ρ y) ^ 2 * ∫ x : ℝ, ρ x :=
    integral_const_mul _ _
  rw [e4, e1, e2, e3, hρ]
  ring

end Griffiths.Ch1

namespace Griffiths.Ch1.Problem1_1

open Griffiths.Ch1

/-- Griffiths Problem 1.1(a): for the room of §1.3.1, `⟨j²⟩ = 3217/7` and `⟨j⟩² = 441`. -/
theorem a_averages : avgN roomProb (fun j => (j : ℝ) ^ 2) = 3217 / 7 ∧
    meanN roomProb ^ 2 = 441 := by
  rw [roomSqMean, roomMean]; norm_num

/-- Griffiths Problem 1.1(b): the deviations `Δj = j − ⟨j⟩ = j − 21` for the ages that occur. -/
theorem b_deviations :
    devN roomProb 14 = -7 ∧ devN roomProb 15 = -6 ∧ devN roomProb 16 = -5 ∧
    devN roomProb 22 = 1 ∧ devN roomProb 24 = 3 ∧ devN roomProb 25 = 4 := by
  simp only [devN, roomMean]; norm_num

/-- Griffiths Problem 1.1(b), Eq. (1.11): `σ² = ∑_j (Δj)² P(j) = 130/7`. -/
theorem b_variance : varN roomProb = 130 / 7 := by
  unfold varN avgN
  rw [tsum_eq_sum (s := range 26) (fun j hj => by
    have : 26 ≤ j := by simpa using hj
    simp [roomProb_eq, roomCount_eq_zero_of_ge j this])]
  simp only [devN, roomMean]
  norm_num [Finset.sum_range_succ, roomProb_eq, roomCount]

/-- Griffiths Problem 1.1(b): the standard deviation is `σ = √(130/7) ≈ 4.31`. -/
theorem b_stdDev : stdN roomProb = Real.sqrt (130 / 7) := by
  unfold stdN; rw [b_variance]

/-- Griffiths Problem 1.1(c), Eq. (1.12): `σ² = ⟨j²⟩ − ⟨j⟩²` holds for the room, and
both sides equal `130/7`, in agreement with (a) and (b). -/
theorem c_check_eq_112 :
    varN roomProb = avgN roomProb (fun j => (j : ℝ) ^ 2) - meanN roomProb ^ 2 ∧
    avgN roomProb (fun j => (j : ℝ) ^ 2) - meanN roomProb ^ 2 = 130 / 7 := by
  refine ⟨varN_eq roomProb_sum summable_roomProb
    (summable_roomProb_mul (fun j => (j : ℝ)))
    (summable_roomProb_mul (fun j => (j : ℝ) ^ 2)), ?_⟩
  rw [a_averages.1, a_averages.2]
  norm_num

end Griffiths.Ch1.Problem1_1
