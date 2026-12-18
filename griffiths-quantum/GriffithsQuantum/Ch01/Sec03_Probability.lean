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
  The five "Questions" of §1.3.1 are formalised as well.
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

Figure 1.6 (two histograms with the same `N`, mean, mode and median but different
spread) is formalised from the histogram data (`fig16Left`, `fig16Right`).
Figure 1.5 is graphical and is not formalised. Figure 1.7 plots the falling-rock
density `rockDensity`; the properties the figure displays (strict decrease on
`(0,h]`, the value `ρ(h) = 1/(2h)`) are proved.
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

/-- Griffiths Eq. (1.6), general form: for any count function `N(j)` with nonzero total
`N = ∑_j N(j)`, the probabilities `P(j) = N(j)/N` sum to one, `∑_j N(j)/N = 1`. -/
theorem counts_div_total_sum {N : ℕ → ℝ} (hN : ∑' k, N k ≠ 0) :
    ∑' j, N j / ∑' k, N k = 1 := by
  rw [tsum_div_const, div_self hN]


/-- Griffiths Eq. (1.9): average of `f(j)` with respect to a distribution `P`,
`⟨f(j)⟩ = ∑_j f(j) P(j)`. -/
def avgN (P : ℕ → ℝ) (f : ℕ → ℝ) : ℝ := ∑' j, f j * P j

/-- Griffiths Eq. (1.7): the average age `⟨j⟩ = ∑_j j P(j)`. -/
def meanN (P : ℕ → ℝ) : ℝ := avgN P (fun j => (j : ℝ))

/-- Griffiths Eq. (1.7), general form: for any count function `N(j)` with total `N`,
`∑_j j N(j)/N = ⟨j⟩ computed with P(j) = N(j)/N`. -/
theorem meanN_eq_counts_general (N : ℕ → ℝ) :
    ∑' j : ℕ, (j : ℝ) * N j / ∑' k, N k = meanN (fun j => N j / ∑' k, N k) := by
  unfold meanN avgN
  congr 1
  ext j
  simp [mul_div_assoc]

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

/-- Griffiths Eq. (1.13), equality case (one direction): if the spread vanishes,
`σ² = 0` (equivalently `⟨j²⟩ = ⟨j⟩²` by Eq. 1.12), then every age `j` that occurs
(`P j ≠ 0`) equals the average `⟨j⟩`. The converse is `varN_eq_zero_of_mean`. -/
theorem eq_mean_of_varN_eq_zero {P : ℕ → ℝ} (hP0 : ∀ j, 0 ≤ P j)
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

/-- Converse of `eq_mean_of_varN_eq_zero` (Eq. 1.13, equality case): if every age that
occurs equals the average `⟨j⟩`, then the spread vanishes, `σ² = 0`. -/
theorem varN_eq_zero_of_mean {P : ℕ → ℝ} (hP : ∀ j : ℕ, P j ≠ 0 → (j : ℝ) = meanN P) :
    varN P = 0 := by
  have hz : ∀ j : ℕ, devN P j ^ 2 * P j = 0 := by
    intro j
    by_cases hj : P j = 0
    · simp [hj]
    · have := hP j hj
      simp [devN, this]
  unfold varN avgN
  simp [hz]

/-- Griffiths Eq. (1.12), square-root form: `σ = √(⟨j²⟩ − ⟨j⟩²)`. -/
theorem stdN_eq {P : ℕ → ℝ} (hP1 : ∑' j, P j = 1) (hP : Summable P)
    (hjP : Summable (fun j : ℕ => (j : ℝ) * P j))
    (hj2P : Summable (fun j : ℕ => (j : ℝ) ^ 2 * P j)) :
    stdN P = Real.sqrt (avgN P (fun j => (j : ℝ) ^ 2) - meanN P ^ 2) := by
  unfold stdN
  rw [varN_eq hP1 hP hjP hj2P]

/-- Griffiths Eq. (1.6) written as a special case of Eq. (1.9): `⟨1⟩ = ∑ P(j)`. -/
theorem avgN_one (P : ℕ → ℝ) : avgN P (fun _ => 1) = ∑' j, P j := by
  unfold avgN; simp

/-- Summability of `f(j) P(j)` for the room distribution (finite support). -/
theorem summable_roomProb_mul (f : ℕ → ℝ) : Summable (fun j : ℕ => f j * roomProb j) :=
  summable_of_ne_finset_zero (s := range 26) (fun j hj => by
    have : 26 ≤ j := by simpa using hj
    simp [roomProb_eq, roomCount_eq_zero_of_ge j this])

/-- The room probabilities are summable (they have finite support). -/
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

/-- Griffiths §1.3.1 (Question 3, p. 9): the median `m` of a distribution `P` is the value
for which the probability of a smaller result equals the probability of a larger
result, `P(smaller) = P(larger)`. Both sides are full sums over `ℕ` (`tsum`s). -/
def IsMedian (P : ℕ → ℝ) (m : ℕ) : Prop :=
  ∑' j, (if j < m then P j else 0) = ∑' j, (if m < j then P j else 0)

/-- The room distribution has finite support: `P(j) = 0` for `j ≥ 26`. -/
private theorem roomProb_eq_zero_of_ge (j : ℕ) (hj : 26 ≤ j) : roomProb j = 0 := by
  simp [roomProb_eq, roomCount_eq_zero_of_ge j hj]

private theorem tsum_room_lt (m : ℕ) :
    ∑' j, (if j < m then roomProb j else 0) = ∑ j ∈ range 26, (if j < m then roomProb j else 0) :=
  tsum_eq_sum (s := range 26) (fun j hj => by
    have : 26 ≤ j := by simpa using hj
    simp [roomProb_eq_zero_of_ge j this])

private theorem tsum_room_gt (m : ℕ) :
    ∑' j, (if m < j then roomProb j else 0) = ∑ j ∈ range 26, (if m < j then roomProb j else 0) :=
  tsum_eq_sum (s := range 26) (fun j hj => by
    have : 26 ≤ j := by simpa using hj
    simp [roomProb_eq_zero_of_ge j this])

/-- Griffiths §1.3.1, Question 3: the median age is `23`. Seven people are younger than
`23` and seven are older, so `P(younger) = P(older) = 1/2`. The sums are the full
`tsum`s over all ages, and `IsMedian roomProb 23` is the book's definition of the median. -/
theorem question3 : IsMedian roomProb 23 ∧
    (∑' j, (if j < 23 then roomProb j else 0) = 1 / 2) ∧
    (∑' j, (if 23 < j then roomProb j else 0) = 1 / 2) ∧
    (∑ j ∈ range 23, roomCount j = 7) ∧
    (∑' j, (if 23 < j then (roomCount j : ℝ) else 0) = 7) := by
  have hL := tsum_room_lt 23
  have hR := tsum_room_gt 23
  have hsum : ∑ j ∈ range 26, (if j < 23 then roomProb j else 0) = 1 / 2 := by
    simp [Finset.sum_range_succ, roomProb_eq, roomCount]; norm_num
  have hsum' : ∑ j ∈ range 26, (if 23 < j then roomProb j else 0) = 1 / 2 := by
    simp [Finset.sum_range_succ, roomProb_eq, roomCount]; norm_num
  have hcount : ∑' j, (if 23 < j then (roomCount j : ℝ) else 0) = 7 := by
    rw [tsum_eq_sum (s := range 26) (fun j hj => by
      have : 26 ≤ j := by simpa using hj
      simp [roomCount_eq_zero_of_ge j this])]
    simp [Finset.sum_range_succ, roomCount]; norm_num
  refine ⟨?_, ?_, ?_, ?_, hcount⟩
  · unfold IsMedian
    rw [hL, hR, hsum, hsum']
  · rw [hL, hsum]
  · rw [hR, hsum']
  · simp [Finset.sum_range_succ, roomCount]

/-- Finite check for the room counts: for `m < 26`, `m ≠ 23`, the count of people younger
than `m` differs from the count of people older than `m`. -/
private theorem room_nat_ne (m : ℕ) (hm : m < 26) (hne : m ≠ 23) :
    ∑ j ∈ range 26, (if j < m then roomCount j else 0) ≠
      ∑ j ∈ range 26, (if m < j then roomCount j else 0) := by
  revert m
  decide

/-- Griffiths §1.3.1, Question 3 (uniqueness): the integer median of the room is
exactly `23`: no other age `m` has `P(younger) = P(older)`. -/
theorem question3_unique (m : ℕ) : IsMedian roomProb m ↔ m = 23 := by
  constructor
  · intro h
    by_contra hne
    unfold IsMedian at h
    rw [tsum_room_lt m, tsum_room_gt m] at h
    have hA : ∑ j ∈ range 26, (if j < m then roomProb j else 0) =
        ((∑ j ∈ range 26, if j < m then roomCount j else 0 : ℕ) : ℝ) / 14 := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [roomProb_eq]; split_ifs <;> simp
    have hB : ∑ j ∈ range 26, (if m < j then roomProb j else 0) =
        ((∑ j ∈ range 26, if m < j then roomCount j else 0 : ℕ) : ℝ) / 14 := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [roomProb_eq]; split_ifs <;> simp
    by_cases hm : 26 ≤ m
    · have hL : ∑ j ∈ range 26, (if j < m then roomProb j else 0)
          = ∑ j ∈ range 26, roomProb j :=
        Finset.sum_congr rfl (fun j hj => by
          have : j < m := by simp at hj; omega
          simp [this])
      have hR : ∑ j ∈ range 26, (if m < j then roomProb j else 0) = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          have : ¬ m < j := by simp at hj; omega
          simp [this])
      rw [hL, hR] at h
      have : ∑ j ∈ range 26, roomProb j = 1 := by
        simp [Finset.sum_range_succ, roomProb_eq, roomCount]; norm_num
      linarith
    · push_neg at hm
      rw [hA, hB] at h
      have h' : ((∑ j ∈ range 26, if j < m then roomCount j else 0 : ℕ) : ℝ) =
          ((∑ j ∈ range 26, if m < j then roomCount j else 0 : ℕ) : ℝ) := by linarith
      exact room_nat_ne m hm hne (by exact_mod_cast h')
  · rintro rfl
    exact question3.1

/-- Griffiths §1.3.1: nobody in the room is 21 or 23, so no one has the average age
(`⟨j⟩ = 21`) or the median age (`23`) as a count. -/
theorem room_no_21_23 : roomCount 21 = 0 ∧ roomCount 23 = 0 := ⟨rfl, rfl⟩

/-- Griffiths §1.3.1, Question 4 (Eq. 1.7): the average age is `294/14 = 21`. -/
theorem question4 : meanN roomProb = 21 := roomMean

/-- Griffiths §1.3.1, Question 5 (Eq. 1.8): `⟨j²⟩ = (14²+15²+3·16²+2·22²+2·24²+5·25²)/14
= 6434/14`. -/
theorem question5 : avgN roomProb (fun j => (j : ℝ) ^ 2) = 6434 / 14 := by
  rw [roomSqMean]; norm_num

/-- The "babies" distribution: probability `1/2` at age `1` and at age `3`, zero otherwise. -/
def babyProb (j : ℕ) : ℝ := if j = 1 ∨ j = 3 then 1 / 2 else 0

/-- Griffiths §1.3.1, "babies" remark after Eq. (1.9): a room with two babies, aged `1`
and `3`, has `⟨j²⟩ = 5` but `⟨j⟩² = 4`. -/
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

/-! ### Figure 1.6: same median, average, mode and size, different spread

The left histogram has `N(4) = 1`, `N(5) = 8`, `N(6) = 1`; the right one has `N(j) = 1`
for `j = 1,…,9` except `N(5) = 2` (read off the figure). -/

/-- Figure 1.6, left histogram: `N(4)=1`, `N(5)=8`, `N(6)=1`, all other `N(j) = 0`. -/
def fig16Left : ℕ → ℕ
  | 4 => 1
  | 5 => 8
  | 6 => 1
  | _ => 0

/-- Figure 1.6, right histogram: `N(j) = 1` for `1 ≤ j ≤ 9`, except `N(5) = 2`. -/
def fig16Right : ℕ → ℕ
  | 5 => 2
  | j => if 1 ≤ j ∧ j ≤ 9 then 1 else 0

/-- The probabilities `P(j) = N(j)/N` with `N = 10` for a histogram `N`. -/
def histP (N : ℕ → ℕ) (j : ℕ) : ℝ := (N j : ℝ) / 10

/-- Figure 1.6: the left histogram vanishes for `j ≥ 11`. -/
theorem fig16Left_eq_zero (j : ℕ) (hj : 11 ≤ j) : fig16Left j = 0 := by
  unfold fig16Left; split <;> omega

/-- Figure 1.6: the right histogram vanishes for `j ≥ 11`. -/
theorem fig16Right_eq_zero (j : ℕ) (hj : 11 ≤ j) : fig16Right j = 0 := by
  unfold fig16Right; split <;> (try split_ifs) <;> omega

/-- Figure 1.6: both histograms contain `N = ∑_j N(j) = 10` people (Eq. 1.4). -/
theorem fig16_total :
    (∑' j, (fig16Left j : ℝ)) = 10 ∧ (∑' j, (fig16Right j : ℝ)) = 10 := by
  constructor
  · rw [tsum_eq_sum (s := range 11) (fun j hj => by
      have : 11 ≤ j := by simpa using hj
      simp [fig16Left_eq_zero j this])]
    norm_num [Finset.sum_range_succ, fig16Left]
  · rw [tsum_eq_sum (s := range 11) (fun j hj => by
      have : 11 ≤ j := by simpa using hj
      simp [fig16Right_eq_zero j this])]
    norm_num [Finset.sum_range_succ, fig16Right]

/-- Figure 1.6: both histograms have average age `⟨j⟩ = 5` (Eq. 1.7). -/
theorem fig16_mean :
    meanN (histP fig16Left) = 5 ∧ meanN (histP fig16Right) = 5 := by
  constructor
  · unfold meanN avgN
    rw [tsum_eq_sum (s := range 11) (fun j hj => by
      have : 11 ≤ j := by simpa using hj
      simp [histP, fig16Left_eq_zero j this])]
    norm_num [Finset.sum_range_succ, histP, fig16Left]
  · unfold meanN avgN
    rw [tsum_eq_sum (s := range 11) (fun j hj => by
      have : 11 ≤ j := by simpa using hj
      simp [histP, fig16Right_eq_zero j this])]
    norm_num [Finset.sum_range_succ, histP, fig16Right]

/-- Figure 1.6: the most probable value is `5` for both histograms (the largest count
is `N(5)`, which is `8` on the left and `2` on the right). Each is the unique maximiser:
every other age has strictly smaller count. -/
theorem fig16_mode :
    (∀ j, fig16Left j ≤ fig16Left 5) ∧ (∀ j, fig16Right j ≤ fig16Right 5) ∧
    (∀ j, j ≠ 5 → fig16Left j < fig16Left 5) ∧ (∀ j, j ≠ 5 → fig16Right j < fig16Right 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    show fig16Left j ≤ 8
    unfold fig16Left; split <;> omega
  · intro j
    show fig16Right j ≤ 2
    unfold fig16Right; split <;> (try split_ifs) <;> omega
  · intro j hj
    show fig16Left j < 8
    unfold fig16Left; split <;> omega
  · intro j hj
    show fig16Right j < 2
    unfold fig16Right; split <;> (try split_ifs) <;> omega

/-- Figure 1.6, support lemma: the histogram probabilities vanish for `j ≥ 11`, so the
`tsum`s below may be truncated to `range 11`. -/
private theorem tsum_histP_lt (N : ℕ → ℕ) (hN : ∀ j, 11 ≤ j → N j = 0) (m : ℕ) :
    ∑' j, (if j < m then histP N j else 0) = ∑ j ∈ range 11, (if j < m then histP N j else 0) :=
  tsum_eq_sum (s := range 11) (fun j hj => by
    have : 11 ≤ j := by simpa using hj
    simp [histP, hN j this])

private theorem tsum_histP_gt (N : ℕ → ℕ) (hN : ∀ j, 11 ≤ j → N j = 0) (m : ℕ) :
    ∑' j, (if m < j then histP N j else 0) = ∑ j ∈ range 11, (if m < j then histP N j else 0) :=
  tsum_eq_sum (s := range 11) (fun j hj => by
    have : 11 ≤ j := by simpa using hj
    simp [histP, hN j this])

/-- Figure 1.6: both histograms have median `5` in the book's sense (Question 3):
the probability of a smaller result equals the probability of a larger one. For the
left histogram both are `1/10`; for the right histogram both are `4/10`. -/
theorem fig16_median : IsMedian (histP fig16Left) 5 ∧ IsMedian (histP fig16Right) 5 := by
  constructor
  · unfold IsMedian
    rw [tsum_histP_lt fig16Left fig16Left_eq_zero, tsum_histP_gt fig16Left fig16Left_eq_zero]
    norm_num [Finset.sum_range_succ, histP, fig16Left]
  · unfold IsMedian
    rw [tsum_histP_lt fig16Right fig16Right_eq_zero, tsum_histP_gt fig16Right fig16Right_eq_zero]
    norm_num [Finset.sum_range_succ, histP, fig16Right]

/-- Figure 1.6: the two histograms have the same median, average, most probable value
and number of elements, but different standard deviations: `σ² = 1/5` on the left
(sharp peak) and `σ² = 6` on the right (broad and flat). -/
theorem fig16_variance :
    varN (histP fig16Left) = 1 / 5 ∧ varN (histP fig16Right) = 6 := by
  constructor
  · have hm := (fig16_mean).1
    unfold varN avgN
    rw [tsum_eq_sum (s := range 11) (fun j hj => by
      have : 11 ≤ j := by simpa using hj
      simp [histP, fig16Left_eq_zero j this])]
    simp only [devN, hm]
    norm_num [Finset.sum_range_succ, histP, fig16Left]
  · have hm := (fig16_mean).2
    unfold varN avgN
    rw [tsum_eq_sum (s := range 11) (fun j hj => by
      have : 11 ≤ j := by simpa using hj
      simp [histP, fig16Right_eq_zero j this])]
    simp only [devN, hm]
    norm_num [Finset.sum_range_succ, histP, fig16Right]

/-! ## §1.3.2 Continuous variables -/

/-- Griffiths Eq. (1.15): the probability that `x` lies between `a` and `b`,
`P_ab = ∫_a^b ρ(x) dx`. -/
def probInterval (ρ : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ x in a..b, ρ x

/-- Griffiths Eq. (1.14): `ρ(x) dx` is the probability that the individual lies
between `x` and `x + dx` (infinitesimal interval). Formally, for a density that is
locally integrable and continuous at `x` (the rock density of Example 1.2 is not
continuous everywhere, so only pointwise continuity is assumed),
`P_{x, x+h} / h → ρ(x)` as `h → 0`. -/
theorem probInterval_tendsto (ρ : ℝ → ℝ)
    (hloc : LocallyIntegrable ρ volume) {x : ℝ} (hcont : ContinuousAt ρ x) :
    Tendsto (fun h : ℝ => h⁻¹ * probInterval ρ x (x + h)) (𝓝[≠] 0) (𝓝 (ρ x)) := by
  have hII : ∀ a b : ℝ, IntervalIntegrable ρ volume a b := fun a b =>
    (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hF : HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, ρ t) (ρ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hII 0 x)
      hloc.aestronglyMeasurable.stronglyMeasurableAtFilter hcont
  refine hF.tendsto_slope_zero.congr' ?_
  filter_upwards with h
  simp only [probInterval, smul_eq_mul]
  rw [intervalIntegral.integral_interval_sub_left (hII 0 (x + h)) (hII 0 x)]

/-- Griffiths Eq. (1.15): additivity of interval probabilities, `P_ab + P_bc = P_ac`,
for any densities that are interval integrable on the two intervals. -/
theorem probInterval_add (ρ : ℝ → ℝ) {a b c : ℝ} (hab : IntervalIntegrable ρ volume a b)
    (hbc : IntervalIntegrable ρ volume b c) :
    probInterval ρ a b + probInterval ρ b c = probInterval ρ a c :=
  intervalIntegral.integral_add_adjacent_intervals hab hbc

/-- Griffiths Eq. (1.15): a non-negative density gives non-negative probabilities. -/
theorem probInterval_nonneg {ρ : ℝ → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ probInterval ρ a b :=
  intervalIntegral.integral_nonneg hab (fun x _ => hρ0 x)

/-- Griffiths Eq. (1.16): the density is normalised, `∫_{-∞}^{+∞} ρ(x) dx = 1`. -/
def IsNormalizedDensity (ρ : ℝ → ℝ) : Prop := ∫ x, ρ x = 1

/-- Griffiths Eq. (1.17): the average position `⟨x⟩ = ∫ x ρ(x) dx`. -/
def avgX (ρ : ℝ → ℝ) : ℝ := Quantum.Continuous.mean ρ (fun x => x)

/-- Griffiths Eq. (1.18): the average of `f(x)`, `⟨f(x)⟩ = ∫ f(x) ρ(x) dx`. The book
states this as a definition; here it is the Core definition `Quantum.Continuous.mean`
restated, so the proof is `rfl`. -/
theorem avg_eq_integral (ρ f : ℝ → ℝ) :
    Quantum.Continuous.mean ρ f = ∫ x, f x * ρ x := rfl

/-- Griffiths Eq. (1.19): `σ² = ⟨x²⟩ − ⟨x⟩²` for a normalised density with integrable
moments `x ρ` and `x² ρ`. -/
theorem variance_eq_sq_sub {ρ : ℝ → ℝ} (hρ : IsNormalizedDensity ρ)
    (hi1 : Integrable (fun x => x * ρ x)) (hi2 : Integrable (fun x => x ^ 2 * ρ x)) :
    Quantum.Continuous.variance ρ (fun x => x) =
      Quantum.Continuous.mean ρ (fun x => x ^ 2) - Quantum.Continuous.mean ρ (fun x => x) ^ 2 := by
  have hi0 : Integrable ρ := by
    by_contra h
    unfold IsNormalizedDensity at hρ
    rw [integral_undef h] at hρ
    norm_num at hρ
  exact Quantum.Continuous.variance_eq hρ hi0 (by simpa using hi1) (by simpa using hi2)

/-! ## Example 1.2: a rock dropped from height `h` -/

/-- Griffiths Example 1.2: the probability density of the distance `x` fallen,
`ρ(x) = 1/(2√(hx))` for `0 ≤ x ≤ h` (and zero outside the range). -/
def rockDensity (h x : ℝ) : ℝ := if 0 ≤ x ∧ x ≤ h then 1 / (2 * Real.sqrt (h * x)) else 0

/-- Griffiths Example 1.2, derivation (algebraic part only): with `x(t) = g t²/2` and
flight time `T = √(2h/g)`, the density `(1/T)·(dt/dx)` with `dt/dx = 1/(g t)` (inserted
by hand here) equals `1/(2√(hx))`. The link between this formula and the motion is
proved in `rock_density_eq_deriv`. -/
theorem rock_density_from_motion {g h t : ℝ} (hg : 0 < g) (hh : 0 < h) (ht : 0 < t) :
    (1 / Real.sqrt (2 * h / g)) * (1 / (g * t)) =
      1 / (2 * Real.sqrt (h * (g * t ^ 2 / 2))) := by
  have key : Real.sqrt (2 * h / g) * (g * t) = 2 * Real.sqrt (h * (g * t ^ 2 / 2)) := by
    have h1 : (Real.sqrt (2 * h / g) * (g * t)) ^ 2 = (2 * Real.sqrt (h * (g * t ^ 2 / 2))) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 * h / g by positivity),
        Real.sq_sqrt (show (0 : ℝ) ≤ h * (g * t ^ 2 / 2) by positivity)]
      field_simp
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h1
  rw [one_div_mul_one_div, key]

/-- Griffiths Example 1.2, derivation (derivative form): the inverse of the motion
`x = g t²/2` is `t(x) = √(2x/g)`, and the cumulative probability
`F(x) = t(x)/T = (1/√(2h/g))·√(2x/g)` (the fraction of the flight time spent before the
rock has fallen `x`) has derivative `F'(x) = (1/T)·dt/dx = 1/(2√(hx))` on `(0, h]`,
which is `rockDensity h x`. -/
theorem rock_density_eq_deriv {g h x : ℝ} (hg : 0 < g) (hh : 0 < h) (hx : 0 < x)
    (hxh : x ≤ h) :
    HasDerivAt (fun y : ℝ => (1 / Real.sqrt (2 * h / g)) * Real.sqrt (2 * y / g))
      (rockDensity h x) x := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * y / g) (2 / g) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).div_const g
  convert (h1.sqrt (by positivity)).const_mul _ using 1
  rw [rockDensity, if_pos ⟨hx.le, hxh⟩, Real.sqrt_div' _ hg.le, Real.sqrt_div' _ hg.le,
    Real.sqrt_mul' _ hx.le, Real.sqrt_mul' _ hh.le]
  field_simp
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt hg.le]
  linear_combination (g * Real.sqrt x) * Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)


/-- Pointwise form of the Example 1.2 density: for `x ≥ 0`,
`x^k · 1/(2√(hx)) = (1/(2√h)) · x^(k − 1/2)`. -/
theorem rock_pointwise {h : ℝ} (hh : 0 < h) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k * (1 / (2 * Real.sqrt (h * x))) = (1 / (2 * Real.sqrt h)) * x ^ ((k : ℝ) - 1 / 2) := by
  rcases hx.eq_or_lt with rfl | hx'
  · have hne : (k : ℝ) - 1 / 2 ≠ 0 := by
      intro h0
      have h2 : ((2 * k : ℕ) : ℝ) = 1 := by push_cast; linarith
      have h3 : 2 * k = 1 := by exact_mod_cast h2
      omega
    rw [Real.zero_rpow hne]
    simp
  · rw [Real.rpow_sub hx', Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.sqrt_mul hh.le x]
    have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx'
    field_simp

/-- Example 1.2 probability on a subinterval: `∫_a^b ρ = (√b − √a)/√h` for `0 ≤ a ≤ b ≤ h`. -/
theorem rock_integral_interval {h a b : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ h) :
    ∫ x in a..b, rockDensity h x = (Real.sqrt b - Real.sqrt a) / Real.sqrt h := by
  have hc : ∀ x ∈ Set.uIcc a b,
      rockDensity h x = (1 / (2 * Real.sqrt h)) * x ^ ((0 : ℝ) - 1 / 2) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : 0 ≤ x := le_trans ha hx.1
    have hxh : x ≤ h := le_trans hx.2 hb
    have hr := rock_pointwise hh 0 hx0
    simp only [pow_zero, one_mul, Nat.cast_zero] at hr
    rw [rockDensity, if_pos ⟨hx0, hxh⟩]
    exact hr
  rw [show (∫ x in a..b, rockDensity h x)
      = ∫ x in a..b, (1 / (2 * Real.sqrt h)) * x ^ ((0 : ℝ) - 1 / 2) from
    intervalIntegral.integral_congr hc]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  have e : (0 : ℝ) - 1 / 2 + 1 = 1 / 2 := by norm_num
  rw [e, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hs : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  field_simp

/-- Griffiths Example 1.2, push-forward: the rock is released at `t = 0` and falls
`x(t) = g t²/2` in the flight time `T = √(2h/g)`. If the time `t` is uniformly distributed
on `[0, T]` (probability `dt/T`), then the probability that the fallen distance lies in
`[a, b] ⊆ [0, h]` is `|{t ∈ [0,T] : a ≤ g t²/2 ≤ b}| / T`, and this equals
`∫_a^b ρ(x) dx` with `ρ = rockDensity h`. -/
theorem rock_pushforward_time {g h T a b : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hT : T = Real.sqrt (2 * h / g)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ h) :
    (volume {t : ℝ | t ∈ Icc 0 T ∧ a ≤ g * t ^ 2 / 2 ∧ g * t ^ 2 / 2 ≤ b}).toReal / T
      = ∫ x in a..b, rockDensity h x := by
  have hb0 : 0 ≤ b := ha.trans hab
  have hu0 : 0 ≤ Real.sqrt (2 * a / g) := Real.sqrt_nonneg _
  have hv0 : 0 ≤ Real.sqrt (2 * b / g) := Real.sqrt_nonneg _
  have hu2 : Real.sqrt (2 * a / g) ^ 2 = 2 * a / g :=
    Real.sq_sqrt (div_nonneg (by linarith) hg.le)
  have hv2 : Real.sqrt (2 * b / g) ^ 2 = 2 * b / g :=
    Real.sq_sqrt (div_nonneg (by linarith) hg.le)
  have huv : Real.sqrt (2 * a / g) ≤ Real.sqrt (2 * b / g) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hg.le)
  have hvT : Real.sqrt (2 * b / g) ≤ T := by
    rw [hT]; exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hg.le)
  have hset : {t : ℝ | t ∈ Icc 0 T ∧ a ≤ g * t ^ 2 / 2 ∧ g * t ^ 2 / 2 ≤ b}
      = Icc (Real.sqrt (2 * a / g)) (Real.sqrt (2 * b / g)) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨ht0, _⟩, h1, h2⟩
      constructor
      · have : Real.sqrt (2 * a / g) ^ 2 ≤ t ^ 2 := by
          rw [hu2, div_le_iff₀ hg]; nlinarith
        exact (sq_le_sq₀ hu0 ht0).mp this
      · have : t ^ 2 ≤ Real.sqrt (2 * b / g) ^ 2 := by
          rw [hv2, le_div_iff₀ hg]; nlinarith
        exact (sq_le_sq₀ ht0 hv0).mp this
    · rintro ⟨h1, h2⟩
      have ht0 : 0 ≤ t := hu0.trans h1
      refine ⟨⟨ht0, h2.trans hvT⟩, ?_, ?_⟩
      · have : Real.sqrt (2 * a / g) ^ 2 ≤ t ^ 2 := (sq_le_sq₀ hu0 ht0).mpr h1
        rw [hu2, div_le_iff₀ hg] at this; nlinarith
      · have : t ^ 2 ≤ Real.sqrt (2 * b / g) ^ 2 := (sq_le_sq₀ ht0 hv0).mpr h2
        rw [hv2, le_div_iff₀ hg] at this; nlinarith
  have e1 : ∀ x : ℝ, 0 ≤ x → Real.sqrt (2 * x / g) = Real.sqrt x * Real.sqrt (2 / g) := by
    intro x hx
    rw [← Real.sqrt_mul hx]
    congr 1
    ring
  have hc : 0 < Real.sqrt (2 / g) := Real.sqrt_pos.mpr (by positivity)
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
    rock_integral_interval hh ha hab hb, hT, e1 b hb0, e1 a ha, e1 h hh.le]
  rw [div_eq_div_iff (mul_pos hsh hc).ne' hsh.ne']
  ring
/-- The integral of the Example 1.2 density moments up to a general upper limit `c`:
`∫_0^c x^k · 1/(2√(hx)) dx = c^(k+1/2) / (2√h (k + 1/2))`. -/
theorem rock_integral_upto {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (k : ℕ) :
    ∫ x in (0 : ℝ)..c, x ^ k * (1 / (2 * Real.sqrt (h * x)))
      = c ^ ((k : ℝ) + 1 / 2) / (2 * Real.sqrt h * ((k : ℝ) + 1 / 2)) := by
  have hcongr : ∫ x in (0 : ℝ)..c, x ^ k * (1 / (2 * Real.sqrt (h * x)))
      = ∫ x in (0 : ℝ)..c, (1 / (2 * Real.sqrt h)) * x ^ ((k : ℝ) - 1 / 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hc] at hx
    exact rock_pointwise hh k hx.1
  have hr : (-1 : ℝ) < (k : ℝ) - 1 / 2 := by
    have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr)]
  have hexp : (k : ℝ) - 1 / 2 + 1 = (k : ℝ) + 1 / 2 := by ring
  have hpos : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hsh : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  rw [hexp, sub_eq_add_neg, Real.zero_rpow hpos]
  field_simp
  ring

/-- Griffiths Example 1.2: for any `f`, the Lebesgue integral of `f ρ` over `ℝ` (Eq. 1.18
with the rock density) equals the interval integral `∫_0^h f(x) · 1/(2√(hx)) dx`. -/
theorem integral_rock_eq_interval {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) :
    ∫ x, f x * rockDensity h x = ∫ x in (0 : ℝ)..h, f x * (1 / (2 * Real.sqrt (h * x))) := by
  have hfun : (fun x => f x * rockDensity h x)
      = Set.indicator (Set.Icc (0 : ℝ) h) (fun x => f x * (1 / (2 * Real.sqrt (h * x)))) := by
    funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) h
    · have hx' : 0 ≤ x ∧ x ≤ h := hx
      rw [Set.indicator_of_mem hx]
      simp [rockDensity, hx']
    · have hx' : ¬ (0 ≤ x ∧ x ≤ h) := fun h' => hx h'
      rw [Set.indicator_of_notMem hx]
      simp [rockDensity, hx']
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le]

/-- Griffiths Example 1.2 (normalization, Eq. 1.16): `∫ ρ(x) dx = 1`, i.e. the check
`∫_0^h dx/(2√(hx)) = 1`. -/
theorem rock_normalized {h : ℝ} (hh : 0 < h) : ∫ x, rockDensity h x = 1 := by
  have h0 := integral_rock_eq_interval hh (fun _ => 1)
  simp only [one_mul] at h0
  have h1 := rock_integral_upto hh hh.le 0
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at h1
  rw [h0, h1, ← Real.sqrt_eq_rpow]
  have hs : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  field_simp

/-- Griffiths Example 1.2: the moments of the rock density, `∫ x^k ρ(x) dx = h^k/(2k+1)`. -/
theorem rock_moment {h : ℝ} (hh : 0 < h) (k : ℕ) :
    ∫ x, x ^ k * rockDensity h x = h ^ k / (2 * k + 1) := by
  rw [integral_rock_eq_interval hh (fun x => x ^ k), rock_integral_upto hh hh.le k]
  have hs : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have e : h ^ ((k : ℝ) + 1 / 2) = h ^ k * Real.sqrt h := by
    rw [Real.sqrt_eq_rpow, Real.rpow_add hh, Real.rpow_natCast]
  rw [e]
  have hpos : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
  field_simp

/-- Griffiths Example 1.2 (Eq. 1.17): the average distance fallen is `⟨x⟩ = h/3`,
i.e. `∫ x ρ(x) dx = h/3` for the rock density. -/
theorem rock_average {h : ℝ} (hh : 0 < h) : ∫ x, x * rockDensity h x = h / 3 := by
  have := rock_moment hh 1
  norm_num at this
  exact this

/-- Griffiths Example 1.2 (Eq. 1.17), in terms of `avgX`: `⟨x⟩ = h/3`. -/
theorem avgX_rock {h : ℝ} (hh : 0 < h) : avgX (rockDensity h) = h / 3 := by
  rw [avgX, avg_eq_integral]
  exact rock_average hh

/-- Griffiths Eq. (1.13), equality case: `⟨j²⟩ = ⟨j⟩²` if and only if `σ = 0`. -/
theorem eq_1_13_iff {P : ℕ → ℝ} (hP1 : ∑' j, P j = 1) (hP : Summable P)
    (hjP : Summable (fun j : ℕ => (j : ℝ) * P j))
    (hj2P : Summable (fun j : ℕ => (j : ℝ) ^ 2 * P j)) :
    meanN P ^ 2 = avgN P (fun j => (j : ℝ) ^ 2) ↔ varN P = 0 := by
  rw [varN_eq hP1 hP hjP hj2P]
  constructor <;> intro h <;> linarith

/-- Griffiths Example 1.2: the average distance `⟨x⟩ = avgX (rockDensity h)` is less than
`h/2` (the midpoint of the fall), as the text anticipates. -/
theorem rock_average_lt_half {h : ℝ} (hh : 0 < h) : avgX (rockDensity h) < h / 2 := by
  rw [avgX_rock hh]
  linarith

/-- Figure 1.7 (dashed line): the density at the top of the fall is `ρ(h) = 1/(2h)`. -/
theorem rockDensity_top {h : ℝ} (hh : 0 < h) : rockDensity h h = 1 / (2 * h) := by
  rw [rockDensity, if_pos ⟨hh.le, le_rfl⟩, Real.sqrt_mul_self hh.le]

/-- Figure 1.7: the rock density is strictly decreasing on `(0, h]`. -/
theorem rockDensity_strictAntiOn {h : ℝ} (hh : 0 < h) :
    StrictAntiOn (rockDensity h) (Ioc 0 h) := by
  intro x hx y hy hxy
  have hx0 : 0 < Real.sqrt (h * x) := Real.sqrt_pos.mpr (mul_pos hh hx.1)
  simp only [rockDensity, if_pos (⟨hx.1.le, hx.2⟩ : 0 ≤ x ∧ x ≤ h),
    if_pos (⟨hy.1.le, hy.2⟩ : 0 ≤ y ∧ y ≤ h)]
  refine one_div_lt_one_div_of_lt ?_ ?_
  · linarith
  · have := Real.sqrt_lt_sqrt (mul_nonneg hh.le hx.1.le) (mul_lt_mul_of_pos_left hxy hh)
    linarith

/-- Example 1.2 remark (p. 13): the density can be infinite. `ρ(x) → +∞` as `x → 0⁺`,
although a probability is always finite (`rock_prob_mem_unit`). -/
theorem rockDensity_tendsto_top {h : ℝ} (hh : 0 < h) :
    Tendsto (rockDensity h) (𝓝[>] 0) atTop := by
  have hc : Continuous (fun x : ℝ => 2 * Real.sqrt (h * x)) := by fun_prop
  have h0 : Tendsto (fun x : ℝ => 2 * Real.sqrt (h * x)) (𝓝[>] 0) (𝓝 0) := by
    have hc0 : Tendsto (fun x : ℝ => 2 * Real.sqrt (h * x)) (𝓝 0) (𝓝 (2 * Real.sqrt (h * 0))) :=
      hc.tendsto 0
    have := hc0.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < 2 * Real.sqrt (h * x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (0 : ℝ) < x := hx
    have := Real.sqrt_pos.mpr (mul_pos hh hx')
    linarith
  have hg : Tendsto (fun x : ℝ => 2 * Real.sqrt (h * x)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0, hpos⟩
  have hinv := tendsto_inv_nhdsGT_zero.comp hg
  refine hinv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hh] with x hx
  simp only [Function.comp_apply]
  rw [rockDensity, if_pos (⟨hx.1.le, hx.2.le⟩ : 0 ≤ x ∧ x ≤ h), one_div]

/-- Example 1.2 remark: although the density is unbounded, every probability is finite:
for `0 ≤ a ≤ b ≤ h`, `0 ≤ P_ab ≤ 1` (closed form `(√b − √a)/√h`). -/
theorem rock_prob_mem_unit {h a b : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ h) :
    0 ≤ probInterval (rockDensity h) a b ∧ probInterval (rockDensity h) a b ≤ 1 := by
  unfold probInterval
  rw [rock_integral_interval hh ha hab hb]
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have h1 : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have h2 : Real.sqrt b ≤ Real.sqrt h := Real.sqrt_le_sqrt hb
  have h0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  constructor
  · exact div_nonneg (by linarith) hsh.le
  · rw [div_le_one hsh]
    linarith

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

namespace Griffiths.Ch1.Problem1_2

open Griffiths.Ch1

/-- Integrability of `x^k ρ(x)` for the Example 1.2 density (needed for the moments). -/
theorem rock_integrable {h : ℝ} (hh : 0 < h) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * rockDensity h x) := by
  have hr : (-1 : ℝ) < (k : ℝ) - 1 / 2 := by
    have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  have hfun : (fun x : ℝ => x ^ k * rockDensity h x)
      = Set.indicator (Set.Icc (0 : ℝ) h)
          (fun x => (1 / (2 * Real.sqrt h)) * x ^ ((k : ℝ) - 1 / 2)) := by
    funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) h
    · have hx' : 0 ≤ x ∧ x ≤ h := hx
      rw [Set.indicator_of_mem hx, rockDensity, if_pos hx']
      exact rock_pointwise hh k hx'.1
    · have hx' : ¬ (0 ≤ x ∧ x ≤ h) := fun h' => hx h'
      rw [Set.indicator_of_notMem hx, rockDensity, if_neg hx']
      simp
  have hint : IntervalIntegrable (fun x : ℝ => x ^ ((k : ℝ) - 1 / 2)) volume 0 h :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hI : IntegrableOn (fun x : ℝ => (1 / (2 * Real.sqrt h)) * x ^ ((k : ℝ) - 1 / 2))
      (Set.Icc (0 : ℝ) h) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hint.1.const_mul _
  rw [hfun]
  exact (integrable_indicator_iff measurableSet_Icc).mpr hI

/-- The standard deviation of the rock distance (Problem 1.2(a)):
`σ = √(⟨x²⟩ − ⟨x⟩²)`, defined through the variance of Eq. (1.19). -/
def rockSigma (h : ℝ) : ℝ := Real.sqrt (Quantum.Continuous.variance (rockDensity h) (fun x => x))

/-- Griffiths Problem 1.2(a): `⟨x²⟩ = h²/5`, `⟨x⟩ = h/3`, so `σ² = 4h²/45` and
`σ = 2h√5/15 ≈ 0.298 h`. -/
theorem a_stdDev {h : ℝ} (hh : 0 < h) :
    Quantum.Continuous.variance (rockDensity h) (fun x => x) = 4 * h ^ 2 / 45 ∧
    rockSigma h = 2 * h * Real.sqrt 5 / 15 := by
  have hm2 : Quantum.Continuous.mean (rockDensity h) (fun x => x ^ 2) = h ^ 2 / 5 := by
    rw [avg_eq_integral]
    have := rock_moment hh 2
    norm_num at this
    simpa using this
  have hm1 : Quantum.Continuous.mean (rockDensity h) (fun x => x) = h / 3 := by
    rw [avg_eq_integral]
    simpa using rock_average hh
  have hvar : Quantum.Continuous.variance (rockDensity h) (fun x => x) = 4 * h ^ 2 / 45 := by
    rw [variance_eq_sq_sub (rock_normalized hh) (by simpa using rock_integrable hh 1)
      (rock_integrable hh 2), hm2, hm1]
    ring
  refine ⟨hvar, ?_⟩
  unfold rockSigma
  rw [hvar, show 4 * h ^ 2 / 45 = (2 * h * Real.sqrt 5 / 15) ^ 2 by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring]
  exact Real.sqrt_sq (by positivity)

/-- Griffiths Problem 1.2(b): the probability that a randomly selected photograph shows a
distance `x` more than one standard deviation from the average `⟨x⟩ = h/3`. The set is
`{x | σ < |x − ⟨x⟩|}`; the answer is `1 − (√b − √a)/√h` with
`a = h/3 − σ`, `b = h/3 + σ`. Numerically this is `≈ 0.393`. -/
theorem b_probability {h : ℝ} (hh : 0 < h) :
    ∫ x in {x : ℝ | rockSigma h < |x - avgX (rockDensity h)|}, rockDensity h x
      = 1 - (Real.sqrt (h * (5 + 2 * Real.sqrt 5) / 15)
          - Real.sqrt (h * (5 - 2 * Real.sqrt 5) / 15)) / Real.sqrt h := by
  rw [avgX_rock hh]
  have hσ : rockSigma h = 2 * h * Real.sqrt 5 / 15 := (a_stdDev hh).2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5n : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hlo : 0 < h * (5 - 2 * Real.sqrt 5) / 15 := by
    apply div_pos (mul_pos hh _) (by norm_num)
    nlinarith
  have hab : h * (5 - 2 * Real.sqrt 5) / 15 ≤ h * (5 + 2 * Real.sqrt 5) / 15 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left (by linarith) hh.le
  have hhi : h * (5 + 2 * Real.sqrt 5) / 15 ≤ h := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  set S : Set ℝ := {x : ℝ | rockSigma h < |x - h / 3|} with hS
  have hcompl : Sᶜ = Set.Icc (h * (5 - 2 * Real.sqrt 5) / 15) (h * (5 + 2 * Real.sqrt 5) / 15) := by
    ext x
    simp only [hS, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_Icc, hσ, abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
  have hmeas : MeasurableSet S :=
    measurableSet_lt measurable_const (by fun_prop)
  have hsplit := MeasureTheory.integral_add_compl hmeas (by simpa using rock_integrable hh 0
    : Integrable (rockDensity h))
  have hcI : ∫ x in Sᶜ, rockDensity h x
      = (Real.sqrt (h * (5 + 2 * Real.sqrt 5) / 15) - Real.sqrt (h * (5 - 2 * Real.sqrt 5) / 15))
        / Real.sqrt h := by
    rw [hcompl, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact rock_integral_interval hh hlo.le hab hhi
  rw [rock_normalized hh] at hsplit
  rw [hcI] at hsplit
  linarith

/-- Equivalent form of Problem 1.2(b): `1 + √((5−2√5)/15) − √((5+2√5)/15)`, independent of
the scale `h` (the answer is dimensionless). -/
theorem b_probability_alt {h : ℝ} (hh : 0 < h) :
    ∫ x in {x : ℝ | rockSigma h < |x - avgX (rockDensity h)|}, rockDensity h x
      = 1 + Real.sqrt ((5 - 2 * Real.sqrt 5) / 15) - Real.sqrt ((5 + 2 * Real.sqrt 5) / 15) := by
  rw [b_probability hh, show h * (5 + 2 * Real.sqrt 5) / 15 = h * ((5 + 2 * Real.sqrt 5) / 15) by ring,
    show h * (5 - 2 * Real.sqrt 5) / 15 = h * ((5 - 2 * Real.sqrt 5) / 15) by ring,
    Real.sqrt_mul hh.le, Real.sqrt_mul hh.le]
  have hs : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  field_simp
  ring

/-- Griffiths Problem 1.2(b), numerical value: the probability of `|x − ⟨x⟩| > σ` lies in
`(0.392, 0.394)` (the book's value is `≈ 0.393`), obtained from the closed form
`b_probability_alt` by bounding the square roots. -/
theorem b_probability_numeric :
    (0.392 : ℝ) < 1 + Real.sqrt ((5 - 2 * Real.sqrt 5) / 15) - Real.sqrt ((5 + 2 * Real.sqrt 5) / 15) ∧
    1 + Real.sqrt ((5 - 2 * Real.sqrt 5) / 15) - Real.sqrt ((5 + 2 * Real.sqrt 5) / 15) < (0.394 : ℝ) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs1 : (2.236 : ℝ) < Real.sqrt 5 := by nlinarith
  have hs2 : Real.sqrt 5 < (2.237 : ℝ) := by nlinarith
  have hA : 0 ≤ (5 - 2 * Real.sqrt 5) / 15 := by apply div_nonneg <;> linarith
  have hB : 0 ≤ (5 + 2 * Real.sqrt 5) / 15 := by apply div_nonneg <;> linarith
  have hu2 := Real.sq_sqrt hA
  have hv2 := Real.sq_sqrt hB
  have hu0 := Real.sqrt_nonneg ((5 - 2 * Real.sqrt 5) / 15)
  have hv0 := Real.sqrt_nonneg ((5 + 2 * Real.sqrt 5) / 15)
  set u := Real.sqrt ((5 - 2 * Real.sqrt 5) / 15)
  set v := Real.sqrt ((5 + 2 * Real.sqrt 5) / 15)
  have hu_lo : (0.1872 : ℝ) < u := by nlinarith
  have hu_hi : u < (0.1877 : ℝ) := by nlinarith
  have hv_lo : (0.7946 : ℝ) < v := by nlinarith
  have hv_hi : v < (0.7948 : ℝ) := by nlinarith
  constructor <;> linarith

end Griffiths.Ch1.Problem1_2

namespace Griffiths.Ch1.Problem1_3

open Griffiths.Ch1

/-- Griffiths Problem 1.3: the Gaussian distribution `ρ(x) = A e^{−λ(x−a)²}`
(`A`, `a`, `λ` are real constants; positivity of `λ` is assumed where needed). -/
def gaussDensity (A a lam x : ℝ) : ℝ := A * Real.exp (-lam * (x - a) ^ 2)

/-- Integrability helper: a function equal pointwise to an integrable one is integrable. -/
private theorem integrable_congr_fun {f g : ℝ → ℝ} (hf : Integrable f) (h : ∀ x, f x = g x) :
    Integrable g :=
  hf.congr (Filter.Eventually.of_forall h)

/-- The Gaussian integral centred at `a`: `∫ e^{−λ(x−a)²} dx = √(π/λ)` (used in
Problem 1.3(a); the integral tables are inside the back cover of the book). -/
theorem gauss_shift_integral (a : ℝ) {lam : ℝ} :
    ∫ x, Real.exp (-lam * (x - a) ^ 2) = Real.sqrt (Real.pi / lam) := by
  have h := integral_sub_right_eq_self (μ := volume) (fun y : ℝ => Real.exp (-lam * y ^ 2)) a
  rw [h]
  exact integral_gaussian lam

/-- Griffiths Problem 1.3(a): normalization (Eq. 1.16) holds iff `A = √(λ/π)`. -/
theorem a_normalization {A a lam : ℝ} (hlam : 0 < lam) :
    IsNormalizedDensity (gaussDensity A a lam) ↔ A = Real.sqrt (lam / Real.pi) := by
  unfold IsNormalizedDensity gaussDensity
  rw [integral_const_mul, gauss_shift_integral a]
  have hs : Real.sqrt (Real.pi / lam) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos Real.pi_pos hlam)).ne'
  have key : Real.sqrt (lam / Real.pi) = (Real.sqrt (Real.pi / lam))⁻¹ := by
    rw [← inv_div, Real.sqrt_inv]
  rw [key]
  constructor
  · intro h
    exact eq_inv_of_mul_eq_one_left h
  · intro h
    rw [h, inv_mul_cancel₀ hs]

/-- The odd moment vanishes: `∫ y e^{−λy²} dy = 0`. -/
theorem gauss_odd_integral (lam : ℝ) : ∫ y : ℝ, y * Real.exp (-lam * y ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun y : ℝ => y * Real.exp (-lam * y ^ 2)) volume
  have h' : ∫ y : ℝ, (-y) * Real.exp (-lam * (-y) ^ 2)
      = -∫ y : ℝ, y * Real.exp (-lam * y ^ 2) := by
    rw [← integral_neg]
    congr 1
    funext y
    rw [neg_sq]
    ring
  linarith

/-- The second moment of the centred Gaussian (integration by parts):
`∫ y² e^{−λy²} dy = (1/(2λ)) √(π/λ)`. -/
theorem gauss_second_moment {lam : ℝ} (hlam : 0 < lam) :
    ∫ y : ℝ, y ^ 2 * Real.exp (-lam * y ^ 2) = (1 / (2 * lam)) * Real.sqrt (Real.pi / lam) := by
  have hv : ∀ y : ℝ, HasDerivAt (fun x : ℝ => -(1 / (2 * lam)) * Real.exp (-lam * x ^ 2))
      (y * Real.exp (-lam * y ^ 2)) y := by
    intro y
    have h1 := (((hasDerivAt_pow 2 y).const_mul (-lam)).exp).const_mul (-(1 / (2 * lam)))
    convert h1 using 1
    have hl : lam ≠ 0 := hlam.ne'
    norm_num
    field_simp
  have hI2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-lam * x ^ 2)) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hlam (s := 2) (by norm_num)
    simpa [Real.rpow_two] using this
  have hI1 : Integrable (fun x : ℝ => x * Real.exp (-lam * x ^ 2)) :=
    integrable_mul_exp_neg_mul_sq hlam
  have hI0 : Integrable (fun x : ℝ => Real.exp (-lam * x ^ 2)) := integrable_exp_neg_mul_sq hlam
  have huv' : Integrable ((fun x : ℝ => x) * (fun x : ℝ => x * Real.exp (-lam * x ^ 2))) :=
    integrable_congr_fun hI2 (fun x => by simp only [Pi.mul_apply]; ring)
  have huv : Integrable ((fun x : ℝ => x) *
      (fun x : ℝ => -(1 / (2 * lam)) * Real.exp (-lam * x ^ 2))) :=
    integrable_congr_fun (hI1.const_mul (-(1 / (2 * lam))))
      (fun x => by simp only [Pi.mul_apply]; ring)
  have hu'v : Integrable ((fun _ : ℝ => (1 : ℝ)) *
      (fun x : ℝ => -(1 / (2 * lam)) * Real.exp (-lam * x ^ 2))) :=
    integrable_congr_fun (hI0.const_mul (-(1 / (2 * lam))))
      (fun x => by simp only [Pi.mul_apply]; ring)
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x) (u' := fun _ : ℝ => (1 : ℝ))
    (v := fun x : ℝ => -(1 / (2 * lam)) * Real.exp (-lam * x ^ 2))
    (v' := fun x : ℝ => x * Real.exp (-lam * x ^ 2))
    (fun x _ => hasDerivAt_id' x) (fun x _ => hv x) huv' hu'v huv
  have L : ∫ x : ℝ, x * (x * Real.exp (-lam * x ^ 2))
      = ∫ x : ℝ, x ^ 2 * Real.exp (-lam * x ^ 2) := by
    congr 1
    funext x
    ring
  have R : ∫ x : ℝ, 1 * (-(1 / (2 * lam)) * Real.exp (-lam * x ^ 2))
      = -(1 / (2 * lam)) * ∫ x : ℝ, Real.exp (-lam * x ^ 2) := by
    simp only [one_mul]
    rw [integral_const_mul]
  rw [L, R, integral_gaussian lam] at hparts
  linear_combination hparts

/-- Griffiths Problem 1.3, helper: the centred normalization integral. If the Gaussian
`A e^{−λ(x−a)²}` is normalized, then the centred integral `∫ A e^{−λx²} dx` equals `1`
(translation invariance of the integral). -/
theorem gauss_centred_normalized {A a lam : ℝ}
    (hnorm : IsNormalizedDensity (gaussDensity A a lam)) :
    ∫ x : ℝ, A * Real.exp (-lam * x ^ 2) = 1 := by
  have h := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ => A * Real.exp (-lam * y ^ 2)) a
  rw [← h]
  exact hnorm

/-- Odd moment with amplitude: `∫ x·A e^{−λx²} dx = 0`. -/
theorem gauss_odd_A (A lam : ℝ) : ∫ x : ℝ, x * (A * Real.exp (-lam * x ^ 2)) = 0 := by
  have e : ∀ x : ℝ, x * (A * Real.exp (-lam * x ^ 2)) = A * (x * Real.exp (-lam * x ^ 2)) :=
    fun x => by ring
  simp_rw [e]
  rw [integral_const_mul, gauss_odd_integral, mul_zero]

/-- `x² e^{−λx²}` is integrable (`λ > 0`). -/
theorem gauss_integrable_sq {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-lam * x ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq hlam (s := 2) (by norm_num)
  simpa [Real.rpow_two] using this

/-- The second moment with amplitude `A = √(λ/π)`: `∫ x² A e^{−λx²} dx = 1/(2λ)`. -/
theorem gauss_sq_moment {A lam : ℝ} (hlam : 0 < lam) (hA : A = Real.sqrt (lam / Real.pi)) :
    ∫ x : ℝ, x ^ 2 * (A * Real.exp (-lam * x ^ 2)) = 1 / (2 * lam) := by
  have hprod : Real.sqrt (lam / Real.pi) * Real.sqrt (Real.pi / lam) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hlam.le Real.pi_pos.le),
      show lam / Real.pi * (Real.pi / lam) = 1 by field_simp, Real.sqrt_one]
  have e : ∀ x : ℝ, x ^ 2 * (A * Real.exp (-lam * x ^ 2))
      = A * (x ^ 2 * Real.exp (-lam * x ^ 2)) := fun x => by ring
  simp_rw [e]
  rw [integral_const_mul, gauss_second_moment hlam, hA]
  linear_combination (1 / (2 * lam)) * hprod

/-- Griffiths Problem 1.3(b): the average position `⟨x⟩ = a`. -/
theorem b_mean {A a lam : ℝ} (hlam : 0 < lam)
    (hnorm : IsNormalizedDensity (gaussDensity A a lam)) :
    avgX (gaussDensity A a lam) = a := by
  have hn := gauss_centred_normalized hnorm
  have hI1 : Integrable (fun x : ℝ => x * (A * Real.exp (-lam * x ^ 2))) :=
    integrable_congr_fun ((integrable_mul_exp_neg_mul_sq hlam).const_mul A)
      (fun x => mul_left_comm A x _)
  have hI0 : Integrable (fun x : ℝ => A * Real.exp (-lam * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hlam).const_mul A
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ => (y + a) * (A * Real.exp (-lam * y ^ 2))) a
  have e1 : ∫ x : ℝ, x * gaussDensity A a lam x
      = ∫ x : ℝ, (x - a + a) * (A * Real.exp (-lam * (x - a) ^ 2)) := by
    congr 1
    funext x
    unfold gaussDensity
    ring
  have e2 : ∫ x : ℝ, (x + a) * (A * Real.exp (-lam * x ^ 2))
      = (∫ x : ℝ, x * (A * Real.exp (-lam * x ^ 2)))
        + a * ∫ x : ℝ, A * Real.exp (-lam * x ^ 2) := by
    rw [← integral_const_mul, ← integral_add hI1 (hI0.const_mul a)]
    congr 1
    funext x
    ring
  show ∫ x : ℝ, x * gaussDensity A a lam x = a
  rw [e1, hshift, e2, gauss_odd_A, hn]
  ring

/-- Griffiths Problem 1.3(b): the second moment `⟨x²⟩ = a² + 1/(2λ)`. -/
theorem b_second_moment {A a lam : ℝ} (hlam : 0 < lam)
    (hnorm : IsNormalizedDensity (gaussDensity A a lam)) :
    Quantum.Continuous.mean (gaussDensity A a lam) (fun x => x ^ 2)
      = a ^ 2 + 1 / (2 * lam) := by
  have hA : A = Real.sqrt (lam / Real.pi) := (a_normalization hlam).mp hnorm
  have hn := gauss_centred_normalized hnorm
  have hI1 : Integrable (fun x : ℝ => x * (A * Real.exp (-lam * x ^ 2))) :=
    integrable_congr_fun ((integrable_mul_exp_neg_mul_sq hlam).const_mul A)
      (fun x => mul_left_comm A x _)
  have hI2 : Integrable (fun x : ℝ => x ^ 2 * (A * Real.exp (-lam * x ^ 2))) :=
    integrable_congr_fun ((gauss_integrable_sq hlam).const_mul A)
      (fun x => mul_left_comm A (x ^ 2) _)
  have hI0 : Integrable (fun x : ℝ => A * Real.exp (-lam * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hlam).const_mul A
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ => (y + a) ^ 2 * (A * Real.exp (-lam * y ^ 2))) a
  have e1 : ∫ x : ℝ, x ^ 2 * gaussDensity A a lam x
      = ∫ x : ℝ, (x - a + a) ^ 2 * (A * Real.exp (-lam * (x - a) ^ 2)) := by
    congr 1
    funext x
    unfold gaussDensity
    ring
  have IB : Integrable (fun x : ℝ => (2 * a) * (x * (A * Real.exp (-lam * x ^ 2)))) :=
    hI1.const_mul (2 * a)
  have IC : Integrable (fun x : ℝ =>
      x ^ 2 * (A * Real.exp (-lam * x ^ 2)) + (2 * a) * (x * (A * Real.exp (-lam * x ^ 2)))) :=
    hI2.add IB
  have ID : Integrable (fun x : ℝ => a ^ 2 * (A * Real.exp (-lam * x ^ 2))) :=
    hI0.const_mul (a ^ 2)
  have e2 : ∫ x : ℝ, (x + a) ^ 2 * (A * Real.exp (-lam * x ^ 2))
      = (∫ x : ℝ, x ^ 2 * (A * Real.exp (-lam * x ^ 2)))
        + 2 * a * (∫ x : ℝ, x * (A * Real.exp (-lam * x ^ 2)))
        + a ^ 2 * ∫ x : ℝ, A * Real.exp (-lam * x ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hI2 IB,
      ← integral_add IC ID]
    congr 1
    funext x
    ring
  show ∫ x : ℝ, (fun y : ℝ => y ^ 2) x * gaussDensity A a lam x = a ^ 2 + 1 / (2 * lam)
  simp only []
  rw [e1, hshift, e2, gauss_odd_A, hn, gauss_sq_moment hlam hA]
  ring

/-- Griffiths Problem 1.3(b): the variance `σ² = 1/(2λ)`. -/
theorem b_variance {A a lam : ℝ} (hlam : 0 < lam)
    (hnorm : IsNormalizedDensity (gaussDensity A a lam)) :
    Quantum.Continuous.variance (gaussDensity A a lam) (fun x => x) = 1 / (2 * lam) := by
  have hA : A = Real.sqrt (lam / Real.pi) := (a_normalization hlam).mp hnorm
  have hm : Quantum.Continuous.mean (gaussDensity A a lam) (fun x => x) = a :=
    b_mean hlam hnorm
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ => y ^ 2 * (A * Real.exp (-lam * y ^ 2))) a
  show ∫ x : ℝ, (x - Quantum.Continuous.mean (gaussDensity A a lam) (fun x => x)) ^ 2
      * gaussDensity A a lam x = 1 / (2 * lam)
  rw [hm]
  have e1 : ∫ x : ℝ, (x - a) ^ 2 * gaussDensity A a lam x
      = ∫ x : ℝ, (x - a) ^ 2 * (A * Real.exp (-lam * (x - a) ^ 2)) := rfl
  rw [e1, hshift, gauss_sq_moment hlam hA]

/-- Griffiths Problem 1.3(b): the standard deviation `σ = 1/√(2λ)`. -/
theorem b_sigma {A a lam : ℝ} (hlam : 0 < lam)
    (hnorm : IsNormalizedDensity (gaussDensity A a lam)) :
    Real.sqrt (Quantum.Continuous.variance (gaussDensity A a lam) (fun x => x))
      = 1 / Real.sqrt (2 * lam) := by
  rw [b_variance hlam hnorm, one_div (2 * lam), Real.sqrt_inv, one_div]

/-- Griffiths Problem 1.3(c): the peak height is `ρ(a) = A`. -/
theorem c_peak_value (A a lam : ℝ) : gaussDensity A a lam a = A := by
  unfold gaussDensity; simp

/-- Griffiths Problem 1.3(c): the density decays to zero as `x → +∞` (`λ > 0`). -/
theorem c_decay_atTop (A a : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (gaussDensity A a lam) atTop (𝓝 0) := by
  have h2 : Tendsto (fun x : ℝ => (x - a) ^ 2) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => x - a) atTop atTop :=
      tendsto_atTop_add_const_right _ (-a) tendsto_id |>.congr (fun x => by simp [sub_eq_add_neg])
    exact (tendsto_pow_atTop two_ne_zero).comp h1
  have h3 : Tendsto (fun x : ℝ => -lam * (x - a) ^ 2) atTop atBot :=
    h2.const_mul_atTop_of_neg (by linarith)
  have h4 := (Real.tendsto_exp_atBot.comp h3).const_mul A
  unfold gaussDensity
  simpa using h4

/-- Griffiths Problem 1.3(c) (sketch, qualitative features): the graph of `ρ` peaks at
`x = a`, is symmetric about `a`, and is strictly positive (for `A > 0`). -/
theorem c_shape {A a lam : ℝ} (hA : 0 < A) (hlam : 0 < lam) :
    (∀ x, gaussDensity A a lam x ≤ gaussDensity A a lam a) ∧
    (∀ d, gaussDensity A a lam (a + d) = gaussDensity A a lam (a - d)) ∧
    (∀ x, 0 < gaussDensity A a lam x) := by
  refine ⟨fun x => ?_, fun d => ?_, fun x => ?_⟩
  · unfold gaussDensity
    apply mul_le_mul_of_nonneg_left _ hA.le
    rw [Real.exp_le_exp]
    have h0 : -lam * (a - a) ^ 2 = 0 := by ring
    rw [h0]
    have := mul_nonneg hlam.le (sq_nonneg (x - a))
    linarith
  · have h1 : (a + d - a) ^ 2 = (a - d - a) ^ 2 := by ring
    unfold gaussDensity
    rw [h1]
  · unfold gaussDensity
    positivity

/-- Griffiths Problem 1.3(c): the density also decays to zero as `x → −∞` (`λ > 0`). -/
theorem c_decay_atBot (A a : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (gaussDensity A a lam) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => -x + a) atBot atTop :=
    tendsto_neg_atBot_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun x : ℝ => (x - a) ^ 2) atBot atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp h1).congr (fun x => by
      simp only [Function.comp_apply]; ring)
  have h3 : Tendsto (fun x : ℝ => -lam * (x - a) ^ 2) atBot atBot :=
    h2.const_mul_atTop_of_neg (by linarith)
  have h4 := (Real.tendsto_exp_atBot.comp h3).const_mul A
  unfold gaussDensity
  simpa using h4

/-- Griffiths Problem 1.3(c): `ρ` is strictly increasing on `(−∞, a]`, i.e. to the left
of the peak. -/
theorem c_strictMonoOn_Iic {A a lam : ℝ} (hA : 0 < A) (hlam : 0 < lam) :
    StrictMonoOn (gaussDensity A a lam) (Iic a) := by
  intro x hx y hy hxy
  have hx' : x ≤ a := hx
  have hy' : y ≤ a := hy
  have h2 : 0 < 2 * a - x - y := by linarith
  have h1 : (y - a) ^ 2 < (x - a) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hxy) h2]
  unfold gaussDensity
  refine mul_lt_mul_of_pos_left ?_ hA
  apply Real.exp_lt_exp.mpr
  linarith [mul_lt_mul_of_pos_left h1 hlam]

/-- Griffiths Problem 1.3(c): on the right of the peak `ρ` is strictly decreasing,
on `[a, ∞)`. -/
theorem c_strictAntiOn_Ici {A a lam : ℝ} (hA : 0 < A) (hlam : 0 < lam) :
    StrictAntiOn (gaussDensity A a lam) (Ici a) := by
  intro x hx y hy hxy
  have hx' : a ≤ x := hx
  have h2 : 0 < x + y - 2 * a := by linarith
  have h1 : (x - a) ^ 2 < (y - a) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hxy) h2]
  unfold gaussDensity
  refine mul_lt_mul_of_pos_left ?_ hA
  apply Real.exp_lt_exp.mpr
  linarith [mul_lt_mul_of_pos_left h1 hlam]

/-- Griffiths Problem 1.3(c), partial: at `x = a ± σ` with `σ = 1/√(2λ)` the density takes
the value `ρ = A e^{−1/2}`. These are the inflection points of the graph (not proved here:
only the value `A e^{−1/2}` is formalised; the sign change of `ρ''` is not). -/
theorem c_at_sigma {A a lam : ℝ} (hlam : 0 < lam) :
    gaussDensity A a lam (a + 1 / Real.sqrt (2 * lam)) = A * Real.exp (-1 / 2) ∧
    gaussDensity A a lam (a - 1 / Real.sqrt (2 * lam)) = A * Real.exp (-1 / 2) := by
  have hs : (1 / Real.sqrt (2 * lam)) ^ 2 = 1 / (2 * lam) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
  have key : lam * (1 / Real.sqrt (2 * lam)) ^ 2 = 1 / 2 := by
    rw [hs]
    field_simp
  constructor
  · have e : (a + 1 / Real.sqrt (2 * lam) - a) ^ 2 = (1 / Real.sqrt (2 * lam)) ^ 2 := by ring
    unfold gaussDensity
    rw [e]
    congr 2
    linear_combination (-1 : ℝ) * key
  · have e : (a - 1 / Real.sqrt (2 * lam) - a) ^ 2 = (1 / Real.sqrt (2 * lam)) ^ 2 := by ring
    unfold gaussDensity
    rw [e]
    congr 2
    linear_combination (-1 : ℝ) * key

end Griffiths.Ch1.Problem1_3
