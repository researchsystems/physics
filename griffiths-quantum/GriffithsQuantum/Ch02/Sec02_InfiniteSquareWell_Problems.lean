import Mathlib
import GriffithsQuantum.Core.Basic

/-!
# Griffiths §2.2 — Problems 2.5, 2.6, 2.7 (infinite square well)

Companion file to `GriffithsQuantum/Ch02/Sec02_InfiniteSquareWell.lean`. It is
self-contained: the helper facts it needs (the real-valued well states, sine and
cosine integrals over the well, a superposition formula for `|·|²`) are stated in
`Griffiths.Ch2.Aux22`, so the file compiles without the main file being built.

Notation: `ψₙ(x) = √(2/a) sin(nπx/a)` (Griffiths Eq. 2.31), `Eₙ = n²π²ħ²/(2ma²)`
(Eq. 2.30), and `ω ≡ π²ħ/(2ma²)` (Problem 2.5), so `E₁ = ħω` and `Eₙ = n²ħω`.
Time dependence is `Ψ(x,t) = ψ(x) e^{−iEt/ħ}` (Eq. 2.7), via `Quantum.stationaryState`.
-/

noncomputable section

open Complex Real Set MeasureTheory intervalIntegral
open scoped ComplexConjugate

namespace Griffiths.Ch2.Aux22

/-! ## Stationary states and their derivatives -/

/-- The real-valued normalized stationary state `sₙ(x) = √(2/a) sin(nπx/a)` (Griffiths Eq. 2.31). -/
def sn (a : ℝ) (n : ℕ) (x : ℝ) : ℝ := Real.sqrt (2 / a) * Real.sin (n * π * x / a)

/-- Its derivative `sₙ'(x) = √(2/a) (nπ/a) cos(nπx/a)`. -/
def dsn (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / a) * ((n * π / a) * Real.cos (n * π * x / a))

/-- Griffiths Eq. (2.31) as a complex-valued function, `ψₙ = ↑sₙ`. -/
def wellState (a : ℝ) (n : ℕ) (x : ℝ) : ℂ := ((sn a n x : ℝ) : ℂ)

/-- Griffiths Eq. (2.30): `Eₙ = n²π²ħ²/(2ma²)`. -/
def energyLevel (ħ m a : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ 2 * π ^ 2 * ħ ^ 2 / (2 * m * a ^ 2)

theorem wellState_eq (a : ℝ) (n : ℕ) (x : ℝ) : wellState a n x = ((sn a n x : ℝ) : ℂ) := rfl

theorem sn_sq (a : ℝ) (ha : 0 < a) (n : ℕ) (x : ℝ) :
    sn a n x ^ 2 = (2 / a) * Real.sin (n * π * x / a) ^ 2 := by
  unfold sn
  rw [mul_pow, Real.sq_sqrt (by positivity)]

theorem sn_one (a x : ℝ) : sn a 1 x = Real.sqrt (2 / a) * Real.sin (π * x / a) := by
  unfold sn; norm_num

theorem sn_two (a x : ℝ) : sn a 2 x = Real.sqrt (2 / a) * Real.sin (2 * (π * x / a)) := by
  unfold sn
  congr 2
  push_cast
  ring

theorem dsn_one (a x : ℝ) :
    dsn a 1 x = Real.sqrt (2 / a) * ((π / a) * Real.cos (π * x / a)) := by
  unfold dsn; norm_num

theorem dsn_two (a x : ℝ) :
    dsn a 2 x = Real.sqrt (2 / a) * ((2 * π / a) * Real.cos (2 * (π * x / a))) := by
  unfold dsn
  push_cast
  rw [show (2 : ℝ) * π * x / a = 2 * (π * x / a) by ring]

/-- Derivative of the real well state: `(sₙ)'(x) = dsn a n x`. -/
theorem hasDerivAt_sn (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => sn a n y) (dsn a n x) x := by
  have hfun : (fun y => sn a n y) = fun y => Real.sqrt (2 / a) * Real.sin ((n * π / a) * y) := by
    funext y
    unfold sn
    rw [show (n : ℝ) * π * y / a = (n * π / a) * y by ring]
  have hs : HasDerivAt (fun y : ℝ => Real.sin ((n * π / a) * y))
      (Real.cos ((n * π / a) * x) * (n * π / a)) x := by
    exact (((hasDerivAt_id' x).const_mul (n * π / a)).sin).congr_deriv (by ring)
  rw [hfun]
  refine (hs.const_mul (Real.sqrt (2 / a))).congr_deriv ?_
  unfold dsn
  rw [show (n : ℝ) * π * x / a = (n * π / a) * x by ring]
  ring

/-- Griffiths Eq. (2.7): the stationary-state phase `ψ(x) e^{−iEt/ħ}` with real exponent. -/
theorem stationaryState_eq_exp (ħ E : ℝ) (ψ : ℝ → ℂ) (x t : ℝ) :
    Quantum.stationaryState ħ E ψ x t = ψ x * Complex.exp (((-(E * t / ħ)) : ℝ) * I) := by
  unfold Quantum.stationaryState
  congr 2
  push_cast
  ring

/-! ## Superposition formula for `|·|²` -/

/-- `|s₁ e^{iu} + s₂ e^{iv}|² = s₁² + s₂² + 2 s₁ s₂ cos(v − u)` for real `s₁, s₂, u, v`. -/
theorem normSq_two_phase (s1 s2 u v : ℝ) :
    Complex.normSq ((s1 : ℂ) * Complex.exp ((u : ℂ) * I) + (s2 : ℂ) * Complex.exp ((v : ℂ) * I))
      = s1 ^ 2 + s2 ^ 2 + 2 * s1 * s2 * Real.cos (v - u) := by
  rw [Complex.normSq_apply, Real.cos_sub]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
    sub_zero, add_zero]
  linear_combination (s1 ^ 2) * Real.sin_sq_add_cos_sq u + (s2 ^ 2) * Real.sin_sq_add_cos_sq v

/-- `|c (s₁ e^{iu} + s₂ e^{iv})|² = c² (s₁² + s₂² + 2 s₁ s₂ cos(v − u))` for real `c`. -/
theorem normSq_mul_two_phase (c s1 s2 u v : ℝ) :
    Complex.normSq ((c : ℂ) * ((s1 : ℂ) * Complex.exp ((u : ℂ) * I)
        + (s2 : ℂ) * Complex.exp ((v : ℂ) * I)))
      = c ^ 2 * (s1 ^ 2 + s2 ^ 2 + 2 * s1 * s2 * Real.cos (v - u)) := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal, normSq_two_phase]
  ring

/-! ## Trigonometric identities used for the well integrals -/

theorem sin_mul_sin_two (y : ℝ) :
    Real.sin y * Real.sin (2 * y) = (Real.cos y - Real.cos (3 * y)) / 2 := by
  rw [Real.sin_two_mul, Real.cos_three_mul]
  linear_combination (2 * Real.cos y) * Real.sin_sq_add_cos_sq y

theorem sin_mul_cos_two (y : ℝ) :
    Real.sin y * Real.cos (2 * y) = (Real.sin (3 * y) - Real.sin y) / 2 := by
  rw [Real.cos_two_mul, Real.sin_three_mul]
  linear_combination (2 * Real.sin y) * Real.sin_sq_add_cos_sq y

theorem sin_two_mul_cos (y : ℝ) :
    Real.sin (2 * y) * Real.cos y = (Real.sin (3 * y) + Real.sin y) / 2 := by
  rw [Real.sin_two_mul, Real.sin_three_mul]
  linear_combination (2 * Real.sin y) * Real.sin_sq_add_cos_sq y

/-! ## Integrals over the well -/

/-- `∫₀^b sin(c x) dx = (1 − cos(c b))/c` for `c ≠ 0`. -/
theorem integral_sin_scaled {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    ∫ x in (0 : ℝ)..b, Real.sin (c * x) = (1 - Real.cos (c * b)) / c := by
  rw [intervalIntegral.integral_comp_mul_left Real.sin hc, integral_sin]
  simp only [mul_zero, Real.cos_zero, smul_eq_mul]
  ring

/-- `∫₀ᵃ sin(j (πx/a)) dx = (1 − (−1)ʲ) a/(jπ)` for a natural `j ≥ 1`. -/
theorem integral_sin_pi_mode {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : 0 < j) :
    ∫ x in (0 : ℝ)..a, Real.sin (j * (π * x / a)) = (1 - (-1) ^ j) * a / (j * π) := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hk : (j : ℝ) * π / a ≠ 0 := div_ne_zero (mul_ne_zero hj0 Real.pi_ne_zero) ha.ne'
  have hf : (fun x : ℝ => Real.sin (j * (π * x / a)))
      = fun x => Real.sin (((j : ℝ) * π / a) * x) := by
    funext x
    congr 1
    ring
  rw [hf, integral_sin_scaled hk]
  have hka : ((j : ℝ) * π / a) * a = (j : ℝ) * π := by field_simp
  rw [hka, Real.cos_nat_mul_pi]
  have hjπ : (j : ℝ) * π ≠ 0 := mul_ne_zero hj0 Real.pi_ne_zero
  field_simp

/-- `∫₀ᵃ x cos(kx) dx = (cos(ka) − 1)/k² + a sin(ka)/k` for `k ≠ 0`. -/
theorem integral_x_cos {a k : ℝ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..a, x * Real.cos (k * x)
      = (Real.cos (k * a) - 1) / k ^ 2 + a * Real.sin (k * a) / k := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun y : ℝ => y * Real.sin (k * y) / k + Real.cos (k * y) / k ^ 2)
        (x * Real.cos (k * x)) x := by
    intro x _
    have hs : HasDerivAt (fun y : ℝ => Real.sin (k * y)) (Real.cos (k * x) * k) x := by
      exact (((hasDerivAt_id' x).const_mul k).sin).congr_deriv (by ring)
    have hc : HasDerivAt (fun y : ℝ => Real.cos (k * y)) (-Real.sin (k * x) * k) x := by
      exact (((hasDerivAt_id' x).const_mul k).cos).congr_deriv (by ring)
    have T := (((hasDerivAt_id' x).mul hs).div_const k).add (hc.div_const (k ^ 2))
    convert T using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun x : ℝ => x * Real.cos (k * x)) volume 0 a := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, zero_mul, Real.sin_zero, zero_div, zero_add, Real.cos_zero]
  ring

/-- `∫₀ᵃ x sin²(kx) dx = a²/4` when `k a = nπ` for a natural `n` and `k ≠ 0`. -/
theorem integral_x_sin_sq {a k : ℝ} (hk : k ≠ 0) {n : ℕ} (hka : k * a = n * π) :
    ∫ x in (0 : ℝ)..a, x * Real.sin (k * x) ^ 2 = a ^ 2 / 4 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun y : ℝ => y * y / 4 - y * Real.sin (2 * (k * y)) / (4 * k)
          - Real.cos (2 * (k * y)) / (8 * k ^ 2))
        (x * Real.sin (k * x) ^ 2) x := by
    intro x _
    have hA : HasDerivAt (fun y : ℝ => Real.sin (2 * (k * y)))
        (Real.cos (2 * (k * x)) * (2 * k)) x :=
      ((((hasDerivAt_id' x).const_mul k).const_mul 2).sin).congr_deriv (by ring)
    have hB : HasDerivAt (fun y : ℝ => Real.cos (2 * (k * y)))
        (-Real.sin (2 * (k * x)) * (2 * k)) x :=
      ((((hasDerivAt_id' x).const_mul k).const_mul 2).cos).congr_deriv (by ring)
    have T := ((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 4).sub
      (((hasDerivAt_id' x).mul hA).div_const (4 * k))).sub (hB.div_const (8 * k ^ 2))
    refine T.congr_deriv ?_
    rw [Real.sin_sq_eq_half_sub]
    field_simp
    ring
  have hint : IntervalIntegrable (fun x : ℝ => x * Real.sin (k * x) ^ 2) volume 0 a := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hs : Real.sin (2 * (k * a)) = 0 := by
    rw [show 2 * (k * a) = ((2 * n : ℕ) : ℝ) * π by rw [hka]; push_cast; ring]
    exact Real.sin_nat_mul_pi _
  have hc : Real.cos (2 * (k * a)) = 1 := by
    rw [show 2 * (k * a) = ((2 * n : ℕ) : ℝ) * π by rw [hka]; push_cast; ring,
      Real.cos_nat_mul_pi, pow_mul]
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, zero_mul, Real.sin_zero, zero_div, Real.cos_zero, sub_zero, zero_sub]
  rw [hs, hc]
  ring

/-- `∫₀ᵃ cos(j π x/a) dx = 0` for a nonzero integer `j`. -/
theorem integral_cos_mode {a : ℝ} (ha : a ≠ 0) {j : ℤ} (hj : j ≠ 0) :
    ∫ x in (0 : ℝ)..a, Real.cos (j * π * x / a) = 0 := by
  have hc : (j : ℝ) * π / a ≠ 0 :=
    div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hj) Real.pi_ne_zero) ha
  have hf : (fun x : ℝ => Real.cos (j * π * x / a)) = fun x => Real.cos ((j * π / a) * x) :=
    funext fun x => by congr 1; ring
  rw [hf, intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
  have hsin : Real.sin ((j * π / a) * a) = 0 := by
    have : (j * π / a) * a = (j : ℝ) * π := by field_simp
    rw [this, Real.sin_int_mul_pi]
  simp [hsin]

/-- `∫₀ᵃ sin(mπx/a) sin(nπx/a) dx = (a/2) δₘₙ` for `m, n ≥ 1` (Griffiths Eqs. 2.32–2.33). -/
theorem integral_sin_mul_sin_mode {a : ℝ} (ha : 0 < a) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..a, Real.sin (m * π * x / a) * Real.sin (n * π * x / a)
      = if m = n then a / 2 else 0 := by
  have hf : (fun x : ℝ => Real.sin (m * π * x / a) * Real.sin (n * π * x / a)) =
      fun x => (Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * π * x / a)
        - Real.cos (((m : ℤ) + (n : ℤ) : ℤ) * π * x / a)) / 2 := by
    funext x
    have e1 : (m : ℝ) * π * x / a - (n : ℝ) * π * x / a
        = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * π * x / a := by push_cast; ring
    have e2 : (m : ℝ) * π * x / a + (n : ℝ) * π * x / a
        = (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * π * x / a := by push_cast; ring
    have hs : Real.sin (m * π * x / a) * Real.sin (n * π * x / a)
        = (Real.cos ((m * π * x / a) - (n * π * x / a))
          - Real.cos ((m * π * x / a) + (n * π * x / a))) / 2 := by
      rw [Real.cos_sub, Real.cos_add]
      ring
    rw [hs, e1, e2]
  rw [hf, intervalIntegral.integral_div]
  have hcont1 : Continuous (fun x : ℝ => Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * π * x / a)) := by
    fun_prop
  have hcont2 : Continuous (fun x : ℝ => Real.cos (((m : ℤ) + (n : ℤ) : ℤ) * π * x / a)) := by
    fun_prop
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  have hmpos : ((m : ℤ) + (n : ℤ) : ℤ) ≠ 0 := by omega
  rw [integral_cos_mode ha.ne' hmpos]
  by_cases hmn : m = n
  · subst hmn
    simp
  · have hne : ((m : ℤ) - (n : ℤ) : ℤ) ≠ 0 := by omega
    rw [integral_cos_mode ha.ne' hne]
    simp [hmn]

/-- Griffiths Eq. (2.32)–(2.33) for the real states: `∫₀ᵃ sₘ sₙ dx = δₘₙ` for `m, n ≥ 1`. -/
theorem integral_sn_mul_sn {a : ℝ} (ha : 0 < a) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..a, sn a m x * sn a n x = if m = n then 1 else 0 := by
  have hsq : Real.sqrt (2 / a) * Real.sqrt (2 / a) = 2 / a := Real.mul_self_sqrt (by positivity)
  have hf : (fun x : ℝ => sn a m x * sn a n x)
      = fun x => (2 / a) * (Real.sin (m * π * x / a) * Real.sin (n * π * x / a)) := by
    funext x
    unfold sn
    linear_combination (Real.sin (m * π * x / a) * Real.sin (n * π * x / a)) * hsq
  rw [hf, intervalIntegral.integral_const_mul, integral_sin_mul_sin_mode ha hm hn]
  split_ifs with h
  · field_simp
  · simp

/-! ## Derivatives and mode integrals used in Problems 2.5–2.7 -/

/-- `∫₀ᵃ sin(j (πx/a)) dx = (1 − cos(jπ)) a/(jπ)` for real `j ≠ 0`. -/
theorem integral_sin_y {a : ℝ} (ha : 0 < a) {j : ℝ} (hj : j ≠ 0) :
    ∫ x in (0 : ℝ)..a, Real.sin (j * (π * x / a))
      = (1 - Real.cos (j * π)) * a / (j * π) := by
  have hk : j * π / a ≠ 0 := div_ne_zero (mul_ne_zero hj Real.pi_ne_zero) ha.ne'
  have hf : (fun x : ℝ => Real.sin (j * (π * x / a)))
      = fun x => Real.sin ((j * π / a) * x) := by
    funext x
    congr 1
    ring
  rw [hf, integral_sin_scaled hk]
  have hka : (j * π / a) * a = j * π := by field_simp
  rw [hka]
  have hjπ : j * π ≠ 0 := mul_ne_zero hj Real.pi_ne_zero
  field_simp

/-- `∫₀ᵃ x cos(j (πx/a)) dx = (cos(jπ) − 1) a²/(jπ)²` for a natural `j ≥ 1`. -/
theorem integral_x_cos_y {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : 0 < j) :
    ∫ x in (0 : ℝ)..a, x * Real.cos (j * (π * x / a))
      = (Real.cos (j * π) - 1) * a ^ 2 / (j * π) ^ 2 := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hk : (j : ℝ) * π / a ≠ 0 := div_ne_zero (mul_ne_zero hj0 Real.pi_ne_zero) ha.ne'
  have hf : (fun x : ℝ => x * Real.cos (j * (π * x / a)))
      = fun x => x * Real.cos (((j : ℝ) * π / a) * x) := by
    funext x
    rw [show (j : ℝ) * (π * x / a) = ((j : ℝ) * π / a) * x by ring]
  rw [hf, integral_x_cos hk]
  have hka : ((j : ℝ) * π / a) * a = (j : ℝ) * π := by field_simp
  rw [hka, Real.sin_nat_mul_pi]
  have hjπ : (j : ℝ) * π ≠ 0 := mul_ne_zero hj0 Real.pi_ne_zero
  field_simp
  ring

theorem hS2 (a : ℝ) (ha : 0 < a) : Real.sqrt (2 / a) ^ 2 = 2 / a := Real.sq_sqrt (by positivity)

/-- `∫₀ᵃ x sin²(πx/a) dx = a²/4` (Problem 2.4 input). -/
theorem int_x_sin_sq_one {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, x * Real.sin (π * x / a) ^ 2 = a ^ 2 / 4 := by
  have hk : π / a ≠ 0 := div_ne_zero Real.pi_ne_zero ha.ne'
  have hka : π / a * a = ((1 : ℕ) : ℝ) * π := by rw [div_mul_cancel₀ _ ha.ne']; simp
  have h := integral_x_sin_sq hk hka
  have hf : (fun x : ℝ => x * Real.sin (π * x / a) ^ 2)
      = fun x => x * Real.sin ((π / a) * x) ^ 2 := by
    funext x
    rw [show π * x / a = (π / a) * x by ring]
  rw [hf]
  exact h

/-- `∫₀ᵃ x sin²(2πx/a) dx = a²/4`. -/
theorem int_x_sin_sq_two {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, x * Real.sin (2 * (π * x / a)) ^ 2 = a ^ 2 / 4 := by
  have hk : 2 * π / a ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ha.ne'
  have hka : 2 * π / a * a = ((2 : ℕ) : ℝ) * π := by rw [div_mul_cancel₀ _ ha.ne']; norm_num
  have h := integral_x_sin_sq hk hka
  have hf : (fun x : ℝ => x * Real.sin (2 * (π * x / a)) ^ 2)
      = fun x => x * Real.sin ((2 * π / a) * x) ^ 2 := by
    funext x
    rw [show 2 * (π * x / a) = (2 * π / a) * x by ring]
  rw [hf]
  exact h

/-- `∫₀ᵃ x sin(πx/a) sin(2πx/a) dx = −8a²/(9π²)`. -/
theorem int_x_sin_sin {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, x * (Real.sin (π * x / a) * Real.sin (2 * (π * x / a)))
      = -8 * a ^ 2 / (9 * π ^ 2) := by
  have hf : ∀ x : ℝ, x * (Real.sin (π * x / a) * Real.sin (2 * (π * x / a)))
      = (x * Real.cos (((1 : ℕ) : ℝ) * (π * x / a)) - x * Real.cos (((3 : ℕ) : ℝ) * (π * x / a))) / 2 := by
    intro x
    rw [sin_mul_sin_two]
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hf x)]
  have i1 : IntervalIntegrable (fun x : ℝ => x * Real.cos (((1 : ℕ) : ℝ) * (π * x / a))) volume 0 a := by
    apply Continuous.intervalIntegrable; fun_prop
  have i3 : IntervalIntegrable (fun x : ℝ => x * Real.cos (((3 : ℕ) : ℝ) * (π * x / a))) volume 0 a := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub i1 i3,
    integral_x_cos_y ha (j := 1) one_pos, integral_x_cos_y ha (j := 3) (by norm_num)]
  have c1 : Real.cos (((1 : ℕ) : ℝ) * π) = -1 := by simp
  have c3 : Real.cos (((3 : ℕ) : ℝ) * π) = -1 := by
    rw [Nat.cast_ofNat, Real.cos_three_mul, Real.cos_pi]; norm_num
  rw [c1, c3]
  norm_num
  field_simp
  ring

/-- `∫₀ᵃ sin(πx/a) cos(2πx/a) dx = −2a/(3π)`. -/
theorem int_sin_cos2 {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, Real.sin (π * x / a) * Real.cos (2 * (π * x / a)) = -2 * a / (3 * π) := by
  rw [intervalIntegral.integral_congr (fun x _ => sin_mul_cos_two (π * x / a))]
  have i3 : IntervalIntegrable (fun x : ℝ => Real.sin (3 * (π * x / a))) volume 0 a := by
    apply Continuous.intervalIntegrable; fun_prop
  have i1 : IntervalIntegrable (fun x : ℝ => Real.sin (π * x / a)) volume 0 a := by
    apply Continuous.intervalIntegrable; fun_prop
  have e1 : ∫ x in (0 : ℝ)..a, Real.sin (π * x / a) = (1 - Real.cos π) * a / π := by
    have h := integral_sin_y ha (j := 1) one_ne_zero
    simp only [one_mul] at h
    exact h
  have e3 := integral_sin_y ha (j := 3) (by norm_num)
  have c3 : Real.cos (3 * π) = -1 := by rw [Real.cos_three_mul, Real.cos_pi]; norm_num
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub i3 i1, e3, e1, c3, Real.cos_pi]
  field_simp
  ring

/-- `∫₀ᵃ sin(2πx/a) cos(πx/a) dx = 4a/(3π)`. -/
theorem int_sin2_cos1 {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, Real.sin (2 * (π * x / a)) * Real.cos (π * x / a) = 4 * a / (3 * π) := by
  rw [intervalIntegral.integral_congr (fun x _ => sin_two_mul_cos (π * x / a))]
  have i3 : IntervalIntegrable (fun x : ℝ => Real.sin (3 * (π * x / a))) volume 0 a := by
    apply Continuous.intervalIntegrable; fun_prop
  have i1 : IntervalIntegrable (fun x : ℝ => Real.sin (π * x / a)) volume 0 a := by
    apply Continuous.intervalIntegrable; fun_prop
  have e1 : ∫ x in (0 : ℝ)..a, Real.sin (π * x / a) = (1 - Real.cos π) * a / π := by
    have h := integral_sin_y ha (j := 1) one_ne_zero
    simp only [one_mul] at h
    exact h
  have e3 := integral_sin_y ha (j := 3) (by norm_num)
  have c3 : Real.cos (3 * π) = -1 := by rw [Real.cos_three_mul, Real.cos_pi]; norm_num
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add i3 i1, e3, e1, c3, Real.cos_pi]
  field_simp
  ring

/-- `s₁ ∂s₁ = 0` integrates to zero: `∫₀ᵃ sₙ sₙ' dx = 0` for the first mode. -/
theorem int_sn1_dsn1 {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, sn a 1 x * dsn a 1 x = 0 := by
  have hf : ∀ x : ℝ, sn a 1 x * dsn a 1 x = (π / a ^ 2) * Real.sin (2 * (π * x / a)) := by
    intro x
    rw [sn_one, dsn_one, Real.sin_two_mul (π * x / a)]
    linear_combination ((π / a) * Real.sin (π * x / a) * Real.cos (π * x / a)) * hS2 a ha
  rw [intervalIntegral.integral_congr (fun x _ => hf x), intervalIntegral.integral_const_mul,
    integral_sin_y ha (j := 2) two_ne_zero, Real.cos_two_pi]
  simp

/-- `∫₀ᵃ s₂ s₂' dx = 0`. -/
theorem int_sn2_dsn2 {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, sn a 2 x * dsn a 2 x = 0 := by
  have hf : ∀ x : ℝ, sn a 2 x * dsn a 2 x = (2 * π / a ^ 2) * Real.sin (4 * (π * x / a)) := by
    intro x
    rw [sn_two, dsn_two, show 4 * (π * x / a) = 2 * (2 * (π * x / a)) by ring,
      Real.sin_two_mul (2 * (π * x / a))]
    linear_combination ((2 * π / a) * Real.sin (2 * (π * x / a)) * Real.cos (2 * (π * x / a)))
      * hS2 a ha
  rw [intervalIntegral.integral_congr (fun x _ => hf x), intervalIntegral.integral_const_mul,
    integral_sin_y ha (j := 4) (by norm_num)]
  have c4 : Real.cos (4 * π) = 1 := by
    rw [show (4 : ℝ) * π = 2 * (2 * π) by ring, Real.cos_two_mul, Real.cos_two_pi]; norm_num
  rw [c4]
  simp

/-- `∫₀ᵃ s₁ s₂' dx = −8/(3a)`. -/
theorem int_sn1_dsn2 {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, sn a 1 x * dsn a 2 x = -8 / (3 * a) := by
  have hf : ∀ x : ℝ, sn a 1 x * dsn a 2 x
      = (4 * π / a ^ 2) * (Real.sin (π * x / a) * Real.cos (2 * (π * x / a))) := by
    intro x
    rw [sn_one, dsn_two]
    linear_combination ((2 * π / a) * Real.sin (π * x / a) * Real.cos (2 * (π * x / a))) * hS2 a ha
  rw [intervalIntegral.integral_congr (fun x _ => hf x), intervalIntegral.integral_const_mul,
    int_sin_cos2 ha]
  field_simp
  ring

/-- `∫₀ᵃ s₂ s₁' dx = 8/(3a)`. -/
theorem int_sn2_dsn1 {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, sn a 2 x * dsn a 1 x = 8 / (3 * a) := by
  have hf : ∀ x : ℝ, sn a 2 x * dsn a 1 x
      = (2 * π / a ^ 2) * (Real.sin (2 * (π * x / a)) * Real.cos (π * x / a)) := by
    intro x
    rw [sn_two, dsn_one]
    linear_combination ((π / a) * Real.sin (2 * (π * x / a)) * Real.cos (π * x / a)) * hS2 a ha
  rw [intervalIntegral.integral_congr (fun x _ => hf x), intervalIntegral.integral_const_mul,
    int_sin2_cos1 ha]
  field_simp
  ring

/-- Derivative of the two-state superposition `α ψ₁ + β ψ₂`. -/
theorem hasDerivAt_twoState (a : ℝ) (α β : ℂ) (x : ℝ) :
    HasDerivAt (fun y => α * wellState a 1 y + β * wellState a 2 y)
      (α * ((dsn a 1 x : ℝ) : ℂ) + β * ((dsn a 2 x : ℝ) : ℂ)) x := by
  have h1 : HasDerivAt (fun y => wellState a 1 y) ((dsn a 1 x : ℝ) : ℂ) x :=
    (hasDerivAt_sn a 1 x).ofReal_comp
  have h2 : HasDerivAt (fun y => wellState a 2 y) ((dsn a 2 x : ℝ) : ℂ) x :=
    (hasDerivAt_sn a 2 x).ofReal_comp
  exact (h1.const_mul α).add (h2.const_mul β)

/-- The momentum operator on a two-state superposition (Griffiths Eq. 1.38). -/
theorem pOp_twoState (ħ a : ℝ) (α β : ℂ) (x : ℝ) :
    Quantum.pOp ħ (fun y => α * wellState a 1 y + β * wellState a 2 y) x
      = (-I * ħ) * (α * ((dsn a 1 x : ℝ) : ℂ) + β * ((dsn a 2 x : ℝ) : ℂ)) := by
  unfold Quantum.pOp
  rw [(hasDerivAt_twoState a α β x).deriv]

/-- `∫₀ᵃ Ψ* p̂ Ψ dx` for `Ψ = α ψ₁ + β ψ₂` (the integral behind Problem 2.5(d)). -/
theorem integral_conj_pOp_twoState {ħ a : ℝ} (ha : 0 < a) (α β : ℂ) :
    ∫ x in (0 : ℝ)..a, conj (α * wellState a 1 x + β * wellState a 2 x)
        * Quantum.pOp ħ (fun y => α * wellState a 1 y + β * wellState a 2 y) x
      = (-I * ħ) * ((conj β * α) * ((8 / (3 * a) : ℝ) : ℂ)
          + (conj α * β) * ((-8 / (3 * a) : ℝ) : ℂ)) := by
  have hint : ∀ x : ℝ, conj (α * wellState a 1 x + β * wellState a 2 x)
        * Quantum.pOp ħ (fun y => α * wellState a 1 y + β * wellState a 2 y) x
      = (-I * ħ) * ((conj α * α) * ((sn a 1 x * dsn a 1 x : ℝ) : ℂ)
          + (conj α * β) * ((sn a 1 x * dsn a 2 x : ℝ) : ℂ)
          + (conj β * α) * ((sn a 2 x * dsn a 1 x : ℝ) : ℂ)
          + (conj β * β) * ((sn a 2 x * dsn a 2 x : ℝ) : ℂ)) := by
    intro x
    rw [pOp_twoState]
    simp only [wellState, map_add, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hint x), intervalIntegral.integral_const_mul]
  have cont : ∀ f : ℝ → ℝ, Continuous f → ∀ c : ℂ,
      IntervalIntegrable (fun x => c * ((f x : ℝ) : ℂ)) volume 0 a := by
    intro f hf c
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hf)).intervalIntegrable _ _
  have g1 : Continuous fun x => sn a 1 x * dsn a 1 x := by unfold sn dsn; fun_prop
  have g2 : Continuous fun x => sn a 1 x * dsn a 2 x := by unfold sn dsn; fun_prop
  have g3 : Continuous fun x => sn a 2 x * dsn a 1 x := by unfold sn dsn; fun_prop
  have g4 : Continuous fun x => sn a 2 x * dsn a 2 x := by unfold sn dsn; fun_prop
  rw [intervalIntegral.integral_add (((cont _ g1 (conj α * α)).add (cont _ g2 (conj α * β))).add
      (cont _ g3 (conj β * α))) (cont _ g4 (conj β * β)),
    intervalIntegral.integral_add ((cont _ g1 (conj α * α)).add (cont _ g2 (conj α * β)))
      (cont _ g3 (conj β * α)),
    intervalIntegral.integral_add (cont _ g1 (conj α * α)) (cont _ g2 (conj α * β))]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [int_sn1_dsn1 ha, int_sn1_dsn2 ha, int_sn2_dsn1 ha, int_sn2_dsn2 ha]
  simp only [Complex.ofReal_zero, mul_zero, zero_add, add_zero]
  push_cast
  ring

/-- `e^{iθ} = cos θ + i sin θ` for real `θ`. -/
theorem exp_mul_I_real (θ : ℝ) :
    Complex.exp ((θ : ℂ) * I) = ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Complex conjugate of a phase: `conj(e^{iu}) = e^{−iu}` for real `u`. -/
theorem conj_exp_mul_I_real (u : ℝ) :
    conj (Complex.exp ((u : ℂ) * I)) = Complex.exp (((-u : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

end Griffiths.Ch2.Aux22

/-! ## Problem 2.5 -/

namespace Griffiths.Ch2.Problem2_5

open Griffiths.Ch2.Aux22

/-- Griffiths Problem 2.5: the frequency `ω ≡ π²ħ/(2ma²)`. -/
def omega (ħ m a : ℝ) : ℝ := π ^ 2 * ħ / (2 * m * a ^ 2)

/-- `E₁ = ħω` (Problem 2.5). -/
theorem energyLevel_one (ħ m a : ℝ) : energyLevel ħ m a 1 = ħ * omega ħ m a := by
  unfold energyLevel omega
  push_cast
  ring

/-- `E₂ = 4ħω` (Problem 2.5). -/
theorem energyLevel_two (ħ m a : ℝ) : energyLevel ħ m a 2 = 4 * (ħ * omega ħ m a) := by
  unfold energyLevel omega
  push_cast
  ring

/-- Griffiths Problem 2.5(a): the initial wave function `Ψ(x,0) = A[ψ₁(x) + ψ₂(x)]`. -/
def psi0 (A : ℂ) (a x : ℝ) : ℂ := A * (wellState a 1 x + wellState a 2 x)

/-- Problem 2.5(a): `∫₀ᵃ |Ψ(x,0)|² dx = 2|A|²`. -/
theorem integral_normSq_psi0 {a : ℝ} (ha : 0 < a) (A : ℂ) :
    ∫ x in (0 : ℝ)..a, Complex.normSq (psi0 A a x) = 2 * Complex.normSq A := by
  have hf : ∀ x : ℝ, Complex.normSq (psi0 A a x)
      = Complex.normSq A * (sn a 1 x * sn a 1 x + sn a 2 x * sn a 2 x
          + 2 * (sn a 1 x * sn a 2 x)) := by
    intro x
    unfold psi0 wellState
    rw [Complex.normSq_mul, ← Complex.ofReal_add, Complex.normSq_ofReal]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hf x), intervalIntegral.integral_const_mul]
  have c11 : Continuous fun x => sn a 1 x * sn a 1 x := by unfold sn; fun_prop
  have c22 : Continuous fun x => sn a 2 x * sn a 2 x := by unfold sn; fun_prop
  have c12 : Continuous fun x => sn a 1 x * sn a 2 x := by unfold sn; fun_prop
  have i11 := c11.intervalIntegrable (μ := volume) 0 a
  have i22 := c22.intervalIntegrable (μ := volume) 0 a
  have i12 := c12.intervalIntegrable (μ := volume) 0 a
  rw [intervalIntegral.integral_add (i11.add i22) (i12.const_mul 2),
    intervalIntegral.integral_add i11 i22, intervalIntegral.integral_const_mul,
    integral_sn_mul_sn ha one_pos one_pos, integral_sn_mul_sn ha two_pos two_pos,
    integral_sn_mul_sn ha one_pos two_pos]
  norm_num
  ring

/-- Problem 2.5(a): the state is normalized iff `|A|² = 1/2`. -/
theorem normalized_iff {a : ℝ} (ha : 0 < a) (A : ℂ) :
    (∫ x in (0 : ℝ)..a, Complex.normSq (psi0 A a x) = 1) ↔ Complex.normSq A = 1 / 2 := by
  rw [integral_normSq_psi0 ha]
  constructor <;> intro h <;> linarith

/-- The positive real root `A = 1/√2` of Problem 2.5(a), as a complex number. -/
theorem normSq_sqrt_two_inv : Complex.normSq (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Griffiths Problem 2.5(b): the time-dependent state `Ψ(x,t) = (1/√2)[ψ₁ e^{−iE₁t/ħ} + ψ₂ e^{−iE₂t/ħ}]`
(Eq. 2.7 applied to each stationary state). -/
def psi25 (ħ m a : ℝ) (x t : ℝ) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Quantum.stationaryState ħ (energyLevel ħ m a 1) (wellState a 1) x t
    + Quantum.stationaryState ħ (energyLevel ħ m a 2) (wellState a 2) x t)

/-- The coefficient of `ψ₁` in `Ψ(x,t)`. -/
def alphaCoef (ħ m a t : ℝ) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (((-(energyLevel ħ m a 1 * t / ħ)) : ℝ) * I)

/-- The coefficient of `ψ₂` in `Ψ(x,t)`. -/
def betaCoef (ħ m a t : ℝ) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (((-(energyLevel ħ m a 2 * t / ħ)) : ℝ) * I)

theorem psi25_eq_coef (ħ m a x t : ℝ) :
    psi25 ħ m a x t = alphaCoef ħ m a t * wellState a 1 x + betaCoef ħ m a t * wellState a 2 x := by
  unfold psi25 alphaCoef betaCoef
  rw [stationaryState_eq_exp, stationaryState_eq_exp]
  ring

/-- The phase difference `v − u` for `Ψ(x,t)`: `−(E₂ − E₁)t/ħ = −3ωt`. -/
theorem phase_diff {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : 0 < a) (t : ℝ) :
    -(energyLevel ħ m a 2 * t / ħ) - -(energyLevel ħ m a 1 * t / ħ)
      = -(3 * omega ħ m a * t) := by
  have ha' : a ≠ 0 := ha.ne'
  unfold energyLevel omega
  field_simp
  ring

/-- `|Ψ(x,t)|²` as a sum over the two stationary states (Problem 2.5(b)). -/
theorem normSq_psi25_sn {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : 0 < a) (x t : ℝ) :
    Complex.normSq (psi25 ħ m a x t)
      = (1 / 2) * (sn a 1 x * sn a 1 x + sn a 2 x * sn a 2 x
          + 2 * (sn a 1 x * sn a 2 x) * Real.cos (3 * omega ħ m a * t)) := by
  unfold psi25
  rw [stationaryState_eq_exp, stationaryState_eq_exp]
  simp only [wellState]
  have hc : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hcos : Real.cos (-(energyLevel ħ m a 2 * t / ħ) - -(energyLevel ħ m a 1 * t / ħ))
      = Real.cos (3 * omega ħ m a * t) := by
    rw [phase_diff hħ hm ha t, Real.cos_neg]
  rw [normSq_mul_two_phase, hcos, hc]
  ring

/-- Problem 2.5(b): `|Ψ(x,t)|² = (1/a)[sin²(πx/a) + sin²(2πx/a)] + (2/a) sin(πx/a) sin(2πx/a) cos(3ωt)`. -/
theorem normSq_psi25 {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : 0 < a) (x t : ℝ) :
    Complex.normSq (psi25 ħ m a x t)
      = (1 / a) * (Real.sin (π * x / a) ^ 2 + Real.sin (2 * (π * x / a)) ^ 2)
        + (2 / a) * Real.sin (π * x / a) * Real.sin (2 * (π * x / a))
          * Real.cos (3 * omega ħ m a * t) := by
  rw [normSq_psi25_sn hħ hm ha, sn_one, sn_two]
  have hs : Real.sqrt (2 / a) ^ 2 = 2 / a := Real.sq_sqrt (by positivity)
  linear_combination (1 / 2 : ℝ) * (Real.sin (π * x / a) ^ 2 + Real.sin (2 * (π * x / a)) ^ 2
    + 2 * Real.sin (π * x / a) * Real.sin (2 * (π * x / a)) * Real.cos (3 * omega ħ m a * t)) * hs

/-- Problem 2.5(b), normalization check: `∫₀ᵃ |Ψ(x,t)|² dx = 1` for every `t`. -/
theorem integral_normSq_psi25 {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : 0 < a) (t : ℝ) :
    ∫ x in (0 : ℝ)..a, Complex.normSq (psi25 ħ m a x t) = 1 := by
  rw [intervalIntegral.integral_congr (fun x _ => normSq_psi25_sn hħ hm ha x t)]
  have c11 : Continuous fun x => sn a 1 x * sn a 1 x := by unfold sn; fun_prop
  have c22 : Continuous fun x => sn a 2 x * sn a 2 x := by unfold sn; fun_prop
  have c12 : Continuous fun x => sn a 1 x * sn a 2 x := by unfold sn; fun_prop
  have i11 := c11.intervalIntegrable (μ := volume) 0 a
  have i22 := c22.intervalIntegrable (μ := volume) 0 a
  have i12 := c12.intervalIntegrable (μ := volume) 0 a
  rw [intervalIntegral.integral_congr (g := fun x => (1 / 2) * (sn a 1 x * sn a 1 x)
      + (1 / 2) * (sn a 2 x * sn a 2 x) + Real.cos (3 * omega ħ m a * t) * (sn a 1 x * sn a 2 x))
    (fun x _ => by ring)]
  rw [intervalIntegral.integral_add (((i11.const_mul _)).add (i22.const_mul _))
      ((i12.const_mul _)),
    intervalIntegral.integral_add (i11.const_mul _) (i22.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_sn_mul_sn ha one_pos one_pos, integral_sn_mul_sn ha two_pos two_pos,
    integral_sn_mul_sn ha one_pos two_pos]
  norm_num

/-- Problem 2.5(c): `⟨x⟩ = a/2 − (16a/(9π²)) cos(3ωt)`. -/
theorem mean_x {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : 0 < a) (t : ℝ) :
    ∫ x in (0 : ℝ)..a, x * Complex.normSq (psi25 ħ m a x t)
      = a / 2 - (16 * a / (9 * π ^ 2)) * Real.cos (3 * omega ħ m a * t) := by
  have hf : ∀ x : ℝ, x * Complex.normSq (psi25 ħ m a x t)
      = (1 / a) * (x * Real.sin (π * x / a) ^ 2) + (1 / a) * (x * Real.sin (2 * (π * x / a)) ^ 2)
        + ((2 / a) * Real.cos (3 * omega ħ m a * t))
          * (x * (Real.sin (π * x / a) * Real.sin (2 * (π * x / a)))) := by
    intro x
    rw [normSq_psi25 hħ hm ha]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hf x)]
  have k1 : Continuous fun x : ℝ => (1 / a) * (x * Real.sin (π * x / a) ^ 2) := by fun_prop
  have k2 : Continuous fun x : ℝ => (1 / a) * (x * Real.sin (2 * (π * x / a)) ^ 2) := by fun_prop
  have k3 : Continuous fun x : ℝ => ((2 / a) * Real.cos (3 * omega ħ m a * t))
      * (x * (Real.sin (π * x / a) * Real.sin (2 * (π * x / a)))) := by fun_prop
  rw [intervalIntegral.integral_add ((k1.intervalIntegrable 0 a).add (k2.intervalIntegrable 0 a))
      (k3.intervalIntegrable 0 a),
    intervalIntegral.integral_add (k1.intervalIntegrable 0 a) (k2.intervalIntegrable 0 a)]
  simp only [intervalIntegral.integral_const_mul]
  rw [int_x_sin_sq_one ha, int_x_sin_sq_two ha, int_x_sin_sin ha]
  field_simp
  ring

/-- Problem 2.5(c): the amplitude `16a/(9π²)` of the oscillation is less than `a/2`. -/
theorem amplitude_lt_half {a : ℝ} (ha : 0 < a) : 16 * a / (9 * π ^ 2) < a / 2 := by
  have hπ2 : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos ha (sub_pos.mpr hπ2)]

/-- The phase factor `c = (√2)⁻¹`: `c·c = 1/2` as complex numbers. -/
theorem sqrt_two_inv_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [← Complex.ofReal_mul, h2]
  push_cast
  ring

/-- `conj(α) β = (1/2) e^{−3iωt}` for the coefficients of `Ψ(x,t)` (Problem 2.5(d) input). -/
theorem conj_alpha_mul_beta {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : 0 < a) (t : ℝ) :
    conj (alphaCoef ħ m a t) * betaCoef ħ m a t
      = (1 / 2 : ℂ) * Complex.exp (((-(3 * omega ħ m a * t)) : ℝ) * I) := by
  have harg : ((-(-(energyLevel ħ m a 1 * t / ħ)) : ℝ) : ℂ) * I
      + ((-(energyLevel ħ m a 2 * t / ħ) : ℝ) : ℂ) * I
      = ((-(3 * omega ħ m a * t) : ℝ) : ℂ) * I := by
    rw [← add_mul, ← Complex.ofReal_add]
    congr 2
    have := phase_diff hħ hm ha t
    linarith
  unfold alphaCoef betaCoef
  rw [map_mul, Complex.conj_ofReal, conj_exp_mul_I_real]
  calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (((-(-(energyLevel ħ m a 1 * t / ħ))) : ℝ) * I)
        * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (((-(energyLevel ħ m a 2 * t / ħ)) : ℝ) * I))
      = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          * Complex.exp (((-(-(energyLevel ħ m a 1 * t / ħ)) : ℝ) : ℂ) * I
            + ((-(energyLevel ħ m a 2 * t / ħ) : ℝ) : ℂ) * I) := by
        rw [Complex.exp_add]
        ring
    _ = (1 / 2 : ℂ) * Complex.exp (((-(3 * omega ħ m a * t)) : ℝ) * I) := by
        rw [sqrt_two_inv_mul_self, harg]

/-- Problem 2.5(d): `⟨p⟩ = (8ħ/(3a)) sin(3ωt)`. -/
theorem mean_p {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : 0 < a) (t : ℝ) :
    ∫ x in (0 : ℝ)..a, conj (psi25 ħ m a x t)
        * Quantum.pOp ħ (fun y => psi25 ħ m a y t) x
      = ((8 * ħ / (3 * a) * Real.sin (3 * omega ħ m a * t) : ℝ) : ℂ) := by
  simp only [psi25_eq_coef]
  rw [integral_conj_pOp_twoState ha]
  have key1 : conj (betaCoef ħ m a t) * alphaCoef ħ m a t
      = (1 / 2 : ℂ) * Complex.exp (((3 * omega ħ m a * t) : ℝ) * I) := by
    have harg : ((-(-(energyLevel ħ m a 2 * t / ħ)) : ℝ) : ℂ) * I
        + ((-(energyLevel ħ m a 1 * t / ħ) : ℝ) : ℂ) * I
        = ((3 * omega ħ m a * t : ℝ) : ℂ) * I := by
      rw [← add_mul, ← Complex.ofReal_add]
      congr 2
      have := phase_diff hħ hm ha t
      linarith
    unfold alphaCoef betaCoef
    rw [map_mul, Complex.conj_ofReal, conj_exp_mul_I_real]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (((-(-(energyLevel ħ m a 2 * t / ħ))) : ℝ) * I)
          * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (((-(energyLevel ħ m a 1 * t / ħ)) : ℝ) * I))
        = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
            * Complex.exp (((-(-(energyLevel ħ m a 2 * t / ħ))) : ℝ) * I
              + ((-(energyLevel ħ m a 1 * t / ħ) : ℝ) : ℂ) * I) := by
          rw [Complex.exp_add]
          ring
      _ = (1 / 2 : ℂ) * Complex.exp (((3 * omega ħ m a * t) : ℝ) * I) := by
          rw [sqrt_two_inv_mul_self, harg]
  rw [key1, conj_alpha_mul_beta hħ hm ha t, exp_mul_I_real, exp_mul_I_real,
    Real.cos_neg, Real.sin_neg]
  simp only [Complex.ofReal_neg]
  rw [show ((8 * ħ / (3 * a) * Real.sin (3 * omega ħ m a * t) : ℝ) : ℂ)
      = (ħ : ℂ) * ((8 / (3 * a) : ℝ) : ℂ) * ((Real.sin (3 * omega ħ m a * t) : ℝ) : ℂ) by
        push_cast
        ring]
  rw [show ((-8 / (3 * a) : ℝ) : ℂ) = -((8 / (3 * a) : ℝ) : ℂ) by push_cast; ring]
  linear_combination (-(ħ : ℂ) * ((8 / (3 * a) : ℝ) : ℂ)
    * ((Real.sin (3 * omega ħ m a * t) : ℝ) : ℂ)) * Complex.I_mul_I

/-- The expansion coefficients of `Ψ(x,0) = A[ψ₁ + ψ₂]`: `cₙ = ∫ ψₙ* Ψ(x,0) dx` (Eq. 2.40). -/
theorem coeff_psi0 {a : ℝ} (ha : 0 < a) (A : ℂ) {n : ℕ} (hn : 0 < n) :
    ∫ x in (0 : ℝ)..a, conj (wellState a n x) * psi0 A a x
      = (if n = 1 then A else 0) + (if n = 2 then A else 0) := by
  have hf : ∀ x : ℝ, conj (wellState a n x) * psi0 A a x
      = A * ((sn a n x * sn a 1 x : ℝ) : ℂ) + A * ((sn a n x * sn a 2 x : ℝ) : ℂ) := by
    intro x
    unfold psi0 wellState
    simp only [Complex.conj_ofReal]
    push_cast
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hf x)]
  have k1 : Continuous fun x => sn a n x * sn a 1 x := by unfold sn; fun_prop
  have k2 : Continuous fun x => sn a n x * sn a 2 x := by unfold sn; fun_prop
  have i1 : IntervalIntegrable (fun x => A * ((sn a n x * sn a 1 x : ℝ) : ℂ)) volume 0 a :=
    (continuous_const.mul (Complex.continuous_ofReal.comp k1)).intervalIntegrable 0 a
  have i2 : IntervalIntegrable (fun x => A * ((sn a n x * sn a 2 x : ℝ) : ℂ)) volume 0 a :=
    (continuous_const.mul (Complex.continuous_ofReal.comp k2)).intervalIntegrable 0 a
  rw [intervalIntegral.integral_add i1 i2]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [integral_sn_mul_sn ha hn one_pos, integral_sn_mul_sn ha hn two_pos]
  split_ifs <;> simp

/-- The coefficient `cₙ` of Problem 2.5(e) as a function of `n`. -/
def coeffPsi0 (a : ℝ) (A : ℂ) (n : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..a, conj (wellState a n x) * psi0 A a x

/-- Problem 2.5(e): `⟨H⟩ = Σₙ |cₙ|² Eₙ = |A|²(E₁ + E₂)` (Eq. 2.21, with `cₙ = 0` for `n ≠ 1, 2`). -/
theorem energy_expectation {ħ m a : ℝ} (ha : 0 < a) (A : ℂ) :
    ∑' n : ℕ, Complex.normSq (coeffPsi0 a A n) * energyLevel ħ m a n
      = Complex.normSq A * (energyLevel ħ m a 1 + energyLevel ħ m a 2) := by
  have hzero : ∀ n ∉ ({1, 2} : Finset ℕ),
      Complex.normSq (coeffPsi0 a A n) * energyLevel ħ m a n = 0 := by
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      simp [energyLevel]
    · have h1 : n ≠ 1 := fun h => hn (by simp [h])
      have h2 : n ≠ 2 := fun h => hn (by simp [h])
      unfold coeffPsi0
      rw [coeff_psi0 ha A (Nat.pos_of_ne_zero h0), if_neg h1, if_neg h2]
      simp
  rw [tsum_eq_sum hzero, Finset.sum_pair (by norm_num)]
  have c1 : coeffPsi0 a A 1 = A := by
    unfold coeffPsi0
    rw [coeff_psi0 ha A one_pos]
    simp
  have c2 : coeffPsi0 a A 2 = A := by
    unfold coeffPsi0
    rw [coeff_psi0 ha A two_pos]
    simp
  rw [c1, c2]
  ring

/-- Problem 2.5(e), numerical content: with `A = 1/√2`, the probabilities of `E₁` and `E₂` are
both `1/2`, and `⟨H⟩ = 5π²ħ²/(4ma²)` lies strictly between `E₁` and `E₂`. -/
theorem problem2_5e {ħ m a : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (ha : 0 < a) :
    (∑' n : ℕ, Complex.normSq (coeffPsi0 a (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) n) * energyLevel ħ m a n
        = 5 * π ^ 2 * ħ ^ 2 / (4 * m * a ^ 2))
      ∧ energyLevel ħ m a 1 < 5 * π ^ 2 * ħ ^ 2 / (4 * m * a ^ 2)
      ∧ 5 * π ^ 2 * ħ ^ 2 / (4 * m * a ^ 2) < energyLevel ħ m a 2 := by
  have hP : 0 < π ^ 2 * ħ ^ 2 / (2 * m * a ^ 2) := by positivity
  have hE1 : energyLevel ħ m a 1 = π ^ 2 * ħ ^ 2 / (2 * m * a ^ 2) := by
    unfold energyLevel; push_cast; ring
  have hE2 : energyLevel ħ m a 2 = 4 * (π ^ 2 * ħ ^ 2 / (2 * m * a ^ 2)) := by
    unfold energyLevel; push_cast; ring
  have havg : 5 * π ^ 2 * ħ ^ 2 / (4 * m * a ^ 2)
      = 5 / 2 * (π ^ 2 * ħ ^ 2 / (2 * m * a ^ 2)) := by
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [energy_expectation ha, normSq_sqrt_two_inv, hE1, hE2, havg]
    ring
  · rw [hE1, havg]
    linarith
  · rw [hE2, havg]
    linarith

end Griffiths.Ch2.Problem2_5

/-! ## Problem 2.6 -/

namespace Griffiths.Ch2.Problem2_6

open Griffiths.Ch2.Aux22
open Griffiths.Ch2.Problem2_5 (omega phase_diff)

/-- Griffiths Problem 2.6: `Ψ(x,t) = (1/√2)[ψ₁ e^{−iE₁t/ħ} + e^{iφ} ψ₂ e^{−iE₂t/ħ}]`
(Eq. 2.7 applied to each stationary state, with relative phase `φ`). -/
def psi26 (ħ m a φ : ℝ) (x t : ℝ) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Quantum.stationaryState ħ (energyLevel ħ m a 1) (wellState a 1) x t
    + Complex.exp ((φ : ℂ) * I) * Quantum.stationaryState ħ (energyLevel ħ m a 2) (wellState a 2) x t)

/-- Problem 2.6, explicit form: `Ψ(x,t) = (1/√2)[ψ₁ e^{i(−E₁t/ħ)} + ψ₂ e^{i(φ − E₂t/ħ)}]`. -/
theorem psi26_eq (ħ m a φ x t : ℝ) :
    psi26 ħ m a φ x t
      = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (wellState a 1 x * Complex.exp (((-(energyLevel ħ m a 1 * t / ħ)) : ℝ) * I)
        + wellState a 2 x * Complex.exp ((((φ + -(energyLevel ħ m a 2 * t / ħ)) : ℝ) : ℂ) * I)) := by
  unfold psi26
  rw [stationaryState_eq_exp, stationaryState_eq_exp,
    show (((φ + -(energyLevel ħ m a 2 * t / ħ)) : ℝ) : ℂ) * I
      = (φ : ℂ) * I + (((-(energyLevel ħ m a 2 * t / ħ)) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_add]
  ring

/-- `|Ψ(x,t)|²` as a sum over the two stationary states, with relative phase `φ`. -/
theorem normSq_psi26_sn {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : 0 < a) (φ x t : ℝ) :
    Complex.normSq (psi26 ħ m a φ x t)
      = (1 / 2) * (sn a 1 x * sn a 1 x + sn a 2 x * sn a 2 x
          + 2 * (sn a 1 x * sn a 2 x) * Real.cos (3 * omega ħ m a * t - φ)) := by
  rw [psi26_eq]
  simp only [wellState]
  have hc : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hcos : Real.cos ((φ + -(energyLevel ħ m a 2 * t / ħ)) - -(energyLevel ħ m a 1 * t / ħ))
      = Real.cos (3 * omega ħ m a * t - φ) := by
    rw [show (φ + -(energyLevel ħ m a 2 * t / ħ)) - -(energyLevel ħ m a 1 * t / ħ)
        = -(3 * omega ħ m a * t - φ) by linarith [phase_diff hħ hm ha t], Real.cos_neg]
  rw [normSq_mul_two_phase, hcos, hc]
  ring

/-- Problem 2.6: `|Ψ(x,t)|² = (1/a)[sin²(πx/a) + sin²(2πx/a)] + (2/a) sin(πx/a) sin(2πx/a) cos(3ωt − φ)`. -/
theorem normSq_psi26 {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : 0 < a) (φ x t : ℝ) :
    Complex.normSq (psi26 ħ m a φ x t)
      = (1 / a) * (Real.sin (π * x / a) ^ 2 + Real.sin (2 * (π * x / a)) ^ 2)
        + (2 / a) * Real.sin (π * x / a) * Real.sin (2 * (π * x / a))
          * Real.cos (3 * omega ħ m a * t - φ) := by
  rw [normSq_psi26_sn hħ hm ha, sn_one, sn_two]
  have hs : Real.sqrt (2 / a) ^ 2 = 2 / a := Real.sq_sqrt (by positivity)
  linear_combination (1 / 2 : ℝ) * (Real.sin (π * x / a) ^ 2 + Real.sin (2 * (π * x / a)) ^ 2
    + 2 * Real.sin (π * x / a) * Real.sin (2 * (π * x / a)) * Real.cos (3 * omega ħ m a * t - φ)) * hs

/-- Problem 2.6: the normalization `∫₀ᵃ |Ψ|² dx = 1` holds for every `φ` and `t`. -/
theorem integral_normSq_psi26 {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : 0 < a) (φ t : ℝ) :
    ∫ x in (0 : ℝ)..a, Complex.normSq (psi26 ħ m a φ x t) = 1 := by
  rw [intervalIntegral.integral_congr (fun x _ => normSq_psi26_sn hħ hm ha φ x t)]
  have c11 : Continuous fun x => sn a 1 x * sn a 1 x := by unfold sn; fun_prop
  have c22 : Continuous fun x => sn a 2 x * sn a 2 x := by unfold sn; fun_prop
  have c12 : Continuous fun x => sn a 1 x * sn a 2 x := by unfold sn; fun_prop
  have i11 := c11.intervalIntegrable (μ := volume) 0 a
  have i22 := c22.intervalIntegrable (μ := volume) 0 a
  have i12 := c12.intervalIntegrable (μ := volume) 0 a
  rw [intervalIntegral.integral_congr (g := fun x => (1 / 2) * (sn a 1 x * sn a 1 x)
      + (1 / 2) * (sn a 2 x * sn a 2 x)
      + Real.cos (3 * omega ħ m a * t - φ) * (sn a 1 x * sn a 2 x))
    (fun x _ => by ring)]
  rw [intervalIntegral.integral_add (((i11.const_mul _)).add (i22.const_mul _))
      ((i12.const_mul _)),
    intervalIntegral.integral_add (i11.const_mul _) (i22.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_sn_mul_sn ha one_pos one_pos, integral_sn_mul_sn ha two_pos two_pos,
    integral_sn_mul_sn ha one_pos two_pos]
  norm_num

/-- Problem 2.6: `⟨x⟩ = a/2 − (16a/(9π²)) cos(3ωt − φ)` for the phase-shifted state. -/
theorem mean_x {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : 0 < a) (φ t : ℝ) :
    ∫ x in (0 : ℝ)..a, x * Complex.normSq (psi26 ħ m a φ x t)
      = a / 2 - (16 * a / (9 * π ^ 2)) * Real.cos (3 * omega ħ m a * t - φ) := by
  have hf : ∀ x : ℝ, x * Complex.normSq (psi26 ħ m a φ x t)
      = (1 / a) * (x * Real.sin (π * x / a) ^ 2) + (1 / a) * (x * Real.sin (2 * (π * x / a)) ^ 2)
        + ((2 / a) * Real.cos (3 * omega ħ m a * t - φ))
          * (x * (Real.sin (π * x / a) * Real.sin (2 * (π * x / a)))) := by
    intro x
    rw [normSq_psi26 hħ hm ha]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hf x)]
  have k1 : Continuous fun x : ℝ => (1 / a) * (x * Real.sin (π * x / a) ^ 2) := by fun_prop
  have k2 : Continuous fun x : ℝ => (1 / a) * (x * Real.sin (2 * (π * x / a)) ^ 2) := by fun_prop
  have k3 : Continuous fun x : ℝ => ((2 / a) * Real.cos (3 * omega ħ m a * t - φ))
      * (x * (Real.sin (π * x / a) * Real.sin (2 * (π * x / a)))) := by fun_prop
  rw [intervalIntegral.integral_add ((k1.intervalIntegrable 0 a).add (k2.intervalIntegrable 0 a))
      (k3.intervalIntegrable 0 a),
    intervalIntegral.integral_add (k1.intervalIntegrable 0 a) (k2.intervalIntegrable 0 a)]
  simp only [intervalIntegral.integral_const_mul]
  rw [int_x_sin_sq_one ha, int_x_sin_sq_two ha, int_x_sin_sin ha]
  field_simp
  ring

/-- Problem 2.6, `φ = 0`: the result of Problem 2.5(c) is recovered. -/
theorem mean_x_phase_zero {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : 0 < a) (t : ℝ) :
    ∫ x in (0 : ℝ)..a, x * Complex.normSq (psi26 ħ m a 0 x t)
      = a / 2 - (16 * a / (9 * π ^ 2)) * Real.cos (3 * omega ħ m a * t) := by
  rw [mean_x hħ hm ha 0 t, sub_zero]

/-- Problem 2.6, `φ = π/2`: `⟨x⟩ = a/2 − (16a/(9π²)) sin(3ωt)`. -/
theorem mean_x_phase_half_pi {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : 0 < a) (t : ℝ) :
    ∫ x in (0 : ℝ)..a, x * Complex.normSq (psi26 ħ m a (π / 2) x t)
      = a / 2 - (16 * a / (9 * π ^ 2)) * Real.sin (3 * omega ħ m a * t) := by
  rw [mean_x hħ hm ha (π / 2) t, Real.cos_sub_pi_div_two]

/-- Problem 2.6, `φ = π`: `⟨x⟩ = a/2 + (16a/(9π²)) cos(3ωt)`. -/
theorem mean_x_phase_pi {ħ m a : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : 0 < a) (t : ℝ) :
    ∫ x in (0 : ℝ)..a, x * Complex.normSq (psi26 ħ m a π x t)
      = a / 2 + (16 * a / (9 * π ^ 2)) * Real.cos (3 * omega ħ m a * t) := by
  rw [mean_x hħ hm ha π t, Real.cos_sub_pi]
  ring

end Griffiths.Ch2.Problem2_6


/-! ## Problem 2.7 -/

namespace Griffiths.Ch2.Problem2_7

open Griffiths.Ch2.Aux22
open Griffiths.Ch2.Problem2_5 (omega)

/-- The triangular initial profile of Problem 2.7: `tri a x = x` for `x ≤ a/2`, `a − x` otherwise. -/
def tri (a x : ℝ) : ℝ := if x ≤ a / 2 then x else a - x

/-- Griffiths Problem 2.7: the initial wave function `Ψ(x,0) = A·tri(x)` with `A = √(12/a³)`
(the normalization found in Problem 2.7(a)). -/
def psi27_0 (a x : ℝ) : ℂ := ((Real.sqrt (12 / a ^ 3) : ℝ) : ℂ) * ((tri a x : ℝ) : ℂ)

/-- The triangular profile is `min x (a − x)`, hence continuous. -/
theorem tri_eq_min (a : ℝ) : tri a = fun x => min x (a - x) := by
  funext x
  unfold tri
  split_ifs with h
  · exact (min_eq_left (by linarith)).symm
  · exact (min_eq_right (by linarith)).symm

theorem continuous_tri (a : ℝ) : Continuous (tri a) := by
  rw [tri_eq_min a]
  fun_prop

theorem tri_left {a x : ℝ} (hx : x ≤ a / 2) : tri a x = x := by
  unfold tri
  exact if_pos hx

theorem tri_right {a x : ℝ} (hx : a / 2 ≤ x) : tri a x = a - x := by
  unfold tri
  split_ifs with h
  · have : x = a / 2 := le_antisymm h hx
    linarith
  · rfl

/-- `∫₀ᵃ tri(x)² dx = a³/12` (used for the normalization in Problem 2.7(a)). -/
theorem integral_tri_sq {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, tri a x ^ 2 = a ^ 3 / 12 := by
  have ct : Continuous fun x => tri a x ^ 2 := (continuous_tri a).pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a / 2)
    (ct.intervalIntegrable _ _) (ct.intervalIntegrable _ _)]
  have h1 : ∫ x in (0 : ℝ)..a / 2, tri a x ^ 2 = ∫ x in (0 : ℝ)..a / 2, x ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    show tri a x ^ 2 = x ^ 2
    rw [tri_left hx.2]
  have h2 : ∫ x in a / 2..a, tri a x ^ 2 = ∫ x in a / 2..a, (a - x) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    show tri a x ^ 2 = (a - x) ^ 2
    rw [tri_right hx.1]
  have h3 : ∫ x in a / 2..a, (a - x) ^ 2 = ∫ x in (0 : ℝ)..a / 2, x ^ 2 := by
    have h := intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ 2) a
      (a := a / 2) (b := a)
    rw [show a - a = 0 by ring, show a - a / 2 = a / 2 by ring] at h
    exact h
  rw [h1, h2, h3, integral_pow]
  ring

/-- Griffiths Problem 2.7(a): the normalization `∫₀ᵃ |Ψ(x,0)|² dx = 1` for `A = √(12/a³)`. -/
theorem problem2_7a {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, Complex.normSq (psi27_0 a x) = 1 := by
  have hf : ∀ x : ℝ, Complex.normSq (psi27_0 a x) = (12 / a ^ 3) * tri a x ^ 2 := by
    intro x
    unfold psi27_0
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by positivity)]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hf x), intervalIntegral.integral_const_mul,
    integral_tri_sq ha]
  field_simp

/-- `√(12/a³) √(2/a) = 2√6/a²`. -/
theorem sqrt_prod {a : ℝ} (ha : 0 < a) :
    Real.sqrt (12 / a ^ 3) * Real.sqrt (2 / a) = 2 * Real.sqrt 6 / a ^ 2 := by
  rw [← Real.sqrt_mul (by positivity)]
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [show 12 / a ^ 3 * (2 / a) = (2 * Real.sqrt 6 / a ^ 2) ^ 2 by
    rw [div_pow, mul_pow, h6]
    field_simp
    ring]
  exact Real.sqrt_sq (by positivity)

/-- `∫₀ᵃ tri(x) g(x) dx` split at the midpoint, for the sine integrals. -/
theorem integral_tri_mul_sin {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    ∫ x in (0 : ℝ)..a, tri a x * Real.sin (n * π * x / a)
      = 2 * a ^ 2 * Real.sin (n * π / 2) / (n ^ 2 * π ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set k : ℝ := (n : ℝ) * π / a with hkdef
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero hn0 Real.pi_ne_zero) ha.ne'
  have hka : k * a = n * π := by rw [hkdef]; field_simp
  have hkh : k * (a / 2) = n * π / 2 := by
    rw [show k * (a / 2) = (k * a) / 2 by ring, hka]
  have hsin : ∀ x : ℝ, Real.sin (n * π * x / a) = Real.sin (k * x) := by
    intro x
    rw [hkdef]
    congr 1
    ring
  simp only [hsin]
  have hcont : Continuous fun x => Real.sin (k * x) := by fun_prop
  have ct : Continuous fun x => tri a x * Real.sin (k * x) := (continuous_tri a).mul hcont
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a / 2)
    (ct.intervalIntegrable _ _) (ct.intervalIntegrable _ _)]
  -- left half: tri = x
  have hL : ∫ x in (0 : ℝ)..a / 2, tri a x * Real.sin (k * x)
      = ∫ x in (0 : ℝ)..a / 2, x * Real.sin (k * x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    show tri a x * Real.sin (k * x) = x * Real.sin (k * x)
    rw [tri_left hx.2]
  -- right half: tri = a - x
  have hR : ∫ x in a / 2..a, tri a x * Real.sin (k * x)
      = ∫ x in a / 2..a, (a - x) * Real.sin (k * x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    show tri a x * Real.sin (k * x) = (a - x) * Real.sin (k * x)
    rw [tri_right hx.1]
  rw [hL, hR]
  -- antiderivative of x sin(kx)
  have hF : ∀ x ∈ uIcc (0 : ℝ) (a / 2),
      HasDerivAt (fun y : ℝ => Real.sin (k * y) / k ^ 2 - y * Real.cos (k * y) / k)
        (x * Real.sin (k * x)) x := by
    intro x _
    have hS : HasDerivAt (fun y : ℝ => Real.sin (k * y)) (Real.cos (k * x) * k) x :=
      (((hasDerivAt_id' x).const_mul k).sin).congr_deriv (by ring)
    have hC : HasDerivAt (fun y : ℝ => Real.cos (k * y)) (-Real.sin (k * x) * k) x :=
      (((hasDerivAt_id' x).const_mul k).cos).congr_deriv (by ring)
    have T := (hS.div_const (k ^ 2)).sub (((hasDerivAt_id' x).mul hC).div_const k)
    refine T.congr_deriv ?_
    field_simp
    ring
  have hFint : IntervalIntegrable (fun x : ℝ => x * Real.sin (k * x)) volume 0 (a / 2) :=
    ((continuous_id.mul hcont)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hFint]
  -- antiderivative of (a − x) sin(kx)
  have hG : ∀ x ∈ uIcc (a / 2) a,
      HasDerivAt (fun y : ℝ => -((a - y) * Real.cos (k * y)) / k - Real.sin (k * y) / k ^ 2)
        ((a - x) * Real.sin (k * x)) x := by
    intro x _
    have hS : HasDerivAt (fun y : ℝ => Real.sin (k * y)) (Real.cos (k * x) * k) x :=
      (((hasDerivAt_id' x).const_mul k).sin).congr_deriv (by ring)
    have hC : HasDerivAt (fun y : ℝ => Real.cos (k * y)) (-Real.sin (k * x) * k) x :=
      (((hasDerivAt_id' x).const_mul k).cos).congr_deriv (by ring)
    have hA : HasDerivAt (fun y : ℝ => a - y) (-1) x :=
      ((hasDerivAt_id' x).const_sub a).congr_deriv (by ring)
    have T := (((hA.mul hC).neg).div_const k).sub (hS.div_const (k ^ 2))
    refine T.congr_deriv ?_
    field_simp
    ring
  have hGint : IntervalIntegrable (fun x : ℝ => (a - x) * Real.sin (k * x)) volume (a / 2) a :=
    (((continuous_const.sub continuous_id)).mul hcont).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hGint]
  have hsa : Real.sin (k * a) = 0 := by
    rw [hka, Real.sin_nat_mul_pi]
  have hsh : Real.sin (k * (a / 2)) = Real.sin (n * π / 2) := by rw [hkh]
  simp only [mul_zero, zero_mul, Real.sin_zero, zero_div, sub_zero, zero_sub, sub_self,
    Real.cos_zero, mul_one, Real.cos_zero, hsa, hsh]
  have hk2 : k ^ 2 = (n : ℝ) ^ 2 * π ^ 2 / a ^ 2 := by rw [hkdef]; field_simp
  rw [hk2]
  field_simp
  ring

/-- The expansion coefficient `cₙ = ∫ ψₙ* Ψ(x,0) dx` of the triangular state (Eq. 2.40). -/
def coeff27 (a : ℝ) (n : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..a, conj (wellState a n x) * psi27_0 a x

/-- Griffiths Problem 2.7(b): `cₙ = 4√6 sin(nπ/2)/(n²π²)`; in particular `cₙ = 0` for even `n`. -/
theorem coeff27_eq {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    coeff27 a n = ((4 * Real.sqrt 6 * Real.sin (n * π / 2) / (n ^ 2 * π ^ 2) : ℝ) : ℂ) := by
  have hf : ∀ x : ℝ, conj (wellState a n x) * psi27_0 a x
      = ((Real.sqrt (12 / a ^ 3) * Real.sqrt (2 / a) : ℝ) : ℂ)
        * ((tri a x * Real.sin (n * π * x / a) : ℝ) : ℂ) := by
    intro x
    unfold psi27_0 wellState sn
    simp only [Complex.conj_ofReal]
    push_cast
    ring
  unfold coeff27
  rw [intervalIntegral.integral_congr (fun x _ => hf x), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, integral_tri_mul_sin ha hn, sqrt_prod ha,
    ← Complex.ofReal_mul]
  congr 1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Griffiths Problem 2.7(c): `|c₁|² = 96/π⁴`. -/
theorem prob27c_normSq {a : ℝ} (ha : 0 < a) :
    Complex.normSq (coeff27 a 1) = 96 / π ^ 4 := by
  rw [coeff27_eq ha one_pos, Complex.normSq_ofReal]
  have e : Real.sin (((1 : ℕ) : ℝ) * π / 2) = 1 := by
    rw [Nat.cast_one, one_mul, Real.sin_pi_div_two]
  rw [e, show ∀ r : ℝ, r * r = r ^ 2 from fun r => (sq r).symm]
  rw [show (4 * Real.sqrt 6 * 1 / (((1 : ℕ) : ℝ) ^ 2 * π ^ 2)) = 4 * Real.sqrt 6 / π ^ 2 by
    rw [Nat.cast_one]; ring]
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- Problem 2.7(c), numerical content: `0.9855 < |c₁|² < 0.9856`. -/
theorem prob27c_bounds : (0.9855 : ℝ) < 96 / π ^ 4 ∧ 96 / π ^ 4 < 0.9856 := by
  have hlo : π ^ 4 < (3.1416 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by norm_num)
  have hhi : (3.141592 : ℝ) ^ 4 < π ^ 4 :=
    pow_lt_pow_left₀ Real.pi_gt_d6 (by norm_num) (by norm_num)
  have hpos : 0 < π ^ 4 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]
    norm_num at hlo
    linarith
  · rw [div_lt_iff₀ hpos]
    norm_num at hhi
    linarith

/-- `∑_{j≥0} 1/(2j+1)² = π²/8` (the odd-index zeta sum, from `ζ(2) = π²/6`). -/
theorem tsum_odd_inv_sq : ∑' j : ℕ, 1 / (((2 * j + 1 : ℕ)) : ℝ) ^ 2 = π ^ 2 / 8 := by
  set f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 2 with hfdef
  have hS : Summable f := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have he : ∀ j : ℕ, f (2 * j) = (1 / 4) * f j := by
    intro j
    simp only [hfdef]
    push_cast
    rw [mul_pow]
    ring
  have hE : Summable (fun k => f (2 * k)) := by
    simp_rw [he]
    exact hS.mul_left _
  have hO : Summable (fun k => f (2 * k + 1)) :=
    hS.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun a b h => by simp only at h; omega)
  have hsum := tsum_even_add_odd hE hO
  have hEsum : ∑' k, f (2 * k) = (1 / 4) * ∑' k, f k := by
    simp_rw [he]
    exact tsum_mul_left
  have hOdd : ∑' k, f (2 * k + 1) = ∑' j : ℕ, 1 / (((2 * j + 1 : ℕ)) : ℝ) ^ 2 := rfl
  have hzeta : ∑' n : ℕ, f n = π ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  rw [← hOdd]
  rw [hEsum, hzeta] at hsum
  linarith

/-- `∑ₙ sin²(nπ/2)/n² = π²/8`: only odd `n` contribute. -/
theorem sum_sin2_div_sq : ∑' n : ℕ, Real.sin (n * π / 2) ^ 2 / (n : ℝ) ^ 2 = π ^ 2 / 8 := by
  set f : ℕ → ℝ := fun n => Real.sin (n * π / 2) ^ 2 / (n : ℝ) ^ 2 with hfdef
  have hev : ∀ k : ℕ, f (2 * k) = 0 := by
    intro k
    simp only [hfdef]
    rw [show ((2 * k : ℕ) : ℝ) * π / 2 = (k : ℝ) * π by push_cast; ring, Real.sin_nat_mul_pi]
    simp
  have hodd : ∀ k : ℕ, f (2 * k + 1) = 1 / (((2 * k + 1 : ℕ)) : ℝ) ^ 2 := by
    intro k
    simp only [hfdef]
    have h1 : ((2 * k + 1 : ℕ) : ℝ) * π / 2 = (k : ℝ) * π + π / 2 := by push_cast; ring
    rw [h1, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    have h2 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h2, one_div]
  have hS : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hE : Summable (fun k => f (2 * k)) := by
    simp only [hev]
    exact summable_zero
  have hO : Summable (fun k => f (2 * k + 1)) := by
    simp only [hodd]
    exact hS.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun a b h => by simp only at h; omega)
  have hsplit := tsum_even_add_odd hE hO
  simp only [hev, tsum_zero, zero_add] at hsplit
  have hodd_sum : ∑' k, f (2 * k + 1) = π ^ 2 / 8 := by
    simp only [hodd]
    exact tsum_odd_inv_sq
  rw [hodd_sum] at hsplit
  exact hsplit.symm

/-- Griffiths Problem 2.7(d): `⟨H⟩ = Σₙ |cₙ|² Eₙ = 6ħ²/(ma²)` (Eq. 2.21). -/
theorem problem2_7d {ħ m a : ℝ} (ha : 0 < a) (hm : m ≠ 0) :
    ∑' n : ℕ, Complex.normSq (coeff27 a n) * energyLevel ħ m a n = 6 * ħ ^ 2 / (m * a ^ 2) := by
  have hterm : ∀ n : ℕ, Complex.normSq (coeff27 a n) * energyLevel ħ m a n
      = (48 * ħ ^ 2 / (π ^ 2 * m * a ^ 2)) * (Real.sin (n * π / 2) ^ 2 / (n : ℝ) ^ 2) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [energyLevel]
    · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      have hπ : π ≠ 0 := Real.pi_ne_zero
      rw [coeff27_eq ha hpos, Complex.normSq_ofReal]
      have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      unfold energyLevel
      field_simp
      rw [h6]
      ring
  rw [tsum_congr hterm, tsum_mul_left, sum_sin2_div_sq]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- `sin((2j+1)π/2) = (−1)ʲ` (the sine factor in Problem 2.7(b)). -/
theorem sin_odd_half_pi (j : ℕ) : Real.sin (((2 * j + 1 : ℕ) : ℝ) * π / 2) = (-1 : ℝ) ^ j := by
  have h : ((2 * j + 1 : ℕ) : ℝ) * π / 2 = (j : ℝ) * π + π / 2 := by
    push_cast
    ring
  rw [h, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

/-- Griffiths Problem 2.7(b): the coefficients of the triangular state for odd `n = 2j+1`,
`cₙ = 4√6 (−1)ʲ/(n²π²)`. -/
theorem coeff27_odd {a : ℝ} (ha : 0 < a) (j : ℕ) :
    coeff27 a (2 * j + 1) = ((4 * Real.sqrt 6 * (-1 : ℝ) ^ j
      / (((2 * j + 1 : ℕ) : ℝ) ^ 2 * π ^ 2) : ℝ) : ℂ) := by
  rw [coeff27_eq ha (by omega), sin_odd_half_pi]

/-- Griffiths Problem 2.7(b): the coefficients of the triangular state vanish for even `n`. -/
theorem coeff27_even {a : ℝ} (ha : 0 < a) (j : ℕ) : coeff27 a (2 * j) = 0 := by
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    simp [coeff27, wellState, sn]
  · rw [coeff27_eq ha (by omega)]
    have h : ((2 * j : ℕ) : ℝ) * π / 2 = (j : ℝ) * π := by
      push_cast
      ring
    rw [h, Real.sin_nat_mul_pi]
    simp

/-- Splitting a time-dependent series over `n` into odd terms (the even coefficients vanish). -/
theorem tsum_odd_reindex_aux {ħ m a : ℝ} (c : ℕ → ℂ) (hc : ∀ j : ℕ, c (2 * j) = 0) (x t : ℝ) :
    ∑' n : ℕ, Quantum.stationaryState ħ (energyLevel ħ m a n) (fun y => c n * wellState a n y) x t
      = ∑' j : ℕ, Quantum.stationaryState ħ (energyLevel ħ m a (2 * j + 1))
          (fun y => c (2 * j + 1) * wellState a (2 * j + 1) y) x t := by
  have hinj : Function.Injective (fun j : ℕ => 2 * j + 1) := by
    intro i j hij
    simp only at hij
    omega
  have hsupp : Function.support (fun n : ℕ => Quantum.stationaryState ħ (energyLevel ħ m a n)
      (fun y => c n * wellState a n y) x t) ⊆ Set.range (fun j : ℕ => 2 * j + 1) := by
    intro n hn
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp [Quantum.stationaryState, hc k] at hn
    · exact ⟨k, rfl⟩
  exact (Function.Injective.tsum_eq hinj hsupp).symm

/-- Griffiths Problem 2.7(b): the time-dependent wave function of the triangular state,
`Ψ(x,t) = ∑ₙ cₙ ψₙ(x) e^{−iEₙt/ħ}` with `cₙ = coeff27 a n` (Eq. 2.39). -/
def psi27_t (ħ m a : ℝ) (x t : ℝ) : ℂ :=
  ∑' n : ℕ, Quantum.stationaryState ħ (energyLevel ħ m a n)
    (fun y => coeff27 a n * wellState a n y) x t

/-- Griffiths Problem 2.7(b), explicit form (only odd `n` contribute):
`Ψ(x,t) = ∑ⱼ 4√6 (−1)ʲ/((2j+1)²π²) ψ_{2j+1}(x) e^{−iE_{2j+1}t/ħ}`. -/
def psi27_closed (ħ m a : ℝ) (x t : ℝ) : ℂ :=
  ∑' j : ℕ, Quantum.stationaryState ħ (energyLevel ħ m a (2 * j + 1))
    (fun y => ((4 * Real.sqrt 6 * (-1 : ℝ) ^ j / (((2 * j + 1 : ℕ) : ℝ) ^ 2 * π ^ 2) : ℝ) : ℂ)
      * wellState a (2 * j + 1) y) x t

/-- Griffiths Problem 2.7(b): the explicit odd-`n` form agrees with the expansion `∑ₙ cₙ ψₙ e^{…}`. -/
theorem psi27_eq_closed {ħ m a : ℝ} (ha : 0 < a) (x t : ℝ) :
    psi27_t ħ m a x t = psi27_closed ħ m a x t := by
  unfold psi27_t psi27_closed
  refine (tsum_odd_reindex_aux (ħ := ħ) (m := m) (a := a) (fun n => coeff27 a n)
    (fun j => coeff27_even ha j) x t).trans (tsum_congr fun j => ?_)
  simp only [Quantum.stationaryState, coeff27_odd ha j]

end Griffiths.Ch2.Problem2_7

