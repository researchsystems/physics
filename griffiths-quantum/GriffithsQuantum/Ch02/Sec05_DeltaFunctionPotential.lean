import Mathlib
import GriffithsQuantum.Core.Basic

/-!
# Griffiths §2.5 — The delta-function potential

Formalisation of Griffiths & Schroeter, *Introduction to Quantum Mechanics*
(3rd ed.), §2.5 (book pp. 61–70; PDF pp. 69–78), together with
Problems 2.22–2.28.

Summary of the section:

* §2.5.1 (bound and scattering states): the classification criteria
  (Eqs. 2.112–2.113) are interpretive; they are recorded in the coverage
  report, not as Lean declarations.
* §2.5.2 (delta-function well `V = −αδ(x)`, Eq. 2.117):
  * the Dirac delta is the Dirac measure, with sifting property (Eqs. 2.114–2.116),
    implemented as `deltaAt a`;
  * the Schrödinger equation (Eq. 2.118) is understood via its integrated form
    (Eqs. 2.126–2.128): `ψ` is continuous, `ψ'` jumps by `−(2mα/ħ²) ψ(0)`, and
    `−(ħ²/2m) ψ'' = E ψ` for `x ≠ 0` (`IsDeltaWellSolution`);
  * bound states (Eqs. 2.119–2.132): `κ = √(−2mE)/ħ`, `κ = mα/ħ²`,
    `E = −mα²/2ħ²`, normalised `ψ = √(mα)/ħ · e^{−mα|x|/ħ²}`;
  * scattering states (Eqs. 2.133–2.144): `k = √(2mE)/ħ`, `β = mα/ħ²k`, the
    matching relations, the amplitudes `B = iβA/(1−iβ)`, `F = A/(1−iβ)`, and the
    coefficients `R = β²/(1+β²)`, `T = 1/(1+β²)`, `R + T = 1`.
* Problems 2.22–2.28: delta-function integrals, `δ(cx) = δ(x)/|c|`,
  `θ' = δ`, the momentum spread of the bound state, orthogonality of the bound
  state to the scattering states, the Fourier transform of `δ`, the double
  delta well, and its transmission coefficient.

Conventions: `ħ`, `m`, `α` are real with `0 < ħ`, `0 < m`, `0 < α` where
needed; wave functions are `ℝ → ℂ` (time independent), as in `Quantum.*`.
The delta function is represented by Mathlib's Dirac measure `deltaAt`; a
"distribution identity" `D₁ = D₂` is the equality of the pairings
`∫ f D₁ = ∫ f D₂` for test functions `f`.
-/

noncomputable section

open Complex MeasureTheory Set Real Filter Topology
open scoped ComplexConjugate
open Quantum

namespace Griffiths.Ch2

/-! ## The Dirac delta (Griffiths Eqs. 2.114–2.116) -/

/-- The Dirac delta `δ(x − a)` as a measure on `ℝ`: its pairing with a test
function is `f ↦ f(a)` (Griffiths Eqs. 2.114 and 2.116). -/
def deltaAt (a : ℝ) : Measure ℝ := Measure.dirac a

/-- Griffiths Eq. (2.114): `∫ δ(x) dx = 1`. -/
theorem delta_integral_eq_one : ∫ x, (1 : ℝ) ∂(deltaAt 0) = 1 := by
  simp [deltaAt]

/-- Griffiths Eq. (2.116): the sifting property `∫ f(x) δ(x − a) dx = f(a)`. -/
theorem delta_sifting (f : ℝ → ℝ) (a : ℝ) : ∫ x, f x ∂(deltaAt a) = f a := by
  simp [deltaAt]

/-- Griffiths Eq. (2.115): `f(x) δ(x − a) = f(a) δ(x − a)`, in the sense that the
two sides have the same pairing with every test function `g`. -/
theorem delta_mul_eq (f g : ℝ → ℝ) (a : ℝ) :
    ∫ x, g x * f x ∂(deltaAt a) = ∫ x, g x * f a ∂(deltaAt a) := by
  simp [deltaAt]

/-- The delta function restricted to a measurable set containing its support
point `a` (Griffiths Eq. 2.116 with finite limits, as in Problem 2.22). -/
theorem delta_restrict_of_mem {s : Set ℝ} (hs : MeasurableSet s) {a : ℝ} (ha : a ∈ s)
    (f : ℝ → ℝ) : ∫ x in s, f x ∂(deltaAt a) = f a := by
  classical
  unfold deltaAt
  rw [restrict_dirac' hs, if_pos ha, integral_dirac]

/-- The delta function restricted to a set not containing its point gives zero. -/
theorem delta_restrict_of_notMem {s : Set ℝ} (hs : MeasurableSet s) {a : ℝ} (ha : a ∉ s)
    (f : ℝ → ℝ) : ∫ x in s, f x ∂(deltaAt a) = 0 := by
  classical
  unfold deltaAt
  rw [restrict_dirac' hs, if_neg ha, integral_zero_measure]

/-! ## Problem 2.22: evaluate the integrals -/

/-- Griffiths Problem 2.22(a): `∫_{−3}^{+1} (x³ − 3x² + 2x − 1) δ(x + 2) dx = −25`. -/
theorem problem2_22a :
    ∫ x in Icc (-3 : ℝ) 1, (x ^ 3 - 3 * x ^ 2 + 2 * x - 1) ∂(deltaAt (-2)) = -25 := by
  rw [delta_restrict_of_mem measurableSet_Icc (by norm_num [Set.mem_Icc])
    (fun x : ℝ => x ^ 3 - 3 * x ^ 2 + 2 * x - 1)]
  norm_num

/-- Griffiths Problem 2.22(b): `∫_0^∞ [cos(3x) + 2] δ(x − π) dx = 1`. -/
theorem problem2_22b :
    ∫ x in Ioi (0 : ℝ), (Real.cos (3 * x) + 2) ∂(deltaAt π) = 1 := by
  rw [delta_restrict_of_mem measurableSet_Ioi (Set.mem_Ioi.mpr Real.pi_pos)
    (fun x : ℝ => Real.cos (3 * x) + 2)]
  rw [show 3 * π = π + 2 * π by ring, Real.cos_add_two_pi, Real.cos_pi]
  norm_num

/-- Griffiths Problem 2.22(c): `∫_{−1}^{+1} exp(|x| + 3) δ(x − 2) dx = 0`,
since the support point `x = 2` lies outside the interval. -/
theorem problem2_22c :
    ∫ x in Icc (-1 : ℝ) 1, Real.exp (|x| + 3) ∂(deltaAt 2) = 0 :=
  delta_restrict_of_notMem measurableSet_Icc (by norm_num [Set.mem_Icc]) _

/-! ## Problem 2.23: `δ(cx) = δ(x)/|c|` and `θ' = δ` -/

/-- The pairing `∫ f(x) δ(cx) dx` of the scaled delta function. It is defined by the
substitution `u = c x`, which contributes the Jacobian `1/|c|` (note `|c|`, not `c`),
exactly as the distributional meaning of `δ(cx)` requires. -/
def deltaScaledPair (c : ℝ) (f : ℝ → ℝ) : ℝ :=
  |c⁻¹| * ∫ u, f (u / c) ∂(deltaAt 0)

/-- Griffiths Problem 2.23(a): `δ(cx) = δ(x)/|c|` for every real `c ≠ 0`
(both signs of `c` are covered), i.e. `∫ f(x) δ(cx) dx = (1/|c|) f(0)` for every
test function `f`. -/
theorem problem2_23a (c : ℝ) (hc : c ≠ 0) (f : ℝ → ℝ) :
    deltaScaledPair c f = (1 / |c|) * ∫ x, f x ∂(deltaAt 0) := by
  simp only [deltaScaledPair, delta_sifting, zero_div]
  rw [abs_inv, one_div]

/-- Griffiths Eq. (2.146): the step function, with `θ(0) = 1/2`. -/
def heaviside (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then 0 else 1 / 2

/-- Griffiths Problem 2.23(b): `dθ/dx = δ(x)` in the distributional sense:
`∫ θ(x) f'(x) dx = −f(0)` for every `C¹` test function `f` of compact support,
which is `∫ f (dθ/dx) dx = ∫ f δ dx = f(0)`. -/
theorem problem2_23b (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ∫ x, heaviside x * deriv f x = -f 0 := by
  have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hint : Integrable (deriv f) :=
    hcont.integrable_of_hasCompactSupport hs.deriv
  -- θ agrees with `1_{(0,∞)}` away from the single point `0`
  have hae : (fun x => heaviside x * deriv f x) =ᵐ[volume] (Ioi (0 : ℝ)).indicator (deriv f) := by
    have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
      have : volume ({0} : Set ℝ) = 0 := Real.volume_singleton
      rw [ae_iff]; simpa using this
    filter_upwards [h0] with x hx
    rcases lt_trichotomy x 0 with h | h | h
    · simp [heaviside, not_lt.mpr h.le, h]
    · exact absurd h hx
    · simp [heaviside, h]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi]
  -- `f` has compact support, so it vanishes at `+∞`
  have hm : Tendsto f atTop (𝓝 0) := by
    obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (max R 0)] with x hx
    have hRx : R < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_right _ _) hx
    symm
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx0] at h1
    linarith
  have := integral_Ioi_of_hasDerivAt_of_tendsto (f := f) (f' := deriv f) (a := 0) (m := 0)
    (hf.continuous.continuousWithinAt) (fun y _ => ((hf.differentiable one_ne_zero) y).hasDerivAt)
    hint.integrableOn hm
  simpa using this

/-! ## Problem 2.26: Fourier transform of δ(x) -/

/-- Griffiths Problem 2.26 (first part): the Fourier transform of `δ(x)`,
`∫ δ(x) e^{−ikx} dx = 1`, for every real `k`. -/
theorem problem2_26_fourier_delta (k : ℝ) :
    ∫ x : ℝ, Complex.exp (-(I * (k : ℂ) * (x : ℂ))) ∂(deltaAt 0) = 1 := by
  rw [deltaAt, integral_dirac]
  simp

/-! ## §2.5.2 Bound states of the delta-function well (Eqs. 2.119–2.132)

The bound-state ansatz is real up to the constant `B`: `ψ(x) = B e^{κx}` for `x ≤ 0` and
`ψ(x) = B e^{−κx}` for `x ≥ 0` (Eqs. 2.122, 2.125). -/

/-- Griffiths Eqs. (2.122), (2.125): the bound-state wave function, `B e^{κx}` for `x ≤ 0`
and `B e^{−κx}` for `x ≥ 0`, with real `B` and `κ`. -/
def boundPsi (B κ : ℝ) (x : ℝ) : ℂ :=
  ((B * (if x ≤ 0 then Real.exp (κ * x) else Real.exp (-κ * x)) : ℝ) : ℂ)

lemma boundPsi_zero (B κ : ℝ) : boundPsi B κ 0 = (B : ℂ) := by
  simp [boundPsi]

lemma boundPsi_eqOn_Iic (B κ : ℝ) :
    Set.EqOn (boundPsi B κ) (fun x : ℝ => ((B * Real.exp (κ * x) : ℝ) : ℂ)) (Set.Iic 0) := by
  intro x hx
  have hx' : x ≤ 0 := hx
  simp [boundPsi, hx']

lemma boundPsi_eqOn_Ici (B κ : ℝ) :
    Set.EqOn (boundPsi B κ) (fun x : ℝ => ((B * Real.exp (-κ * x) : ℝ) : ℂ)) (Set.Ici 0) := by
  intro x hx
  have hx' : 0 ≤ x := hx
  rcases eq_or_lt_of_le hx' with h | h
  · subst h
    simp [boundPsi]
  · simp [boundPsi, not_le.mpr h]

lemma hasDerivAt_scaledExp (B c x : ℝ) :
    HasDerivAt (fun y : ℝ => ((B * Real.exp (c * y) : ℝ) : ℂ))
      ((B * (c * Real.exp (c * x)) : ℝ) : ℂ) x := by
  have h : HasDerivAt (fun y : ℝ => B * Real.exp (c * y)) (B * (Real.exp (c * x) * (c * 1))) x :=
    (((hasDerivAt_id x).const_mul c).exp).const_mul B
  convert h.ofReal_comp using 1
  push_cast
  ring

/-- Left one-sided derivative of the bound state at the delta: `ψ'(0⁻) = +Bκ`
(Griffiths, §2.5.2, the computation leading to Eq. 2.129). -/
lemma boundPsi_leftDeriv (B κ : ℝ) :
    HasDerivWithinAt (boundPsi B κ) ((B * κ : ℝ) : ℂ) (Set.Iic 0) 0 := by
  have h := (hasDerivAt_scaledExp B κ 0).hasDerivWithinAt (s := Set.Iic 0)
  have hv : ((B * (κ * Real.exp (κ * 0)) : ℝ) : ℂ) = ((B * κ : ℝ) : ℂ) := by
    rw [mul_zero, Real.exp_zero, mul_one]
  rw [hv] at h
  exact h.congr (fun y hy => boundPsi_eqOn_Iic B κ hy) (by simp [boundPsi])

/-- Right one-sided derivative of the bound state at the delta: `ψ'(0⁺) = −Bκ`. -/
lemma boundPsi_rightDeriv (B κ : ℝ) :
    HasDerivWithinAt (boundPsi B κ) ((-(B * κ) : ℝ) : ℂ) (Set.Ici 0) 0 := by
  have h := (hasDerivAt_scaledExp B (-κ) 0).hasDerivWithinAt (s := Set.Ici 0)
  have hv : ((B * (-κ * Real.exp (-κ * 0)) : ℝ) : ℂ) = ((-(B * κ) : ℝ) : ℂ) := by
    rw [mul_zero, Real.exp_zero, mul_one]
    congr 1
    ring
  rw [hv] at h
  exact h.congr (fun y hy => boundPsi_eqOn_Ici B κ hy) (by simp [boundPsi])

/-- Griffiths Eqs. (2.127)–(2.129): for `V = −αδ(x)` the jump of `ψ'` at `0` is
`ψ'(0⁺) − ψ'(0⁻) = −(2mα/ħ²) ψ(0)` (Eq. 2.128). For the bound-state ansatz the one-sided
derivatives are `−Bκ` and `+Bκ` (`boundPsi_rightDeriv`, `boundPsi_leftDeriv`), and the jump
condition holds iff `κ = mα/ħ²` (Eq. 2.129), for `B ≠ 0`. -/
theorem boundPsi_jump_iff (ħ m α B κ : ℝ) (hB : B ≠ 0) :
    -(B * κ) - B * κ = -(2 * m * α / ħ ^ 2) * B ↔ κ = m * α / ħ ^ 2 := by
  constructor
  · intro h
    have h2 : B * (κ - m * α / ħ ^ 2) = 0 := by linear_combination (-1 / 2 : ℝ) * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hB
    · linarith
  · intro h
    rw [h]
    ring

/-- Griffiths Eq. (2.120): for `E < 0`, `κ = √(−2mE)/ħ` satisfies `−(ħ²/2m) κ² = E`, i.e. the
bound-state ansatz solves `−(ħ²/2m) ψ'' = E ψ` with `ψ'' = κ² ψ` (Eq. 2.119). -/
theorem kappa_energy_relation (ħ m E : ℝ) (hħ : ħ ≠ 0) (hm : 0 < m) (hE : E < 0) :
    -(ħ ^ 2 / (2 * m)) * (Real.sqrt (-2 * m * E) / ħ) ^ 2 = E := by
  rw [div_pow, Real.sq_sqrt (by nlinarith [mul_pos hm (neg_pos.mpr hE)])]
  field_simp

/-- Griffiths Eqs. (2.129)–(2.130): with `κ = mα/ħ²`, the bound-state energy
`E = −ħ²κ²/2m` equals `−mα²/(2ħ²)`. -/
theorem delta_bound_energy (ħ m α : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) :
    -(ħ ^ 2 * (m * α / ħ ^ 2) ^ 2) / (2 * m) = -(m * α ^ 2) / (2 * ħ ^ 2) := by
  field_simp

lemma normSq_boundPsi_Iic (B κ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    Complex.normSq (boundPsi B κ x) = B * B * Real.exp (2 * κ * x) := by
  have h2 : Real.exp (2 * κ * x) = Real.exp (κ * x) * Real.exp (κ * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [boundPsi, if_pos hx, Complex.normSq_ofReal, h2]
  ring

lemma normSq_boundPsi_Ioi (B κ : ℝ) {x : ℝ} (hx : 0 < x) :
    Complex.normSq (boundPsi B κ x) = B * B * Real.exp (-2 * κ * x) := by
  have hx' : ¬ x ≤ 0 := not_le.mpr hx
  have h2 : Real.exp (-2 * κ * x) = Real.exp (-κ * x) * Real.exp (-κ * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [boundPsi, if_neg hx', Complex.normSq_ofReal, h2]
  ring

/-- Griffiths Eqs. (2.131)–(2.132): with `B = √(mα)/ħ` and `κ = mα/ħ²`, the bound state
`ψ(x) = √(mα)/ħ · e^{−mα|x|/ħ²}` is normalised, `∫ |ψ|² dx = 1`. -/
theorem delta_bound_normalized (ħ m α : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hα : 0 < α) :
    ∫ x, Complex.normSq (boundPsi (Real.sqrt (m * α) / ħ) (m * α / ħ ^ 2) x) = 1 := by
  have hκ : 0 < m * α / ħ ^ 2 := div_pos (mul_pos hm hα) (pow_pos hħ 2)
  have hBB : Real.sqrt (m * α) / ħ * (Real.sqrt (m * α) / ħ) = m * α / ħ ^ 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (mul_pos hm hα).le]
    ring
  generalize hBdef : Real.sqrt (m * α) / ħ = B at hBB ⊢
  generalize hκdef : m * α / ħ ^ 2 = κ at hBB hκ ⊢
  have h2κ : (0 : ℝ) < 2 * κ := by linarith
  have hκneg : (-2 * κ) < 0 := by linarith
  have hL : MeasureTheory.IntegrableOn (fun x => Complex.normSq (boundPsi B κ x))
      (Set.Iic 0) :=
    MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Iic h2κ 0).const_mul (B * B))
      (fun x hx => (normSq_boundPsi_Iic B κ hx).symm) measurableSet_Iic
  have hR : MeasureTheory.IntegrableOn (fun x => Complex.normSq (boundPsi B κ x))
      (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi hκneg 0).const_mul (B * B))
      (fun x hx => (normSq_boundPsi_Ioi B κ hx).symm) measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi hL hR]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic
      (fun x hx => normSq_boundPsi_Iic B κ hx),
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun x hx => normSq_boundPsi_Ioi B κ hx)]
  have I1 : ∫ x in Set.Iic (0 : ℝ), B * B * Real.exp (2 * κ * x) = B * B / (2 * κ) := by
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Iic h2κ 0, mul_zero, Real.exp_zero]
    ring
  have I2 : ∫ x in Set.Ioi (0 : ℝ), B * B * Real.exp (-2 * κ * x) = B * B / (2 * κ) := by
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi hκneg 0,
      mul_zero, Real.exp_zero]
    ring
  rw [I1, I2, hBB, ← add_div, div_eq_one_iff_eq h2κ.ne']
  ring

/-! ## §2.5.2 Scattering states (Eqs. 2.133–2.144)

For `E > 0` the stationary states are `ψ = A e^{ikx} + B e^{−ikx}` for `x ≤ 0` and
`ψ = F e^{ikx} + G e^{−ikx}` for `x > 0` (Eqs. 2.134–2.135). -/

/-- The plane-wave pair `A e^{ikx} + B e^{−ikx}` (Eq. 2.134). -/
def planeWaves (A B : ℂ) (k : ℝ) (x : ℝ) : ℂ :=
  A * Complex.exp (I * (k : ℂ) * (x : ℂ)) + B * Complex.exp (-(I * (k : ℂ)) * (x : ℂ))

/-- The scattering wave function of Eqs. (2.134)–(2.135): `Ae^{ikx}+Be^{−ikx}` for `x ≤ 0`,
`Fe^{ikx}+Ge^{−ikx}` for `x > 0`. -/
def scatPsi (A B F G : ℂ) (k : ℝ) (x : ℝ) : ℂ :=
  if x ≤ 0 then planeWaves A B k x else planeWaves F G k x

lemma hasDerivAt_cexp_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (c * z))
      (Complex.exp (c * (x : ℂ)) * (c * 1)) (x : ℂ) :=
    ((hasDerivAt_id (x : ℂ)).const_mul c).cexp
  convert h.comp_ofReal using 1
  ring

lemma planeWaves_hasDerivAt (A B : ℂ) (k : ℝ) (x : ℝ) :
    HasDerivAt (planeWaves A B k)
      (A * (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (x : ℂ)))
        + B * (-(I * (k : ℂ)) * Complex.exp (-(I * (k : ℂ)) * (x : ℂ)))) x :=
  ((hasDerivAt_cexp_ofReal (I * (k : ℂ)) x).const_mul A).add
    ((hasDerivAt_cexp_ofReal (-(I * (k : ℂ))) x).const_mul B)

/-- Griffiths Eqs. (2.133)–(2.134): the plane-wave pair satisfies `ψ'' = −k² ψ`, the
`x`-independent form of `ψ'' = −(2mE/ħ²) ψ` for `k² = 2mE/ħ²`. -/
theorem planeWaves_ode (A B : ℂ) (k : ℝ) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ => A * (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (y : ℂ)))
        + B * (-(I * (k : ℂ)) * Complex.exp (-(I * (k : ℂ)) * (y : ℂ))))
      (-((k : ℂ) ^ 2) * planeWaves A B k x) x := by
  have h := ((((hasDerivAt_cexp_ofReal (I * (k : ℂ)) x).const_mul (I * (k : ℂ))).const_mul A).add
    (((hasDerivAt_cexp_ofReal (-(I * (k : ℂ))) x).const_mul (-(I * (k : ℂ)))).const_mul B))
  convert h using 1
  simp only [planeWaves]
  linear_combination (-((k : ℂ) ^ 2) * (A * Complex.exp (I * (k : ℂ) * (x : ℂ))
    + B * Complex.exp (-(I * (k : ℂ)) * (x : ℂ)))) * Complex.I_sq

/-- Right-hand one-sided derivative of the scattering state at `0`, `ψ'(0⁺) = ik(F − G)`,
using the continuity condition `F + G = A + B` (Eq. 2.136). -/
lemma scatPsi_rightDeriv (A B F G : ℂ) (k : ℝ) (hcont : F + G = A + B) :
    HasDerivWithinAt (scatPsi A B F G k) (I * (k : ℂ) * F - I * (k : ℂ) * G) (Set.Ici 0) 0 := by
  have hEq : ∀ y ∈ Set.Ici (0 : ℝ), scatPsi A B F G k y = planeWaves F G k y := by
    intro y hy
    have hy' : 0 ≤ y := hy
    rcases eq_or_lt_of_le hy' with h0 | hpos
    · subst h0
      simp only [scatPsi, le_refl, if_true, planeWaves, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one]
      linear_combination -hcont
    · simp [scatPsi, not_le.mpr hpos]
  have h := (planeWaves_hasDerivAt F G k 0).hasDerivWithinAt (s := Set.Ici 0)
  refine (h.congr hEq (hEq 0 (Set.mem_Ici.mpr le_rfl))).congr_deriv ?_
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  ring

/-- Left-hand one-sided derivative of the scattering state at `0`, `ψ'(0⁻) = ik(A − B)`. -/
lemma scatPsi_leftDeriv (A B F G : ℂ) (k : ℝ) :
    HasDerivWithinAt (scatPsi A B F G k) (I * (k : ℂ) * A - I * (k : ℂ) * B) (Set.Iic 0) 0 := by
  have hEq : ∀ y ∈ Set.Iic (0 : ℝ), scatPsi A B F G k y = planeWaves A B k y := by
    intro y hy
    have hy' : y ≤ 0 := hy
    simp [scatPsi, hy']
  have h := (planeWaves_hasDerivAt A B k 0).hasDerivWithinAt (s := Set.Iic 0)
  refine (h.congr hEq (hEq 0 (Set.mem_Iic.mpr le_rfl))).congr_deriv ?_
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  ring

/-- Griffiths Eqs. (2.137)–(2.138): with the continuity condition `F + G = A + B` (Eq. 2.136),
the jump condition `ψ'(0⁺) − ψ'(0⁻) = −(2mα/ħ²) ψ(0)` (Eq. 2.128) holds iff
`F − G = A(1 + 2iβ) − B(1 − 2iβ)` with `β = mα/(ħ²k)` (Eq. 2.138). -/
theorem scatter_jump_iff (ħ m α k β : ℝ) (A B F G : ℂ) (hħ : ħ ≠ 0) (hk : k ≠ 0)
    (hβ : β = m * α / (ħ ^ 2 * k)) :
    I * (k : ℂ) * (F - G) - I * (k : ℂ) * (A - B)
        = -(2 * (m : ℂ) * (α : ℂ) / (ħ : ℂ) ^ 2) * (A + B)
      ↔ F - G = A * (1 + 2 * I * (β : ℂ)) - B * (1 - 2 * I * (β : ℂ)) := by
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hc : 2 * (m : ℂ) * (α : ℂ) / (ħ : ℂ) ^ 2 = 2 * (β : ℂ) * (k : ℂ) := by
    rw [hβ]
    push_cast
    field_simp
  rw [hc]
  constructor
  · intro h
    have h2 : (I * (k : ℂ)) * ((F - G) - (A * (1 + 2 * I * (β : ℂ))
        - B * (1 - 2 * I * (β : ℂ)))) = 0 := by
      linear_combination h + (-2 * (k : ℂ) * (β : ℂ) * (A + B)) * Complex.I_sq
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (mul_ne_zero Complex.I_ne_zero hkC)
    · linear_combination h3
  · intro h
    linear_combination (I * (k : ℂ)) * h + (2 * (k : ℂ) * (β : ℂ) * (A + B)) * Complex.I_sq

/-- Griffiths Eqs. (2.139)–(2.140): for scattering from the left (`G = 0`, Eq. 2.139), the
amplitudes are `B = iβ/(1 − iβ) A` and `F = 1/(1 − iβ) A`. -/
theorem scatter_amplitudes (β : ℝ) (A B F G : ℂ) (hG : G = 0)
    (hcont : F + G = A + B)
    (hjump : F - G = A * (1 + 2 * I * (β : ℂ)) - B * (1 - 2 * I * (β : ℂ))) :
    B = I * (β : ℂ) / (1 - I * (β : ℂ)) * A ∧ F = A / (1 - I * (β : ℂ)) := by
  subst hG
  have hden : (1 - I * (β : ℂ)) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
  have hB : B * (1 - I * (β : ℂ)) = I * (β : ℂ) * A := by
    linear_combination (1 / 2 : ℂ) * (hjump - hcont)
  constructor
  · rw [div_mul_eq_mul_div, eq_div_iff hden]
    linear_combination hB
  · rw [eq_div_iff hden]
    linear_combination (1 - I * (β : ℂ)) * hcont + hB

/-- Griffiths Eqs. (2.141)–(2.143): the reflection and transmission coefficients
`R = |B|²/|A|²` and `T = |F|²/|A|²` equal `β²/(1+β²)` and `1/(1+β²)`, and `R + T = 1`. -/
theorem reflection_transmission (β : ℝ) (A B F : ℂ) (hA : A ≠ 0)
    (hB : B = I * (β : ℂ) / (1 - I * (β : ℂ)) * A) (hF : F = A / (1 - I * (β : ℂ))) :
    Complex.normSq B / Complex.normSq A = β ^ 2 / (1 + β ^ 2) ∧
      Complex.normSq F / Complex.normSq A = 1 / (1 + β ^ 2) ∧
      Complex.normSq B / Complex.normSq A + Complex.normSq F / Complex.normSq A = 1 := by
  have hnA : Complex.normSq A ≠ 0 := (Complex.normSq_pos.mpr hA).ne'
  have hd : Complex.normSq (1 - I * (β : ℂ)) = 1 + β ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hI : Complex.normSq (I * (β : ℂ)) = β ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hpos : (1 + β ^ 2) ≠ 0 := by positivity
  have hnB : Complex.normSq B = β ^ 2 * Complex.normSq A / (1 + β ^ 2) := by
    rw [hB, map_mul, map_div₀, hI, hd]
    ring
  have hnF : Complex.normSq F = Complex.normSq A / (1 + β ^ 2) := by
    rw [hF, map_div₀, hd]
  refine ⟨?_, ?_, ?_⟩
  · rw [hnB]
    field_simp <;> ring
  · rw [hnF]
    field_simp <;> ring
  · rw [hnB, hnF]
    field_simp <;> ring

/-- Griffiths Eq. (2.144): with `k = √(2mE)/ħ` and `β = mα/(ħ²k)`, one has
`β² = mα²/(2ħ²E)`, so `R = 1/(1 + 2ħ²E/(mα²))` and `T = 1/(1 + mα²/(2ħ²E))`. -/
theorem reflection_energy_form (ħ m α E k β : ℝ) (hħ : ħ ≠ 0) (hm : 0 < m) (hα : α ≠ 0)
    (hE : 0 < E)
    (hk : k = Real.sqrt (2 * m * E) / ħ) (hβ : β = m * α / (ħ ^ 2 * k)) :
    β ^ 2 / (1 + β ^ 2) = 1 / (1 + 2 * ħ ^ 2 * E / (m * α ^ 2)) ∧
      1 / (1 + β ^ 2) = 1 / (1 + m * α ^ 2 / (2 * ħ ^ 2 * E)) := by
  have hk2 : k ^ 2 = 2 * m * E / ħ ^ 2 := by
    rw [hk, div_pow, Real.sq_sqrt (mul_pos (mul_pos two_pos hm) hE).le]
  have hβ2 : β ^ 2 = m * α ^ 2 / (2 * ħ ^ 2 * E) := by
    rw [hβ, div_pow, mul_pow (ħ ^ 2) k 2, hk2]
    have hħ2 : ħ ^ 2 ≠ 0 := pow_ne_zero 2 hħ
    have hE0 : E ≠ 0 := hE.ne'
    have hm0 : m ≠ 0 := hm.ne'
    field_simp <;> ring
  rw [hβ2]
  constructor
  · have hE0 : E ≠ 0 := hE.ne'
    have hm0 : m ≠ 0 := hm.ne'
    field_simp <;> ring
  · rfl

/-- Griffiths §2.5.2 (delta-function barrier): changing the sign of `α` flips `β`, but
`R` and `T` depend only on `β²`, hence are unchanged (`V = +αδ(x)` has the same coefficients). -/
theorem barrier_same_coefficients (β : ℝ) :
    (-β) ^ 2 / (1 + (-β) ^ 2) = β ^ 2 / (1 + β ^ 2) := by
  rw [neg_sq]

/-! ## Problem 2.25: the bound state is orthogonal to the scattering states -/

namespace Problem2_25

/-- Griffiths Problem 2.25: the bound state `ψ_b(x) = B e^{−κ|x|}` (`κ = mα/ħ²`, Eq. 2.132)
is orthogonal to every scattering state `ψ_s` satisfying the matching conditions (Eqs. 2.136
and 2.138): `∫ ψ_b* ψ_s dx = 0`. Stated for `κ, k > 0` with `βk = κ` (so `β = mα/(ħ²k)`). -/
theorem bound_orthogonal_scattering (κ k β Bb : ℝ) (hκ : 0 < κ) (hk : 0 < k) (hβ : β * k = κ)
    (A B F G : ℂ) (hcont : F + G = A + B)
    (hjump : F - G = A * (1 + 2 * I * (β : ℂ)) - B * (1 - 2 * I * (β : ℂ))) :
    ∫ x, (starRingEnd ℂ) (boundPsi Bb κ x) * scatPsi A B F G k x = 0 := by
  have hβC : (β : ℂ) * (k : ℂ) = (κ : ℂ) := by exact_mod_cast hβ
  have hE : (A + G) * ((κ : ℂ) - I * (k : ℂ)) + (B + F) * ((κ : ℂ) + I * (k : ℂ)) = 0 := by
    linear_combination ((k : ℂ) * (β : ℂ)) * hcont + (I * (k : ℂ)) * hjump
      + (-(A + B + F + G)) * hβC + (2 * (k : ℂ) * (β : ℂ) * (A + B)) * Complex.I_sq
  have ha1 : (κ : ℂ) + I * (k : ℂ) ≠ 0 :=
    fun h => hκ.ne' (by have := congrArg Complex.re h; simpa using this)
  have ha2 : (κ : ℂ) - I * (k : ℂ) ≠ 0 :=
    fun h => hκ.ne' (by have := congrArg Complex.re h; simpa using this)
  have hb1 : -(κ : ℂ) + I * (k : ℂ) ≠ 0 :=
    fun h => hκ.ne' (by have := congrArg Complex.re h; simp at this; linarith)
  have hb2 : -(κ : ℂ) - I * (k : ℂ) ≠ 0 :=
    fun h => hκ.ne' (by have := congrArg Complex.re h; simp at this; linarith)
  have hre1 : 0 < ((κ : ℂ) + I * (k : ℂ)).re := by simp [hκ]
  have hre2 : 0 < ((κ : ℂ) - I * (k : ℂ)).re := by simp [hκ]
  have hreb1 : (-(κ : ℂ) + I * (k : ℂ)).re < 0 := by simp; linarith
  have hreb2 : (-(κ : ℂ) - I * (k : ℂ)).re < 0 := by simp; linarith
  -- pointwise forms on each half line
  have hpt1 : ∀ x : ℝ, x ≤ 0 → (starRingEnd ℂ) (boundPsi Bb κ x) * scatPsi A B F G k x
      = (Bb : ℂ) * A * Complex.exp (((κ : ℂ) + I * (k : ℂ)) * (x : ℂ))
        + (Bb : ℂ) * B * Complex.exp (((κ : ℂ) - I * (k : ℂ)) * (x : ℂ)) := by
    intro x hx
    have hc : (starRingEnd ℂ) (boundPsi Bb κ x) = (Bb : ℂ) * Complex.exp ((κ : ℂ) * (x : ℂ)) := by
      rw [boundPsi, Complex.conj_ofReal, if_pos hx, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_mul]
    have e1 : Complex.exp (((κ : ℂ) + I * (k : ℂ)) * (x : ℂ))
        = Complex.exp ((κ : ℂ) * (x : ℂ)) * Complex.exp (I * (k : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have e2 : Complex.exp (((κ : ℂ) - I * (k : ℂ)) * (x : ℂ))
        = Complex.exp ((κ : ℂ) * (x : ℂ)) * Complex.exp (-(I * (k : ℂ)) * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hc, e1, e2, scatPsi, if_pos hx, planeWaves]
    ring
  have hpt2 : ∀ x : ℝ, 0 < x → (starRingEnd ℂ) (boundPsi Bb κ x) * scatPsi A B F G k x
      = (Bb : ℂ) * F * Complex.exp ((-(κ : ℂ) + I * (k : ℂ)) * (x : ℂ))
        + (Bb : ℂ) * G * Complex.exp ((-(κ : ℂ) - I * (k : ℂ)) * (x : ℂ)) := by
    intro x hx
    have hx' : ¬ x ≤ 0 := not_le.mpr hx
    have hc : (starRingEnd ℂ) (boundPsi Bb κ x) = (Bb : ℂ) * Complex.exp (-(κ : ℂ) * (x : ℂ)) := by
      rw [boundPsi, Complex.conj_ofReal, if_neg hx', Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_mul, Complex.ofReal_neg]
    have e1 : Complex.exp ((-(κ : ℂ) + I * (k : ℂ)) * (x : ℂ))
        = Complex.exp (-(κ : ℂ) * (x : ℂ)) * Complex.exp (I * (k : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have e2 : Complex.exp ((-(κ : ℂ) - I * (k : ℂ)) * (x : ℂ))
        = Complex.exp (-(κ : ℂ) * (x : ℂ)) * Complex.exp (-(I * (k : ℂ)) * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hc, e1, e2, scatPsi, if_neg hx', planeWaves]
    ring
  have hI1 : MeasureTheory.IntegrableOn (fun x : ℝ => (Bb : ℂ) * A
      * Complex.exp (((κ : ℂ) + I * (k : ℂ)) * (x : ℂ))
      + (Bb : ℂ) * B * Complex.exp (((κ : ℂ) - I * (k : ℂ)) * (x : ℂ))) (Set.Iic 0) :=
    ((integrableOn_exp_mul_complex_Iic hre1 0).const_mul ((Bb : ℂ) * A)).add
      ((integrableOn_exp_mul_complex_Iic hre2 0).const_mul ((Bb : ℂ) * B))
  have hI2 : MeasureTheory.IntegrableOn (fun x : ℝ => (Bb : ℂ) * F
      * Complex.exp ((-(κ : ℂ) + I * (k : ℂ)) * (x : ℂ))
      + (Bb : ℂ) * G * Complex.exp ((-(κ : ℂ) - I * (k : ℂ)) * (x : ℂ))) (Set.Ioi 0) :=
    ((integrableOn_exp_mul_complex_Ioi hreb1 0).const_mul ((Bb : ℂ) * F)).add
      ((integrableOn_exp_mul_complex_Ioi hreb2 0).const_mul ((Bb : ℂ) * G))
  have hint1 : MeasureTheory.IntegrableOn
      (fun x : ℝ => (starRingEnd ℂ) (boundPsi Bb κ x) * scatPsi A B F G k x) (Set.Iic 0) :=
    MeasureTheory.IntegrableOn.congr_fun hI1 (fun x (hx : x ≤ 0) => (hpt1 x hx).symm) measurableSet_Iic
  have hint2 : MeasureTheory.IntegrableOn
      (fun x : ℝ => (starRingEnd ℂ) (boundPsi Bb κ x) * scatPsi A B F G k x) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun hI2 (fun x (hx : 0 < x) => (hpt2 x hx).symm) measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi hint1 hint2]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic (fun x (hx : x ≤ 0) => hpt1 x hx),
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x (hx : 0 < x) => hpt2 x hx)]
  have J1 : ∫ x in Set.Iic (0 : ℝ), ((Bb : ℂ) * A * Complex.exp (((κ : ℂ) + I * (k : ℂ)) * (x : ℂ))
      + (Bb : ℂ) * B * Complex.exp (((κ : ℂ) - I * (k : ℂ)) * (x : ℂ)))
      = (Bb : ℂ) * A / ((κ : ℂ) + I * (k : ℂ)) + (Bb : ℂ) * B / ((κ : ℂ) - I * (k : ℂ)) := by
    rw [MeasureTheory.integral_add
        ((integrableOn_exp_mul_complex_Iic hre1 0).const_mul ((Bb : ℂ) * A))
        ((integrableOn_exp_mul_complex_Iic hre2 0).const_mul ((Bb : ℂ) * B)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_exp_mul_complex_Iic hre1, integral_exp_mul_complex_Iic hre2]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  have J2 : ∫ x in Set.Ioi (0 : ℝ), ((Bb : ℂ) * F * Complex.exp ((-(κ : ℂ) + I * (k : ℂ)) * (x : ℂ))
      + (Bb : ℂ) * G * Complex.exp ((-(κ : ℂ) - I * (k : ℂ)) * (x : ℂ)))
      = (Bb : ℂ) * F * (-1 / (-(κ : ℂ) + I * (k : ℂ)))
        + (Bb : ℂ) * G * (-1 / (-(κ : ℂ) - I * (k : ℂ))) := by
    rw [MeasureTheory.integral_add
        ((integrableOn_exp_mul_complex_Ioi hreb1 0).const_mul ((Bb : ℂ) * F))
        ((integrableOn_exp_mul_complex_Ioi hreb2 0).const_mul ((Bb : ℂ) * G)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_exp_mul_complex_Ioi hreb1, integral_exp_mul_complex_Ioi hreb2]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [J1, J2]
  have hb1eq : -(κ : ℂ) + I * (k : ℂ) = -((κ : ℂ) - I * (k : ℂ)) := by ring
  have hb2eq : -(κ : ℂ) - I * (k : ℂ) = -((κ : ℂ) + I * (k : ℂ)) := by ring
  rw [hb1eq, hb2eq, neg_div_neg_eq, neg_div_neg_eq]
  have hsum : (A + G) / ((κ : ℂ) + I * (k : ℂ)) + (B + F) / ((κ : ℂ) - I * (k : ℂ)) = 0 := by
    rw [div_add_div _ _ ha1 ha2, div_eq_zero_iff]
    left
    linear_combination hE
  linear_combination (Bb : ℂ) * hsum

end Problem2_25

/-! ## Problem 2.26: Fourier transform of `δ(x)` and the finite-`L` form of Eq. (2.147) -/

namespace Problem2_26

/-- The identity `e^{z i} − e^{−z i} = 2 i sin z`. -/
lemma exp_sub_exp_neg_eq (z : ℂ) :
    Complex.exp (z * I) - Complex.exp (-z * I) = 2 * I * Complex.sin z := by
  rw [Complex.sin]
  linear_combination (Complex.exp (z * I) - Complex.exp (-z * I)) * Complex.I_sq

/-- Griffiths Eq. (2.147), finite-`L` form (Problem 2.26 comment): the truncated Fourier kernel
`∫_{−L}^{L} e^{ikx} dk = 2 sin(Lx)/x` for `x ≠ 0`. -/
theorem fourier_kernel_finite (L x : ℝ) (hx : x ≠ 0) :
    ∫ k in (-L)..L, Complex.exp (I * (k : ℂ) * (x : ℂ))
      = 2 * Complex.sin ((L : ℂ) * (x : ℂ)) / (x : ℂ) := by
  have hIx : I * (x : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hx)
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hcongr : (fun k : ℝ => Complex.exp (I * (k : ℂ) * (x : ℂ)))
      = fun k : ℝ => Complex.exp ((I * (x : ℂ)) * (k : ℂ)) := by
    funext k
    congr 1
    ring
  have hderiv : ∀ k ∈ Set.uIcc (-L) L,
      HasDerivAt (fun k : ℝ => Complex.exp ((I * (x : ℂ)) * (k : ℂ)) / (I * (x : ℂ)))
        (Complex.exp ((I * (x : ℂ)) * (k : ℂ))) k := by
    intro k _
    have h := (hasDerivAt_cexp_ofReal (I * (x : ℂ)) k).div_const (I * (x : ℂ))
    convert h using 1
    rw [mul_div_cancel_left₀ _ hIx]
  have hint : IntervalIntegrable (fun k : ℝ => Complex.exp ((I * (x : ℂ)) * (k : ℂ)))
      MeasureTheory.volume (-L) L := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have e1 : Complex.exp ((I * (x : ℂ)) * (L : ℂ)) = Complex.exp ((L : ℂ) * (x : ℂ) * I) := by
    congr 1
    ring
  have e2 : Complex.exp ((I * (x : ℂ)) * ((-L : ℝ) : ℂ)) = Complex.exp (-((L : ℂ) * (x : ℂ)) * I) := by
    congr 1
    push_cast
    ring
  rw [e1, e2, ← sub_div, exp_sub_exp_neg_eq, div_eq_div_iff hIx hxC]
  ring

/-- Griffiths Eq. (2.147) with the cutoff `L` (Problem 2.26 comment): `(1/2π) ∫_{−L}^{L} e^{ikx} dk`
equals `sin(Lx)/(πx)`, for `x ≠ 0`. As `L → ∞` this is the (distributional) representation of
`δ(x)`; see `fourierDeltaLimit_statement`. -/
theorem fourier_cutoff_over_two_pi (L x : ℝ) (hx : x ≠ 0) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ k in (-L)..L, Complex.exp (I * (k : ℂ) * (x : ℂ))
      = Complex.sin ((L : ℂ) * (x : ℂ)) / ((Real.pi : ℂ) * (x : ℂ)) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [fourier_kernel_finite L x hx]
  field_simp

/-- Griffiths Eq. (2.147) (statement only; the distributional limit `L → ∞` and Plancherel's
theorem, which the book invokes, are not formalised here). For every `C²` test function `f` with
compact support, `∫ f(x) sin(Lx)/(πx) dx → f(0)` as `L → ∞`, which is the content of
`δ(x) = (1/2π) ∫ e^{ikx} dk` in the sense the book describes ("average value of the finite
integral, as `L → ∞`). -/
def fourierDeltaLimit_statement : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
    Tendsto (fun L : ℝ => ∫ x, f x * (Real.sin (L * x) / (Real.pi * x))) atTop (𝓝 (f 0))

end Problem2_26

/-! ## Problem 2.27: the double delta-function well `V = −α[δ(x+a) + δ(x−a)]`

With `λ = 2mα/ħ²` and `κ = √(−2mE)/ħ`, matching gives the transcendental equations below for
`z = κa`, with dimensionless strength `g = mαa/ħ²`. -/

namespace Problem2_27

/-- Even bound states of the double delta well: `z = g (1 + e^{−2z})`, i.e. `κ = (mα/ħ²)(1 +
e^{−2κa})` (the matching condition at `x = a` for the even ansatz `C cosh κx`, `D e^{−κ|x|}`). -/
def ddEven (g z : ℝ) : Prop := z = g * (1 + Real.exp (-2 * z))

/-- Odd bound states of the double delta well: `z = g (1 − e^{−2z})` (from `S sinh κx`). -/
def ddOdd (g z : ℝ) : Prop := z = g * (1 - Real.exp (-2 * z))

/-- Griffiths Problem 2.27(b): an even bound state exists for every `g > 0`. -/
theorem even_root_exists (g : ℝ) (hg : 0 < g) : ∃ z : ℝ, 0 < z ∧ ddEven g z := by
  have hcont : ContinuousOn (fun z : ℝ => z - g * (1 + Real.exp (-2 * z)))
      (Set.Icc 0 (2 * g + 1)) := by
    apply Continuous.continuousOn
    fun_prop
  have h0 : (0 : ℝ) - g * (1 + Real.exp (-2 * 0)) < 0 := by
    norm_num
    linarith
  have hM : 0 ≤ (2 * g + 1) - g * (1 + Real.exp (-2 * (2 * g + 1))) := by
    have he : Real.exp (-2 * (2 * g + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hE0 : 0 ≤ Real.exp (-2 * (2 * g + 1)) := (Real.exp_pos _).le
    nlinarith
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 2 * g + 1 by linarith) hcont
    ⟨h0.le, hM⟩
  have hfz' : z - g * (1 + Real.exp (-2 * z)) = 0 := hfz
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [show Real.exp (-2 * 0) = 1 by simp] at hfz'
    linarith
  exact ⟨z, lt_of_le_of_ne hz.1 (Ne.symm hz0), by unfold ddEven; linarith⟩

/-- Uniqueness of the positive even root: `z ↦ z − g(1 + e^{−2z})` is strictly increasing. -/
theorem even_root_unique (g : ℝ) (hg : 0 < g) (z₁ z₂ : ℝ) (h₁ : ddEven g z₁)
    (h₂ : ddEven g z₂) : z₁ = z₂ := by
  unfold ddEven at h₁ h₂
  rcases lt_trichotomy z₁ z₂ with h | h | h
  · exfalso
    have e : Real.exp (-2 * z₂) < Real.exp (-2 * z₁) := Real.exp_lt_exp.mpr (by linarith)
    nlinarith [mul_lt_mul_of_pos_left e hg]
  · exact h
  · exfalso
    have e : Real.exp (-2 * z₁) < Real.exp (-2 * z₂) := Real.exp_lt_exp.mpr (by linarith)
    nlinarith [mul_lt_mul_of_pos_left e hg]

/-- Griffiths Problem 2.27(b): an odd bound state exists when `g > 1/2`. -/
theorem odd_root_exists (g : ℝ) (hg : 1 / 2 < g) : ∃ z : ℝ, 0 < z ∧ ddOdd g z := by
  have hg0 : 0 < g := by linarith
  have hz0 : 0 < (2 * g - 1) / 4 := by
    apply div_pos
    · linarith
    · norm_num
  have hcont : ContinuousOn (fun z : ℝ => z - g * (1 - Real.exp (-2 * z)))
      (Set.Icc ((2 * g - 1) / 4) (2 * g + 1)) := by
    apply Continuous.continuousOn
    fun_prop
  have h0 : (2 * g - 1) / 4 - g * (1 - Real.exp (-2 * ((2 * g - 1) / 4))) < 0 := by
    have hE : Real.exp (-2 * ((2 * g - 1) / 4)) * Real.exp (2 * ((2 * g - 1) / 4)) = 1 := by
      rw [← Real.exp_add]
      simp
    have hle : 1 + 2 * ((2 * g - 1) / 4) ≤ Real.exp (2 * ((2 * g - 1) / 4)) :=
      by linarith [Real.add_one_le_exp (2 * ((2 * g - 1) / 4))]
    have hEpos : 0 < Real.exp (-2 * ((2 * g - 1) / 4)) := Real.exp_pos _
    have hprod : Real.exp (-2 * ((2 * g - 1) / 4)) * (1 + 2 * ((2 * g - 1) / 4)) ≤ 1 := by
      nlinarith
    set z := (2 * g - 1) / 4 with hzdef
    set E := Real.exp (-2 * z) with hEdef
    have hkey : (z - g * (1 - E)) * (1 + 2 * z) < 0 := by
      have h1 : g * (E * (1 + 2 * z)) ≤ g := by nlinarith
      have h2 : 0 < z * (2 * g - 1 - 2 * z) := mul_pos hz0 (by rw [hzdef]; linarith)
      nlinarith
    have hpos : 0 < 1 + 2 * z := by linarith
    nlinarith
  have hM : 0 ≤ (2 * g + 1) - g * (1 - Real.exp (-2 * (2 * g + 1))) := by
    have hE0 : 0 ≤ Real.exp (-2 * (2 * g + 1)) := (Real.exp_pos _).le
    nlinarith
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc (show (2 * g - 1) / 4 ≤ 2 * g + 1 by linarith)
    hcont ⟨h0.le, hM⟩
  have hfz' : z - g * (1 - Real.exp (-2 * z)) = 0 := hfz
  exact ⟨z, lt_of_lt_of_le hz0 hz.1, by unfold ddOdd; linarith⟩

/-- Griffiths Problem 2.27(b): no odd bound state when `g ≤ 1/2`, since `1 − e^{−2z} < 2z`
for `z > 0`. -/
theorem odd_root_none (g : ℝ) (hg : 0 < g) (hg2 : g ≤ 1 / 2) :
    ¬ ∃ z : ℝ, 0 < z ∧ ddOdd g z := by
  rintro ⟨z, hz, h⟩
  unfold ddOdd at h
  have hlt : -2 * z + 1 < Real.exp (-2 * z) := Real.add_one_lt_exp (by linarith)
  nlinarith [mul_lt_mul_of_pos_left hlt hg, mul_le_mul_of_nonneg_right hg2 (by linarith : (0:ℝ) ≤ 2 * z)]

/-- Griffiths Problem 2.27(b), `α = ħ²/(ma)`: the dimensionless strength is `g = 1`, and there
are (at least) two bound states: an even one and an odd one. -/
theorem two_bound_states_alpha_hbar_over_ma :
    (∃ z : ℝ, 0 < z ∧ ddEven 1 z) ∧ (∃ z : ℝ, 0 < z ∧ ddOdd 1 z) :=
  ⟨even_root_exists 1 one_pos, odd_root_exists 1 (by norm_num)⟩

/-- Griffiths Problem 2.27(b), `α = ħ²/(4ma)`: the dimensionless strength is `g = 1/4`, and
there is exactly one even bound state (positive root unique) and no odd bound state. -/
theorem one_bound_state_alpha_hbar_over_four_ma :
    (∃! z : ℝ, 0 < z ∧ ddEven (1 / 4) z) ∧ ¬ ∃ z : ℝ, 0 < z ∧ ddOdd (1 / 4) z := by
  refine ⟨?_, odd_root_none (1 / 4) (by norm_num) (by norm_num)⟩
  obtain ⟨z, hz, hE⟩ := even_root_exists (1 / 4) (by norm_num)
  refine ⟨z, ⟨hz, hE⟩, ?_⟩
  rintro y ⟨hy, hEy⟩
  exact even_root_unique (1 / 4) (by norm_num) y z hEy hE

/-- Dimensionless strength: `α = ħ²/(ma)` gives `g = mαa/ħ² = 1`. -/
lemma strength_of_alpha (ħ m α a : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (ha : a ≠ 0)
    (hα : α = ħ ^ 2 / (m * a)) : m * α * a / ħ ^ 2 = 1 := by
  rw [hα]
  field_simp

/-- Griffiths Problem 2.27(c) (statement only). As `a → 0` (α fixed), the even bound state has
`κ → 2mα/ħ²`, so `E → −2mα²/ħ²` (the single delta well of strength `2α`). The proof would
need the continuity of the unique positive root in `a`; recorded here as a statement. -/
def limitSmallA_statement : Prop :=
  ∀ (lam0 : ℝ) (κ : ℝ → ℝ), 0 < lam0 →
    (∀ a : ℝ, 0 < a → 0 < κ a ∧ κ a = lam0 * (1 + Real.exp (-2 * κ a * a))) →
      Tendsto κ (𝓝[>] 0) (𝓝 (2 * lam0))

/-- Griffiths Problem 2.27(c) (statement only). As `a → ∞`, the even bound state has
`κ → mα/ħ²`, the energy of the single delta well of strength `α` (the two wells decouple). -/
def limitLargeA_statement : Prop :=
  ∀ (lam0 : ℝ) (κ : ℝ → ℝ), 0 < lam0 →
    (∀ a : ℝ, 0 < a → 0 < κ a ∧ κ a = lam0 * (1 + Real.exp (-2 * κ a * a))) →
      Tendsto κ atTop (𝓝 lam0)

end Problem2_27

/-! ## Problem 2.28: transmission coefficient of the double delta well (statement only)

The matching conditions at `x = ±a` (continuity and the jump `ψ'(a⁺) − ψ'(a⁻) = −(2mα/ħ²)ψ(a)`)
for the ansatz `A e^{ikx} + B e^{−ikx}` (`x < −a`), `C e^{ikx} + D e^{−ikx}` (`|x| < a`),
`F e^{ikx}` (`x > a`) are recorded in `DoubleDeltaMatching`. The formula proved in the transfer
matrix calculation is `T = |F|²/|A|² = 1/(1 + 4β²(cos 2ka − β sin 2ka)²)` with
`β = mα/(ħ²k)`; it was checked numerically against a direct solve of the matching equations. -/
namespace Problem2_28

/-- Matching conditions for the double delta well (Eqs. 2.124 and 2.128 at `x = ±a`). -/
def DoubleDeltaMatching (ħ m α k a : ℝ) (A B C D F : ℂ) : Prop :=
  let lam0 : ℂ := 2 * (m : ℂ) * (α : ℂ) / (ħ : ℂ) ^ 2
  let dL (x : ℝ) : ℂ := A * (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (x : ℂ)))
    + B * (-(I * (k : ℂ)) * Complex.exp (-(I * (k : ℂ)) * (x : ℂ)))
  let dM (x : ℝ) : ℂ := C * (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (x : ℂ)))
    + D * (-(I * (k : ℂ)) * Complex.exp (-(I * (k : ℂ)) * (x : ℂ)))
  let dR (x : ℝ) : ℂ := F * (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (x : ℂ)))
  let vL (x : ℝ) : ℂ := planeWaves A B k x
  let vM (x : ℝ) : ℂ := planeWaves C D k x
  let vR (x : ℝ) : ℂ := F * Complex.exp (I * (k : ℂ) * (x : ℂ))
  vL (-a) = vM (-a) ∧ dM (-a) - dL (-a) = -lam0 * vM (-a) ∧
    vM a = vR a ∧ dR a - dM a = -lam0 * vR a

/-- Griffiths Problem 2.28 (statement only): for incident amplitude `A ≠ 0` (no wave incident
from the right, Eq. 2.139), the transmission coefficient is
`|F|²/|A|² = 1/(1 + 4β²(cos 2ka − β sin 2ka)²)`, `β = mα/(ħ²k)`. -/
def doubleDeltaTransmission_statement : Prop :=
  ∀ (ħ m α k a : ℝ) (A B C D F : ℂ), 0 < ħ → 0 < m → 0 < α → 0 < k → 0 < a → A ≠ 0 →
    DoubleDeltaMatching ħ m α k a A B C D F →
      Complex.normSq F / Complex.normSq A
        = 1 / (1 + 4 * (m * α / (ħ ^ 2 * k)) ^ 2
            * (Real.cos (2 * k * a) - (m * α / (ħ ^ 2 * k)) * Real.sin (2 * k * a)) ^ 2)

end Problem2_28


/-! ## Problem 2.24: the uncertainty principle for the bound state (Eq. 2.132)

Expectation values use the bound state `ψ = boundPsi B κ` with `B² = κ`, `κ = mα/ħ²`. The
momentum-squared expectation is `⟨p²⟩ = ħ² ∫ |ψ'|² dx`; this is the integration-by-parts form of
`−ħ² ∫ ψ* ψ'' dx` (the book's hint), valid because `ψ` is continuous and decays at infinity. -/

namespace Problem2_24

/-- The one-sided derivative of the bound state: `ψ' = Bκ e^{κx}` for `x ≤ 0` and
`ψ' = −Bκ e^{−κx}` for `x > 0` (Griffiths Eq. 2.125 and the jump in Eq. 2.127). -/
def boundDeriv (B κ : ℝ) (x : ℝ) : ℂ :=
  ((B * κ * (if x ≤ 0 then Real.exp (κ * x) else -Real.exp (-κ * x)) : ℝ) : ℂ)

/-- `ψ` is even: `ψ(−x) = ψ(x)`. -/
lemma boundPsi_even (B κ x : ℝ) : boundPsi B κ (-x) = boundPsi B κ x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h1 : ¬ (-x ≤ 0) := not_le.mpr (by linarith)
    simp only [boundPsi, if_pos hx.le, if_neg h1, show -κ * -x = κ * x by ring]
  · subst hx
    simp [boundPsi]
  · have h1 : ¬ (x ≤ 0) := not_le.mpr hx
    simp only [boundPsi, if_pos (by linarith : -x ≤ 0), if_neg h1,
      show κ * -x = -κ * x by ring]

/-- `ψ'` is odd for `x ≠ 0`: `ψ'(−x) = −ψ'(x)`. -/
lemma boundDeriv_odd (B κ x : ℝ) (hx : x ≠ 0) : boundDeriv B κ (-x) = -boundDeriv B κ x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : ¬ (-x ≤ 0) := not_le.mpr (by linarith)
    simp only [boundDeriv, if_pos h.le, if_neg h1, show -κ * -x = κ * x by ring]
    push_cast
    ring
  · have h1 : ¬ (x ≤ 0) := not_le.mpr h
    simp only [boundDeriv, if_pos (by linarith : -x ≤ 0), if_neg h1,
      show κ * -x = -κ * x by ring]
    push_cast
    ring

/-- `|ψ(x)|² = B² e^{−2κ|x|}` for all `x` (Eq. 2.132). -/
lemma normSq_boundPsi_abs (B κ x : ℝ) :
    Complex.normSq (boundPsi B κ x) = B * B * Real.exp (-(2 * κ * |x|)) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [normSq_boundPsi_Iic B κ hx, abs_of_nonpos hx, show 2 * κ * x = -(2 * κ * -x) by ring]
  · rw [normSq_boundPsi_Ioi B κ hx, abs_of_pos hx, show -2 * κ * x = -(2 * κ * x) by ring]

/-- `|ψ'(x)|² = κ² |ψ(x)|²` for all `x`. -/
lemma normSq_boundDeriv_eq (B κ x : ℝ) :
    Complex.normSq (boundDeriv B κ x) = κ ^ 2 * Complex.normSq (boundPsi B κ x) := by
  rcases le_or_gt x 0 with hx | hx
  · have h2 : Real.exp (2 * κ * x) = Real.exp (κ * x) * Real.exp (κ * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [normSq_boundPsi_Iic B κ hx, boundDeriv, if_pos hx, Complex.normSq_ofReal, h2]
    ring
  · have h1 : ¬ (x ≤ 0) := not_le.mpr hx
    have h2 : Real.exp (-2 * κ * x) = Real.exp (-κ * x) * Real.exp (-κ * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [normSq_boundPsi_Ioi B κ hx, boundDeriv, if_neg h1, Complex.normSq_ofReal, h2]
    ring

lemma int_pow_exp_Ioi (n : ℕ) (c : ℝ) (hc : 0 < c) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(c * x)) = (n.factorial : ℝ) / c ^ (n + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := ((n + 1 : ℕ) : ℝ)) (r := c)
    (by positivity) hc
  have hfun : (fun t : ℝ => t ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-(c * t)))
      = fun t : ℝ => t ^ n * Real.exp (-(c * t)) := by
    funext t
    rw [show ((n + 1 : ℕ) : ℝ) - 1 = ((n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hfun] at h
  rw [h, Real.rpow_natCast, show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial]
  ring

/-- Normalisation (Eq. 2.131), for any `B` with `B² = κ`: `∫ |ψ|² dx = 1`. -/
lemma integral_normSq_boundPsi (B κ : ℝ) (hκ : 0 < κ) (hBB : B * B = κ) :
    ∫ x, Complex.normSq (boundPsi B κ x) = 1 := by
  have h1 : (fun x : ℝ => Complex.normSq (boundPsi B κ x))
      = fun x : ℝ => B * B * Real.exp (-(2 * κ * |x|)) := funext (normSq_boundPsi_abs B κ)
  rw [h1, integral_comp_abs (f := fun t : ℝ => B * B * Real.exp (-(2 * κ * t))),
    MeasureTheory.integral_const_mul]
  have hI := int_pow_exp_Ioi 0 (2 * κ) (by linarith)
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at hI
  rw [hI, hBB]
  field_simp

/-- Griffiths Problem 2.24: `⟨x²⟩ = ∫ x² |ψ|² dx = 1/(2κ²)`. -/
theorem bound_second_moment (B κ : ℝ) (hκ : 0 < κ) (hBB : B * B = κ) :
    ∫ x, x ^ 2 * Complex.normSq (boundPsi B κ x) = 1 / (2 * κ ^ 2) := by
  have h1 : (fun x : ℝ => x ^ 2 * Complex.normSq (boundPsi B κ x))
      = fun x : ℝ => B * B * (|x| ^ 2 * Real.exp (-(2 * κ * |x|))) := by
    funext x
    rw [normSq_boundPsi_abs, sq_abs]
    ring
  rw [h1, integral_comp_abs (f := fun t : ℝ => B * B * (t ^ 2 * Real.exp (-(2 * κ * t)))),
    MeasureTheory.integral_const_mul]
  have hI := int_pow_exp_Ioi 2 (2 * κ) (by linarith)
  rw [hI, hBB]
  have hκ0 : κ ≠ 0 := hκ.ne'
  norm_num [Nat.factorial]
  field_simp <;> ring

/-- Griffiths Problem 2.24: `⟨x⟩ = ∫ x |ψ|² dx = 0` (the density is even, `x` is odd). -/
theorem bound_mean_x (B κ : ℝ) : ∫ x, x * Complex.normSq (boundPsi B κ x) = 0 := by
  have hodd : ∀ x : ℝ, (-x) * Complex.normSq (boundPsi B κ (-x))
      = -(x * Complex.normSq (boundPsi B κ x)) := by
    intro x
    rw [boundPsi_even]
    ring
  have h2 : ∫ x, (-x) * Complex.normSq (boundPsi B κ (-x))
      = -∫ x, x * Complex.normSq (boundPsi B κ x) := by
    rw [← MeasureTheory.integral_neg]
    congr 1
    funext x
    exact hodd x
  have h3 := integral_neg_eq_self (fun x : ℝ => x * Complex.normSq (boundPsi B κ x))
    MeasureTheory.volume
  have h4 : ∫ x, (-x) * Complex.normSq (boundPsi B κ (-x))
      = ∫ x, x * Complex.normSq (boundPsi B κ x) := h3
  linarith

/-- Griffiths Problem 2.24: `⟨p⟩ = ∫ ψ* (−iħ ∂ₓ) ψ` reduces to `∫ ψ* ψ'` (up to `−iħ`), which
vanishes because `ψ* ψ'` is odd. We state `∫ ψ* ψ' dx = 0`. -/
theorem bound_mean_p (B κ : ℝ) :
    ∫ x, (starRingEnd ℂ) (boundPsi B κ x) * boundDeriv B κ x = 0 := by
  have h0 : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), x ≠ 0 := by
    have : (MeasureTheory.volume : MeasureTheory.Measure ℝ) ({0} : Set ℝ) = 0 :=
      Real.volume_singleton
    rw [MeasureTheory.ae_iff]
    simpa using this
  have hae : (fun x : ℝ => (starRingEnd ℂ) (boundPsi B κ (-x)) * boundDeriv B κ (-x))
      =ᵐ[MeasureTheory.volume]
        (fun x : ℝ => -((starRingEnd ℂ) (boundPsi B κ x) * boundDeriv B κ x)) := by
    filter_upwards [h0] with x hx
    rw [boundPsi_even, boundDeriv_odd B κ x hx]
    ring
  have h2 : ∫ x, (starRingEnd ℂ) (boundPsi B κ (-x)) * boundDeriv B κ (-x)
      = -∫ x, (starRingEnd ℂ) (boundPsi B κ x) * boundDeriv B κ x := by
    rw [← MeasureTheory.integral_neg]
    exact MeasureTheory.integral_congr_ae hae
  have h3 := integral_neg_eq_self
    (fun x : ℝ => (starRingEnd ℂ) (boundPsi B κ x) * boundDeriv B κ x) MeasureTheory.volume
  have h4 : ∫ x, (starRingEnd ℂ) (boundPsi B κ (-x)) * boundDeriv B κ (-x)
      = ∫ x, (starRingEnd ℂ) (boundPsi B κ x) * boundDeriv B κ x := h3
  linear_combination (1 / 2 : ℂ) * (h2 - h4)

/-- Griffiths Problem 2.24 (hint): `⟨p²⟩ = ħ² ∫ |ψ'|² dx = ħ² κ²`. -/
theorem bound_p2 (B κ : ℝ) (hκ : 0 < κ) (hBB : B * B = κ) :
    ∫ x, Complex.normSq (boundDeriv B κ x) = κ ^ 2 := by
  have h1 : (fun x : ℝ => Complex.normSq (boundDeriv B κ x))
      = fun x : ℝ => κ ^ 2 * Complex.normSq (boundPsi B κ x) := funext (normSq_boundDeriv_eq B κ)
  rw [h1, MeasureTheory.integral_const_mul, integral_normSq_boundPsi B κ hκ hBB, mul_one]

/-- Griffiths Problem 2.24: with `⟨x⟩ = ⟨p⟩ = 0`, `σ_x = √⟨x²⟩` and `σ_p = √⟨p²⟩`, and the
uncertainty principle `σ_x σ_p ≥ ħ/2` holds (in fact `σ_x σ_p = ħ/√2`). -/
theorem uncertainty_bound_state (ħ B κ : ℝ) (hħ : 0 < ħ) (hκ : 0 < κ) (hBB : B * B = κ) :
    ħ / 2 ≤ Real.sqrt (∫ x, x ^ 2 * Complex.normSq (boundPsi B κ x))
      * Real.sqrt (ħ ^ 2 * ∫ x, Complex.normSq (boundDeriv B κ x)) := by
  rw [bound_second_moment B κ hκ hBB, bound_p2 B κ hκ hBB,
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / (2 * κ ^ 2))]
  have hval : 1 / (2 * κ ^ 2) * (ħ ^ 2 * κ ^ 2) = ħ ^ 2 / 2 := by
    field_simp
  rw [hval]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ ħ ^ 2 / 2 by positivity)
  have hs0 := Real.sqrt_nonneg (ħ ^ 2 / 2)
  nlinarith

end Problem2_24


end Griffiths.Ch2
