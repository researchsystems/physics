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

end Griffiths.Ch2
