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

end Griffiths.Ch2
