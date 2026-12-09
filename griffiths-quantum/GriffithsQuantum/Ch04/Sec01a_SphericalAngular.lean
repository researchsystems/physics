import Mathlib
import GriffithsQuantum.Core.Hilbert

/-!
# Griffiths & Schroeter §4.1a: the Schrödinger equation in 3D, spherical coordinates, angular equation

Source: D. J. Griffiths & D. F. Schroeter, *Introduction to Quantum Mechanics* (3rd ed.), §4.1,
book pp. 131–136 (PDF pp. 139–144), Eqs. (4.1)–(4.9), (4.13)–(4.17), (4.18)–(4.24), (4.27)–(4.33),
Table 4.1 (first Legendre polynomials) and Problems 4.1–4.4 (book pp. 132, 134, 137).

Contents:
* Cartesian operators `∂ₓ, ∂_y, ∂_z`, Laplacian (4.5), momenta (4.2)–(4.3), the 3D Schrödinger
  equation (4.4), normalisation (4.6), stationary states (4.7) and the time-independent equation (4.8).
* Spherical Laplacian (4.13), separation of variables (4.15)–(4.17), angular equation (4.18).
* The azimuthal equation and quantisation of `m` (4.21)–(4.24), and the count (4.29).
* Legendre polynomials via the Rodrigues formula (4.28), associated Legendre functions (4.27),
  spherical harmonics (4.32) and orthonormality (4.33).
* Problems 4.1 (commutators, Ehrenfest, uncertainty), 4.2 (cubical box), 4.3 (two potentials
  for which a given Gaussian/exponential is a stationary state), 4.4 (explicit `Y₀⁰` and `Y₂¹`).

Not in this unit: §4.1.3 (radial equation, Eqs. 4.35–4.38) and Problems 4.5–4.8.

Items that need Mathlib infrastructure not available here (3D change of variables, Legendre ODE
for general `ℓ`, the full infinite-range integrals, Ehrenfest's theorem in 3D) are stated as
`…_statement : Prop` definitions and are recorded as `statement` in the coverage report.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Griffiths.Ch4

/-! ## 1. Cartesian derivatives, Laplacian and the 3D Schrödinger equation (Eqs. 4.1–4.9) -/

/-- Partial derivative `∂/∂x` of a function of `(x, y, z)`. -/
def dX (f : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ := fun x y z => deriv (fun s => f s y z) x

/-- Partial derivative `∂/∂y`. -/
def dY (f : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ := fun x y z => deriv (fun s => f x s z) y

/-- Partial derivative `∂/∂z`. -/
def dZ (f : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ := fun x y z => deriv (fun s => f x y s) z

/-- Griffiths Eq. (4.5): the Cartesian Laplacian `∇² = ∂²/∂x² + ∂²/∂y² + ∂²/∂z²`. -/
def lap3 (f : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ :=
  fun x y z => dX (dX f) x y z + dY (dY f) x y z + dZ (dZ f) x y z

/-- Griffiths Eq. (4.2)–(4.3): `p_x = -iħ ∂/∂x`. -/
def pX (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ := fun x y z => -I * (ħ : ℂ) * dX f x y z

/-- Griffiths Eq. (4.2)–(4.3): `p_y = -iħ ∂/∂y`. -/
def pY (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ := fun x y z => -I * (ħ : ℂ) * dY f x y z

/-- Griffiths Eq. (4.2)–(4.3): `p_z = -iħ ∂/∂z`. -/
def pZ (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ := fun x y z => -I * (ħ : ℂ) * dZ f x y z

/-- The position operator `x̂`: multiplication by `x`. -/
def rX (f : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ := fun x y z => (x : ℂ) * f x y z

/-- The position operator `ŷ`: multiplication by `y`. -/
def rY (f : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ := fun x y z => (y : ℂ) * f x y z

/-- The position operator `ẑ`: multiplication by `z`. -/
def rZ (f : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℂ := fun x y z => (z : ℂ) * f x y z

/-- Commutator `[A, B] f = A(Bf) − B(Af)` of two operators on functions of `(x, y, z)`. -/
def comm3 (A B : (ℝ → ℝ → ℝ → ℂ) → ℝ → ℝ → ℝ → ℂ) (f : ℝ → ℝ → ℝ → ℂ) :
    ℝ → ℝ → ℝ → ℂ :=
  fun x y z => A (B f) x y z - B (A f) x y z

/-- Griffiths Eq. (4.1) and (4.4): the three-dimensional time-dependent Schrödinger equation
`iħ ∂Ψ/∂t = −(ħ²/2m) ∇²Ψ + VΨ` for `Ψ(x, y, z, t)` with potential `V(x, y, z)`. -/
def TDSE3 (ħ m : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∀ x y z t : ℝ, I * (ħ : ℂ) * deriv (fun s => Ψ x y z s) t =
    -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * lap3 (fun a b c => Ψ a b c t) x y z
      + (V x y z : ℂ) * Ψ x y z t

/-- Griffiths Eq. (4.6): `∫ |ψ|² d³r = 1` over all space (Lebesgue measure on `ℝ × ℝ × ℝ`). -/
def Normalized3 (ψ : ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∫ p : ℝ × ℝ × ℝ, ‖ψ p.1 p.2.1 p.2.2‖ ^ 2 = 1

/-- Griffiths Eq. (4.7): the stationary state `Ψₙ(r, t) = ψₙ(r) e^{−iEₙt/ħ}`. -/
def stationary3 (ħ E : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) : ℝ → ℝ → ℝ → ℝ → ℂ :=
  fun x y z t => ψ x y z * Complex.exp (-I * (E : ℂ) * (t : ℂ) / (ħ : ℂ))

/-- Griffiths Eq. (4.8): the time-independent Schrödinger equation in 3D,
`−(ħ²/2m) ∇²ψ + Vψ = Eψ`. -/
def TISE3 (ħ m : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (E : ℝ) : Prop :=
  ∀ x y z : ℝ, -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * lap3 ψ x y z + (V x y z : ℂ) * ψ x y z
    = (E : ℂ) * ψ x y z

/-- Griffiths Eq. (4.9): the general solution `Ψ(r, t) = Σₙ cₙ ψₙ(r) e^{−iEₙt/ħ}`. The series is
infinite, so it is taken as a `tsum`; convergence is not part of the definition. -/
def expansion3 (ħ : ℝ) (c : ℕ → ℂ) (ψ : ℕ → ℝ → ℝ → ℝ → ℂ) (E : ℕ → ℝ)
    (x y z t : ℝ) : ℂ :=
  ∑' n, c n * stationary3 ħ (E n) (ψ n) x y z t

/-- Griffiths Eq. (4.9), statement only: a summable expansion of solutions of (4.8) solves (4.4).
The proof needs term-by-term differentiation of the series and C² regularity of each `ψₙ`. -/
def expansion3_solves_statement : Prop :=
  ∀ (ħ m : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (c : ℕ → ℂ) (ψ : ℕ → ℝ → ℝ → ℝ → ℂ) (E : ℕ → ℝ),
    (∀ n, TISE3 ħ m V (ψ n) (E n)) →
    TDSE3 ħ m V (expansion3 ħ c (fun n => ψ n) E)

/-! ### Lemmas on the Cartesian operators -/

lemma dX_mul_const (f : ℝ → ℝ → ℝ → ℂ) (k : ℂ) :
    dX (fun a b c => f a b c * k) = fun a b c => dX f a b c * k := by
  funext a b c
  simp only [dX, deriv_mul_const_field]

lemma dY_mul_const (f : ℝ → ℝ → ℝ → ℂ) (k : ℂ) :
    dY (fun a b c => f a b c * k) = fun a b c => dY f a b c * k := by
  funext a b c
  simp only [dY, deriv_mul_const_field]

lemma dZ_mul_const (f : ℝ → ℝ → ℝ → ℂ) (k : ℂ) :
    dZ (fun a b c => f a b c * k) = fun a b c => dZ f a b c * k := by
  funext a b c
  simp only [dZ, deriv_mul_const_field]

lemma lap3_mul_const (f : ℝ → ℝ → ℝ → ℂ) (k : ℂ) :
    lap3 (fun a b c => f a b c * k) = fun x y z => lap3 f x y z * k := by
  funext x y z
  simp only [lap3, dX_mul_const, dY_mul_const, dZ_mul_const]
  ring

/-- The derivative of `e^{−iEt/ħ}` in `t`. -/
lemma deriv_phase (ħ E t : ℝ) :
    deriv (fun s : ℝ => Complex.exp (-I * (E : ℂ) * (s : ℂ) / (ħ : ℂ)))  t
      = Complex.exp (-I * (E : ℂ) * (t : ℂ) / (ħ : ℂ)) * (-I * (E : ℂ) / (ħ : ℂ)) := by
  apply HasDerivAt.deriv
  have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have h1 := ((h0.const_mul (-I * (E : ℂ))).div_const (ħ : ℂ)).cexp
  convert h1 using 1
  ring

/-- Griffiths Eq. (4.7) ⇒ (4.4): if `ψ` solves the time-independent equation (4.8) with energy `E`,
then `ψ(r) e^{−iEt/ħ}` solves the time-dependent equation (4.4). -/
theorem stationary3_solves_TDSE {ħ m E : ℝ} (hħ : ħ ≠ 0) {V : ℝ → ℝ → ℝ → ℝ}
    {ψ : ℝ → ℝ → ℝ → ℂ} (hψ : TISE3 ħ m V ψ E) :
    TDSE3 ħ m V (stationary3 ħ E ψ) := by
  intro x y z t
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hL : deriv (fun s : ℝ => ψ x y z * Complex.exp (-I * (E : ℂ) * (s : ℂ) / (ħ : ℂ))) t
      = ψ x y z * (Complex.exp (-I * (E : ℂ) * (t : ℂ) / (ħ : ℂ)) * (-I * (E : ℂ) / (ħ : ℂ))) := by
    rw [deriv_const_mul_field']
    dsimp only
    rw [deriv_phase ħ E t]
  have hR : lap3 (fun a b c => stationary3 ħ E ψ a b c t) x y z
      = lap3 ψ x y z * Complex.exp (-I * (E : ℂ) * (t : ℂ) / (ħ : ℂ)) := by
    simp only [stationary3]
    rw [lap3_mul_const]
  have hk := hψ x y z
  have hII : I * (ħ : ℂ) * (-I * (E : ℂ) / (ħ : ℂ)) = (E : ℂ) := by
    have h' : I * (ħ : ℂ) * (-I * (E : ℂ) / (ħ : ℂ)) = -(I * I) * (E : ℂ) := by
      field_simp
    rw [h', Complex.I_mul_I]
    ring
  simp only [stationary3] at hR ⊢
  rw [hL, hR]
  linear_combination (ψ x y z * Complex.exp (-I * (E : ℂ) * (t : ℂ) / (ħ : ℂ))) * hII
    - (Complex.exp (-I * (E : ℂ) * (t : ℂ) / (ħ : ℂ))) * hk

/-! ## 2. Spherical Laplacian and separation of variables (Eqs. 4.13–4.18) -/

/-- The spherical-coordinate Laplacian of Griffiths Eq. (4.13), applied to a function `f(r, θ, φ)`
(the expression on the left of Eq. (4.14)):
`(1/r²) ∂_r(r² ∂_r f) + (1/(r² sin θ)) ∂_θ(sin θ ∂_θ f) + (1/(r² sin²θ)) ∂²_φ f`. -/
def lapSph (f : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  1 / (r : ℂ) ^ 2 * deriv (fun s : ℝ => (s : ℂ) ^ 2 * deriv (fun u => f u θ φ) s) r
  + 1 / ((r : ℂ) ^ 2 * (Real.sin θ : ℂ)) *
      deriv (fun t : ℝ => (Real.sin t : ℂ) * deriv (fun u => f r u φ) t) θ
  + 1 / ((r : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) *
      deriv (fun p : ℝ => deriv (fun q => f r θ q) p) φ

/-- Griffiths Eq. (4.13), statement only: for a C² function `F(x, y, z)`, the Cartesian Laplacian
at `(r sin θ cos φ, r sin θ sin φ, r cos θ)` equals the spherical expression applied to
`ψ(r, θ, φ) = F(r sin θ cos φ, r sin θ sin φ, r cos θ)`. The proof is the chain rule for the
change of variables and is not formalised here. -/
def sphericalLaplacian_statement : Prop :=
  ∀ F : ℝ → ℝ → ℝ → ℂ, ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) →
    ∀ r θ φ : ℝ, 0 < r → 0 < θ → θ < Real.pi →
      lapSph (fun a b c => F (a * Real.sin b * Real.cos c) (a * Real.sin b * Real.sin c)
          (a * Real.cos b)) r θ φ
        = lap3 F (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) (r * Real.cos θ)

/-- Griffiths Eq. (4.14): the time-independent Schrödinger equation in spherical coordinates for a
central potential, on `r > 0`, `0 < θ < π`. -/
def sphericalTISE (ħ m : ℝ) (V : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (E : ℝ) : Prop :=
  ∀ r θ φ : ℝ, 0 < r → 0 < θ → θ < Real.pi →
    -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * lapSph ψ r θ φ + (V r : ℂ) * ψ r θ φ
      = (E : ℂ) * ψ r θ φ

lemma deriv_radial_const_mul (R : ℝ → ℂ) (c : ℂ) (r : ℝ) :
    deriv (fun s : ℝ => (s : ℂ) ^ 2 * deriv (fun u => R u * c) s) r
      = deriv (fun s : ℝ => (s : ℂ) ^ 2 * deriv R s) r * c := by
  have h : (fun s : ℝ => (s : ℂ) ^ 2 * deriv (fun u => R u * c) s)
      = fun s : ℝ => ((s : ℂ) ^ 2 * deriv R s) * c := by
    funext s
    rw [deriv_mul_const_field]
    ring
  rw [h, deriv_mul_const_field]

lemma deriv_theta_const_mul (c : ℂ) (Y : ℝ → ℝ → ℂ) (φ θ : ℝ) :
    deriv (fun t : ℝ => (Real.sin t : ℂ) * deriv (fun u => c * Y u φ) t) θ
      = c * deriv (fun t : ℝ => (Real.sin t : ℂ) * deriv (fun u => Y u φ) t) θ := by
  have h : (fun t : ℝ => (Real.sin t : ℂ) * deriv (fun u => c * Y u φ) t)
      = fun t => c * ((Real.sin t : ℂ) * deriv (fun u => Y u φ) t) := by
    funext t
    rw [deriv_const_mul_field']
    ring
  rw [h, deriv_const_mul_field']

lemma deriv_phi_const_mul (c : ℂ) (Y : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    deriv (fun p : ℝ => deriv (fun q => c * Y θ q) p) φ
      = c * deriv (fun p : ℝ => deriv (fun q => Y θ q) p) φ := by
  have h : (fun p : ℝ => deriv (fun q => c * Y θ q) p)
      = fun p => c * deriv (fun q => Y θ q) p := by
    funext p
    rw [deriv_const_mul_field']
  rw [h, deriv_const_mul_field']

/-- Griffiths Eqs. (4.15)–(4.17): separation of variables `ψ = R(r) Y(θ, φ)`. If the radial
function satisfies Eq. (4.16) with separation constant `L = ℓ(ℓ+1)` and the angular function
satisfies Eq. (4.17) with the same constant, then `ψ = RY` solves the spherical equation (4.14)
with potential `V(r)` and energy `E`. -/
theorem separation_radial_angular {ħ m E L : ℝ} {V : ℝ → ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
    {r θ φ : ℝ} (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) {R : ℝ → ℂ} {Y : ℝ → ℝ → ℂ}
    (hR : R r ≠ 0) (hY : Y θ φ ≠ 0)
    (hrad : 1 / R r * deriv (fun s : ℝ => (s : ℂ) ^ 2 * deriv R s) r
        - 2 * (m : ℂ) * (r : ℂ) ^ 2 / (ħ : ℂ) ^ 2 * ((V r : ℂ) - E) = (L : ℂ))
    (hang : 1 / Y θ φ * (1 / (Real.sin θ : ℂ) *
        deriv (fun t : ℝ => (Real.sin t : ℂ) * deriv (fun u => Y u φ) t) θ
        + 1 / (Real.sin θ : ℂ) ^ 2 * deriv (fun p : ℝ => deriv (fun q => Y θ q) p) φ)
        = -(L : ℂ)) :
    -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * lapSph (fun a b c => R a * Y b c) r θ φ
      + (V r : ℂ) * (R r * Y θ φ) = (E : ℂ) * (R r * Y θ φ) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hsc : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hsin
  have hlap : lapSph (fun a b c => R a * Y b c) r θ φ
      = 1 / (r : ℂ) ^ 2 * (deriv (fun s : ℝ => (s : ℂ) ^ 2 * deriv R s) r * Y θ φ)
        + R r / (r : ℂ) ^ 2 * (1 / (Real.sin θ : ℂ) *
            deriv (fun t : ℝ => (Real.sin t : ℂ) * deriv (fun u => Y u φ) t) θ
            + 1 / (Real.sin θ : ℂ) ^ 2 * deriv (fun p : ℝ => deriv (fun q => Y θ q) p) φ) := by
    unfold lapSph
    simp only [deriv_radial_const_mul, deriv_theta_const_mul, deriv_phi_const_mul]
    ring
  have hS : 1 / (Real.sin θ : ℂ) *
        deriv (fun t : ℝ => (Real.sin t : ℂ) * deriv (fun u => Y u φ) t) θ
        + 1 / (Real.sin θ : ℂ) ^ 2 * deriv (fun p : ℝ => deriv (fun q => Y θ q) p) φ
      = -(L : ℂ) * Y θ φ := by
    have hYc : Y θ φ ≠ 0 := hY
    calc _ = Y θ φ * (1 / Y θ φ * (1 / (Real.sin θ : ℂ) *
            deriv (fun t : ℝ => (Real.sin t : ℂ) * deriv (fun u => Y u φ) t) θ
            + 1 / (Real.sin θ : ℂ) ^ 2 * deriv (fun p : ℝ => deriv (fun q => Y θ q) p) φ)) := by
          field_simp
      _ = Y θ φ * (-(L : ℂ)) := by rw [hang]
      _ = -(L : ℂ) * Y θ φ := by ring
  have hD : deriv (fun s : ℝ => (s : ℂ) ^ 2 * deriv R s) r
      = R r * ((L : ℂ) + 2 * (m : ℂ) * (r : ℂ) ^ 2 / (ħ : ℂ) ^ 2 * ((V r : ℂ) - E)) := by
    have h1 : 1 / R r * deriv (fun s : ℝ => (s : ℂ) ^ 2 * deriv R s) r
        = (L : ℂ) + 2 * (m : ℂ) * (r : ℂ) ^ 2 / (ħ : ℂ) ^ 2 * ((V r : ℂ) - E) := by
      linear_combination hrad
    calc _ = R r * (1 / R r * deriv (fun s : ℝ => (s : ℂ) ^ 2 * deriv R s) r) := by
          field_simp
      _ = _ := by rw [h1]
  rw [hlap, hD, hS]
  field_simp
  ring

/-- Griffiths Eq. (4.18): multiplying Eq. (4.17) by `sin² θ` gives
`sin θ ∂_θ(sin θ ∂_θ Y) + ∂²_φ Y = −ℓ(ℓ+1) sin² θ Y`. -/
theorem angular_eq_4_18 {L θ φ : ℝ} {Y : ℝ → ℝ → ℂ} (hsin : Real.sin θ ≠ 0)
    (hS : 1 / (Real.sin θ : ℂ) *
        deriv (fun t : ℝ => (Real.sin t : ℂ) * deriv (fun u => Y u φ) t) θ
        + 1 / (Real.sin θ : ℂ) ^ 2 * deriv (fun p : ℝ => deriv (fun q => Y θ q) p) φ
      = -(L : ℂ) * Y θ φ) :
    (Real.sin θ : ℂ) * deriv (fun t : ℝ => (Real.sin t : ℂ) * deriv (fun u => Y u φ) t) θ
      + deriv (fun p : ℝ => deriv (fun q => Y θ q) p) φ
      = -(L : ℂ) * (Real.sin θ : ℂ) ^ 2 * Y θ φ := by
  have hsc : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hsin
  calc _ = (Real.sin θ : ℂ) ^ 2 * (1 / (Real.sin θ : ℂ) *
        deriv (fun t : ℝ => (Real.sin t : ℂ) * deriv (fun u => Y u φ) t) θ
        + 1 / (Real.sin θ : ℂ) ^ 2 * deriv (fun p : ℝ => deriv (fun q => Y θ q) p) φ) := by
        field_simp
    _ = (Real.sin θ : ℂ) ^ 2 * (-(L : ℂ) * Y θ φ) := by rw [hS]
    _ = _ := by ring

/-! ## 3. Azimuthal equation and quantisation of `m` (Eqs. 4.19–4.24) -/

/-- Griffiths Eq. (4.22): `Φ(φ) = e^{imφ}` satisfies `d²Φ/dφ² = −m² Φ` (Eq. 4.21). -/
theorem phi_exp_solves (m : ℂ) (φ : ℝ) :
    deriv (fun p : ℝ => deriv (fun q : ℝ => Complex.exp (I * m * (q : ℂ))) p) φ
      = -m ^ 2 * Complex.exp (I * m * (φ : ℂ)) := by
  have hd : ∀ q : ℝ, HasDerivAt (fun q : ℝ => Complex.exp (I * m * (q : ℂ)))
      (Complex.exp (I * m * (q : ℂ)) * (I * m)) q := by
    intro q
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 q := by
      simpa using (hasDerivAt_id' q).ofReal_comp
    have h1 := (h0.const_mul (I * m)).cexp
    convert h1 using 1
    ring
  have hfun : (fun q : ℝ => deriv (fun q : ℝ => Complex.exp (I * m * (q : ℂ))) q)
      = fun q : ℝ => Complex.exp (I * m * (q : ℂ)) * (I * m) := by
    funext q
    exact (hd q).deriv
  rw [hfun]
  have h2 := (hd φ).mul_const (I * m)
  rw [h2.deriv]
  linear_combination (Complex.exp (I * m * (φ : ℂ)) * m ^ 2) * Complex.I_sq

/-- Griffiths Eqs. (4.23)–(4.24): if `Φ(φ) = e^{imφ}` is single-valued (`Φ(φ + 2π) = Φ(φ)`) then
`m` is an integer. -/
theorem m_integer_of_periodic (m : ℂ)
    (h : ∀ φ : ℝ, Complex.exp (I * m * ((φ + 2 * Real.pi : ℝ) : ℂ))
      = Complex.exp (I * m * (φ : ℂ))) :
    ∃ n : ℤ, m = n := by
  have h0 := h 0
  have h1 : Complex.exp (I * m * (2 * Real.pi : ℝ)) = 1 := by
    simpa using h0
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  refine ⟨n, ?_⟩
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) I_ne_zero
  apply mul_right_cancel₀ hpi
  push_cast at hn
  linear_combination hn

/-- Griffiths Eq. (4.29): for given `ℓ` the allowed values `m = −ℓ, …, ℓ` number `2ℓ + 1`. -/
theorem allowed_m_count (ℓ : ℕ) : (Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)).card = 2 * ℓ + 1 := by
  simp only [Int.card_Icc]
  omega

/-! ## 4. Legendre polynomials and associated Legendre functions (Eqs. 4.27–4.28, Table 4.1) -/

/-- Griffiths Eq. (4.28), the Rodrigues formula
`P_ℓ(x) = (1/(2^ℓ ℓ!)) (d/dx)^ℓ (x² − 1)^ℓ`. -/
def legendreP (ℓ : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv ℓ (fun t : ℝ => (t ^ 2 - 1) ^ ℓ) x / (2 ^ ℓ * (ℓ.factorial : ℝ))

/-- Griffiths Eq. (4.27): the associated Legendre function
`P_ℓ^m(x) = (−1)^m (1 − x²)^{m/2} (d/dx)^m P_ℓ(x)` for `m ≥ 0`. -/
def assocLegendre (ℓ m : ℕ) (x : ℝ) : ℝ :=
  (-1) ^ m * (1 - x ^ 2) ^ ((m : ℝ) / 2) * iteratedDeriv m (legendreP ℓ) x

/-- Table 4.1: `P₀(x) = 1`. -/
theorem legendreP_zero (x : ℝ) : legendreP 0 x = 1 := by
  simp [legendreP]

/-- Table 4.1: `P₁(x) = x`. -/
theorem legendreP_one (x : ℝ) : legendreP 1 x = x := by
  have hp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t ^ 2 - 1) ^ 1) (2 * t) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).sub_const 1
    simpa using h2
  unfold legendreP
  rw [iteratedDeriv_one, (funext fun t => (hp t).deriv : deriv (fun t : ℝ => (t ^ 2 - 1) ^ 1) = _)]
  norm_num

/-- Auxiliary: `d/dt (t² − 1)² = 4t(t² − 1)`. -/
lemma hasDerivAt_sq_sub_one_sq (t : ℝ) :
    HasDerivAt (fun t : ℝ => (t ^ 2 - 1) ^ 2) (4 * t * (t ^ 2 - 1)) t := by
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const 1
  have h3 := h2.mul h2
  convert h3 using 1
  · funext y
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Griffiths Eq. (4.28) example: `P₂(x) = (3x² − 1)/2`. -/
theorem legendreP_two (x : ℝ) : legendreP 2 x = (3 * x ^ 2 - 1) / 2 := by
  have h1 : deriv (fun t : ℝ => (t ^ 2 - 1) ^ 2) = fun t => 4 * t * (t ^ 2 - 1) :=
    funext fun t => (hasDerivAt_sq_sub_one_sq t).deriv
  have h2 : ∀ y : ℝ, deriv (fun t : ℝ => 4 * t * (t ^ 2 - 1)) y = 12 * y ^ 2 - 4 := by
    intro y
    have h4 : HasDerivAt (fun t : ℝ => 4 * t * (t ^ 2 - 1)) (12 * y ^ 2 - 4) y := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y).sub_const 1
      have hm := ((hasDerivAt_id' y).const_mul (4 : ℝ)).mul hp
      convert hm using 1
      simp only [Pi.mul_apply, mul_one]
      ring
    exact h4.deriv
  have hi : iteratedDeriv 2 (fun t : ℝ => (t ^ 2 - 1) ^ 2) x = 12 * x ^ 2 - 4 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]
  unfold legendreP
  rw [hi, show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]]
  ring

/-- Table 4.1 (functional form): `P₂(x) = (3x² − 1)/2` as a function. -/
lemma legendreP_two_fun : legendreP 2 = fun t => (3 * t ^ 2 - 1) / 2 :=
  funext legendreP_two

lemma hasDerivAt_P2 (t : ℝ) : HasDerivAt (fun t : ℝ => (3 * t ^ 2 - 1) / 2) (3 * t) t := by
  have h2 : HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 1) (3 * (2 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_mul 3).sub_const 1
    simpa using this
  have h3 := h2.div_const 2
  convert h3 using 1
  ring

/-- Table 4.2 entry: `P₂¹(x) = −3x√(1 − x²)` (from Eq. 4.27 and `P₂` above). -/
theorem assocLegendre_two_one (x : ℝ) :
    assocLegendre 2 1 x = -3 * x * Real.sqrt (1 - x ^ 2) := by
  unfold assocLegendre
  rw [iteratedDeriv_one, legendreP_two_fun,
    (funext fun t => (hasDerivAt_P2 t).deriv : deriv (fun t : ℝ => (3 * t ^ 2 - 1) / 2) = _),
    Real.sqrt_eq_rpow]
  norm_num
  ring

/-- Table 4.2 entry: `P₂²(x) = 3(1 − x²)` (from Eq. 4.27 and `P₂` above). -/
theorem assocLegendre_two_two (x : ℝ) : assocLegendre 2 2 x = 3 * (1 - x ^ 2) := by
  unfold assocLegendre
  have hd2 : iteratedDeriv 2 (legendreP 2) x = 3 := by
    rw [legendreP_two_fun, iteratedDeriv_succ, iteratedDeriv_one,
      (funext fun t => (hasDerivAt_P2 t).deriv : deriv (fun t : ℝ => (3 * t ^ 2 - 1) / 2) = _)]
    simp
  rw [hd2]
  norm_num <;> ring

/-! ## 5. Spherical harmonics (Eqs. 4.32–4.33) and Problem 4.4 -/

/-- Griffiths Eq. (4.32): the normalised spherical harmonic
`Y_ℓ^m(θ, φ) = √((2ℓ+1)/(4π) · (ℓ−m)!/(ℓ+m)!) e^{imφ} P_ℓ^m(cos θ)` for `0 ≤ m ≤ ℓ`. -/
def sphHarm (ℓ m : ℕ) (θ φ : ℝ) : ℂ :=
  ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi) * ((ℓ - m).factorial : ℝ)
      / ((ℓ + m).factorial : ℝ)) : ℝ) : ℂ)
    * Complex.exp (I * (m : ℂ) * (φ : ℂ)) * ((assocLegendre ℓ m (Real.cos θ) : ℝ) : ℂ)

/-- Griffiths Eq. (4.33), statement only: `∫₀^π ∫₀^{2π} [Y_ℓ^m]* Y_ℓ'^{m'} sin θ dθ dφ = δ_{ℓℓ'} δ_{mm'}`
for all admissible `ℓ, ℓ', m, m'`. Only the two instances needed in Problem 4.4 are proved. -/
def sphHarm_orthonormal_statement : Prop :=
  ∀ ℓ ℓ' m m' : ℕ, m ≤ ℓ → m' ≤ ℓ' →
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ) (sphHarm ℓ m θ φ) * sphHarm ℓ' m' θ φ * (Real.sin θ : ℂ)
      = if ℓ = ℓ' ∧ m = m' then 1 else 0

lemma sphHarm_zero_zero (θ φ : ℝ) :
    sphHarm 0 0 θ φ = ((Real.sqrt (1 / (4 * Real.pi)) : ℝ) : ℂ) := by
  simp [sphHarm, assocLegendre, legendreP_zero]

lemma sqrt_const_identity :
    Real.sqrt (15 / (8 * Real.pi)) = 3 * Real.sqrt (5 / (4 * Real.pi) / 6) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [show (15 : ℝ) / (8 * Real.pi) = 3 ^ 2 * (5 / (4 * Real.pi) / 6) by
    field_simp
    ring]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- The explicit form of `Y₂¹` (Table 4.3), valid for `0 ≤ θ ≤ π`:
`Y₂¹ = −√(15/8π) sin θ cos θ e^{iφ}`. -/
theorem sphHarm_two_one {θ φ : ℝ} (hθ : 0 ≤ Real.sin θ) :
    sphHarm 2 1 θ φ
      = -(((Real.sqrt (15 / (8 * Real.pi)) : ℝ) : ℂ)) * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)
        * Complex.exp (I * φ) := by
  have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
    exact Real.sqrt_sq hθ
  have harg : (2 * ((2 : ℕ) : ℝ) + 1) / (4 * Real.pi) * (((2 - 1 : ℕ).factorial : ℕ) : ℝ)
      / (((2 + 1 : ℕ).factorial : ℕ) : ℝ) = 5 / (4 * Real.pi) / 6 := by
    norm_num [Nat.factorial]
  unfold sphHarm
  rw [assocLegendre_two_one, hsq, harg, sqrt_const_identity]
  norm_num <;> ring

/-! ## 6. Problem 4.1: commutation relations, Ehrenfest and uncertainty -/

/-- Griffiths Problem 4.1(a), auxiliary: the derivatives of `x·f` (product rule in `x`). -/
lemma deriv_x_mul_fun (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ)
    (hf : Differentiable ℝ (fun s => f s y z)) :
    deriv (fun s : ℝ => (s : ℂ) * f s y z) x = f x y z + (x : ℂ) * dX f x y z := by
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have h := hc.mul (hf x).hasDerivAt
  have h' : HasDerivAt (fun s : ℝ => (s : ℂ) * f s y z)
      (1 * f x y z + (x : ℂ) * deriv (fun s => f s y z) x) x := h
  rw [h'.deriv]
  simp [dX]

lemma deriv_y_mul_fun (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ)
    (hf : Differentiable ℝ (fun s => f x s z)) :
    deriv (fun s : ℝ => (s : ℂ) * f x s z) y = f x y z + (y : ℂ) * dY f x y z := by
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 y := by
    simpa using (hasDerivAt_id' y).ofReal_comp
  have h := hc.mul (hf y).hasDerivAt
  have h' : HasDerivAt (fun s : ℝ => (s : ℂ) * f x s z)
      (1 * f x y z + (y : ℂ) * deriv (fun s => f x s z) y) y := h
  rw [h'.deriv]
  simp [dY]

lemma deriv_z_mul_fun (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ)
    (hf : Differentiable ℝ (fun s => f x y s)) :
    deriv (fun s : ℝ => (s : ℂ) * f x y s) z = f x y z + (z : ℂ) * dZ f x y z := by
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 z := by
    simpa using (hasDerivAt_id' z).ofReal_comp
  have h := hc.mul (hf z).hasDerivAt
  have h' : HasDerivAt (fun s : ℝ => (s : ℂ) * f x y s)
      (1 * f x y z + (z : ℂ) * deriv (fun s => f x y s) z) z := h
  rw [h'.deriv]
  simp [dZ]

/-- `∂ₓ(y f) = y ∂ₓ f` etc.: multiplication by a coordinate that is constant in the differentiated
variable commutes with the derivative. -/
lemma dX_const_mul (k : ℂ) (g : ℝ → ℝ → ℝ → ℂ) :
    dX (fun a b c => k * g a b c) = fun a b c => k * dX g a b c := by
  funext a b c
  simp only [dX, deriv_const_mul_field']

lemma dY_const_mul (k : ℂ) (g : ℝ → ℝ → ℝ → ℂ) :
    dY (fun a b c => k * g a b c) = fun a b c => k * dY g a b c := by
  funext a b c
  simp only [dY, deriv_const_mul_field']

lemma dZ_const_mul (k : ℂ) (g : ℝ → ℝ → ℝ → ℂ) :
    dZ (fun a b c => k * g a b c) = fun a b c => k * dZ g a b c := by
  funext a b c
  simp only [dZ, deriv_const_mul_field']

lemma dX_rX (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) (hf : Differentiable ℝ (fun s => f s y z)) :
    dX (rX f) x y z = f x y z + (x : ℂ) * dX f x y z :=
  deriv_x_mul_fun f x y z hf

lemma dY_rY (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) (hf : Differentiable ℝ (fun s => f x s z)) :
    dY (rY f) x y z = f x y z + (y : ℂ) * dY f x y z :=
  deriv_y_mul_fun f x y z hf

lemma dZ_rZ (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) (hf : Differentiable ℝ (fun s => f x y s)) :
    dZ (rZ f) x y z = f x y z + (z : ℂ) * dZ f x y z :=
  deriv_z_mul_fun f x y z hf

/-- Derivative of a coordinate-multiplied function in a *different* variable. -/
lemma dX_rY (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : dX (rY f) x y z = (y : ℂ) * dX f x y z := by
  simp only [dX, rY, deriv_const_mul_field']

lemma dX_rZ (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : dX (rZ f) x y z = (z : ℂ) * dX f x y z := by
  simp only [dX, rZ, deriv_const_mul_field']

lemma dY_rX (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : dY (rX f) x y z = (x : ℂ) * dY f x y z := by
  simp only [dY, rX, deriv_const_mul_field']

lemma dY_rZ (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : dY (rZ f) x y z = (z : ℂ) * dY f x y z := by
  simp only [dY, rZ, deriv_const_mul_field']

lemma dZ_rX (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : dZ (rX f) x y z = (x : ℂ) * dZ f x y z := by
  simp only [dZ, rX, deriv_const_mul_field']

lemma dZ_rY (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : dZ (rY f) x y z = (y : ℂ) * dZ f x y z := by
  simp only [dZ, rY, deriv_const_mul_field']

/-- Griffiths Problem 4.1(a): `[x, p_x] = iħ` on differentiable functions. -/
theorem comm_x_px (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (hf : ∀ y z, Differentiable ℝ (fun s => f s y z))
    (x y z : ℝ) : comm3 rX (pX ħ) f x y z = I * (ħ : ℂ) * f x y z := by
  simp only [comm3, pX]
  rw [dX_rX f x y z (hf y z)]
  simp only [rX, pX]
  ring

/-- Griffiths Problem 4.1(a): `[y, p_y] = iħ`. -/
theorem comm_y_py (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (hf : ∀ x z, Differentiable ℝ (fun s => f x s z))
    (x y z : ℝ) : comm3 rY (pY ħ) f x y z = I * (ħ : ℂ) * f x y z := by
  simp only [comm3, pY]
  rw [dY_rY f x y z (hf x z)]
  simp only [rY, pY]
  ring

/-- Griffiths Problem 4.1(a): `[z, p_z] = iħ`. -/
theorem comm_z_pz (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (hf : ∀ x y, Differentiable ℝ (fun s => f x y s))
    (x y z : ℝ) : comm3 rZ (pZ ħ) f x y z = I * (ħ : ℂ) * f x y z := by
  simp only [comm3, pZ]
  rw [dZ_rZ f x y z (hf x y)]
  simp only [rZ, pZ]
  ring

/-- Griffiths Problem 4.1(a): `[x, p_y] = 0`. -/
theorem comm_x_py (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) :
    comm3 rX (pY ħ) f x y z = 0 := by
  simp only [comm3, pY, rX]
  rw [dY_rX f x y z]
  ring

/-- Griffiths Problem 4.1(a): `[x, p_z] = 0`. -/
theorem comm_x_pz (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) :
    comm3 rX (pZ ħ) f x y z = 0 := by
  simp only [comm3, pZ, rX]
  rw [dZ_rX f x y z]
  ring

/-- Griffiths Problem 4.1(a): `[y, p_x] = 0`. -/
theorem comm_y_px (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) :
    comm3 rY (pX ħ) f x y z = 0 := by
  simp only [comm3, pX, rY]
  rw [dX_rY f x y z]
  ring

/-- Griffiths Problem 4.1(a): `[y, p_z] = 0`. -/
theorem comm_y_pz (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) :
    comm3 rY (pZ ħ) f x y z = 0 := by
  simp only [comm3, pZ, rY]
  rw [dZ_rY f x y z]
  ring

/-- Griffiths Problem 4.1(a): `[z, p_x] = 0`. -/
theorem comm_z_px (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) :
    comm3 rZ (pX ħ) f x y z = 0 := by
  simp only [comm3, pX, rZ]
  rw [dX_rZ f x y z]
  ring

/-- Griffiths Problem 4.1(a): `[z, p_y] = 0`. -/
theorem comm_z_py (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) :
    comm3 rZ (pY ħ) f x y z = 0 := by
  simp only [comm3, pY, rZ]
  rw [dY_rZ f x y z]
  ring

/-- Griffiths Problem 4.1(a): `[r_i, r_j] = 0` (position operators commute). -/
theorem comm_rX_rY (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : comm3 rX rY f x y z = 0 := by
  simp only [comm3, rX, rY]
  ring

theorem comm_rX_rZ (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : comm3 rX rZ f x y z = 0 := by
  simp only [comm3, rX, rZ]
  ring

theorem comm_rY_rZ (f : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : comm3 rY rZ f x y z = 0 := by
  simp only [comm3, rY, rZ]
  ring

/-! ### Mixed partial derivatives commute for C² functions (Schwarz's theorem) -/

/-- Auxiliary (two variables): for `C²` function `f(s, t)`, the mixed partial derivatives
`∂ₛ∂ₜ f` and `∂ₜ∂ₛ f` agree. -/
lemma mixed_partials_comm2 (f : ℝ → ℝ → ℂ) (hC : ContDiff ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2))
    (s t : ℝ) :
    deriv (fun s' => deriv (fun t' => f s' t') t) s
      = deriv (fun t' => deriv (fun s' => f s' t') s) t := by
  set G : ℝ × ℝ → ℂ := fun p => f p.1 p.2 with hGdef
  have hG1 : Differentiable ℝ G := hC.differentiable (by norm_num)
  have hFD : Differentiable ℝ (fderiv ℝ G) :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hA : ∀ s' t' : ℝ, HasDerivAt (fun u => f s' u) (fderiv ℝ G (s', t') (0, 1)) t' := by
    intro s' t'
    exact (hG1 (s', t')).hasFDerivAt.comp_hasDerivAt t'
      ((hasDerivAt_const t' s').prodMk (hasDerivAt_id t'))
  have hA' : ∀ s' t' : ℝ, HasDerivAt (fun u => f u t') (fderiv ℝ G (s', t') (1, 0)) s' := by
    intro s' t'
    exact (hG1 (s', t')).hasFDerivAt.comp_hasDerivAt s'
      ((hasDerivAt_id s').prodMk (hasDerivAt_const s' t'))
  have hB : ∀ s' t' : ℝ, HasDerivAt (fun u => fderiv ℝ G (u, t') (0, 1))
      (fderiv ℝ (fderiv ℝ G) (s', t') (1, 0) (0, 1)) s' := by
    intro s' t'
    have hΦ : HasFDerivAt (fun p => fderiv ℝ G p (0, 1))
        ((fderiv ℝ (fderiv ℝ G) (s', t')).flip (0, 1)) (s', t') := by
      have := (hFD (s', t')).hasFDerivAt.clm_apply
        (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (s', t'))
      simpa using this
    exact hΦ.comp_hasDerivAt s' ((hasDerivAt_id s').prodMk (hasDerivAt_const s' t'))
  have hB' : ∀ s' t' : ℝ, HasDerivAt (fun u => fderiv ℝ G (s', u) (1, 0))
      (fderiv ℝ (fderiv ℝ G) (s', t') (0, 1) (1, 0)) t' := by
    intro s' t'
    have hΦ : HasFDerivAt (fun p => fderiv ℝ G p (1, 0))
        ((fderiv ℝ (fderiv ℝ G) (s', t')).flip (1, 0)) (s', t') := by
      have := (hFD (s', t')).hasFDerivAt.clm_apply
        (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (s', t'))
      simpa using this
    exact hΦ.comp_hasDerivAt t' ((hasDerivAt_const t' s').prodMk (hasDerivAt_id t'))
  have hL : deriv (fun s' => deriv (fun t' => f s' t') t) s
      = fderiv ℝ (fderiv ℝ G) (s, t) (1, 0) (0, 1) := by
    have e : (fun s' => deriv (fun t' => f s' t') t) = fun s' => fderiv ℝ G (s', t) (0, 1) :=
      funext fun s' => (hA s' t).deriv
    rw [e]
    exact (hB s t).deriv
  have hR : deriv (fun t' => deriv (fun s' => f s' t') s) t
      = fderiv ℝ (fderiv ℝ G) (s, t) (0, 1) (1, 0) := by
    have e : (fun t' => deriv (fun s' => f s' t') s) = fun t' => fderiv ℝ G (s, t') (1, 0) :=
      funext fun t' => (hA' s t').deriv
    rw [e]
    exact (hB' s t).deriv
  have hsymm : IsSymmSndFDerivAt ℝ G (s, t) :=
    (hC.contDiffAt (x := (s, t))).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  rw [hL, hR]
  exact hsymm (1, 0) (0, 1)

/-- Griffiths Problem 4.1(a): `[p_x, p_y] = 0` for `C²` wave functions (mixed partials commute). -/
theorem comm_px_py (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ)
    (hC : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) (x y z : ℝ) :
    comm3 (pX ħ) (pY ħ) f x y z = 0 := by
  have hC' : ContDiff ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2 z) :=
    hC.comp (by fun_prop : ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1, p.2, z)))
  have key : dX (dY f) x y z = dY (dX f) x y z := by
    simp only [dX, dY]
    exact mixed_partials_comm2 (fun a b => f a b z) hC' x y
  have e1 : pY ħ f = fun a b c => -I * (ħ : ℂ) * dY f a b c := rfl
  have e2 : pX ħ f = fun a b c => -I * (ħ : ℂ) * dX f a b c := rfl
  show pX ħ (pY ħ f) x y z - pY ħ (pX ħ f) x y z = 0
  rw [e1, e2]
  show -I * (ħ : ℂ) * dX (fun a b c => -I * (ħ : ℂ) * dY f a b c) x y z
      - -I * (ħ : ℂ) * dY (fun a b c => -I * (ħ : ℂ) * dX f a b c) x y z = 0
  rw [dX_const_mul, dY_const_mul]
  dsimp only
  rw [key]
  ring

/-- Griffiths Problem 4.1(a): `[p_x, p_z] = 0` for `C²` wave functions. -/
theorem comm_px_pz (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ)
    (hC : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) (x y z : ℝ) :
    comm3 (pX ħ) (pZ ħ) f x y z = 0 := by
  have hC' : ContDiff ℝ 2 (fun p : ℝ × ℝ => f p.1 y p.2) :=
    hC.comp (by fun_prop : ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1, y, p.2)))
  have key : dX (dZ f) x y z = dZ (dX f) x y z := by
    simp only [dX, dZ]
    exact mixed_partials_comm2 (fun a b => f a y b) hC' x z
  have e1 : pZ ħ f = fun a b c => -I * (ħ : ℂ) * dZ f a b c := rfl
  have e2 : pX ħ f = fun a b c => -I * (ħ : ℂ) * dX f a b c := rfl
  show pX ħ (pZ ħ f) x y z - pZ ħ (pX ħ f) x y z = 0
  rw [e1, e2]
  show -I * (ħ : ℂ) * dX (fun a b c => -I * (ħ : ℂ) * dZ f a b c) x y z
      - -I * (ħ : ℂ) * dZ (fun a b c => -I * (ħ : ℂ) * dX f a b c) x y z = 0
  rw [dX_const_mul, dZ_const_mul]
  dsimp only
  rw [key]
  ring

/-- Griffiths Problem 4.1(a): `[p_y, p_z] = 0` for `C²` wave functions. -/
theorem comm_py_pz (ħ : ℝ) (f : ℝ → ℝ → ℝ → ℂ)
    (hC : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) (x y z : ℝ) :
    comm3 (pY ħ) (pZ ħ) f x y z = 0 := by
  have hC' : ContDiff ℝ 2 (fun p : ℝ × ℝ => f x p.1 p.2) :=
    hC.comp (by fun_prop : ContDiff ℝ 2 (fun p : ℝ × ℝ => (x, p.1, p.2)))
  have key : dY (dZ f) x y z = dZ (dY f) x y z := by
    simp only [dY, dZ]
    exact mixed_partials_comm2 (fun a b => f x a b) hC' y z
  have e1 : pZ ħ f = fun a b c => -I * (ħ : ℂ) * dZ f a b c := rfl
  have e2 : pY ħ f = fun a b c => -I * (ħ : ℂ) * dY f a b c := rfl
  show pY ħ (pZ ħ f) x y z - pZ ħ (pY ħ f) x y z = 0
  rw [e1, e2]
  show -I * (ħ : ℂ) * dY (fun a b c => -I * (ħ : ℂ) * dZ f a b c) x y z
      - -I * (ħ : ℂ) * dZ (fun a b c => -I * (ħ : ℂ) * dY f a b c) x y z = 0
  rw [dY_const_mul, dZ_const_mul]
  dsimp only
  rw [key]
  ring

/-! ### Problem 4.1(b) and (c) -/

/-- Expectation value `⟨Q⟩ = ∫ Ψ* (QΨ) d³r` over all space (Lebesgue measure on `ℝ × ℝ × ℝ`). -/
def expect3 (Q : (ℝ → ℝ → ℝ → ℂ) → ℝ → ℝ → ℝ → ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) : ℂ :=
  ∫ p : ℝ × ℝ × ℝ, (starRingEnd ℂ) (Ψ p.1 p.2.1 p.2.2) * Q Ψ p.1 p.2.1 p.2.2

/-- Griffiths Problem 4.1(b), statement only: three-dimensional Ehrenfest theorem, the `x`
component of Eq. (4.11): `d⟨x⟩/dt = ⟨p_x⟩/m` and `d⟨p_x⟩/dt = ⟨−∂V/∂x⟩`. The proof requires
integration by parts over `ℝ³` and decay/integrability hypotheses that are not part of this
statement, so it is not formalised here. The `y` and `z` components are identical in form. -/
def ehrenfest3D_statement : Prop :=
  ∀ (ħ m : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ), TDSE3 ħ m V Ψ →
    ∀ t : ℝ,
      deriv (fun s => expect3 rX (fun x y z => Ψ x y z s)) t
          = expect3 (pX ħ) (fun x y z => Ψ x y z t) / (m : ℂ)
        ∧ deriv (fun s => expect3 (pX ħ) (fun x y z => Ψ x y z s)) t
          = expect3 (fun f x y z => (-(deriv (fun u => V u y z) x : ℝ) : ℂ) * f x y z)
              (fun x y z => Ψ x y z t)

/-- Griffiths Problem 4.1(c): Heisenberg's uncertainty principle `σ_A σ_B ≥ ħ/2` for a pair of
Hermitian operators with `[A, B] = iħ`. Applied with `A = x̂` and `B = p̂_x` (whose commutator is
Problem 4.1(a), `comm_x_px`) this is the first inequality of Eq. (4.12); the `y` and `z`
inequalities are identical. This is a direct consequence of the Core theorem. -/
theorem uncertainty_eq_4_12 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X P : H →ₗ[ℂ] H} {ħ : ℝ} (hħ : 0 ≤ ħ) (hX : Quantum.IsHermitian X)
    (hP : Quantum.IsHermitian P) (hcomm : ⁅X, P⁆ = (I * (ħ : ℂ)) • (1 : H →ₗ[ℂ] H))
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    ħ / 2 ≤ Quantum.stdDev X ψ * Quantum.stdDev P ψ :=
  Quantum.heisenberg_uncertainty hX hP hħ hcomm hψ

/-- Griffiths Problem 4.1(c), statement only: the product `σ_x σ_{p_y}` has no lower bound (the
inequality for it is absent from Eq. 4.12). Formalised as: for every `c > 0` there is a
normalised state with `σ_x σ_{p_y} < c`. A concrete witness needs a Hilbert space model of the
wave functions, which is not built here. -/
def noBoundXPy_statement : Prop :=
  ∀ c : ℝ, 0 < c → ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (X P : H →ₗ[ℂ] H) (ψ : H), Quantum.IsHermitian X ∧ Quantum.IsHermitian P ∧ ‖ψ‖ = 1 ∧
      Quantum.stdDev X ψ * Quantum.stdDev P ψ < c

/-! ### Equation (4.31): factorisation of the normalisation (finite-range form) -/

/-- Griffiths Eq. (4.31) (finite-range version): for `ψ = R(r) Y(θ, φ)` the integral of `|ψ|² r² sin θ`
factorises into `∫|R|² r² dr` times `∫∫|Y|² sin θ dθ dφ`, which is why `R` and `Y` can be
normalised separately. The infinite-range case is the same identity with improper limits. -/
theorem normalization_factorizes (R : ℝ → ℂ) (Y : ℝ → ℝ → ℂ) (a b : ℝ) :
    ∫ r in a..b, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ) (R r * Y θ φ) * (R r * Y θ φ) * ((r : ℂ) ^ 2 * (Real.sin θ : ℂ))
      = (∫ r in a..b, (starRingEnd ℂ) (R r) * R r * (r : ℂ) ^ 2)
        * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
            (starRingEnd ℂ) (Y θ φ) * Y θ φ * (Real.sin θ : ℂ) := by
  have key : ∀ r θ φ : ℝ, (starRingEnd ℂ) (R r * Y θ φ) * (R r * Y θ φ) * ((r : ℂ) ^ 2 * (Real.sin θ : ℂ))
      = ((starRingEnd ℂ) (R r) * R r * (r : ℂ) ^ 2)
        * ((starRingEnd ℂ) (Y θ φ) * Y θ φ * (Real.sin θ : ℂ)) := by
    intro r θ φ
    rw [map_mul]
    ring
  simp only [key]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-! ## 7. Problem 4.4: `Y₀⁰` and `Y₂¹` are normalised and orthogonal -/

lemma conj_exp_I_mul_real (φ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (I * (φ : ℂ))) * Complex.exp (I * (φ : ℂ)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp

/-- `∫₀^{2π} e^{iφ} dφ = 0` (used for orthogonality in Problem 4.4). -/
lemma integral_exp_I_zero : ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (I * (φ : ℂ)) = 0 := by
  have hd : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => -I * Complex.exp (I * (φ : ℂ)))
      (Complex.exp (I * (φ : ℂ))) φ := by
    intro φ
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 φ := by
      simpa using (hasDerivAt_id' φ).ofReal_comp
    have h1 := ((h0.const_mul I).cexp).const_mul (-I)
    convert h1 using 1
    linear_combination (Complex.exp (I * (φ : ℂ))) * Complex.I_sq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hd φ)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have h2 : Complex.exp (I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * I by push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  show -I * Complex.exp (I * ((2 * Real.pi : ℝ) : ℂ)) - -I * Complex.exp (I * ((0 : ℝ) : ℂ)) = 0
  rw [h2]
  simp

/-- `∫₀^π sin³θ cos²θ dθ = 4/15`. -/
lemma integral_sin3_cos2 : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 3 * Real.cos θ ^ 2 = 4 / 15 := by
  have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => Real.cos θ ^ 5 / 5 - Real.cos θ ^ 3 / 3)
      (Real.sin θ ^ 3 * Real.cos θ ^ 2) θ := by
    intro θ
    have h5 : HasDerivAt (fun θ : ℝ => Real.cos θ ^ 5) (-(5 * Real.cos θ ^ 4 * Real.sin θ)) θ :=
      ((hasDerivAt_pow 5 (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).congr_deriv (by
        simp)
    have h3 : HasDerivAt (fun θ : ℝ => Real.cos θ ^ 3) (-(3 * Real.cos θ ^ 2 * Real.sin θ)) θ :=
      ((hasDerivAt_pow 3 (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).congr_deriv (by
        simp)
    have h := (h5.div_const 5).sub (h3.div_const 3)
    convert h using 1
    linear_combination (Real.sin θ * Real.cos θ ^ 2) * Real.sin_sq_add_cos_sq θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [Real.cos_pi, Real.cos_zero]
  norm_num

/-- Pointwise value of `|Y₂¹|² sin θ` (for `0 ≤ sin θ`): `(15/8π) sin³θ cos²θ`, times `e^{iφ}e^{−iφ}=1`. -/
lemma sphHarm_two_one_integrand {θ φ : ℝ} (hθ : 0 ≤ Real.sin θ) :
    (starRingEnd ℂ) (sphHarm 2 1 θ φ) * sphHarm 2 1 θ φ * (Real.sin θ : ℂ)
      = ((15 / (8 * Real.pi) * (Real.sin θ ^ 3 * Real.cos θ ^ 2) : ℝ) : ℂ) := by
  have he := conj_exp_I_mul_real φ
  have hc : ((Real.sqrt (15 / (8 * Real.pi)) : ℝ) : ℂ) * ((Real.sqrt (15 / (8 * Real.pi)) : ℝ) : ℂ)
      = ((15 / (8 * Real.pi) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  rw [sphHarm_two_one hθ]
  simp only [map_mul, map_neg, Complex.conj_ofReal]
  calc _ = (((Real.sqrt (15 / (8 * Real.pi)) : ℝ) : ℂ) * ((Real.sqrt (15 / (8 * Real.pi)) : ℝ) : ℂ))
        * ((Real.sin θ : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2 * (Real.sin θ : ℂ))
        * ((starRingEnd ℂ) (Complex.exp (I * (φ : ℂ))) * Complex.exp (I * (φ : ℂ))) := by ring
    _ = ((15 / (8 * Real.pi) : ℝ) : ℂ) * ((Real.sin θ : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2 * (Real.sin θ : ℂ))
        * 1 := by rw [hc, he]
    _ = _ := by push_cast; ring

/-- `∫₀^{2π} (real constant) dφ = 2π·(constant)`. -/
lemma integral_phi_const (r : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ((r : ℝ) : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) := by
  simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  push_cast
  ring

lemma sin_nonneg_of_mem_uIcc {θ : ℝ} (hθ : θ ∈ Set.uIcc 0 Real.pi) : 0 ≤ Real.sin θ := by
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  exact Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2

/-- Griffiths Problem 4.4: `Y₀⁰` is normalised, `∫₀^π∫₀^{2π} |Y₀⁰|² sin θ dφ dθ = 1`. -/
theorem problem4_4_norm_00 :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (starRingEnd ℂ) (sphHarm 0 0 θ φ) * sphHarm 0 0 θ φ * (Real.sin θ : ℂ) = 1 := by
  have h2 : Real.sqrt (1 / (4 * Real.pi)) * Real.sqrt (1 / (4 * Real.pi)) = 1 / (4 * Real.pi) :=
    Real.mul_self_sqrt (by positivity)
  have hpt : ∀ θ φ : ℝ, (starRingEnd ℂ) (sphHarm 0 0 θ φ) * sphHarm 0 0 θ φ * (Real.sin θ : ℂ)
      = ((1 / (4 * Real.pi) * Real.sin θ : ℝ) : ℂ) := by
    intro θ φ
    rw [sphHarm_zero_zero, Complex.conj_ofReal]
    rw [show (1 / (4 * Real.pi) * Real.sin θ : ℝ)
      = Real.sqrt (1 / (4 * Real.pi)) * Real.sqrt (1 / (4 * Real.pi)) * Real.sin θ by rw [h2]]
    push_cast
    ring
  rw [intervalIntegral.integral_congr (fun θ _ => by
    simp only [hpt]
    exact integral_phi_const _)]
  rw [intervalIntegral.integral_ofReal]
  have hr : ∫ θ in (0 : ℝ)..Real.pi, 2 * Real.pi * (1 / (4 * Real.pi) * Real.sin θ) = 1 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin]
    simp only [Real.cos_pi, Real.cos_zero]
    field_simp
    norm_num
  rw [hr]
  simp

/-- Pointwise identity `|Y₂¹|² sin θ` (Problem 4.4), with `e^{iφ}` cancelling. -/
lemma sphHarm_two_one_integrand_congr :
    ∀ θ ∈ Set.uIcc 0 Real.pi, ∀ φ : ℝ,
      (starRingEnd ℂ) (sphHarm 2 1 θ φ) * sphHarm 2 1 θ φ * (Real.sin θ : ℂ)
        = ((15 / (8 * Real.pi) * (Real.sin θ ^ 3 * Real.cos θ ^ 2) : ℝ) : ℂ) :=
  fun θ hθ φ => sphHarm_two_one_integrand (sin_nonneg_of_mem_uIcc hθ)

/-- Griffiths Problem 4.4: `Y₂¹` is normalised, `∫₀^π∫₀^{2π} |Y₂¹|² sin θ dφ dθ = 1`. -/
theorem problem4_4_norm_21 :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (starRingEnd ℂ) (sphHarm 2 1 θ φ) * sphHarm 2 1 θ φ * (Real.sin θ : ℂ) = 1 := by
  rw [intervalIntegral.integral_congr (fun θ hθ => by
    have hfun : ∀ φ : ℝ, (starRingEnd ℂ) (sphHarm 2 1 θ φ) * sphHarm 2 1 θ φ * (Real.sin θ : ℂ)
        = ((15 / (8 * Real.pi) * (Real.sin θ ^ 3 * Real.cos θ ^ 2) : ℝ) : ℂ) :=
      fun φ => sphHarm_two_one_integrand (sin_nonneg_of_mem_uIcc hθ)
    simp only [hfun]
    exact integral_phi_const _)]
  rw [intervalIntegral.integral_ofReal]
  have hr : ∫ θ in (0 : ℝ)..Real.pi, 2 * Real.pi * (15 / (8 * Real.pi) * (Real.sin θ ^ 3 * Real.cos θ ^ 2))
      = 1 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin3_cos2]
    field_simp
    norm_num
  rw [hr]
  simp

/-- Pointwise factor of `conj(Y₀⁰) Y₂¹ sin θ`: `e^{iφ}` times a function of `θ`. -/
lemma orth_integrand {θ φ : ℝ} (hθ : 0 ≤ Real.sin θ) :
    (starRingEnd ℂ) (sphHarm 0 0 θ φ) * sphHarm 2 1 θ φ * (Real.sin θ : ℂ)
      = (((Real.sqrt (1 / (4 * Real.pi)) : ℝ) : ℂ) * (-(((Real.sqrt (15 / (8 * Real.pi)) : ℝ) : ℂ))
          * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * (Real.sin θ : ℂ)))
        * Complex.exp (I * (φ : ℂ)) := by
  rw [sphHarm_zero_zero, sphHarm_two_one hθ, Complex.conj_ofReal]
  ring

/-- Griffiths Problem 4.4: `Y₀⁰` and `Y₂¹` are orthogonal,
`∫₀^π∫₀^{2π} [Y₀⁰]* Y₂¹ sin θ dφ dθ = 0` (Eq. 4.33 with `ℓ ≠ ℓ'`). -/
theorem problem4_4_orth_00_21 :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (starRingEnd ℂ) (sphHarm 0 0 θ φ) * sphHarm 2 1 θ φ * (Real.sin θ : ℂ) = 0 := by
  rw [intervalIntegral.integral_congr (fun θ hθ => by
    have hfun : ∀ φ : ℝ, (starRingEnd ℂ) (sphHarm 0 0 θ φ) * sphHarm 2 1 θ φ * (Real.sin θ : ℂ)
        = (((Real.sqrt (1 / (4 * Real.pi)) : ℝ) : ℂ) * (-(((Real.sqrt (15 / (8 * Real.pi)) : ℝ) : ℂ))
          * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * (Real.sin θ : ℂ)))
          * Complex.exp (I * (φ : ℂ)) :=
      fun φ => orth_integrand (sin_nonneg_of_mem_uIcc hθ)
    simp only [hfun]
    rw [intervalIntegral.integral_const_mul, integral_exp_I_zero, mul_zero])]
  simp

end Griffiths.Ch4
