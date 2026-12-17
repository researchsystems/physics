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

/-- Griffiths Eq. (4.9), infinite series, statement only. Let `ħ, m ≠ 0`, let each `ψₙ` be a `C²`
solution of (4.8) with energy `Eₙ`, and assume the series `Σₙ cₙ ψₙ e^{−iEₙt/ħ}` together with its
term-wise Laplacian and time derivative converge absolutely, with the two derivatives taken
term by term (the usual uniform-convergence side condition, stated here as hypotheses). Then
the sum solves (4.4). The finite-sum case is proved as `expansion3_finite_solves`. -/
def expansion3_solves_statement : Prop :=
  ∀ (ħ m : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (c : ℕ → ℂ) (ψ : ℕ → ℝ → ℝ → ℝ → ℂ) (E : ℕ → ℝ),
    ħ ≠ 0 → m ≠ 0 → (∀ n, TISE3 ħ m V (ψ n) (E n)) →
    (∀ n, ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => ψ n p.1 p.2.1 p.2.2)) →
    (∀ x y z t : ℝ, Summable (fun n => c n * stationary3 ħ (E n) (ψ n) x y z t)) →
    (∀ x y z t : ℝ, Summable (fun n => deriv (fun s => c n * stationary3 ħ (E n) (ψ n) x y z s) t)) →
    (∀ x y z t : ℝ, Summable (fun n => lap3 (fun a b d => c n * stationary3 ħ (E n) (ψ n) a b d t) x y z)) →
    (∀ x y z t : ℝ, lap3 (fun a b d => expansion3 ħ c (fun n => ψ n) E a b d t) x y z
      = ∑' n, lap3 (fun a b d => c n * stationary3 ħ (E n) (ψ n) a b d t) x y z) →
    (∀ x y z t : ℝ, deriv (fun s => expansion3 ħ c (fun n => ψ n) E x y z s) t
      = ∑' n, deriv (fun s => c n * stationary3 ħ (E n) (ψ n) x y z s) t) →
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

/-! ### Finite linear combinations of stationary solutions (finite form of Eq. 4.9) -/

lemma dX_kmul (f : ℝ → ℝ → ℝ → ℂ) (k : ℂ) :
    dX (fun a b c => k * f a b c) = fun a b c => k * dX f a b c := by
  funext a b c
  simp only [dX, deriv_const_mul_field']

lemma dY_kmul (f : ℝ → ℝ → ℝ → ℂ) (k : ℂ) :
    dY (fun a b c => k * f a b c) = fun a b c => k * dY f a b c := by
  funext a b c
  simp only [dY, deriv_const_mul_field']

lemma dZ_kmul (f : ℝ → ℝ → ℝ → ℂ) (k : ℂ) :
    dZ (fun a b c => k * f a b c) = fun a b c => k * dZ f a b c := by
  funext a b c
  simp only [dZ, deriv_const_mul_field']

lemma lap3_const_mul' (f : ℝ → ℝ → ℝ → ℂ) (k : ℂ) :
    lap3 (fun a b c => k * f a b c) = fun x y z => k * lap3 f x y z := by
  funext x y z
  simp only [lap3, dX_kmul, dY_kmul, dZ_kmul]
  ring

lemma slice_x_contDiff {F : ℝ → ℝ → ℝ → ℂ}
    (hC : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)) (b c : ℝ) :
    ContDiff ℝ 2 (fun s : ℝ => F s b c) :=
  hC.comp (by fun_prop : ContDiff ℝ 2 (fun s : ℝ => ((s, b, c) : ℝ × ℝ × ℝ)))

lemma slice_y_contDiff {F : ℝ → ℝ → ℝ → ℂ}
    (hC : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)) (a c : ℝ) :
    ContDiff ℝ 2 (fun s : ℝ => F a s c) :=
  hC.comp (by fun_prop : ContDiff ℝ 2 (fun s : ℝ => ((a, s, c) : ℝ × ℝ × ℝ)))

lemma slice_z_contDiff {F : ℝ → ℝ → ℝ → ℂ}
    (hC : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)) (a b : ℝ) :
    ContDiff ℝ 2 (fun s : ℝ => F a b s) :=
  hC.comp (by fun_prop : ContDiff ℝ 2 (fun s : ℝ => ((a, b, s) : ℝ × ℝ × ℝ)))

/-- For a `C²` function, the `x`-derivative is differentiable in `x`. -/
lemma dX_differentiable {F : ℝ → ℝ → ℝ → ℂ}
    (hC : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)) (b c : ℝ) :
    Differentiable ℝ (fun s : ℝ => dX F s b c) :=
  (slice_x_contDiff hC b c).differentiable_deriv_two

lemma dY_differentiable {F : ℝ → ℝ → ℝ → ℂ}
    (hC : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)) (a c : ℝ) :
    Differentiable ℝ (fun s : ℝ => dY F a s c) :=
  (slice_y_contDiff hC a c).differentiable_deriv_two

lemma dZ_differentiable {F : ℝ → ℝ → ℝ → ℂ}
    (hC : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)) (a b : ℝ) :
    Differentiable ℝ (fun s : ℝ => dZ F a b s) :=
  (slice_z_contDiff hC a b).differentiable_deriv_two

lemma dX_finset_sum {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ → ℝ → ℂ)
    (hg : ∀ i ∈ S, ∀ b c : ℝ, Differentiable ℝ (fun s => g i s b c)) :
    dX (fun a b c => ∑ i ∈ S, g i a b c) = fun a b c => ∑ i ∈ S, dX (g i) a b c := by
  funext a b c
  simp only [dX]
  have h := deriv_sum (u := S) (A := fun i s => g i s b c) (x := a) (fun i hi => hg i hi b c a)
  simpa only [Finset.sum_fn] using h

lemma dY_finset_sum {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ → ℝ → ℂ)
    (hg : ∀ i ∈ S, ∀ a c : ℝ, Differentiable ℝ (fun s => g i a s c)) :
    dY (fun a b c => ∑ i ∈ S, g i a b c) = fun a b c => ∑ i ∈ S, dY (g i) a b c := by
  funext a b c
  simp only [dY]
  have h := deriv_sum (u := S) (A := fun i s => g i a s c) (x := b) (fun i hi => hg i hi a c b)
  simpa only [Finset.sum_fn] using h

lemma dZ_finset_sum {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ → ℝ → ℂ)
    (hg : ∀ i ∈ S, ∀ a b : ℝ, Differentiable ℝ (fun s => g i a b s)) :
    dZ (fun a b c => ∑ i ∈ S, g i a b c) = fun a b c => ∑ i ∈ S, dZ (g i) a b c := by
  funext a b c
  simp only [dZ]
  have h := deriv_sum (u := S) (A := fun i s => g i a b s) (x := c) (fun i hi => hg i hi a b c)
  simpa only [Finset.sum_fn] using h

/-- The Cartesian Laplacian commutes with finite sums of `C²` functions. -/
lemma lap3_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ → ℝ → ℂ)
    (hC : ∀ i ∈ S, ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => f i p.1 p.2.1 p.2.2)) :
    lap3 (fun a b c => ∑ i ∈ S, f i a b c) = fun x y z => ∑ i ∈ S, lap3 (f i) x y z := by
  have hX1 : dX (fun a b c => ∑ i ∈ S, f i a b c) = fun a b c => ∑ i ∈ S, dX (f i) a b c :=
    dX_finset_sum S f (fun i hi b c => (slice_x_contDiff (hC i hi) b c).differentiable (by norm_num))
  have hY1 : dY (fun a b c => ∑ i ∈ S, f i a b c) = fun a b c => ∑ i ∈ S, dY (f i) a b c :=
    dY_finset_sum S f (fun i hi a c => (slice_y_contDiff (hC i hi) a c).differentiable (by norm_num))
  have hZ1 : dZ (fun a b c => ∑ i ∈ S, f i a b c) = fun a b c => ∑ i ∈ S, dZ (f i) a b c :=
    dZ_finset_sum S f (fun i hi a b => (slice_z_contDiff (hC i hi) a b).differentiable (by norm_num))
  have hX2 : dX (dX (fun a b c => ∑ i ∈ S, f i a b c))
      = fun a b c => ∑ i ∈ S, dX (dX (f i)) a b c := by
    rw [hX1]
    exact dX_finset_sum S (fun i a b c => dX (f i) a b c)
      (fun i hi b c => dX_differentiable (hC i hi) b c)
  have hY2 : dY (dY (fun a b c => ∑ i ∈ S, f i a b c))
      = fun a b c => ∑ i ∈ S, dY (dY (f i)) a b c := by
    rw [hY1]
    exact dY_finset_sum S (fun i a b c => dY (f i) a b c)
      (fun i hi a c => dY_differentiable (hC i hi) a c)
  have hZ2 : dZ (dZ (fun a b c => ∑ i ∈ S, f i a b c))
      = fun a b c => ∑ i ∈ S, dZ (dZ (f i)) a b c := by
    rw [hZ1]
    exact dZ_finset_sum S (fun i a b c => dZ (f i) a b c)
      (fun i hi a b => dZ_differentiable (hC i hi) a b)
  funext x y z
  simp only [lap3]
  rw [hX2, hY2, hZ2]
  simp only [Finset.sum_add_distrib]

lemma stationary3_contDiff {ħ E : ℝ} {ψ : ℝ → ℝ → ℝ → ℂ} (c : ℂ) (t : ℝ)
    (hC : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => ψ p.1 p.2.1 p.2.2)) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => c * stationary3 ħ E ψ p.1 p.2.1 p.2.2 t) := by
  unfold stationary3
  exact contDiff_const.mul (hC.mul contDiff_const)

/-- A constant multiple of a stationary solution solves the time-dependent equation (4.4). -/
theorem stationary3_term_TDSE {ħ m E : ℝ} (hħ : ħ ≠ 0) {V : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ → ℂ}
    (c : ℂ) (hψ : TISE3 ħ m V ψ E) :
    TDSE3 ħ m V (fun x y z t => c * stationary3 ħ E ψ x y z t) := by
  have hG : TISE3 ħ m V (fun x y z => c * ψ x y z) E := by
    intro x y z
    have hl : lap3 (fun x y z => c * ψ x y z) = fun x y z => c * lap3 ψ x y z :=
      lap3_const_mul' ψ c
    rw [hl]
    beta_reduce
    linear_combination c * hψ x y z
  have e : (fun x y z t => c * stationary3 ħ E ψ x y z t)
      = stationary3 ħ E (fun x y z => c * ψ x y z) := by
    funext x y z t
    simp only [stationary3]
    ring
  rw [e]
  exact stationary3_solves_TDSE hħ hG

/-- Griffiths Eq. (4.9), finite form (proved): a finite linear combination
`Ψ = Σₙ cₙ ψₙ e^{−iEₙt/ħ}` of `C²` solutions of the time-independent equation (4.8) solves the
time-dependent equation (4.4). -/
theorem expansion3_finite_solves {ħ m : ℝ} (hħ : ħ ≠ 0) (V : ℝ → ℝ → ℝ → ℝ)
    {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ψ : ι → ℝ → ℝ → ℝ → ℂ) (E : ι → ℝ)
    (hψ : ∀ n ∈ S, TISE3 ħ m V (ψ n) (E n))
    (hC : ∀ n ∈ S, ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => ψ n p.1 p.2.1 p.2.2)) :
    TDSE3 ħ m V (fun x y z t => ∑ n ∈ S, c n * stationary3 ħ (E n) (ψ n) x y z t) := by
  intro x y z t
  dsimp only
  have hdiff : ∀ n ∈ S, DifferentiableAt ℝ
      (fun s => c n * stationary3 ħ (E n) (ψ n) x y z s) t := by
    intro n _
    unfold stationary3
    fun_prop
  have hT : deriv (fun s => ∑ n ∈ S, c n * stationary3 ħ (E n) (ψ n) x y z s) t
      = ∑ n ∈ S, deriv (fun s => c n * stationary3 ħ (E n) (ψ n) x y z s) t := by
    have h := deriv_sum (u := S) (A := fun n s => c n * stationary3 ħ (E n) (ψ n) x y z s)
      (x := t) (fun n hn => hdiff n hn)
    simpa only [Finset.sum_fn] using h
  have key := lap3_finset_sum S (fun n a b d => c n * stationary3 ħ (E n) (ψ n) a b d t)
    (fun n hn => stationary3_contDiff (c n) t (hC n hn))
  have hL : lap3 (fun a b d => ∑ n ∈ S, c n * stationary3 ħ (E n) (ψ n) a b d t) x y z
      = ∑ n ∈ S, lap3 (fun a b d => c n * stationary3 ħ (E n) (ψ n) a b d t) x y z :=
    congrFun (congrFun (congrFun key x) y) z
  have hterm : ∀ n ∈ S, (I * (ħ : ℂ)) * deriv (fun s => c n * stationary3 ħ (E n) (ψ n) x y z s) t
      = -((ħ : ℂ) ^ 2 / (2 * (m : ℂ)))
          * lap3 (fun a b d => c n * stationary3 ħ (E n) (ψ n) a b d t) x y z
        + (V x y z : ℂ) * (c n * stationary3 ħ (E n) (ψ n) x y z t) := by
    intro n hn
    exact stationary3_term_TDSE hħ (c n) (hψ n hn) x y z t
  rw [hT, hL]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hterm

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
`P_ℓ^m(x) = (−1)^m (1 − x²)^{m/2} (d/dx)^m P_ℓ(x)` for `m ≥ 0`. The real power is only meaningful
for `|x| ≤ 1` (the domain of `x = cos θ`); outside it the value is junk. -/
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

/-! ### Table 4.1: `P₃`, `P₄` via polynomial iterated derivatives; `P₅` statement only -/

section LegendrePolynomials

open Polynomial

lemma iter_deriv_poly_aux (k : ℕ) : ∀ Q : ℝ[X],
    deriv^[k] (fun s : ℝ => Q.eval s) = fun t => (derivative^[k] Q).eval t := by
  induction k with
  | zero => intro Q; simp
  | succ k ih =>
    intro Q
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : deriv (fun s : ℝ => Q.eval s) = fun t => (derivative Q).eval t :=
      funext fun t => Polynomial.deriv Q
    rw [h1]
    exact ih (derivative Q)

lemma iteratedDeriv_poly_eval (k : ℕ) (Q : ℝ[X]) (x : ℝ) :
    iteratedDeriv k (fun s : ℝ => Q.eval s) x = (derivative^[k] Q).eval x := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_poly_aux]

/-- Table 4.1: `P₃(x) = (5x³ − 3x)/2`. -/
theorem legendreP_three (x : ℝ) : legendreP 3 x = (5 * x ^ 3 - 3 * x) / 2 := by
  have hP : (fun t : ℝ => (t ^ 2 - 1) ^ 3)
      = fun t : ℝ => (X ^ 6 - 3 * X ^ 4 + 3 * X ^ 2 - 1 : ℝ[X]).eval t := by
    funext t; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]; ring
  have hd : derivative^[3] (X ^ 6 - 3 * X ^ 4 + 3 * X ^ 2 - 1 : ℝ[X])
      = 120 * X ^ 3 - 72 * X := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
      derivative_sub, derivative_add, derivative_mul, derivative_X_pow, derivative_one,
      derivative_ofNat, map_natCast]
    norm_num
    ring
  unfold legendreP
  rw [hP, iteratedDeriv_poly_eval, hd]
  norm_num [Nat.factorial]
  ring

/-- Table 4.1: `P₄(x) = (35x⁴ − 30x² + 3)/8`. -/
theorem legendreP_four (x : ℝ) : legendreP 4 x = (35 * x ^ 4 - 30 * x ^ 2 + 3) / 8 := by
  have hP : (fun t : ℝ => (t ^ 2 - 1) ^ 4)
      = fun t : ℝ => (X ^ 8 - 4 * X ^ 6 + 6 * X ^ 4 - 4 * X ^ 2 + 1 : ℝ[X]).eval t := by
    funext t; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]; ring
  have hd : derivative^[4] (X ^ 8 - 4 * X ^ 6 + 6 * X ^ 4 - 4 * X ^ 2 + 1 : ℝ[X])
      = 1680 * X ^ 4 - 1440 * X ^ 2 + 144 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
      derivative_sub, derivative_add, derivative_mul, derivative_X_pow, derivative_one,
      derivative_ofNat, map_natCast]
    norm_num
    ring
  unfold legendreP
  rw [hP, iteratedDeriv_poly_eval, hd]
  norm_num [Nat.factorial]
  ring

/-- Table 4.1: `P₅(x) = (63x⁵ − 70x³ + 15x)/8`, statement only. The explicit fifth derivative
`(d/dx)⁵ (x²−1)⁵ = 30240x⁵ − 33600x³ + 7200x` is correct, but the kernel check of the
`ℝ[X]`-polynomial computation times out at the default limits, so the proof is not included. -/
def legendreP_five_statement : Prop :=
  ∀ x : ℝ, legendreP 5 x = (63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8

end LegendrePolynomials

/-- Parity of the Legendre polynomials `P₀,…,P₄` (checked from the closed forms in Table 4.1):
`P_ℓ(−x) = (−1)^ℓ P_ℓ(x)`. The general case needs the Rodrigues formula and is not formalised. -/
theorem legendreP_parity_le_four (ℓ : ℕ) (hℓ : ℓ ≤ 4) (x : ℝ) :
    legendreP ℓ (-x) = (-1) ^ ℓ * legendreP ℓ x := by
  interval_cases ℓ
  · simp [legendreP_zero]
  · simp [legendreP_one]
  · rw [legendreP_two, legendreP_two]; ring
  · rw [legendreP_three, legendreP_three]; ring
  · rw [legendreP_four, legendreP_four]; ring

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

/-- Griffiths Problem 4.1(b), statement only: three-dimensional Ehrenfest theorem for the `x` and
`p_x` components of Eq. (4.11): `d⟨x⟩/dt = ⟨p_x⟩/m` and `d⟨p_x⟩/dt = ⟨−∂V/∂x⟩`.
Hypotheses (standard side conditions, all needed for the integration by parts over `ℝ³`):
`ħ, m > 0`; `V` is `C¹`; `Ψ` is jointly `C²` in `(x, y, z, t)` and solves (4.4); `Ψ(·, t)` is
normalised for every `t`; `xΨ` and `p_xΨ` are square integrable (finite `⟨x²⟩`, `⟨p_x²⟩`); and
`(∂V/∂x) Ψ` is integrable. The boundary terms of the integration by parts are assumed to vanish
via decay of `Ψ`, which is what the square-integrability conditions encode. The proof (integration
by parts in `ℝ³`) is not formalised here; the abstract Core `Quantum.ehrenfest` needs bounded
operators and does not apply to `x̂`. The `y` and `z` components are identical in form. -/
def ehrenfest3D_statement : Prop :=
  ∀ (ħ m : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ), 0 < ħ → 0 < m →
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => V p.1 p.2.1 p.2.2) →
    ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ => Ψ q.1 q.2.1 q.2.2.1 q.2.2.2) →
    TDSE3 ħ m V Ψ →
    (∀ t : ℝ, Normalized3 (fun x y z => Ψ x y z t)) →
    (∀ t : ℝ, Integrable (fun p : ℝ × ℝ × ℝ => ‖rX (fun x y z => Ψ x y z t) p.1 p.2.1 p.2.2‖ ^ 2)) →
    (∀ t : ℝ, Integrable (fun p : ℝ × ℝ × ℝ => ‖pX ħ (fun x y z => Ψ x y z t) p.1 p.2.1 p.2.2‖ ^ 2)) →
    (∀ t : ℝ, Integrable (fun p : ℝ × ℝ × ℝ =>
        ‖deriv (fun u => V u p.2.1 p.2.2) p.1 * Ψ p.1 p.2.1 p.2.2 t‖)) →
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

/-- Variance `⟨Q²⟩ − ⟨Q⟩²` of an observable `Q` (acting on `ℝ³` wave functions) in the state `Ψ`.
For Hermitian `Q` and normalised `Ψ` the first term is `∫ |QΨ|² d³r` (Griffiths Eq. 1.19 analogue). -/
def variance3 (Q : (ℝ → ℝ → ℝ → ℂ) → ℝ → ℝ → ℝ → ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) : ℝ :=
  (∫ p : ℝ × ℝ × ℝ, ‖Q Ψ p.1 p.2.1 p.2.2‖ ^ 2) - (expect3 Q Ψ).re ^ 2

/-- Standard deviation `σ_Q = √(⟨Q²⟩ − ⟨Q⟩²)` in the state `Ψ`. -/
def stdDev3 (Q : (ℝ → ℝ → ℝ → ℂ) → ℝ → ℝ → ℝ → ℂ) (Ψ : ℝ → ℝ → ℝ → ℂ) : ℝ :=
  Real.sqrt (variance3 Q Ψ)

/-- Griffiths Problem 4.1(c), statement only: since `[x, p_y] = 0` (Problem 4.1(a), `comm_x_py`),
the Heisenberg bound `σ_x σ_{p_y} ≥ ħ/2` does not hold: for every `ħ, c > 0` there is a
normalised wave function `Ψ`, square integrable against `x` and `p_y`, with `σ_x σ_{p_y} < c`.
(A product of a narrow Gaussian in `x` and a wide Gaussian in `y`.) The witness is a
concrete three-dimensional Gaussian; computing its integrals is not formalised here. -/
def noBoundXPy_statement : Prop :=
  ∀ ħ : ℝ, 0 < ħ → ∀ c : ℝ, 0 < c → ∃ Ψ : ℝ → ℝ → ℝ → ℂ,
    Normalized3 Ψ ∧
    Integrable (fun p : ℝ × ℝ × ℝ => ‖rX Ψ p.1 p.2.1 p.2.2‖ ^ 2) ∧
    Integrable (fun p : ℝ × ℝ × ℝ => ‖pY ħ Ψ p.1 p.2.1 p.2.2‖ ^ 2) ∧
    stdDev3 rX Ψ * stdDev3 (pY ħ) Ψ < c

/-! ### Equation (4.31): factorisation of the normalisation (finite-range form) -/

/-- Finite-range Fubini factorisation behind Griffiths Eq. (4.31): for `ψ = R(r) Y(θ, φ)` the
integral of `|ψ|² r² sin θ` over `r ∈ [a, b]` factorises into `∫ₐᵇ|R|² r² dr` times
`∫∫|Y|² sin θ dθ dφ`. This is an identity, not a normalisation statement; the normalisation
consequence is `normalization_product`. The infinite-range version of (4.31) needs improper limits
and is not formalised. -/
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

/-! ### Orthogonality for `m ≠ m'` (Eq. 4.33, `φ`-integral) and separation converse -/

/-- Real amplitude `√((2ℓ+1)/(4π) · (ℓ−m)!/(ℓ+m)!)` of the spherical harmonic (Eq. 4.32). -/
def sphAmp (ℓ m : ℕ) : ℝ :=
  Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi) * ((ℓ - m).factorial : ℝ) / ((ℓ + m).factorial : ℝ))

lemma sphHarm_eq_amp (ℓ m : ℕ) (θ φ : ℝ) :
    sphHarm ℓ m θ φ = (sphAmp ℓ m : ℂ) * Complex.exp (I * (m : ℂ) * (φ : ℂ))
      * ((assocLegendre ℓ m (Real.cos θ) : ℝ) : ℂ) := rfl

/-- `∫₀^{2π} e^{ikφ} dφ = 0` for a nonzero integer `k`. -/
lemma integral_exp_int_mul_zero (k : ℤ) (hk : k ≠ 0) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (I * (k : ℂ) * (φ : ℂ)) = 0 := by
  have hik : I * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hk)
  have hd : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => Complex.exp (I * (k : ℂ) * (φ : ℂ)) / (I * (k : ℂ)))
      (Complex.exp (I * (k : ℂ) * (φ : ℂ))) φ := by
    intro φ
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 φ := by
      simpa using (hasDerivAt_id' φ).ofReal_comp
    have h1 := ((h0.const_mul (I * (k : ℂ))).cexp).div_const (I * (k : ℂ))
    convert h1 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hd φ)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have h2 : Complex.exp (I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * I) by
      push_cast; ring]
    exact_mod_cast Complex.exp_int_mul_two_pi_mul_I k
  rw [h2]
  simp

/-- Griffiths Eq. (4.33), the case `m ≠ m'` (any `ℓ, ℓ'`): the `φ`-integral of
`[Y_ℓ^m]* Y_ℓ'^{m'}` vanishes, so `∫₀^π∫₀^{2π} [Y_ℓ^m]* Y_ℓ'^{m'} sin θ dφ dθ = 0`. -/
theorem sphHarm_orthogonal_of_ne (ℓ ℓ' m m' : ℕ) (hmm : m ≠ m') :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (starRingEnd ℂ) (sphHarm ℓ m θ φ) * sphHarm ℓ' m' θ φ * (Real.sin θ : ℂ) = 0 := by
  have hne : ((m' : ℤ) - (m : ℤ)) ≠ 0 := by
    intro h
    apply hmm
    omega
  have hpt : ∀ θ φ : ℝ, (starRingEnd ℂ) (sphHarm ℓ m θ φ) * sphHarm ℓ' m' θ φ * (Real.sin θ : ℂ)
      = (((sphAmp ℓ m * sphAmp ℓ' m' * assocLegendre ℓ m (Real.cos θ)
          * assocLegendre ℓ' m' (Real.cos θ) * Real.sin θ : ℝ)) : ℂ)
        * ((starRingEnd ℂ) (Complex.exp (I * (m : ℂ) * (φ : ℂ)))
          * Complex.exp (I * (m' : ℂ) * (φ : ℂ))) := by
    intro θ φ
    rw [sphHarm_eq_amp, sphHarm_eq_amp]
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hexp : ∀ φ : ℝ, (starRingEnd ℂ) (Complex.exp (I * (m : ℂ) * (φ : ℂ)))
      * Complex.exp (I * (m' : ℂ) * (φ : ℂ))
      = Complex.exp (I * (((m' : ℤ) - (m : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
    intro φ
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal]
    push_cast
    ring
  have hint : ∀ θ : ℝ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (starRingEnd ℂ) (sphHarm ℓ m θ φ) * sphHarm ℓ' m' θ φ * (Real.sin θ : ℂ) = 0 := by
    intro θ
    rw [intervalIntegral.integral_congr (fun φ _ => hpt θ φ)]
    simp only [hexp]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_zero _ hne, mul_zero]
  simp only [hint, intervalIntegral.integral_zero]

/-- Separation converse (Eqs. 4.16–4.17): if a function of `r` equals a function of `(θ, φ)` for
all arguments, then both are constant, so the separation constant of a product solution is well
defined. -/
theorem constant_of_separated {A : ℝ → ℂ} {B : ℝ → ℝ → ℂ}
    (h : ∀ r θ φ : ℝ, A r = B θ φ) :
    (∀ r₁ r₂ : ℝ, A r₁ = A r₂) ∧ (∀ θ₁ φ₁ θ₂ φ₂ : ℝ, B θ₁ φ₁ = B θ₂ φ₂) := by
  constructor
  · intro r₁ r₂
    rw [h r₁ 0 0, h r₂ 0 0]
  · intro θ₁ φ₁ θ₂ φ₂
    rw [← h 0 θ₁ φ₁, ← h 0 θ₂ φ₂]

/-- Griffiths Eq. (4.30), statement only: the volume element `d³r = r² sin θ dr dθ dφ` in spherical
coordinates, `∫_{ℝ³} F d³r = ∫₀^∞ ∫₀^π ∫₀^{2π} F(r sin θ cos φ, r sin θ sin φ, r cos θ) r² sin θ`
for integrable `F`. Proof: change of variables (not in Mathlib in this form). -/
def volume_eq_4_30_statement : Prop :=
  ∀ F : ℝ → ℝ → ℝ → ℂ, MeasureTheory.Integrable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) →
    ∫ p : ℝ × ℝ × ℝ, F p.1 p.2.1 p.2.2
      = ∫ r in Set.Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          F (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) (r * Real.cos θ)
            * ((r : ℂ) ^ 2 * (Real.sin θ : ℂ))

/-- Finite-range normalisation (Eq. 4.31 consequence): if `∫ₐᵇ |R|² r² dr = 1` and
`∫₀^π∫₀^{2π} |Y|² sin θ dφ dθ = 1`, then the product `ψ = RY` has `∫ₐᵇ∫∫ |ψ|² r² sin θ = 1`. -/
theorem normalization_product (R : ℝ → ℂ) (Y : ℝ → ℝ → ℂ) (a b : ℝ)
    (hR : ∫ r in a..b, (starRingEnd ℂ) (R r) * R r * (r : ℂ) ^ 2 = 1)
    (hY : ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ) (Y θ φ) * Y θ φ * (Real.sin θ : ℂ) = 1) :
    ∫ r in a..b, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ) (R r * Y θ φ) * (R r * Y θ φ) * ((r : ℂ) ^ 2 * (Real.sin θ : ℂ)) = 1 := by
  rw [normalization_factorizes, hR, hY, one_mul]

/-! ## 8. Problem 4.2: the cubical infinite well -/

/-- One-dimensional factor `√(2/a) sin(nπx/a)` of the cubical stationary states. -/
def cubeG (a : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt (2 / a) : ℝ) : ℂ) * ((Real.sin ((n * Real.pi / a) * x) : ℝ) : ℂ)

/-- Griffiths Problem 4.2(a): the stationary-state formula of the cubical well,
`ψ = (2/a)^{3/2} sin(n₁πx/a) sin(n₂πy/a) sin(n₃πz/a)`, written as the product of three factors
`cubeG`. NOTE: this is the formula on all of `ℝ³`; it is NOT zero outside the box `[0,a]³`, so it
does not by itself satisfy `Normalized3` (Eq. 4.6). The physical state is its restriction to the
box. The version with the indicator of the box (needed for the normalisation over `ℝ³`) is not
formalised yet; `cubeWave_normalized` is the integral over `[0,a]³`. -/
def cubeWave (a : ℝ) (n₁ n₂ n₃ : ℕ) : ℝ → ℝ → ℝ → ℂ :=
  fun x y z => cubeG a n₁ x * cubeG a n₂ y * cubeG a n₃ z

/-- Griffiths Problem 4.2(a): the energies `E = (π²ħ²/2ma²)(n₁² + n₂² + n₃²)`. -/
def cubeEnergy (ħ m a : ℝ) (n₁ n₂ n₃ : ℕ) : ℝ :=
  Real.pi ^ 2 * ħ ^ 2 / (2 * m * a ^ 2) * ((n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2 + (n₃ : ℝ) ^ 2)

lemma hasDerivAt_cubeG (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (cubeG a n)
      (((Real.sqrt (2 / a) : ℝ) : ℂ)
        * (((n * Real.pi / a) * Real.cos ((n * Real.pi / a) * x) : ℝ) : ℂ)) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.sin ((n * Real.pi / a) * t))
      (Real.cos ((n * Real.pi / a) * x) * ((n * Real.pi / a) * 1)) x :=
    ((hasDerivAt_id' x).const_mul ((n : ℝ) * Real.pi / a)).sin
  have h3 := (h1.ofReal_comp).const_mul ((Real.sqrt (2 / a) : ℝ) : ℂ)
  unfold cubeG
  convert h3 using 1
  push_cast
  ring

/-- Second derivative of a cubical factor: `d²/dx² [√(2/a) sin(kx)] = −k² [√(2/a) sin(kx)]`
with `k = nπ/a` (the 1D building block of Eq. (4.8) for Problem 4.2). -/
lemma cubeG_second_deriv (a : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (cubeG a n)) x = -(((n * Real.pi / a : ℝ) : ℂ) ^ 2) * cubeG a n x := by
  have hd : deriv (cubeG a n) = fun t : ℝ => ((Real.sqrt (2 / a) : ℝ) : ℂ)
      * (((n * Real.pi / a) * Real.cos ((n * Real.pi / a) * t) : ℝ) : ℂ) :=
    funext fun t => (hasDerivAt_cubeG a n t).deriv
  rw [hd]
  have h1 : HasDerivAt (fun t : ℝ => Real.cos ((n * Real.pi / a) * t))
      (-Real.sin ((n * Real.pi / a) * x) * ((n * Real.pi / a) * 1)) x :=
    ((hasDerivAt_id' x).const_mul ((n : ℝ) * Real.pi / a)).cos
  have h2 := ((h1.const_mul ((n : ℝ) * Real.pi / a)).ofReal_comp).const_mul
    ((Real.sqrt (2 / a) : ℝ) : ℂ)
  rw [h2.deriv]
  unfold cubeG
  push_cast
  ring

lemma dX_prod3 (g b c : ℝ → ℂ) :
    dX (fun x y z => g x * b y * c z) = fun x y z => deriv g x * b y * c z := by
  funext x y z
  simp only [dX, deriv_mul_const_field]

lemma dY_prod3 (g b c : ℝ → ℂ) :
    dY (fun x y z => g x * b y * c z) = fun x y z => g x * deriv b y * c z := by
  funext x y z
  simp only [dY, deriv_mul_const_field, deriv_const_mul_field']

lemma dZ_prod3 (g b c : ℝ → ℂ) :
    dZ (fun x y z => g x * b y * c z) = fun x y z => g x * b y * deriv c z := by
  funext x y z
  simp only [dZ, deriv_const_mul_field']

/-- The Cartesian Laplacian of a product of one-dimensional factors. -/
lemma lap3_prod3 (g b c : ℝ → ℂ) :
    lap3 (fun x y z => g x * b y * c z) = fun x y z =>
      deriv (deriv g) x * b y * c z + g x * deriv (deriv b) y * c z
        + g x * b y * deriv (deriv c) z := by
  funext x y z
  simp only [lap3, dX_prod3, dY_prod3, dZ_prod3]

/-- Problem 4.2(a): `∇²ψ = −(k₁² + k₂² + k₃²) ψ` for the cubical stationary states,
with `kᵢ = nᵢπ/a`. -/
lemma lap3_cubeWave (a : ℝ) (n₁ n₂ n₃ : ℕ) :
    lap3 (cubeWave a n₁ n₂ n₃) = fun x y z =>
      (-(((n₁ : ℝ) * Real.pi / a) ^ 2 + ((n₂ : ℝ) * Real.pi / a) ^ 2
          + ((n₃ : ℝ) * Real.pi / a) ^ 2 : ℝ) : ℂ) * cubeWave a n₁ n₂ n₃ x y z := by
  have h := lap3_prod3 (cubeG a n₁) (cubeG a n₂) (cubeG a n₃)
  funext x y z
  have hw : cubeWave a n₁ n₂ n₃ = fun x y z => cubeG a n₁ x * cubeG a n₂ y * cubeG a n₃ z := rfl
  rw [hw, h]
  simp only [cubeG_second_deriv]
  push_cast
  ring

/-- Griffiths Problem 4.2(a): each cubical state is a stationary state (Eq. 4.8, with `V = 0`
inside the box) with energy `E = (π²ħ²/2ma²)(n₁²+n₂²+n₃²)`. -/
theorem cubeWave_TISE (ħ m a : ℝ) (n₁ n₂ n₃ : ℕ) :
    TISE3 ħ m (fun _ _ _ => 0) (cubeWave a n₁ n₂ n₃) (cubeEnergy ħ m a n₁ n₂ n₃) := by
  intro x y z
  rw [lap3_cubeWave]
  simp only [cubeEnergy]
  push_cast
  ring

/-- The wave function vanishes at the walls `x = 0` and `x = a` (boundary condition). -/
lemma cubeG_wall (a : ℝ) (ha : 0 < a) (n : ℕ) :
    cubeG a n 0 = 0 ∧ cubeG a n a = 0 := by
  constructor
  · simp [cubeG]
  · have : (n * Real.pi / a) * a = (n : ℝ) * Real.pi := by
      field_simp
    unfold cubeG
    rw [this, Real.sin_nat_mul_pi]
    simp

/-- `∫₀^a sin²(nπx/a) dx = a/2` for `n ≥ 1` (used in Problem 4.2(a) normalisation). -/
lemma integral_sin_sq_cube (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..a, Real.sin ((n * Real.pi / a) * x) ^ 2 = a / 2 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set k : ℝ := (n : ℝ) * Real.pi / a with hk_def
  have hk : 0 < k := by positivity
  have hk0 : k ≠ 0 := hk.ne'
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun t : ℝ => t / 2 - Real.sin ((2 * k) * t) / (4 * k))
        (Real.sin (k * x) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => Real.sin ((2 * k) * t))
        (Real.cos ((2 * k) * x) * ((2 * k) * 1)) x :=
      ((hasDerivAt_id' x).const_mul (2 * k)).sin
    have h2 := ((hasDerivAt_id' x).div_const 2).sub (h1.div_const (4 * k))
    convert h2 using 1
    have hc : Real.cos ((2 * k) * x) = 2 * Real.cos (k * x) ^ 2 - 1 := by
      rw [show (2 * k) * x = 2 * (k * x) by ring]
      exact Real.cos_two_mul _
    rw [hc]
    field_simp
    linear_combination (8 : ℝ) * Real.sin_sq_add_cos_sq (k * x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hs : Real.sin ((2 * k) * a) = 0 := by
    rw [show (2 * k) * a = ((2 * n : ℕ) : ℝ) * Real.pi by
      rw [hk_def]; push_cast; field_simp]
    exact Real.sin_nat_mul_pi _
  rw [hs]
  simp

/-- The one-dimensional factor is normalised on `[0, a]`: `∫₀^a |√(2/a) sin(nπx/a)|² dx = 1`. -/
lemma cubeG_normalized (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..a, (starRingEnd ℂ) (cubeG a n x) * cubeG a n x = 1 := by
  have hpt : ∀ x : ℝ, (starRingEnd ℂ) (cubeG a n x) * cubeG a n x
      = (((2 / a) * Real.sin ((n * Real.pi / a) * x) ^ 2 : ℝ) : ℂ) := by
    intro x
    have hsq : ((Real.sqrt (2 / a) : ℝ) : ℂ) * ((Real.sqrt (2 / a) : ℝ) : ℂ)
        = ((2 / a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    unfold cubeG
    rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    calc _ = (((Real.sqrt (2 / a) : ℝ) : ℂ) * ((Real.sqrt (2 / a) : ℝ) : ℂ))
          * ((Real.sin ((n * Real.pi / a) * x) : ℝ) : ℂ) ^ 2 := by ring
      _ = ((2 / a : ℝ) : ℂ) * ((Real.sin ((n * Real.pi / a) * x) : ℝ) : ℂ) ^ 2 := by rw [hsq]
      _ = _ := by push_cast; ring
  simp only [hpt]
  rw [intervalIntegral.integral_ofReal]
  have hI : ∫ x in (0 : ℝ)..a, (2 / a) * Real.sin ((n * Real.pi / a) * x) ^ 2 = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_sin_sq_cube a ha n hn]
    field_simp
  rw [hI]
  simp

/-- Griffiths Problem 4.2(a): the cubical stationary states are normalised,
`∫₀^a∫₀^a∫₀^a |ψ|² dx dy dz = 1`. -/
theorem cubeWave_normalized (a : ℝ) (ha : 0 < a) (n₁ n₂ n₃ : ℕ)
    (h₁ : 0 < n₁) (h₂ : 0 < n₂) (h₃ : 0 < n₃) :
    ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..a, ∫ z in (0 : ℝ)..a,
      (starRingEnd ℂ) (cubeWave a n₁ n₂ n₃ x y z) * cubeWave a n₁ n₂ n₃ x y z = 1 := by
  have hpt : ∀ x y z : ℝ, (starRingEnd ℂ) (cubeWave a n₁ n₂ n₃ x y z)
        * cubeWave a n₁ n₂ n₃ x y z
      = ((starRingEnd ℂ) (cubeG a n₁ x) * cubeG a n₁ x)
        * ((starRingEnd ℂ) (cubeG a n₂ y) * cubeG a n₂ y)
        * ((starRingEnd ℂ) (cubeG a n₃ z) * cubeG a n₃ z) := by
    intro x y z
    simp only [cubeWave, map_mul]
    ring
  simp only [hpt]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  rw [cubeG_normalized a ha n₁ h₁, cubeG_normalized a ha n₂ h₂, cubeG_normalized a ha n₃ h₃]
  norm_num

/-! ### Problem 4.2(b),(c): the lowest levels and their degeneracies -/

set_option maxRecDepth 8000 in
/-- Griffiths Problem 4.2(b): the distinct energies (in units `π²ħ²/2ma²`) up to the 14th level.
These are `E = 3, 6, 9, 11, 12, 14, 17, …, 27`; the first fourteen distinct values are listed.
A triple with `n₁²+n₂²+n₃² ≤ 27` has every `nᵢ ≤ 5`, so the search over `{1,…,5}³` is complete. -/
theorem cube_first_levels :
    ((Finset.Icc 1 5 ×ˢ Finset.Icc 1 5 ×ˢ Finset.Icc 1 5).image
        (fun t : ℕ × ℕ × ℕ => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2)).filter (· ≤ 27)
      = {3, 6, 9, 11, 12, 14, 17, 18, 19, 21, 22, 24, 26, 27} := by
  decide

set_option maxRecDepth 8000 in
/-- Griffiths Problem 4.2(b): degeneracies of the energies `E₁,…,E₆ = 3, 6, 9, 11, 12, 14`
(number of triples `(n₁, n₂, n₃)` with the given sum of squares) are `1, 3, 3, 3, 1, 6`. -/
theorem cube_degeneracies_first_six :
    [3, 6, 9, 11, 12, 14].map (fun v =>
      ((Finset.Icc 1 5 ×ˢ Finset.Icc 1 5 ×ˢ Finset.Icc 1 5).filter
        (fun t : ℕ × ℕ × ℕ => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = v)).card)
      = [1, 3, 3, 3, 1, 6] := by
  decide

set_option maxRecDepth 8000 in
/-- Griffiths Problem 4.2(c): the fourteenth distinct energy is `E₁₄ = 27` (units `π²ħ²/2ma²`),
and its degeneracy is 4: the states `(1,1,5)` (three orderings) and `(3,3,3)`. -/
theorem cube_degeneracy_E14 :
    ((Finset.Icc 1 5 ×ˢ Finset.Icc 1 5 ×ˢ Finset.Icc 1 5).filter
      (fun t : ℕ × ℕ × ℕ => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 27)).card = 4 := by
  decide

/-! ## 9. Problem 4.3: potentials for which a given function is a stationary state -/

/-- The radial part of the spherical Laplacian (Eq. 4.13) for a function of `r` alone:
`(1/r²) d/dr (r² df/dr)`. -/
def lapRad (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  1 / (r : ℂ) ^ 2 * deriv (fun s : ℝ => (s : ℂ) ^ 2 * deriv f s) r

/-- For a function of `r` alone, the spherical Laplacian of Eq. (4.13) reduces to `lapRad`. -/
lemma lapSph_radial (f : ℝ → ℂ) (r θ φ : ℝ) :
    lapSph (fun a _ _ => f a) r θ φ = lapRad f r := by
  simp [lapSph, lapRad]

lemma hasDerivAt_sq_ofReal (s : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (s : ℂ)) s := by
  have h := (hasDerivAt_pow 2 (s : ℂ)).comp_ofReal
  convert h using 1
  norm_num

/-- If `f' = c f` then `∇²f = (c² + 2c/r) f` (radial). -/
lemma lapRad_of_const (f : ℝ → ℂ) (c : ℂ) (hf : ∀ s : ℝ, HasDerivAt f (c * f s) s)
    (r : ℝ) (hr : r ≠ 0) :
    lapRad f r = (c ^ 2 + 2 * c / (r : ℂ)) * f r := by
  have hfun : (fun s : ℝ => (s : ℂ) ^ 2 * deriv f s)
      = fun s : ℝ => (s : ℂ) ^ 2 * (c * f s) :=
    funext fun s : ℝ => by rw [(hf s).deriv]
  have key : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2 * (c * f s))
      (2 * (r : ℂ) * (c * f r) + (r : ℂ) ^ 2 * (c * (c * f r))) r :=
    (hasDerivAt_sq_ofReal r).mul ((hf r).const_mul c)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  unfold lapRad
  rw [hfun, key.deriv]
  field_simp
  ring

/-- If `f' = −(2s/a²) f` (Gaussian) then `∇²f = (4r²/a⁴ − 6/a²) f`. -/
lemma lapRad_of_gauss (f : ℝ → ℂ) (a : ℝ) (ha : a ≠ 0)
    (hf : ∀ s : ℝ, HasDerivAt f (-(2 * (s : ℂ) / (a : ℂ) ^ 2) * f s) s) (r : ℝ) (hr : r ≠ 0) :
    lapRad f r = (4 * (r : ℂ) ^ 2 / (a : ℂ) ^ 4 - 6 / (a : ℂ) ^ 2) * f r := by
  have hfun : (fun s : ℝ => (s : ℂ) ^ 2 * deriv f s)
      = fun s : ℝ => (s : ℂ) ^ 2 * (-(2 * (s : ℂ) / (a : ℂ) ^ 2) * f s) :=
    funext fun s : ℝ => by rw [(hf s).deriv]
  have h2 : HasDerivAt (fun s : ℝ => -(2 * (s : ℂ) / (a : ℂ) ^ 2)) (-(2 / (a : ℂ) ^ 2)) r := by
    have := ((((hasDerivAt_id' r).ofReal_comp).const_mul (2 : ℂ)).div_const ((a : ℂ) ^ 2)).neg
    convert this using 1
    push_cast
    ring
  have key : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2 * (-(2 * (s : ℂ) / (a : ℂ) ^ 2) * f s))
      (2 * (r : ℂ) * (-(2 * (r : ℂ) / (a : ℂ) ^ 2) * f r)
        + (r : ℂ) ^ 2 * (-(2 / (a : ℂ) ^ 2) * f r
          + -(2 * (r : ℂ) / (a : ℂ) ^ 2) * (-(2 * (r : ℂ) / (a : ℂ) ^ 2) * f r))) r :=
    (hasDerivAt_sq_ofReal r).mul (h2.mul (hf r))
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  unfold lapRad
  rw [hfun, key.deriv]
  field_simp
  ring

/-- Derivative of `A e^{−r/a}`. -/
lemma hasDerivAt_exp_lin (A : ℂ) (a : ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => A * Complex.exp (-(t : ℂ) / (a : ℂ)))
      (-(1 / (a : ℂ)) * (A * Complex.exp (-(s : ℂ) / (a : ℂ)))) s := by
  have h : HasDerivAt (fun z : ℂ => -z / (a : ℂ)) (-(1 / (a : ℂ))) (s : ℂ) := by
    have := ((hasDerivAt_id' (s : ℂ)).neg).div_const (a : ℂ)
    convert this using 1
    ring
  have h2 := ((h.cexp).const_mul A).comp_ofReal
  convert h2 using 1
  ring

/-- Derivative of `A e^{−r²/a²}`. -/
lemma hasDerivAt_exp_sq (A : ℂ) (a : ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => A * Complex.exp (-(t : ℂ) ^ 2 / (a : ℂ) ^ 2))
      (-(2 * (s : ℂ) / (a : ℂ) ^ 2) * (A * Complex.exp (-(s : ℂ) ^ 2 / (a : ℂ) ^ 2))) s := by
  have h : HasDerivAt (fun z : ℂ => -z ^ 2 / (a : ℂ) ^ 2) (-(2 * (s : ℂ)) / (a : ℂ) ^ 2)
      (s : ℂ) := by
    have := ((hasDerivAt_pow 2 (s : ℂ)).neg).div_const ((a : ℂ) ^ 2)
    convert this using 1
    norm_num <;> ring
  have h2 := ((h.cexp).const_mul A).comp_ofReal
  convert h2 using 1
  ring

/-- Problem 4.3(a) (verification): `ψ = A e^{−r/a}` solves the spherical equation (Eq. 4.14)
with `V(r) = −ħ²/(m a r)` and `E = −ħ²/(2ma²)`. -/
theorem p4_3a_is_solution (ħ m a : ℝ) (A : ℂ) (ha : a ≠ 0) (hm : m ≠ 0) :
    sphericalTISE ħ m (fun r => -(ħ ^ 2) / (m * a * r))
      (fun r _ _ => A * Complex.exp (-(r : ℂ) / (a : ℂ))) (-(ħ ^ 2) / (2 * m * a ^ 2)) := by
  intro r θ φ hr _ _
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hL := lapSph_radial (fun s : ℝ => A * Complex.exp (-(s : ℂ) / (a : ℂ))) r θ φ
  rw [hL, lapRad_of_const _ (-(1 / (a : ℂ))) (hasDerivAt_exp_lin A a) r hr.ne']
  push_cast
  field_simp
  ring

/-- Problem 4.3(a) (uniqueness): if `ψ = A e^{−r/a}` solves the spherical equation for some
potential `V(r) → 0` as `r → ∞`, then `E = −ħ²/(2ma²)` and `V(r) = −ħ²/(mar)`. -/
theorem p4_3a_unique (ħ m a : ℝ) (A : ℂ) (hA : A ≠ 0) (ha : a ≠ 0) (hm : m ≠ 0)
    {V : ℝ → ℝ} {E : ℝ} (hV : Tendsto V atTop (𝓝 0))
    (hT : sphericalTISE ħ m V (fun r _ _ => A * Complex.exp (-(r : ℂ) / (a : ℂ))) E) :
    E = -(ħ ^ 2 / (2 * m * a ^ 2)) ∧ ∀ r : ℝ, 0 < r → V r = -(ħ ^ 2 / (m * a * r)) := by
  have hkey : ∀ r : ℝ, 0 < r → V r + ħ ^ 2 / (m * a) * r⁻¹ = E + ħ ^ 2 / (2 * m * a ^ 2) := by
    intro r hr
    have h := hT r (Real.pi / 2) 0 hr (by positivity) (by linarith [Real.pi_pos])
    have hL := lapSph_radial (fun s : ℝ => A * Complex.exp (-(s : ℂ) / (a : ℂ))) r (Real.pi / 2) 0
    rw [hL, lapRad_of_const _ (-(1 / (a : ℂ))) (hasDerivAt_exp_lin A a) r hr.ne'] at h
    have hψ : A * Complex.exp (-(r : ℂ) / (a : ℂ)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hA) (Complex.exp_ne_zero _)
    have h' : (V r : ℂ) = (E : ℂ) + (ħ : ℂ) ^ 2 / (2 * (m : ℂ))
        * ((-(1 / (a : ℂ))) ^ 2 + 2 * (-(1 / (a : ℂ))) / (r : ℂ)) := by
      apply mul_right_cancel₀ hψ
      linear_combination h
    have h'' : V r = E + ħ ^ 2 / (2 * m) * ((1 / a ^ 2) - 2 / (a * r)) := by
      have : ((V r : ℝ) : ℂ) = ((E + ħ ^ 2 / (2 * m) * ((1 / a ^ 2) - 2 / (a * r)) : ℝ) : ℂ) := by
        push_cast
        rw [h']
        ring
      exact_mod_cast this
    rw [h'']
    ring
  have hlim : Tendsto (fun r : ℝ => V r + ħ ^ 2 / (m * a) * r⁻¹) atTop (𝓝 0) := by
    have h2 : Tendsto (fun r : ℝ => ħ ^ 2 / (m * a) * r⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (ħ ^ 2 / (m * a)))
    simpa using hV.add h2
  have hconst : Tendsto (fun _ : ℝ => E + ħ ^ 2 / (2 * m * a ^ 2)) atTop (𝓝 0) :=
    hlim.congr' (by filter_upwards [eventually_gt_atTop 0] with r hr using hkey r hr)
  have hc0 : E + ħ ^ 2 / (2 * m * a ^ 2) = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  refine ⟨by linarith, fun r hr => ?_⟩
  have e := hkey r hr
  have e2 : V r = -(ħ ^ 2 / (m * a)) * r⁻¹ := by linarith
  rw [e2]
  ring

/-- Problem 4.3(b) (verification): `ψ = A e^{−r²/a²}` solves the spherical equation (Eq. 4.14)
with `V(r) = 2ħ²r²/(ma⁴)` and `E = 3ħ²/(ma²)`. -/
theorem p4_3b_is_solution (ħ m a : ℝ) (A : ℂ) (ha : a ≠ 0) (hm : m ≠ 0) :
    sphericalTISE ħ m (fun r => 2 * ħ ^ 2 * r ^ 2 / (m * a ^ 4))
      (fun r _ _ => A * Complex.exp (-(r : ℂ) ^ 2 / (a : ℂ) ^ 2)) (3 * ħ ^ 2 / (m * a ^ 2)) := by
  intro r θ φ hr _ _
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hL := lapSph_radial (fun s : ℝ => A * Complex.exp (-(s : ℂ) ^ 2 / (a : ℂ) ^ 2)) r θ φ
  rw [hL, lapRad_of_gauss _ a ha (fun s => hasDerivAt_exp_sq A a s) r hr.ne']
  push_cast
  field_simp
  ring

/-- Problem 4.3(b) (uniqueness): if `ψ = A e^{−r²/a²}` solves the spherical equation with a
potential satisfying `V(r) → 0` as `r → 0⁺` (i.e. `V(0) = 0`), then `E = 3ħ²/(ma²)` and
`V(r) = 2ħ²r²/(ma⁴)`. -/
theorem p4_3b_unique (ħ m a : ℝ) (A : ℂ) (hA : A ≠ 0) (ha : a ≠ 0) (hm : m ≠ 0)
    {V : ℝ → ℝ} {E : ℝ} (hV0 : Tendsto V (𝓝[>] 0) (𝓝 0))
    (hT : sphericalTISE ħ m V (fun r _ _ => A * Complex.exp (-(r : ℂ) ^ 2 / (a : ℂ) ^ 2)) E) :
    E = 3 * ħ ^ 2 / (m * a ^ 2) ∧ ∀ r : ℝ, 0 < r → V r = 2 * ħ ^ 2 * r ^ 2 / (m * a ^ 4) := by
  have hkey : ∀ r : ℝ, 0 < r →
      V r = E + ħ ^ 2 / (2 * m) * (4 * r ^ 2 / a ^ 4 - 6 / a ^ 2) := by
    intro r hr
    have h := hT r (Real.pi / 2) 0 hr (by positivity) (by linarith [Real.pi_pos])
    have hL := lapSph_radial (fun s : ℝ => A * Complex.exp (-(s : ℂ) ^ 2 / (a : ℂ) ^ 2)) r
      (Real.pi / 2) 0
    rw [hL, lapRad_of_gauss _ a ha (fun s => hasDerivAt_exp_sq A a s) r hr.ne'] at h
    have hψ : A * Complex.exp (-(r : ℂ) ^ 2 / (a : ℂ) ^ 2) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hA) (Complex.exp_ne_zero _)
    have h' : (V r : ℂ) = (E : ℂ) + (ħ : ℂ) ^ 2 / (2 * (m : ℂ))
        * (4 * (r : ℂ) ^ 2 / (a : ℂ) ^ 4 - 6 / (a : ℂ) ^ 2) := by
      apply mul_right_cancel₀ hψ
      linear_combination h
    have h'' : ((V r : ℝ) : ℂ)
        = ((E + ħ ^ 2 / (2 * m) * (4 * r ^ 2 / a ^ 4 - 6 / a ^ 2) : ℝ) : ℂ) := by
      push_cast
      rw [h']
    exact_mod_cast h''
  have hcont : Continuous (fun r : ℝ => E + ħ ^ 2 / (2 * m) * (4 * r ^ 2 / a ^ 4 - 6 / a ^ 2)) := by
    fun_prop
  have hlim : Tendsto (fun r : ℝ => E + ħ ^ 2 / (2 * m) * (4 * r ^ 2 / a ^ 4 - 6 / a ^ 2))
      (𝓝[>] 0) (𝓝 (E + ħ ^ 2 / (2 * m) * (4 * 0 ^ 2 / a ^ 4 - 6 / a ^ 2))) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hV' : Tendsto V (𝓝[>] 0) (𝓝 (E + ħ ^ 2 / (2 * m) * (4 * 0 ^ 2 / a ^ 4 - 6 / a ^ 2))) :=
    hlim.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => (hkey r hr).symm)
  have hz := tendsto_nhds_unique hV' hV0
  have hE : E = 3 * ħ ^ 2 / (m * a ^ 2) := by
    have e3 : 3 * ħ ^ 2 / (m * a ^ 2) = ħ ^ 2 / (2 * m) * (6 / a ^ 2) := by
      field_simp
      ring
    have e4 : E + ħ ^ 2 / (2 * m) * (4 * 0 ^ 2 / a ^ 4 - 6 / a ^ 2)
        = E - ħ ^ 2 / (2 * m) * (6 / a ^ 2) := by ring
    rw [e3]
    linarith [hz, e4]
  refine ⟨hE, fun r hr => ?_⟩
  rw [hkey r hr, hE]
  field_simp
  ring

end Griffiths.Ch4
