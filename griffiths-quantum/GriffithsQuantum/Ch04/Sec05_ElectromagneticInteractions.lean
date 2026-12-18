import Mathlib
import GriffithsQuantum.Core.Basic

/-!
# Electromagnetic interactions (Griffiths §4.5, Eqs. 4.186–4.214, Problems 4.42–4.45)

Summary of the section. A charged particle (charge `q`, mass `m`) in fields
`E = −∇ϕ − ∂A/∂t`, `B = ∇ × A` obeys the Lorentz force law (Eq. 4.186); the
classical Hamiltonian `H = (p − qA)²/2m + qϕ` (Eq. 4.188) gives, under
`p ↦ −iħ∇`, the minimal-coupling Schrödinger equation (Eqs. 4.190–4.191).
Under a gauge transformation `ϕ ↦ ϕ − ∂Λ/∂t`, `A ↦ A + ∇Λ` (Eq. 4.196) the
wave function acquires the phase `e^{iqΛ/ħ}` (Eq. 4.197). The Aharonov–Bohm
effect (Example 4.6, Eqs. 4.198–4.206) is the statement that the vector
potential, through the flux enclosed by a ring, shifts the allowed energies
even where `B = 0`; the phase difference of the two arms of the interferometer
is `qΦ/ħ` (Eqs. 4.209–4.214).

Conventions. The book sets `ħ = 1` implicitly in Eqs. (4.190)–(4.191) (it
writes `p → −i∇`); we keep `ħ` explicit throughout, so every formula reduces to
the book's at `ħ = 1`. Vector fields are `Fin 3 → ℝ`; partial derivatives are
Mathlib `deriv` along coordinate directions (`Function.update`), so theorems
carry explicit differentiability hypotheses. One-dimensional (x-only) versions
of the operator identities are proved where the book's argument is
one-dimensional in substance (Problems 4.42(a), 4.44, 4.45(a),(b)); the
three-dimensional statements are recorded as `_statement` propositions where
the full vector calculus is not formalised.
-/

noncomputable section

open Complex intervalIntegral Quantum Real
open scoped ComplexConjugate

namespace Griffiths.Ch4

/-! ## Partial derivatives and fields -/

/-- `∂f/∂xᵢ` for a real function `f(r,t)` on `ℝ³ × ℝ` (coordinate direction `i`). -/
def partialR (f : (Fin 3 → ℝ) → ℝ → ℝ) (i : Fin 3) (r : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s : ℝ => f (Function.update r i s) t) (r i)

/-- `∂f/∂xᵢ` for a complex function `f(r,t)` on `ℝ³ × ℝ`. -/
def partialC (f : (Fin 3 → ℝ) → ℝ → ℂ) (i : Fin 3) (r : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  deriv (fun s : ℝ => f (Function.update r i s) t) (r i)

/-- `∂f/∂t` for a real function `f(r,t)`. -/
def timeDerivR (f : (Fin 3 → ℝ) → ℝ → ℝ) (r : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s : ℝ => f r s) t

/-- Electric field `E = −∇ϕ − ∂A/∂t` (Griffiths Eq. 4.189). -/
def elecField (ϕ : (Fin 3 → ℝ) → ℝ → ℝ) (A : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (r : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun i => -partialR ϕ i r t - timeDerivR (fun r s => A r s i) r t

/-- Magnetic field `B = ∇ × A` (Griffiths Eq. 4.189), with cyclic indices:
`(∇×A)ᵢ = ∂_{i+1} A_{i+2} − ∂_{i+2} A_{i+1}`. -/
def magField (A : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (r : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun i => partialR (fun r s => A r s (i + 2)) (i + 1) r t
    - partialR (fun r s => A r s (i + 1)) (i + 2) r t

/-- Lorentz force `F = q (E + v × B)` (Griffiths Eq. 4.186). -/
def lorentzForce (q : ℝ) (E v B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  q • (E + crossProduct v B)

/-- Gauge transformation of the potentials (Griffiths Eq. 4.196):
`ϕ' = ϕ − ∂Λ/∂t`, `A' = A + ∇Λ`. -/
def gaugeϕ (ϕ : (Fin 3 → ℝ) → ℝ → ℝ) (Λ : (Fin 3 → ℝ) → ℝ → ℝ) :
    (Fin 3 → ℝ) → ℝ → ℝ :=
  fun r t => ϕ r t - timeDerivR Λ r t

/-- See `gaugeϕ`: the vector-potential half of Eq. (4.196), `A' = A + ∇Λ`. -/
def gaugeA (A : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (Λ : (Fin 3 → ℝ) → ℝ → ℝ) :
    (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ :=
  fun r t => fun i => A r t i + partialR Λ i r t

/-- Gauge-transformed wave function `Ψ' = e^{iqΛ/ħ} Ψ` (Griffiths Eq. 4.197). -/
def gaugeWave (ħ q : ℝ) (Λ : (Fin 3 → ℝ) → ℝ → ℝ) (Ψ : (Fin 3 → ℝ) → ℝ → ℂ) :
    (Fin 3 → ℝ) → ℝ → ℂ :=
  fun r t => exp (I * ((q * Λ r t / ħ : ℝ) : ℂ)) * Ψ r t

/-! ## Minimal coupling in one dimension

The component `−iħ∂ₓ − qA` of `p − qA` acting on a (time-dependent) wave
function, and the one-dimensional minimal-coupling Schrödinger equation
(Griffiths Eq. 4.191 with the x-dependence only). -/

/-- `D Ψ = (−iħ ∂ₓ − qA) Ψ` for `Ψ(x,t)`. -/
def minD1 (ħ q : ℝ) (A : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x t => -I * ħ * pdx Ψ x t - (q * A x t : ℂ) * Ψ x t

/-- One-dimensional minimal-coupling Schrödinger equation (Griffiths Eq. 4.191):
`iħ ∂Ψ/∂t = (1/2m)(−iħ∂ₓ − qA)²Ψ + qϕΨ`. -/
def MinCoupling1D (ħ m q : ℝ) (A ϕ : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t, I * ħ * pdt Ψ x t
    = (1 / (2 * (m : ℂ))) * (-I * ħ * pdx (minD1 ħ q A Ψ) x t
        - (q * A x t : ℂ) * minD1 ħ q A Ψ x t) + (q * ϕ x t : ℂ) * Ψ x t

/-- Three-dimensional minimal-coupling operator `Π_i = −iħ∂_i − qA_i` on `Ψ(r,t)`. -/
def piOp (ħ q : ℝ) (A : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (Ψ : (Fin 3 → ℝ) → ℝ → ℂ)
    (i : Fin 3) (r : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  -I * ħ * partialC Ψ i r t - (q * A r t i : ℂ) * Ψ r t

/-- Three-dimensional minimal-coupling Schrödinger equation (Griffiths Eq. 4.191),
`iħ ∂Ψ/∂t = [(1/2m) Σᵢ Πᵢ² + qϕ] Ψ`, with `Πᵢ²` the `i`-th component applied twice. -/
def MinCoupling3D (ħ m q : ℝ) (A : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (ϕ : (Fin 3 → ℝ) → ℝ → ℝ) (Ψ : (Fin 3 → ℝ) → ℝ → ℂ) : Prop :=
  ∀ r t, I * ħ * (deriv (fun s => Ψ r s) t)
    = (1 / (2 * (m : ℂ))) * ∑ i : Fin 3, piOp ħ q A (fun r' t' => piOp ħ q A Ψ i r' t') i r t
      + (q * ϕ r t : ℂ) * Ψ r t

/-! ## Example 4.6: the Aharonov–Bohm ring (Eqs. 4.198–4.206)

A particle on a ring of radius `b` in the field-free region outside a solenoid
of flux `Φ`; the vector potential on the ring is `A_φ = Φ/(2πb)` (Eq. 4.198). -/

/-- Flux-carrying vector potential outside the solenoid, Eq. (4.198):
`A = Φ/(2πr) φ̂`, written in Cartesian components `(−y, x, 0) Φ/(2π(x²+y²))`. -/
def solenoidA (Φ x y : ℝ) : Fin 3 → ℝ :=
  ![-(Φ / (2 * π * (x ^ 2 + y ^ 2))) * y, (Φ / (2 * π * (x ^ 2 + y ^ 2))) * x, 0]

/-- The Hamiltonian on the ring (Griffiths Eq. 4.200, left-hand side):
`Ĥ = (1/2m)[ −(ħ²/b²) d²/dφ² + (qΦ/2πb)² + i ħ qΦ/(πb²) d/dφ ]`. -/
def ringH (ħ m q b Φ : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun φ => (1 / (2 * (m : ℂ))) *
    (-((ħ : ℂ) ^ 2 / (b : ℂ) ^ 2) * deriv (deriv f) φ
      + (I * ħ * q * Φ / (π * b ^ 2)) * deriv f φ
      + ((q : ℂ) * Φ / (2 * π * b)) ^ 2 * f φ)

/-- Griffiths Example 4.6, Eqs. (4.203)–(4.206): for real `λ`, the plane wave
`e^{iλφ}` is an eigenfunction of the ring Hamiltonian with eigenvalue
`(ħ²/2mb²)(λ − β)²`, where `β = qΦ/(2πħ)` (Eq. 4.202). In particular the energy
`E = (ħ²/2mb²)(λ − β)²` is attained by `e^{iλφ}` exactly when `λ = β ± b√(2mE)/ħ`
(Eq. 4.204), and the ODE (4.201) holds for it. -/
theorem ring_plane_wave {ħ m q b Φ : ℝ} (hħ : ħ ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) (l : ℝ) :
    ringH ħ m q b Φ (fun φ : ℝ => exp (I * (l : ℂ) * (φ : ℂ))) =
      fun φ : ℝ => ((ħ ^ 2 / (2 * m * b ^ 2) * (l - q * Φ / (2 * π * ħ)) ^ 2 : ℝ) : ℂ)
        * exp (I * (l : ℂ) * (φ : ℂ)) := by
  have hd : ∀ φ : ℝ, HasDerivAt (fun y : ℝ => exp (I * (l : ℂ) * (y : ℂ)))
      (exp (I * (l : ℂ) * (φ : ℂ)) * (I * (l : ℂ))) φ := by
    intro φ
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 φ := by
      simpa using (hasDerivAt_id φ).ofReal_comp
    exact ((h1.const_mul (I * (l : ℂ))).cexp).congr_deriv (by ring)
  have hf : deriv (fun y : ℝ => exp (I * (l : ℂ) * (y : ℂ)))
      = fun φ : ℝ => exp (I * (l : ℂ) * (φ : ℂ)) * (I * (l : ℂ)) :=
    funext fun φ => (hd φ).deriv
  have hff : ∀ φ : ℝ, deriv (deriv (fun y : ℝ => exp (I * (l : ℂ) * (y : ℂ)))) φ
      = (I * (l : ℂ)) * ((I * (l : ℂ)) * exp (I * (l : ℂ) * (φ : ℂ))) := by
    intro φ
    rw [hf]
    rw [((hd φ).mul_const (I * (l : ℂ))).deriv]
    ring
  funext φ
  unfold ringH
  simp only
  rw [hff φ, hf]
  simp only
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring


/-! ## One-dimensional gauge covariance of the kinetic operator

Griffiths Eqs. (4.208)–(4.211) and Problem 4.45(b). The operator
`D = −iħ∂ₓ − qA` acts on `e^{ig}f` as `e^{ig}(−iħ∂ₓ f)` whenever `ħ g' = qA`. -/

/-- The operator `D = −iħ∂ₓ − qA` on a time-independent wave function `ψ(x)`
(the x-component of `p − qA`, Griffiths Eq. 4.190 in one dimension). -/
def Dop (ħ q : ℝ) (A : ℝ → ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun x => -I * ħ * deriv ψ x - (q * A x : ℂ) * ψ x

/-- Griffiths Eq. (4.209) in one dimension: the phase `g(x) = (q/ħ) ∫₀ˣ A(s) ds`. -/
def gaugePhase (ħ q : ℝ) (A : ℝ → ℝ) (x : ℝ) : ℝ :=
  q / ħ * ∫ s in (0 : ℝ)..x, A s

/-- `g' = (q/ħ) A` for the phase of Eq. (4.209) (the identity `∇g = (q/ħ)A` used
after Eq. (4.209)), for continuous `A`. -/
theorem gaugePhase_hasDerivAt {ħ q : ℝ} {A : ℝ → ℝ} (hA : Continuous A) (x : ℝ) :
    HasDerivAt (gaugePhase ħ q A) (q / ħ * A x) x := by
  unfold gaugePhase
  exact ((hA.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul (q / ħ)

/-- Griffiths Eq. (4.210), one-dimensional form (Problem 4.45(b)): if `ħ g' = qA`
then `D (e^{ig} f) = e^{ig} (−iħ f')`. -/
theorem Dop_gauge_phase {ħ q : ℝ} (hħ : ħ ≠ 0) (A g : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (q / ħ * A x) x) (f : ℝ → ℂ) (hf : Differentiable ℝ f)
    (x : ℝ) :
    Dop ħ q A (fun y => exp (I * (g y : ℂ)) * f y) x
      = exp (I * (g x : ℂ)) * (-I * ħ * deriv f x) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hgc : HasDerivAt (fun y => (g y : ℂ)) ((q / ħ * A x : ℝ) : ℂ) x :=
    (hg x).ofReal_comp
  have hexp : HasDerivAt (fun y => exp (I * (g y : ℂ)))
      (exp (I * (g x : ℂ)) * (I * ((q / ħ * A x : ℝ) : ℂ))) x :=
    (hgc.const_mul I).cexp
  have hprod := hexp.mul (hf x).hasDerivAt
  have hd : deriv (fun y => exp (I * (g y : ℂ)) * f y) x
      = exp (I * (g x : ℂ)) * (I * ((q / ħ * A x : ℝ) : ℂ)) * f x
        + exp (I * (g x : ℂ)) * deriv f x := hprod.deriv
  unfold Dop
  rw [hd]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Griffiths Eq. (4.211), one-dimensional form (Problem 4.45(b)):
`D² (e^{ig} f) = −ħ² e^{ig} f''`. -/
theorem Dop_sq_gauge_phase {ħ q : ℝ} (hħ : ħ ≠ 0) (A g : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (q / ħ * A x) x) (f : ℝ → ℂ)
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f)) (x : ℝ) :
    Dop ħ q A (Dop ħ q A (fun y => exp (I * (g y : ℂ)) * f y)) x
      = -((ħ : ℂ) ^ 2) * exp (I * (g x : ℂ)) * deriv (deriv f) x := by
  have h1 : Dop ħ q A (fun y => exp (I * (g y : ℂ)) * f y)
      = fun y => exp (I * (g y : ℂ)) * (-I * ħ * deriv f y) :=
    funext fun y => Dop_gauge_phase hħ A g hg f hf y
  have hf2 : Differentiable ℝ (fun y => -I * ħ * deriv f y) :=
    fun y => ((hf' y).const_mul _)
  have h2 := Dop_gauge_phase hħ A g hg (fun y => -I * ħ * deriv f y) hf2 x
  rw [h1, h2, ((hf' x).hasDerivAt.const_mul (-I * (ħ : ℂ))).deriv]
  linear_combination (exp (I * (g x : ℂ)) * (ħ : ℂ) ^ 2 * deriv (deriv f) x) * I_sq

/-! ## Problem 4.45(a): expansion of `(−iħ∂ₓ − qA)²` (one-dimensional form of Eq. 4.199)

In three dimensions `(−iħ∇ − qA)² = −ħ²∇² + 2iħq A·∇ + iħq(∇·A) + q²A²`; the
term `iħq(∇·A)` vanishes in the Griffiths gauge `∇·A = 0` (Example 4.6). The
one-dimensional identity below is the x-component computation. -/

/-- Griffiths Problem 4.45(a), one-dimensional form: for `A` differentiable and `f`
twice differentiable,
`(−iħ∂ − qA)² f = −ħ² f'' + 2iħqA f' + iħq A' f + q²A² f`. -/
theorem Dop_sq_expand {ħ q : ℝ} (A : ℝ → ℝ) (hA : Differentiable ℝ A)
    (f : ℝ → ℂ) (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f)) (x : ℝ) :
    Dop ħ q A (Dop ħ q A f) x
      = -((ħ : ℂ) ^ 2) * deriv (deriv f) x + 2 * I * ħ * q * A x * deriv f x
        + I * ħ * q * deriv A x * f x + ((q : ℂ) * A x) ^ 2 * f x := by
  have hA' : HasDerivAt (fun y => (q * A y : ℂ)) ((q * deriv A x : ℝ) : ℂ) x := by
    have h := ((hA x).hasDerivAt.const_mul q).ofReal_comp
    simpa using h
  have hDf : HasDerivAt (fun y => -I * ħ * deriv f y - (q * A y : ℂ) * f y)
      (-I * ħ * deriv (deriv f) x - ((q * deriv A x : ℝ) : ℂ) * f x
        - (q * A x : ℂ) * deriv f x) x := by
    have h1 := (hf' x).hasDerivAt.const_mul (-I * (ħ : ℂ))
    have h2 := hA'.mul (hf x).hasDerivAt
    convert h1.sub h2 using 1 <;> first | rfl | (push_cast; ring)
  have hDd : deriv (Dop ħ q A f) x
      = -I * ħ * deriv (deriv f) x - ((q * deriv A x : ℝ) : ℂ) * f x
        - (q * A x : ℂ) * deriv f x := hDf.deriv
  show -I * ħ * deriv (Dop ħ q A f) x - (q * A x : ℂ) * Dop ħ q A f x = _
  rw [hDd]
  unfold Dop
  push_cast
  linear_combination ((ħ : ℂ) ^ 2 * deriv (deriv f) x) * I_sq

/-- The derivative of `x ↦ x ψ(x)` (Griffiths Problem 4.42(a) bookkeeping). -/
theorem deriv_xOp {ψ : ℝ → ℂ} (hψ : Differentiable ℝ ψ) (x : ℝ) :
    deriv (xOp ψ) x = ψ x + (x : ℂ) * deriv ψ x := by
  have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have h := hx.mul (hψ x).hasDerivAt
  have h' : HasDerivAt (fun y : ℝ => (y : ℂ) * ψ y) (1 * ψ x + (x : ℂ) * deriv ψ x) x := h
  unfold xOp
  rw [h'.deriv]
  ring

/-- Griffiths Problem 4.42(a), operator form: the commutator of the kinetic operator
`K = (1/2m)(−iħ∂ − qA)²` with position is `[K, x̂] = −(iħ/m)(−iħ∂ − qA)`, i.e.
`K(xψ) − x Kψ = −(iħ/m) D ψ`. Hence `(i/ħ)[K, x̂] = (1/m) D`, which is the
Ehrenfest relation `d⟨x⟩/dt = ⟨p − qA⟩/m` of Eq. (4.192) (the expectation-value
step is the generalized Ehrenfest theorem (3.73), `Quantum.ehrenfest`). -/
theorem commutator_kinetic_x {ħ m q : ℝ} (A : ℝ → ℝ) (hA : Differentiable ℝ A)
    (ψ : ℝ → ℂ) (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ)) (x : ℝ) :
    (1 / (2 * (m : ℂ))) * Dop ħ q A (Dop ħ q A (xOp ψ)) x
      - (x : ℂ) * ((1 / (2 * (m : ℂ))) * Dop ħ q A (Dop ħ q A ψ) x)
      = -(I * (ħ : ℂ) / (m : ℂ)) * Dop ħ q A ψ x := by
  have hxd : Differentiable ℝ (xOp ψ) := by
    intro y
    have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := by
      simpa using (hasDerivAt_id y).ofReal_comp
    exact (hx.mul (hψ y).hasDerivAt).differentiableAt
  have hxd' : Differentiable ℝ (deriv (xOp ψ)) := by
    intro y
    have hfun : deriv (xOp ψ) = fun y => ψ y + (y : ℂ) * deriv ψ y := funext (deriv_xOp hψ)
    rw [hfun]
    have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := by
      simpa using (hasDerivAt_id y).ofReal_comp
    exact ((hψ y).hasDerivAt.add (hx.mul (hψ' y).hasDerivAt)).differentiableAt
  rw [Dop_sq_expand A hA (xOp ψ) hxd hxd' x, Dop_sq_expand A hA ψ hψ hψ' x]
  have hfun : deriv (xOp ψ) = fun y => ψ y + (y : ℂ) * deriv ψ y := funext (deriv_xOp hψ)
  have hdd : deriv (deriv (xOp ψ)) x = deriv ψ x + (1 * deriv ψ x + (x : ℂ) * deriv (deriv ψ) x) := by
    rw [hfun]
    have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    exact ((hψ x).hasDerivAt.add (hx.mul (hψ' x).hasDerivAt)).deriv
  rw [hdd, hfun]
  unfold Dop
  simp only [xOp]
  push_cast
  linear_combination (-((ħ : ℂ) ^ 2 * deriv ψ x / (m : ℂ))) * I_sq

/-! ## Problem 4.42(b),(c): the uniform-field Lorentz law (algebraic core)

Eq. (4.193) gives `m dv/dt = qE + (q/2m)(p×B − B×p) − (q²/m)(A×B)`. For a uniform
`B` the components of `B` commute with those of `p`, so `B×p = −p×B` (Griffiths
Problem 4.42(c)); the right-hand side is then `qE + (q/m)(p − qA)×B`, the
Lorentz force `q(E + v×B)` with `m v = p − qA` (Eq. 4.194). -/

/-- Griffiths Eq. (4.193)–(4.194), algebraic core of Problem 4.42(c): for vectors
`p, A, B` whose components commute (uniform `B`),
`qE + (q/2m)(p×B − B×p) − (q²/m)(A×B) = qE + (q/m)(p − qA)×B`. -/
theorem eq_4_194_core (q m : ℂ) (hm : m ≠ 0) (E p A B : Fin 3 → ℂ) :
    q • E + (q / (2 * m)) • (crossProduct p B - crossProduct B p) - (q ^ 2 / m) • (crossProduct A B)
      = q • E + (q / m) • (crossProduct (p - q • A) B) := by
  have hs : crossProduct (p - q • A) B = crossProduct p B - q • crossProduct A B := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [← cross_anticomm p B, hs]
  module

/-! ## Aharonov–Bohm phases (Griffiths Eqs. 4.213–4.214)

Along a circle of radius `r > a`, `A·dr = (Φ/2πr) φ̂·(r φ̂ dφ) = Φ dφ/(2π)`. -/

/-- The line integral of the solenoid vector potential along an arc `φ ∈ [0, θ]`
of the circle: `∫ A·dr = ∫₀^θ Φ/(2π) dφ` (Griffiths Eq. 4.213, integrand). -/
theorem AB_arc_integral (Φ θ : ℝ) :
    ∫ _φ in (0 : ℝ)..θ, Φ / (2 * π) = Φ * θ / (2 * π) := by
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Griffiths Eq. (4.213): the phase `g = (q/ħ)∫A·dr` along the upper half of the ring
(`φ` from `0` to `π`) equals `qΦ/2ħ`. -/
theorem AB_phase_upper {ħ q Φ : ℝ} (hħ : ħ ≠ 0) :
    q / ħ * ∫ φ in (0 : ℝ)..π, Φ / (2 * π) = q * Φ / (2 * ħ) := by
  rw [AB_arc_integral]
  field_simp

/-- Griffiths Eq. (4.213): along the lower half (`φ` from `0` to `−π`) the phase is
`−qΦ/2ħ`, the sign reversal of the path direction. -/
theorem AB_phase_lower {ħ q Φ : ℝ} (hħ : ħ ≠ 0) :
    q / ħ * ∫ φ in (0 : ℝ)..(-π), Φ / (2 * π) = -(q * Φ / (2 * ħ)) := by
  rw [AB_arc_integral]
  field_simp

/-- Griffiths Eq. (4.214): the phase difference between the two arms of the
Aharonov–Bohm interferometer is `qΦ/ħ` (the enclosed flux). -/
theorem AB_phase_difference {ħ q Φ : ℝ} (hħ : ħ ≠ 0) :
    (q / ħ * ∫ φ in (0 : ℝ)..π, Φ / (2 * π)) - (q / ħ * ∫ φ in (0 : ℝ)..(-π), Φ / (2 * π))
      = q * Φ / ħ := by
  rw [AB_phase_upper hħ, AB_phase_lower hħ]
  field_simp
  ring

/-- Full circuit: `∮ A·dr = Φ` (flux through the solenoid, Griffiths Eq. 4.198). -/
theorem AB_full_loop (Φ : ℝ) : ∫ _φ in (0 : ℝ)..(2 * π), Φ / (2 * π) = Φ := by
  rw [AB_arc_integral]
  field_simp

/-! ## Problem 4.44: gauge covariance of the minimal-coupling equation (one dimension)

Eqs. (4.196)–(4.197): with `A' = A + ∂ₓΛ`, `ϕ' = ϕ − ∂_tΛ` and `Ψ' = e^{iqΛ/ħ}Ψ`,
the wave function `Ψ'` solves the minimal-coupling equation with the transformed
potentials whenever `Ψ` solves it with `(A, ϕ)`. -/

/-- The gauge-transformed wave function `Ψ'(x,t) = e^{iqΛ(x,t)/ħ} Ψ(x,t)`
(Griffiths Eq. 4.197, one-dimensional). -/
def gaugeWave1 (ħ q : ℝ) (Λ : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x t => exp (I * ((q * Λ x t / ħ : ℝ) : ℂ)) * Ψ x t

/-- Real-valued partial derivative `∂ₓ f(x,t)` (for the real potentials `A`, `ϕ`, `Λ`). -/
def rdx (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun y => f y t) x

/-- Real-valued partial derivative `∂_t f(x,t)`. -/
def rdt (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun s => f x s) t

/-- Gauge covariance of the operator `D = −iħ∂ₓ − qA` (Griffiths Problem 4.44, step
(4.210) in shifted form): with `A' = A + g'` and phase `e^{iq g/ħ}`,
`D'(e^{iqg/ħ} u) = e^{iqg/ħ} D u`. -/
theorem Dop_shift {ħ q : ℝ} (hħ : ħ ≠ 0) (A g g' : ℝ → ℝ)
    (hg : ∀ y, HasDerivAt g (g' y) y) (u : ℝ → ℂ) (x : ℝ) (hu : DifferentiableAt ℝ u x) :
    Dop ħ q (fun y => A y + g' y) (fun y => exp (I * ((q * g y / ħ : ℝ) : ℂ)) * u y) x
      = exp (I * ((q * g x / ħ : ℝ) : ℂ)) * Dop ħ q A u x := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hθ : HasDerivAt (fun y => ((q * g y / ħ : ℝ) : ℂ)) ((q * g' x / ħ : ℝ) : ℂ) x :=
    (((hg x).const_mul q).div_const ħ).ofReal_comp
  have hexp : HasDerivAt (fun y => exp (I * ((q * g y / ħ : ℝ) : ℂ)))
      (exp (I * ((q * g x / ħ : ℝ) : ℂ)) * (I * ((q * g' x / ħ : ℝ) : ℂ))) x :=
    (hθ.const_mul I).cexp
  have hprod := hexp.mul hu.hasDerivAt
  have hd : deriv (fun y => exp (I * ((q * g y / ħ : ℝ) : ℂ)) * u y) x
      = exp (I * ((q * g x / ħ : ℝ) : ℂ)) * (I * ((q * g' x / ħ : ℝ) : ℂ)) * u x
        + exp (I * ((q * g x / ħ : ℝ) : ℂ)) * deriv u x := hprod.deriv
  unfold Dop
  rw [hd]
  push_cast
  field_simp
  linear_combination (-((q : ℂ) * (g' x : ℂ) * u x)) * I_sq

/-- Griffiths Problem 4.44 (one-dimensional form): if `Ψ` solves the minimal-coupling
equation (Eq. 4.191) with potentials `(A, ϕ)`, then `Ψ' = e^{iqΛ/ħ} Ψ` solves it with
`A' = A + ∂ₓΛ` and `ϕ' = ϕ − ∂_tΛ` (Eq. 4.196). Hypotheses are the differentiability
(`C²` in `x`, `C¹` in `t`) needed for the derivatives to exist. -/
theorem problem_4_44 {ħ m q : ℝ} (hħ : ħ ≠ 0) (A ϕ Λ : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ)
    (hΨx : ∀ t, Differentiable ℝ (fun y => Ψ y t))
    (hΨxx : ∀ t, Differentiable ℝ (fun y => pdx Ψ y t))
    (hΨt : ∀ x, Differentiable ℝ (fun s => Ψ x s))
    (hA : ∀ t, Differentiable ℝ (fun y => A y t))
    (hΛx : ∀ t, Differentiable ℝ (fun y => Λ y t))
    (hΛt : ∀ x, Differentiable ℝ (fun s => Λ x s))
    (hS : MinCoupling1D ħ m q A ϕ Ψ) :
    MinCoupling1D ħ m q (fun x t => A x t + rdx Λ x t) (fun x t => ϕ x t - rdt Λ x t)
      (gaugeWave1 ħ q Λ Ψ) := by
  intro x t
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  -- time derivative of Ψ'
  have hT : I * ħ * pdt (gaugeWave1 ħ q Λ Ψ) x t
      = exp (I * ((q * Λ x t / ħ : ℝ) : ℂ)) * (I * ħ * pdt Ψ x t - (q : ℂ) * (rdt Λ x t : ℂ) * Ψ x t) := by
    have hθ : HasDerivAt (fun s => ((q * Λ x s / ħ : ℝ) : ℂ)) ((q * rdt Λ x t / ħ : ℝ) : ℂ) t :=
      (((hΛt x t).hasDerivAt.const_mul q).div_const ħ).ofReal_comp
    have hexp : HasDerivAt (fun s => exp (I * ((q * Λ x s / ħ : ℝ) : ℂ)))
        (exp (I * ((q * Λ x t / ħ : ℝ) : ℂ)) * (I * ((q * rdt Λ x t / ħ : ℝ) : ℂ))) t :=
      (hθ.const_mul I).cexp
    have hprod := hexp.mul (hΨt x t).hasDerivAt
    have hd : deriv (fun s => exp (I * ((q * Λ x s / ħ : ℝ) : ℂ)) * Ψ x s) t
        = exp (I * ((q * Λ x t / ħ : ℝ) : ℂ)) * (I * ((q * rdt Λ x t / ħ : ℝ) : ℂ)) * Ψ x t
          + exp (I * ((q * Λ x t / ħ : ℝ) : ℂ)) * pdt Ψ x t := hprod.deriv
    unfold pdt gaugeWave1
    rw [hd]
    unfold pdt
    push_cast
    field_simp
    linear_combination ((q : ℂ) * (rdt Λ x t : ℂ) * Ψ x t) * I_sq
  -- first-order gauge covariance of D
  have hK1 : ∀ y, minD1 ħ q (fun z t => A z t + rdx Λ z t) (gaugeWave1 ħ q Λ Ψ) y t
      = exp (I * ((q * Λ y t / ħ : ℝ) : ℂ)) * minD1 ħ q A Ψ y t := by
    intro y
    exact Dop_shift hħ (fun z => A z t) (fun z => Λ z t) (fun z => rdx Λ z t)
      (fun z => (hΛx t z).hasDerivAt) (fun z => Ψ z t) y (hΨx t y)
  have hfun : (fun y => minD1 ħ q (fun z t => A z t + rdx Λ z t) (gaugeWave1 ħ q Λ Ψ) y t)
      = fun y => exp (I * ((q * Λ y t / ħ : ℝ) : ℂ)) * minD1 ħ q A Ψ y t := funext hK1
  have hu : DifferentiableAt ℝ (fun y => minD1 ħ q A Ψ y t) x := by
    have h1 : DifferentiableAt ℝ (fun y => -I * (ħ : ℂ) * pdx Ψ y t) x :=
      (hΨxx t x).const_mul _
    have h2 : DifferentiableAt ℝ (fun y => (q * A y t : ℂ) * Ψ y t) x := by
      have hA1 : DifferentiableAt ℝ (fun y => (q * A y t : ℂ)) x :=
        (((hA t x).hasDerivAt.ofReal_comp).const_mul (q : ℂ)).differentiableAt
      exact hA1.mul (hΨx t x)
    exact h1.sub h2
  have hK2 : -I * ħ * pdx (minD1 ħ q (fun z t => A z t + rdx Λ z t) (gaugeWave1 ħ q Λ Ψ)) x t
        - ((q : ℂ) * ((A x t + rdx Λ x t : ℝ) : ℂ))
          * minD1 ħ q (fun z t => A z t + rdx Λ z t) (gaugeWave1 ħ q Λ Ψ) x t
      = exp (I * ((q * Λ x t / ħ : ℝ) : ℂ)) * (-I * ħ * pdx (minD1 ħ q A Ψ) x t
        - ((q : ℂ) * (A x t : ℂ)) * minD1 ħ q A Ψ x t) := by
    have h : Dop ħ q (fun y => A y t + rdx Λ y t)
        (fun y => exp (I * ((q * Λ y t / ħ : ℝ) : ℂ)) * minD1 ħ q A Ψ y t) x
        = exp (I * ((q * Λ x t / ħ : ℝ) : ℂ)) * Dop ħ q (fun y => A y t) (fun y => minD1 ħ q A Ψ y t) x :=
      Dop_shift hħ (fun z => A z t) (fun z => Λ z t) (fun z => rdx Λ z t)
        (fun z => (hΛx t z).hasDerivAt) (fun y => minD1 ħ q A Ψ y t) x hu
    have h2 : -I * ħ * pdx (minD1 ħ q (fun z t => A z t + rdx Λ z t) (gaugeWave1 ħ q Λ Ψ)) x t
        - ((q : ℂ) * ((A x t + rdx Λ x t : ℝ) : ℂ))
          * minD1 ħ q (fun z t => A z t + rdx Λ z t) (gaugeWave1 ħ q Λ Ψ) x t
        = Dop ħ q (fun y => A y t + rdx Λ y t)
          (fun y => minD1 ħ q (fun z t => A z t + rdx Λ z t) (gaugeWave1 ħ q Λ Ψ) y t) x := rfl
    rw [h2, hfun, h]
    rfl
  -- the Schrödinger equation for Ψ
  have hg1 : gaugeWave1 ħ q Λ Ψ x t = exp (I * ((q * Λ x t / ħ : ℝ) : ℂ)) * Ψ x t := rfl
  show I * ħ * pdt (gaugeWave1 ħ q Λ Ψ) x t
    = (1 / (2 * (m : ℂ))) * (-I * ħ * pdx (minD1 ħ q (fun z t => A z t + rdx Λ z t)
          (gaugeWave1 ħ q Λ Ψ)) x t
        - ((q : ℂ) * ((A x t + rdx Λ x t : ℝ) : ℂ))
          * minD1 ħ q (fun z t => A z t + rdx Λ z t) (gaugeWave1 ħ q Λ Ψ) x t)
      + ((q : ℂ) * ((ϕ x t - rdt Λ x t : ℝ) : ℂ)) * gaugeWave1 ħ q Λ Ψ x t
  have hS' := hS x t
  rw [hT, hK2, hg1]
  generalize exp (I * ((q * Λ x t / ħ : ℝ) : ℂ)) = E
  push_cast at hS' ⊢
  linear_combination E * hS'

/-! ## Problem 4.43: the fields `A = (B₀/2)(x ŷ − y x̂)`, `ϕ = K z²`

Part (a): `E = −∇ϕ − ∂A/∂t = −2Kz ẑ` and `B = ∇ × A = B₀ ẑ`. -/

/-- The vector potential of Problem 4.43: `A = (B₀/2)(x ŷ − y x̂)`. -/
def A43 (B0 : ℝ) : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ :=
  fun r _ => ![-(B0 / 2) * r 1, (B0 / 2) * r 0, 0]

/-- The scalar potential of Problem 4.43: `ϕ = K z²`. -/
def phi43 (K : ℝ) : (Fin 3 → ℝ) → ℝ → ℝ :=
  fun r _ => K * (r 2) ^ 2

/-- Griffiths Problem 4.43(a): `E = −2Kz ẑ` for the fields of Problem 4.43. -/
theorem problem_4_43_E (B0 K : ℝ) (r : Fin 3 → ℝ) (t : ℝ) :
    elecField (phi43 K) (A43 B0) r t = ![0, 0, -(2 * K * r 2)] := by
  funext i
  fin_cases i <;>
    simp [elecField, partialR, timeDerivR, phi43, A43, Function.update_apply] <;> ring

/-- Griffiths Problem 4.43(a): `B = B₀ ẑ` for the fields of Problem 4.43. -/
theorem problem_4_43_B (B0 K : ℝ) (r : Fin 3 → ℝ) (t : ℝ) :
    magField (A43 B0) r t = ![0, 0, B0] := by
  funext i
  fin_cases i <;>
    simp [magField, partialR, A43, Function.update_apply] <;> ring

/-! ### Problem 4.43(b): allowed energies

`E(n₁,n₂) = (n₁ + ½) ħω₁ + (n₂ + ½) ħω₂` with `ω₁ = qB₀/m`, `ω₂ = √(2qK/m)`
(Eq. 4.195, with `ħ` restored). -/

/-- The frequencies of Problem 4.43(b): `ω₁ = qB₀/m` and `ω₂ = √(2qK/m)`. -/
def landauOmega1 (q B0 m : ℝ) : ℝ := q * B0 / m
def landauOmega2 (q K m : ℝ) : ℝ := Real.sqrt (2 * q * K / m)

/-- Griffiths Eq. (4.195): the allowed energies `E(n₁,n₂)`, `n₁,n₂ = 0,1,2,…`. -/
def landauEnergy (ħ q B0 K m : ℝ) (n1 n2 : ℕ) : ℝ :=
  (n1 + 1 / 2) * ħ * landauOmega1 q B0 m + (n2 + 1 / 2) * ħ * landauOmega2 q K m

/-- The time-independent minimal-coupling equation in three dimensions, `Ĥψ = Eψ` with
`Ĥ = (1/2m) Σᵢ Πᵢ² + qϕ` (Griffiths Eqs. 4.190 and 4.191, stationary form), for
`ψ(r)` (evaluated at time `0`, the fields being static). -/
def TISE3 (ħ m q : ℝ) (A : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (ϕ : (Fin 3 → ℝ) → ℝ → ℝ)
    (ψ : (Fin 3 → ℝ) → ℂ) (E : ℝ) : Prop :=
  ∀ r : Fin 3 → ℝ,
    (1 / (2 * (m : ℂ))) * ∑ i : Fin 3,
        piOp ħ q A (fun r' _ => piOp ħ q A (fun r'' _ => ψ r'') i r' 0) i r 0
      + (q * ϕ r 0 : ℂ) * ψ r = (E : ℂ) * ψ r

/-- Statement only (Griffiths Problem 4.43(b), Eq. 4.195): every allowed energy
`E(n₁,n₂)` is an energy of a stationary state of Problem 4.43's Hamiltonian
(existence part). The completeness part (that there are no other energies) and the
explicit Landau-level eigenfunctions are not formalised. -/
def landau_eigenvalue_statement (ħ q B0 K m : ℝ) : Prop :=
  ∀ n1 n2 : ℕ, ∃ ψ : (Fin 3 → ℝ) → ℂ, ψ ≠ 0 ∧
    TISE3 ħ m q (A43 B0) (phi43 K) ψ (landauEnergy ħ q B0 K m n1 n2)

/-- One-dimensional ground state of the `z`-oscillator in Problem 4.43(b): with
`ω₂ = √(2qK/m)` and `a = mω₂/(2ħ)`, `ψ(z) = e^{−a z²}` satisfies
`−(ħ²/2m) ψ'' + qK z² ψ = (ħω₂/2) ψ`, so the `z`-part of the ground state has energy
`ħω₂/2`, the `n₂ = 0` term of Eq. (4.195). -/
theorem landau_z_ground_state {ħ q K m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (hq : 0 < q * K)
    (hmpos : 0 < m) (z : ℝ) :
    -(ħ ^ 2 / (2 * m)) * deriv (deriv (fun y : ℝ => Real.exp (-(m * landauOmega2 q K m / (2 * ħ)) * y ^ 2))) z
      + q * K * z ^ 2 * Real.exp (-(m * landauOmega2 q K m / (2 * ħ)) * z ^ 2)
      = (ħ * landauOmega2 q K m / 2) * Real.exp (-(m * landauOmega2 q K m / (2 * ħ)) * z ^ 2) := by
  have hsq : landauOmega2 q K m ^ 2 = 2 * q * K / m := by
    unfold landauOmega2
    rw [Real.sq_sqrt (div_nonneg (by nlinarith) hmpos.le)]
  have hK : q * K = m * landauOmega2 q K m ^ 2 / 2 := by
    rw [hsq]
    field_simp
  generalize landauOmega2 q K m = ω at hK ⊢
  generalize hA : m * ω / (2 * ħ) = a
  have hd1 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-a * y ^ 2))
      (Real.exp (-a * y ^ 2) * (-a * (2 * y))) y := by
    intro y
    have h : HasDerivAt (fun y : ℝ => -a * y ^ 2) (-a * (2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_mul (-a)
    exact h.exp
  have hfun : deriv (fun y : ℝ => Real.exp (-a * y ^ 2))
      = fun y => Real.exp (-a * y ^ 2) * (-a * (2 * y)) := funext fun y => (hd1 y).deriv
  have hl : HasDerivAt (fun y : ℝ => -a * (2 * y)) (-a * 2) z := by
    simpa using ((hasDerivAt_id' z).const_mul 2).const_mul (-a)
  have hd2 : deriv (deriv (fun y : ℝ => Real.exp (-a * y ^ 2))) z
      = Real.exp (-a * z ^ 2) * (-a * (2 * z)) * (-a * (2 * z))
        + Real.exp (-a * z ^ 2) * (-a * 2) := by
    rw [hfun]
    exact ((hd1 z).mul hl).deriv
  rw [hd2, hK, ← hA]
  field_simp
  ring

/-! ## Eqs. (4.207)–(4.212): removing a curl-free vector potential by a phase

With `ħ g' = qA` (Eq. 4.209) and `Ψ = e^{ig}Ψ'` (Eq. 4.208), the equation
`(1/2m)(−iħ∂ − qA)²Ψ = iħ ∂Ψ/∂t` (Eq. 4.207) becomes the free equation
`−(ħ²/2m) ∂²Ψ'/∂x² = iħ ∂Ψ'/∂t` (Eq. 4.212), one dimension. -/

/-- Griffiths Eqs. (4.207)–(4.212), one-dimensional: if `Ψ'` solves the free equation
`−(ħ²/2m)∂ₓ²Ψ' = iħ∂_tΨ'`, then `Ψ = e^{ig}Ψ'`, with `ħg' = qA` (static `A`),
solves `(1/2m)(−iħ∂ₓ − qA)²Ψ = iħ∂_tΨ`. -/
theorem eq_4_212_gauge_removal {ħ m q : ℝ} (hħ : ħ ≠ 0) (A g : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (q / ħ * A x) x) (Ψ' : ℝ → ℝ → ℂ)
    (hΨx : ∀ t, Differentiable ℝ (fun y => Ψ' y t))
    (hΨxx : ∀ t, Differentiable ℝ (fun y => deriv (fun z => Ψ' z t) y))
    (hΨt : ∀ x, Differentiable ℝ (fun s => Ψ' x s))
    (hfree : ∀ x t, -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * pdx2 Ψ' x t = I * ħ * pdt Ψ' x t) :
    ∀ x t, (1 / (2 * (m : ℂ))) * Dop ħ q A (Dop ħ q A (fun y => exp (I * (g y : ℂ)) * Ψ' y t)) x
      = I * ħ * pdt (fun y s => exp (I * (g y : ℂ)) * Ψ' y s) x t := by
  intro x t
  have hdd := Dop_sq_gauge_phase hħ A g hg (fun y => Ψ' y t) (hΨx t) (hΨxx t) x
  have hT : pdt (fun y s => exp (I * (g y : ℂ)) * Ψ' y s) x t
      = exp (I * (g x : ℂ)) * pdt Ψ' x t := by
    unfold pdt
    exact ((hΨt x t).hasDerivAt.const_mul (exp (I * (g x : ℂ)))).deriv
  rw [hT, hdd]
  have hf2 : -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv (deriv (fun z => Ψ' z t)) x
      = I * ħ * pdt Ψ' x t := hfree x t
  linear_combination (exp (I * (g x : ℂ))) * hf2

/-! ## Eq. (4.201)–(4.204): the ODE on the ring -/

/-- Griffiths Eqs. (4.201)–(4.204): for `f(φ) = e^{iλφ}` the residual of the ODE
`f'' − 2iβ f' + ε f` is `(−λ² + 2βλ + ε) f`; it vanishes exactly when
`λ = β ± √(β² + ε)` (Eq. 4.204). -/
theorem ode_residual_plane_wave (β ε l : ℝ) (φ : ℝ) :
    deriv (deriv (fun y : ℝ => exp (I * (l : ℂ) * (y : ℂ)))) φ
        - 2 * I * (β : ℂ) * deriv (fun y : ℝ => exp (I * (l : ℂ) * (y : ℂ))) φ
        + (ε : ℂ) * exp (I * (l : ℂ) * (φ : ℂ))
      = (-(l : ℂ) ^ 2 + 2 * (β : ℂ) * l + ε) * exp (I * (l : ℂ) * (φ : ℂ)) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => exp (I * (l : ℂ) * (y : ℂ)))
      (exp (I * (l : ℂ) * (y : ℂ)) * (I * (l : ℂ))) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := by
      simpa using (hasDerivAt_id y).ofReal_comp
    exact ((h1.const_mul (I * (l : ℂ))).cexp).congr_deriv (by ring)
  have hf : deriv (fun y : ℝ => exp (I * (l : ℂ) * (y : ℂ)))
      = fun y : ℝ => exp (I * (l : ℂ) * (y : ℂ)) * (I * (l : ℂ)) :=
    funext fun y => (hd y).deriv
  have hff : deriv (deriv (fun y : ℝ => exp (I * (l : ℂ) * (y : ℂ)))) φ
      = (I * (l : ℂ)) * ((I * (l : ℂ)) * exp (I * (l : ℂ) * (φ : ℂ))) := by
    rw [hf]
    rw [((hd φ).mul_const (I * (l : ℂ))).deriv]
    ring
  rw [hff, hf]
  simp only
  linear_combination (exp (I * (l : ℂ) * (φ : ℂ)) * ((l : ℂ) ^ 2 - 2 * (β : ℂ) * l)) * I_sq

/-! ## Three-dimensional statements (Eqs. 4.188, 4.189, 4.192, 4.193, 4.196, 4.199, 4.211)

The three-dimensional vector-calculus identities below are recorded as propositions
(`_statement`); they type-check the book's claims over `ℝ³` with Lebesgue measure,
but their proofs (integration by parts in `ℝ³`, symmetry of mixed partials, the
divergence and curl identities) are not formalised here. -/

/-- Griffiths Eq. (4.188): the classical Hamiltonian `H(r,p) = (p − qA)²/2m + qϕ`. -/
def classicalH (q m : ℝ) (A : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (ϕ : (Fin 3 → ℝ) → ℝ → ℝ)
    (r p : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (1 / (2 * m)) * ∑ i : Fin 3, (p i - q * A r t i) ^ 2 + q * ϕ r t

/-- Momentum-type operator `p_j = −iħ ∂_j` on a complex function `F(r,t)`. -/
def pOpFn (ħ : ℝ) (F : (Fin 3 → ℝ) → ℝ → ℂ) (j : Fin 3) (r : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  -I * ħ * partialC F j r t

/-- The cross-product operator `(p × B − B × p)ᵢ` acting on `Ψ` (the operator of
Eq. 4.193, component `i`, with cyclic indices). -/
def pCrossBminusBCrossP (ħ q : ℝ) (A : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (Ψ : (Fin 3 → ℝ) → ℝ → ℂ)
    (i : Fin 3) (r : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  (pOpFn ħ (fun r' s => (magField A r' s (i + 2) : ℂ) * Ψ r' s) (i + 1) r t
      - pOpFn ħ (fun r' s => (magField A r' s (i + 1) : ℂ) * Ψ r' s) (i + 2) r t)
    - ((magField A r t (i + 1) : ℂ) * pOpFn ħ Ψ (i + 2) r t
      - (magField A r t (i + 2) : ℂ) * pOpFn ħ Ψ (i + 1) r t)

/-- Griffiths Eq. (4.193) (Problem 4.42(b)), in component form, as a statement: for
every solution `Ψ` of the three-dimensional minimal-coupling equation (Eq. 4.191), the
expectation value of `Πᵢ = pᵢ − qAᵢ` obeys
`m d⟨vᵢ⟩/dt = q⟨Eᵢ⟩ + (q/2m)⟨(p×B − B×p)ᵢ⟩ − (q²/m)⟨(A×B)ᵢ⟩`
(with `⟨F⟩ = ∫ Ψ* F Ψ d³r` and `m⟨vᵢ⟩ = ⟨Πᵢ⟩`). -/
def eq_4_193_statement (ħ m q : ℝ) (A : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (ϕ : (Fin 3 → ℝ) → ℝ → ℝ) : Prop :=
  ∀ (Ψ : (Fin 3 → ℝ) → ℝ → ℂ), MinCoupling3D ħ m q A ϕ Ψ → ∀ (i : Fin 3) (t : ℝ),
    deriv (fun s => ∫ r : Fin 3 → ℝ, conj (Ψ r s) * piOp ħ q A Ψ i r s) t
      = ∫ r : Fin 3 → ℝ, conj (Ψ r t) * ((q * elecField ϕ A r t i : ℝ) : ℂ) * Ψ r t
        + (q / (2 * m) : ℝ) * ∫ r : Fin 3 → ℝ, conj (Ψ r t) * pCrossBminusBCrossP ħ q A Ψ i r t
        - (q ^ 2 / m : ℝ) * ∫ r : Fin 3 → ℝ, conj (Ψ r t)
            * (((A r t (i + 1) * magField A r t (i + 2) - A r t (i + 2) * magField A r t (i + 1) : ℝ)
              : ℂ) * Ψ r t)

/-- Griffiths Eq. (4.192) (Problem 4.42(a)), three-dimensional form: for solutions of
Eq. (4.191) with `Ĥ` as in Eq. (4.190), `d⟨r⟩/dt = ⟨p − qA⟩/m` (component-wise). -/
def eq_4_192_statement (ħ m q : ℝ) (A : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (ϕ : (Fin 3 → ℝ) → ℝ → ℝ) : Prop :=
  ∀ (Ψ : (Fin 3 → ℝ) → ℝ → ℂ), MinCoupling3D ħ m q A ϕ Ψ → ∀ (i : Fin 3) (t : ℝ),
    deriv (fun s => ∫ r : Fin 3 → ℝ, (r i : ℂ) * (conj (Ψ r s) * Ψ r s)) t
      = (1 / m : ℝ) * ∫ r : Fin 3 → ℝ, conj (Ψ r t) * piOp ħ q A Ψ i r t

/-- Griffiths Eq. (4.196): gauge invariance of the fields, `E` and `B` are unchanged
under `ϕ ↦ ϕ − ∂_tΛ`, `A ↦ A + ∇Λ` for `C²` gauge functions `Λ` (statement only; the
mixed-partial symmetry needed for `∇ × ∇Λ = 0` and `∂_t∇Λ = ∇∂_tΛ` is not
formalised here). -/
def gauge_invariance_EB_statement (ϕ : (Fin 3 → ℝ) → ℝ → ℝ) (A : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (Λ : (Fin 3 → ℝ) → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (fun p : (Fin 3 → ℝ) × ℝ => Λ p.1 p.2) →
    ∀ (r : Fin 3 → ℝ) (t : ℝ),
      elecField (gaugeϕ ϕ Λ) (gaugeA A Λ) r t = elecField ϕ A r t
        ∧ magField (gaugeA A Λ) r t = magField A r t

/-- Griffiths Eq. (4.199) (Problem 4.45(a)), three-dimensional form (statement only):
when `∇ · A = 0`, `(−iħ∇ − qA)² Ψ = −ħ²∇²Ψ + 2iħq A·∇Ψ + q²A²Ψ`. -/
def eq_4_199_statement (ħ q : ℝ) (A : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) : Prop :=
  ∀ (Ψ : (Fin 3 → ℝ) → ℝ → ℂ), (∀ r t, ∑ i : Fin 3, partialR (fun r' s => A r' s i) i r t = 0) →
    ∀ (r : Fin 3 → ℝ) (t : ℝ),
      ∑ i : Fin 3, piOp ħ q A (fun r' t' => piOp ħ q A Ψ i r' t') i r t
        = -((ħ : ℂ) ^ 2) * ∑ i : Fin 3, partialC (fun r' s => partialC Ψ i r' s) i r t
          + 2 * I * ħ * q * ∑ i : Fin 3, (A r t i : ℂ) * partialC Ψ i r t
          + (q : ℂ) ^ 2 * ((∑ i : Fin 3, A r t i ^ 2 : ℝ) : ℂ) * Ψ r t

/-- Griffiths Eq. (4.211) (Problem 4.45(b)), three-dimensional form (statement only):
if `∇g = (q/ħ)A` then `(−iħ∇ − qA)²(e^{ig}ψ) = −ħ² e^{ig} ∇²ψ`. -/
def eq_4_211_statement (ħ q : ℝ) (A : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (g : (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ r i, HasDerivAt (fun s => g (Function.update r i s)) (q / ħ * A r 0 i) (r i)) →
    ∀ (ψ : (Fin 3 → ℝ) → ℂ) (r : Fin 3 → ℝ),
      ∑ i : Fin 3, piOp ħ q A (fun r' _ => piOp ħ q A (fun r'' _ => exp (I * (g r'' : ℂ)) * ψ r'') i r' 0) i r 0
        = -((ħ : ℂ) ^ 2) * exp (I * (g r : ℂ)) * ∑ i : Fin 3, partialC (fun r' _ => partialC (fun r'' _ => ψ r'') i r' 0) i r 0

/-! ## The solenoid vector potential is divergence-free and curl-free (Example 4.6)

For `r > a` the vector potential `A = Φ/(2πr) φ̂` of Eq. (4.198) satisfies `∇·A = 0`
(the gauge used in Example 4.6) and `(∇×A)_z = 0` (so `B = 0` outside the solenoid).
We check the two components of the planar problem directly. -/

/-- The radial factor `Φ/(2π(s² + y²))` of `solenoidA` as a function of `x = s`. -/
theorem hasDerivAt_solenoid_x (Φ x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => Φ / (2 * π * (s ^ 2 + y ^ 2)))
      (-(Φ * (2 * π * (2 * x))) / (2 * π * (x ^ 2 + y ^ 2)) ^ 2) x := by
  have hden : (2 * π * (x ^ 2 + y ^ 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) h
  have h1 : HasDerivAt (fun s : ℝ => 2 * π * (s ^ 2 + y ^ 2)) (2 * π * (2 * x)) x := by
    have := (((hasDerivAt_pow 2 x).add_const (y ^ 2)).const_mul (2 * π))
    convert this using 1
    simp
  have h2 := (hasDerivAt_const x Φ).div h1 hden
  exact h2.congr_deriv (by ring)

/-- The radial factor `Φ/(2π(x² + s²))` of `solenoidA` as a function of `y = s`. -/
theorem hasDerivAt_solenoid_y (Φ x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => Φ / (2 * π * (x ^ 2 + s ^ 2)))
      (-(Φ * (2 * π * (2 * y))) / (2 * π * (x ^ 2 + y ^ 2)) ^ 2) y := by
  have hden : (2 * π * (x ^ 2 + y ^ 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) h
  have h1 : HasDerivAt (fun s : ℝ => 2 * π * (x ^ 2 + s ^ 2)) (2 * π * (2 * y)) y := by
    have := (((hasDerivAt_pow 2 y).const_add (x ^ 2)).const_mul (2 * π))
    convert this using 1
    simp
  have h2 := (hasDerivAt_const y Φ).div h1 hden
  exact h2.congr_deriv (by ring)

/-- Example 4.6: `∇·A = 0` for the solenoid potential `A = Φ/(2πr) φ̂` (planar part,
`∂ₓA_x + ∂_yA_y = 0`), for `r ≠ 0`. -/
theorem solenoid_div_free (Φ x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    deriv (fun s => solenoidA Φ s y 0) x + deriv (fun s => solenoidA Φ x s 1) y = 0 := by
  have h1 : (fun s => solenoidA Φ s y 0) = fun s => -(Φ / (2 * π * (s ^ 2 + y ^ 2))) * y := by
    funext s; simp [solenoidA]
  have h2 : (fun s => solenoidA Φ x s 1) = fun s => (Φ / (2 * π * (x ^ 2 + s ^ 2))) * x := by
    funext s; simp [solenoidA]
  have d1 : HasDerivAt (fun s : ℝ => -(Φ / (2 * π * (s ^ 2 + y ^ 2))) * y)
      (-(-(Φ * (2 * π * (2 * x))) / (2 * π * (x ^ 2 + y ^ 2)) ^ 2) * y) x :=
    (hasDerivAt_solenoid_x Φ x y h).neg.mul_const y
  have d2 : HasDerivAt (fun s : ℝ => Φ / (2 * π * (x ^ 2 + s ^ 2)) * x)
      (-(Φ * (2 * π * (2 * y))) / (2 * π * (x ^ 2 + y ^ 2)) ^ 2 * x) y :=
    (hasDerivAt_solenoid_y Φ x y h).mul_const x
  rw [h1, h2, d1.deriv, d2.deriv]
  ring

/-- Example 4.6: `(∇×A)_z = ∂ₓA_y − ∂_yA_x = 0` for `r ≠ 0`, i.e. `B = 0` outside the
solenoid. -/
theorem solenoid_curl_free (Φ x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    deriv (fun s => solenoidA Φ s y 1) x - deriv (fun s => solenoidA Φ x s 0) y = 0 := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have h1 : (fun s => solenoidA Φ s y 1) = fun s => (Φ / (2 * π * (s ^ 2 + y ^ 2))) * s := by
    funext s; simp [solenoidA]
  have h2 : (fun s => solenoidA Φ x s 0) = fun s => -(Φ / (2 * π * (x ^ 2 + s ^ 2))) * s := by
    funext s; simp [solenoidA]
  have d1 : HasDerivAt (fun s : ℝ => Φ / (2 * π * (s ^ 2 + y ^ 2)) * s)
      (-(Φ * (2 * π * (2 * x))) / (2 * π * (x ^ 2 + y ^ 2)) ^ 2 * x
        + Φ / (2 * π * (x ^ 2 + y ^ 2)) * 1) x :=
    ((hasDerivAt_solenoid_x Φ x y h).mul (hasDerivAt_id' x)).congr_deriv rfl
  have d2 : HasDerivAt (fun s : ℝ => -(Φ / (2 * π * (x ^ 2 + s ^ 2))) * s)
      (-(-(Φ * (2 * π * (2 * y))) / (2 * π * (x ^ 2 + y ^ 2)) ^ 2) * y
        + -(Φ / (2 * π * (x ^ 2 + y ^ 2))) * 1) y :=
    ((hasDerivAt_solenoid_y Φ x y h).neg.mul (hasDerivAt_id' y)).congr_deriv rfl
  rw [h1, h2, d1.deriv, d2.deriv]
  field_simp
  ring

end Griffiths.Ch4
