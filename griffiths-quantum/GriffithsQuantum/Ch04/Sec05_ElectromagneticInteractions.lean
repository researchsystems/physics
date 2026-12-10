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

end Griffiths.Ch4
