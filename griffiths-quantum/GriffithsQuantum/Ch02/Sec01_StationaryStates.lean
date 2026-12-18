import Mathlib
import GriffithsQuantum.Core.Basic

/-!
# Griffiths & Schroeter, §2.1 — Stationary states

Formalisation of Section 2.1 ("Stationary States", book pp. 25–31) of
*Introduction to Quantum Mechanics* (3rd ed.), together with Problems 2.1 and 2.2.

Contents:
* separation of variables for the time-dependent Schrödinger equation
  (Eqs. 2.2–2.6): a product solution `ψ(x) φ(t)` forces an energy constant `E`,
  the time-independent equation `Ĥψ = Eψ`, and `φ(t) = C e^{−iEt/ħ}`;
* stationary states `Ψ = ψ e^{−iEt/ħ}` (Eqs. 2.7–2.8): the probability density is
  time independent, and every expectation value of an observable is constant
  (Eq. 2.9);
* the Hamiltonian operator (Eqs. 2.10–2.12), the mean energy `⟨H⟩ = E` (Eq. 2.13) and
  the vanishing variance `σ_H² = 0` (Eq. 2.14);
* superpositions of stationary states (Eqs. 2.15–2.18, 2.20–2.21 for finite sums), the
  two-state example (Example 2.1), and the expansion coefficient interpretation (Eq. 2.19,
  statement only);
* Problem 2.1 (reality of `E`, reality and parity of `ψ`) and Problem 2.2 (`E` exceeds
  the minimum of `V`).

Conventions follow `GriffithsQuantum.Core.Basic`: time-independent wave functions are
`ψ : ℝ → ℂ`, `ħ`, `m` are real with `ħ ≠ 0`, `m ≠ 0` where needed, and derivatives are
Mathlib's `deriv` with explicit `C²` hypotheses where needed.
-/

noncomputable section

open Complex MeasureTheory
open scoped ComplexConjugate

namespace Griffiths.Ch2

open Quantum

/-! ## Separation of variables (Eqs. 2.1–2.6) -/

/-- Griffiths Eq. (2.1): the time-dependent Schrödinger equation for a potential
`V(x)` independent of `t`. This is `Quantum.SchrodingerEq` with `V(x,t) = V(x)`. -/
abbrev TDSE (ħ m : ℝ) (V : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) : Prop :=
  SchrodingerEq ħ m (fun x _ => V x) Ψ

/-- Griffiths Eqs. (2.2)–(2.6): separation of variables. Let `ψ` be `C²` and `φ`
differentiable, and suppose the product `Ψ(x,t) = ψ(x) φ(t)` solves the time-dependent
Schrödinger equation (2.1) for a potential `V(x)`, with `ψ` and `φ` not identically zero.
Then there is a separation constant `E` (complex in general; it is real for normalizable
solutions by Problem 2.1(a)) such that
* `iħ φ'(t) = E φ(t)`, i.e. Eq. (2.4);
* `Ĥψ = E ψ`, i.e. the time-independent equation (2.5) and (2.12);
* `φ(t) = C e^{−iEt/ħ}` for a constant `C`, i.e. Eq. (2.6) up to the constant `C`,
  which is absorbed into `ψ`. -/
theorem separation_of_variables {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) {V : ℝ → ℝ}
    {ψ φ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (hφ : Differentiable ℝ φ)
    (hS : TDSE ħ m V (fun x t => ψ x * φ t))
    (hψ0 : ∃ x0, ψ x0 ≠ 0) (hφ0 : ∃ t0, φ t0 ≠ 0) :
    ∃ E : ℂ, (∀ t, I * ħ * deriv φ t = E * φ t) ∧
      (∀ x, hamiltonian ħ m V ψ x = E * ψ x) ∧
      ∃ C : ℂ, ∀ t, φ t = C * exp (-I * E * t / ħ) := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hmc : (2 * (m : ℂ)) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    exact mul_ne_zero two_ne_zero this
  -- the product rule pieces of `∂Ψ/∂t` and `∂²Ψ/∂x²`
  have hpdt : ∀ x t, pdt (fun x t => ψ x * φ t) x t = ψ x * deriv φ t := by
    intro x t
    simp only [pdt]
    exact congrFun (deriv_const_mul_field' (ψ x)) t
  have hpdx : ∀ y t, pdx (fun x t => ψ x * φ t) y t = deriv ψ y * φ t := by
    intro y t
    simp only [pdx]
    exact deriv_mul_const_field _
  have hpdx2 : ∀ x t, pdx2 (fun x t => ψ x * φ t) x t = deriv (deriv ψ) x * φ t := by
    intro x t
    simp only [pdx2]
    have : (fun y => pdx (fun x t => ψ x * φ t) y t) = fun y => deriv ψ y * φ t := by
      funext y; exact hpdx y t
    rw [this]
    exact deriv_mul_const_field _
  -- the key pointwise identity `iħ ψ(x) φ'(t) = (Ĥψ)(x) φ(t)`
  have hkey : ∀ x t, I * ħ * ψ x * deriv φ t = hamiltonian ħ m V ψ x * φ t := by
    intro x t
    have h := hS x t
    rw [hpdt, hpdx2] at h
    simp only [hamiltonian]
    linear_combination h
  obtain ⟨x0, hx0⟩ := hψ0
  obtain ⟨t0, ht0⟩ := hφ0
  have hIħ : I * (ħ : ℂ) * ψ x0 ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero I_ne_zero hħc) hx0
  -- the constant `c` with `φ'(t) = c φ(t)`
  set c : ℂ := hamiltonian ħ m V ψ x0 / (I * ħ * ψ x0) with hc_def
  have hconst : ∀ t, deriv φ t = c * φ t := by
    intro t
    rw [hc_def]
    field_simp
    linear_combination hkey x0 t
  have hE : ∀ x, hamiltonian ħ m V ψ x = (I * ħ * c) * ψ x := by
    intro x
    apply mul_right_cancel₀ ht0
    have h := hkey x t0
    rw [hconst t0] at h
    linear_combination (-1 : ℂ) * h
  -- solve `φ' = c φ`
  have hgd : ∀ s : ℝ, HasDerivAt (fun u : ℝ => φ u * exp (-c * (u : ℂ))) 0 s := by
    intro s
    have hl : HasDerivAt (fun u : ℝ => ((u : ℝ) : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    have he := (hl.const_mul (-c)).cexp
    have hmul := (hφ s).hasDerivAt.mul he
    convert hmul using 1
    rw [hconst s]
    ring
  have hgc : ∀ s : ℝ, φ s * exp (-c * (s : ℂ)) = φ 0 * exp (-c * ((0 : ℝ) : ℂ)) := by
    intro s
    exact is_const_of_deriv_eq_zero (fun u => (hgd u).differentiableAt)
      (fun u => (hgd u).deriv) s 0
  have hcE : ∀ s : ℝ, -I * (I * ħ * c) * (s : ℂ) / ħ = c * s := by
    intro s
    field_simp
    ring_nf
    rw [I_sq]
    ring
  refine ⟨I * ħ * c, ?_, fun x => hE x, φ 0, ?_⟩
  · intro t
    rw [hconst t]
    ring
  · intro t
    have h1 := hgc t
    have hexp : exp (-c * (t : ℂ)) * exp (c * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      simp
    have h0 : exp (-c * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [h0, mul_one] at h1
    have hφt : φ t = φ 0 * exp (c * (t : ℂ)) := by
      calc φ t = φ t * (exp (-c * (t : ℂ)) * exp (c * (t : ℂ))) := by rw [hexp, mul_one]
        _ = (φ t * exp (-c * (t : ℂ))) * exp (c * (t : ℂ)) := by ring
        _ = φ 0 * exp (c * (t : ℂ)) := by rw [h1]
    rw [hφt, hcE t]

/-! ## Stationary states (Eqs. 2.7–2.8) -/

/-- Griffiths Eq. (2.7): the stationary state `Ψ(x,t) = ψ(x) e^{−iEt/ħ}`. -/
abbrev stationary (ħ E : ℝ) (ψ : ℝ → ℂ) : ℝ → ℝ → ℂ := stationaryState ħ E ψ

/-- Griffiths Eq. (2.8): `|Ψ(x,t)|² = |ψ(x)|²`; the probability density of a stationary
state does not depend on `t`. -/
theorem eq_2_8 (ħ E : ℝ) (ψ : ℝ → ℂ) (x t : ℝ) :
    probDensity (stationary ħ E ψ) x t = normSq (ψ x) :=
  probDensity_stationaryState ħ E ψ x t

/-- The phase factor `e^{−iEt/ħ}` has modulus one. -/
theorem normSq_stat_phase (ħ E t : ℝ) : normSq (exp (-I * E * t / ħ)) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  have h : (-I * E * t / ħ) = ((-(E * t / ħ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- The phase factor in polar form: `e^{−iEt/ħ} = cos(Et/ħ) − i sin(Et/ħ)`.

ERRATUM CANDIDATE: Griffiths p. 26, footnote 3, writes `φ(t) = cos(Et/ħ) + i sin(Et/ħ)` as an
equivalent form of `φ(t) = e^{−iEt/ħ}`. The sign of the sine term must be minus; the
formalisation below (`exp_phase_eq`) is the corrected identity, checked by the Lean proof. -/
theorem exp_phase_eq (ħ E t : ℝ) :
    exp (-I * E * t / ħ) = ((Real.cos (E * t / ħ) : ℝ) : ℂ) - ((Real.sin (E * t / ħ) : ℝ) : ℂ) * I := by
  have h1 : -I * (E : ℂ) * (t : ℂ) / (ħ : ℂ) = (((-(E * t / ħ)) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h1, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-! ## Expectation values and the Hamiltonian (Eqs. 2.9–2.14) -/

/-- Griffiths Eq. (2.9): for a stationary state, the expectation value of an observable
`Q(x, −iħ ∂/∂x)`, modelled by a `ℂ`-linear operator `Qop` on wave functions, is
`∫ Ψ* (Q Ψ) dx = ∫ ψ* (Q ψ) dx`. In particular it is independent of `t`. -/
theorem eq_2_9 (ħ E : ℝ) (Qop : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)) (ψ : ℝ → ℂ) (t : ℝ) :
    ∫ x, conj (stationary ħ E ψ x t) * Qop (fun y => stationary ħ E ψ y t) x
      = ∫ x, conj (ψ x) * Qop ψ x := by
  have hcc : conj (exp (-I * E * t / ħ)) * exp (-I * E * t / ħ) = 1 := by
    rw [← normSq_eq_conj_mul_self, normSq_stat_phase]
    simp
  have hfun : (fun y => stationary ħ E ψ y t) = (exp (-I * E * t / ħ)) • ψ := by
    funext y
    simp only [stationary, stationaryState, Pi.smul_apply, smul_eq_mul]
    ring
  have hpt : ∀ x, conj (stationary ħ E ψ x t) * Qop (fun y => stationary ħ E ψ y t) x
      = conj (ψ x) * Qop ψ x := by
    intro x
    rw [hfun, map_smul]
    simp only [stationary, stationaryState, Pi.smul_apply, smul_eq_mul, map_mul]
    linear_combination (conj (ψ x) * Qop ψ x) * hcc
  congr 1
  funext x
  exact hpt x

/-- Griffiths Eq. (2.10): the classical Hamiltonian `H(x,p) = p²/2m + V(x)`. -/
def classicalHamiltonian (m : ℝ) (V : ℝ → ℝ) (x p : ℝ) : ℝ := p ^ 2 / (2 * m) + V x

/-- Griffiths Eq. (2.11): with the momentum operator `p̂ = −iħ d/dx` (`pOp`), the Hamiltonian
operator is `Ĥ = p̂²/2m + V(x)`, i.e. `−(ħ²/2m) d²/dx² + V(x)`. -/
theorem eq_2_11 {ħ m : ℝ} (V : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    hamiltonian ħ m V ψ x = (1 / (2 * (m : ℂ))) * pOp ħ (pOp ħ ψ) x + (V x : ℂ) * ψ x := by
  have hI2 : I ^ 2 = -1 := I_sq
  have hp : pOp ħ ψ = fun y => -I * ħ * deriv ψ y := rfl
  have h1 : pOp ħ (pOp ħ ψ) x = (-I * ħ) * ((-I * ħ) * deriv (deriv ψ) x) := by
    rw [hp]
    simp only [pOp]
    rw [deriv_const_mul_field]
  rw [h1]
  simp only [hamiltonian]
  linear_combination (-((ħ : ℂ) ^ 2) * deriv (deriv ψ) x / (2 * (m : ℂ))) * hI2

/-- Griffiths Eq. (2.12): the time-independent Schrödinger equation `Ĥψ = Eψ`, as an equality
of functions. -/
theorem eq_2_12 (ħ m : ℝ) (V : ℝ → ℝ) (ψ : ℝ → ℂ) (E : ℝ) :
    TISE ħ m V ψ E ↔ hamiltonian ħ m V ψ = fun x => (E : ℂ) * ψ x :=
  ⟨fun h => funext h, fun h x => congrFun h x⟩

/-- Griffiths Eq. (2.5) written out: `−(ħ²/2m) ψ'' + V ψ = E ψ` pointwise. -/
theorem eq_2_5_iff (ħ m : ℝ) (V : ℝ → ℝ) (ψ : ℝ → ℂ) (E : ℝ) :
    TISE ħ m V ψ E ↔ ∀ x, -((ħ : ℂ) ^ 2 / (2 * m)) * deriv (deriv ψ) x + (V x : ℂ) * ψ x
      = (E : ℂ) * ψ x :=
  Iff.rfl

/-- The integral of a real function, viewed as complex-valued. -/
theorem integral_ofReal_complex (f : ℝ → ℝ) :
    ∫ x, ((f x : ℝ) : ℂ) = ((∫ x, f x : ℝ) : ℂ) :=
  integral_ofReal

/-- Helper: if `g = c ψ` pointwise and `∫ |ψ|² = 1`, then `∫ ψ* g dx = c`. -/
theorem integral_conj_mul_of_eigen {ψ g : ℝ → ℂ} {c : ℂ} (hg : ∀ x, g x = c * ψ x)
    (hnorm : ∫ x, normSq (ψ x) = 1) : ∫ x, conj (ψ x) * g x = c := by
  have hpt : ∀ x, conj (ψ x) * g x = c * ((normSq (ψ x) : ℝ) : ℂ) := by
    intro x
    rw [hg x, normSq_eq_conj_mul_self]
    ring
  simp only [hpt]
  rw [integral_const_mul, integral_ofReal_complex, hnorm]
  simp

/-- A normalized stationary state has `∫ |ψ|² dx = 1` (Griffiths Eqs. 1.20 and 2.8). -/
theorem normalized_stationary_iff (ħ E : ℝ) (ψ : ℝ → ℂ) (t : ℝ) :
    IsNormalizedAt (stationary ħ E ψ) t ↔ ∫ x, normSq (ψ x) = 1 := by
  unfold IsNormalizedAt
  simp only [eq_2_8]

/-- Griffiths Eq. (2.13): `⟨H⟩ = ∫ ψ* Ĥψ dx = E ∫ |ψ|² dx = E` for a normalized solution. -/
theorem eq_2_13 {ħ m : ℝ} {V : ℝ → ℝ} {ψ : ℝ → ℂ} {E : ℝ} (h : TISE ħ m V ψ E)
    (hnorm : ∫ x, normSq (ψ x) = 1) :
    ∫ x, conj (ψ x) * hamiltonian ħ m V ψ x = (E : ℂ) :=
  integral_conj_mul_of_eigen (fun x => h x) hnorm

/-- Helper: `Ĥ(c ψ) = c Ĥψ` for a constant `c`. -/
theorem hamiltonian_const_mul (ħ m : ℝ) (V : ℝ → ℝ) (c : ℂ) (ψ : ℝ → ℂ) (x : ℝ) :
    hamiltonian ħ m V (fun y => c * ψ y) x = c * hamiltonian ħ m V ψ x := by
  simp only [hamiltonian, deriv_const_mul_field']
  ring

/-- Griffiths Eq. (2.14): `⟨H²⟩ − ⟨H⟩² = 0` for a normalized solution with energy `E`,
where `⟨H²⟩ = ∫ ψ* Ĥ(Ĥψ) dx`. -/
theorem eq_2_14 {ħ m : ℝ} {V : ℝ → ℝ} {ψ : ℝ → ℂ} {E : ℝ} (h : TISE ħ m V ψ E)
    (hnorm : ∫ x, normSq (ψ x) = 1) :
    (∫ x, conj (ψ x) * hamiltonian ħ m V (hamiltonian ħ m V ψ) x)
      - (∫ x, conj (ψ x) * hamiltonian ħ m V ψ x) ^ 2 = 0 := by
  have hfun : hamiltonian ħ m V ψ = fun y => (E : ℂ) * ψ y := funext (fun x => h x)
  have hHH : ∀ x, hamiltonian ħ m V (hamiltonian ħ m V ψ) x = ((E : ℂ) ^ 2) * ψ x := by
    intro x
    rw [hfun, hamiltonian_const_mul, h x]
    ring
  have h2 := integral_conj_mul_of_eigen hHH hnorm
  rw [h2, eq_2_13 h hnorm]
  ring

/-! ## Superpositions of stationary states (Eqs. 2.15–2.18) -/

/-- Griffiths Eqs. (2.15), (2.17): the superposition `Σ_{n∈s} c_n Ψ_n(x,t)` of stationary
states `Ψ_n = ψ_n e^{−iE_n t/ħ}` (finite index set `s`). -/
def superposition (ħ : ℝ) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (E : ι → ℝ)
    (ψ : ι → ℝ → ℂ) (x t : ℝ) : ℂ :=
  ∑ n ∈ s, c n * stationary ħ (E n) (ψ n) x t

/-- Helper: the time derivative of `c · e^{−iEt/ħ}`. -/
theorem hasDerivAt_phase (ħ E t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (-I * E * s / ħ)) (exp (-I * E * t / ħ) * (-I * E / ħ)) t := by
  have hl : HasDerivAt (fun u : ℝ => ((u : ℝ) : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h2 := (hl.const_mul (-I * E / ħ)).cexp
  have e1 : (fun s : ℝ => exp (-I * E * s / ħ)) = fun u : ℝ => exp ((-I * E / ħ) * (u : ℂ)) := by
    funext u
    congr 1
    ring
  have e2 : exp (-I * E * t / ħ) * (-I * E / ħ) = exp ((-I * E / ħ) * (t : ℂ)) * ((-I * E / ħ) * 1) := by
    rw [mul_one]
    congr 2
    ring
  rw [e1, e2]
  exact h2

/-- Helper: `t`-derivative of `c Ψ_n(x,t)` for a single stationary state. -/
theorem hasDerivAt_stat_t (ħ E : ℝ) (ψ : ℝ → ℂ) (x t : ℝ) (c : ℂ) :
    HasDerivAt (fun s : ℝ => c * stationary ħ E ψ x s)
      (c * (ψ x * (exp (-I * E * t / ħ) * (-I * E / ħ)))) t :=
  ((hasDerivAt_phase ħ E t).const_mul (ψ x)).const_mul c

/-- Helper: `x`-derivative of `c Ψ_n(x,t)` for a single stationary state. -/
theorem hasDerivAt_stat_x (ħ E : ℝ) {ψ : ℝ → ℂ} (hψ : Differentiable ℝ ψ) (c : ℂ) (y t : ℝ) :
    HasDerivAt (fun z => c * stationary ħ E ψ z t)
      (c * (deriv ψ y * exp (-I * E * t / ħ))) y :=
  (((hψ y).hasDerivAt).mul_const (exp (-I * E * t / ħ))).const_mul c

/-- Helper: second `x`-derivative of `c Ψ_n(x,t)` for a single stationary state. -/
theorem hasDerivAt_stat_xx (ħ E : ℝ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (c : ℂ) (y t : ℝ) :
    HasDerivAt (fun z => c * (deriv ψ z * exp (-I * E * t / ħ)))
      (c * (deriv (deriv ψ) y * exp (-I * E * t / ħ))) y := by
  have hd : Differentiable ℝ (deriv ψ) := (hψ.deriv' (n := 1)).differentiable (by norm_num)
  exact (((hd y).hasDerivAt).mul_const (exp (-I * E * t / ħ))).const_mul c

/-- Helper: `iħ · (−iE/ħ) = E` for real `ħ ≠ 0`, `E`. -/
theorem I_mul_hbar_mul_phase {ħ E : ℝ} (hħ : ħ ≠ 0) :
    I * (ħ : ℂ) * (-I * (E : ℂ) / (ħ : ℂ)) = (E : ℂ) := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Griffiths Eq. (2.15): every finite linear combination `Σ_{n∈s} c_n Ψ_n` of stationary
states, with each `ψ_n` a `C²` solution of the time-independent equation with energy `E_n`,
solves the time-dependent Schrödinger equation (2.1). (The infinite series of Eq. 2.15 needs
term-by-term differentiation under a convergence hypothesis, not formalised here.) -/
theorem superposition_solves {ħ m : ℝ} (hħ : ħ ≠ 0) {V : ℝ → ℝ} {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (E : ι → ℝ) (ψ : ι → ℝ → ℂ)
    (hψ : ∀ n ∈ s, ContDiff ℝ 2 (ψ n)) (hH : ∀ n ∈ s, TISE ħ m V (ψ n) (E n)) :
    TDSE ħ m V (superposition ħ s c E ψ) := by
  intro x t
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hT : pdt (superposition ħ s c E ψ) x t
      = ∑ n ∈ s, c n * (ψ n x * (exp (-I * E n * t / ħ) * (-I * E n / ħ))) := by
    unfold pdt
    have hs : HasDerivAt (fun y => ∑ n ∈ s, c n * stationary ħ (E n) (ψ n) x y)
        (∑ n ∈ s, c n * (ψ n x * (exp (-I * E n * t / ħ) * (-I * E n / ħ)))) t :=
      HasDerivAt.fun_sum (fun n _ => hasDerivAt_stat_t ħ (E n) (ψ n) x t (c n))
    exact hs.deriv
  have hX : ∀ y t', pdx (superposition ħ s c E ψ) y t'
      = ∑ n ∈ s, c n * (deriv (ψ n) y * exp (-I * E n * t' / ħ)) := by
    intro y t'
    unfold pdx
    have hs : HasDerivAt (fun z => ∑ n ∈ s, c n * stationary ħ (E n) (ψ n) z t')
        (∑ n ∈ s, c n * (deriv (ψ n) y * exp (-I * E n * t' / ħ))) y :=
      HasDerivAt.fun_sum (fun n hn => hasDerivAt_stat_x ħ (E n) ((hψ n hn).differentiable (by norm_num)) (c n) y t')
    exact hs.deriv
  have hXX : pdx2 (superposition ħ s c E ψ) x t
      = ∑ n ∈ s, c n * (deriv (deriv (ψ n)) x * exp (-I * E n * t / ħ)) := by
    unfold pdx2
    have hf : (fun y => pdx (superposition ħ s c E ψ) y t)
        = fun y => ∑ n ∈ s, c n * (deriv (ψ n) y * exp (-I * E n * t / ħ)) :=
      funext (fun y => hX y t)
    rw [hf]
    have hs : HasDerivAt (fun z => ∑ n ∈ s, c n * (deriv (ψ n) z * exp (-I * E n * t / ħ)))
        (∑ n ∈ s, c n * (deriv (deriv (ψ n)) x * exp (-I * E n * t / ħ))) x :=
      HasDerivAt.fun_sum (fun n hn => hasDerivAt_stat_xx ħ (E n) (hψ n hn) (c n) x t)
    exact hs.deriv
  have hterm : ∀ n ∈ s, I * ħ * (c n * (ψ n x * (exp (-I * E n * t / ħ) * (-I * E n / ħ))))
      = (-((ħ : ℂ) ^ 2 / (2 * m))) * (c n * (deriv (deriv (ψ n)) x * exp (-I * E n * t / ħ)))
        + (V x : ℂ) * (c n * (ψ n x * exp (-I * E n * t / ħ))) := by
    intro n hn
    have hk := I_mul_hbar_mul_phase (ħ := ħ) (E := E n) hħ
    have he : hamiltonian ħ m V (ψ n) x = (E n : ℂ) * ψ n x := hH n hn x
    simp only [hamiltonian] at he
    linear_combination (c n * ψ n x * exp (-I * E n * t / ħ)) * hk - (c n * exp (-I * E n * t / ħ)) * he
  show I * ħ * pdt (superposition ħ s c E ψ) x t
      = -((ħ : ℂ) ^ 2 / (2 * m)) * pdx2 (superposition ħ s c E ψ) x t
        + ((V x : ℝ) : ℂ) * superposition ħ s c E ψ x t
  rw [hT, hXX]
  have hS : superposition ħ s c E ψ x t = ∑ n ∈ s, c n * (ψ n x * exp (-I * E n * t / ħ)) := rfl
  rw [hS, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hterm

/-- Griffiths Eq. (2.16): at `t = 0` the superposition reduces to `Σ c_n ψ_n(x)`. -/
theorem superposition_at_zero {ι : Type*} (ħ : ℝ) (s : Finset ι) (c : ι → ℂ) (E : ι → ℝ)
    (ψ : ι → ℝ → ℂ) (x : ℝ) :
    superposition ħ s c E ψ x 0 = ∑ n ∈ s, c n * ψ n x := by
  simp [superposition, stationary, stationaryState]

/-! ## Example 2.1 -/

/-- Griffiths Example 2.1: for real `c₁, c₂` and real `ψ₁, ψ₂`, the probability density of
`Ψ = c₁ψ₁e^{−iE₁t/ħ} + c₂ψ₂e^{−iE₂t/ħ}` is
`|Ψ|² = c₁²ψ₁² + c₂²ψ₂² + 2c₁c₂ψ₁ψ₂ cos((E₂−E₁)t/ħ)`. Its angular frequency is
`ω = (E₂ − E₁)/ħ`. -/
theorem example_2_1 (ħ E1 E2 c1 c2 : ℝ) (ψ1 ψ2 : ℝ → ℝ) (x t : ℝ) :
    normSq ((c1 : ℂ) * (ψ1 x : ℂ) * exp (-I * E1 * t / ħ)
        + (c2 : ℂ) * (ψ2 x : ℂ) * exp (-I * E2 * t / ħ))
      = c1 ^ 2 * ψ1 x ^ 2 + c2 ^ 2 * ψ2 x ^ 2
        + 2 * c1 * c2 * ψ1 x * ψ2 x * Real.cos ((E2 - E1) * t / ħ) := by
  have hz : (c1 : ℂ) * (ψ1 x : ℂ) * exp (-I * E1 * t / ħ)
        + (c2 : ℂ) * (ψ2 x : ℂ) * exp (-I * E2 * t / ħ)
      = (((c1 * ψ1 x) * Real.cos (E1 * t / ħ) + (c2 * ψ2 x) * Real.cos (E2 * t / ħ) : ℝ) : ℂ)
        + (((-(c1 * ψ1 x) * Real.sin (E1 * t / ħ) - (c2 * ψ2 x) * Real.sin (E2 * t / ħ) : ℝ) : ℂ)) * I := by
    rw [exp_phase_eq, exp_phase_eq]
    push_cast
    ring
  rw [hz, normSq_add_mul_I]
  have h1 := Real.sin_sq_add_cos_sq (E1 * t / ħ)
  have h2 := Real.sin_sq_add_cos_sq (E2 * t / ħ)
  rw [show (E2 - E1) * t / ħ = E2 * t / ħ - E1 * t / ħ by ring, Real.cos_sub]
  linear_combination (c1 * ψ1 x) ^ 2 * h1 + (c2 * ψ2 x) ^ 2 * h2

/-! ## Expansion coefficients (Eqs. 2.19–2.21) -/

/-- Helper: `∫ ψ_n* (Σ_m c_m ψ_m) dx = c_n` for an orthonormal family (Griffiths Eq. 2.19,
the coefficient identity). -/
theorem eq_2_19_coeff {ι : Type*} [DecidableEq ι] (s : Finset ι) (ψ : ι → ℝ → ℂ) (c : ι → ℂ)
    (horth : ∀ n ∈ s, ∀ m ∈ s, ∫ x, conj (ψ n x) * ψ m x = if n = m then 1 else 0)
    (hint : ∀ n ∈ s, ∀ m ∈ s, Integrable (fun x => conj (ψ n x) * ψ m x))
    {n : ι} (hn : n ∈ s) :
    l2inner (ψ n) (fun x => ∑ m ∈ s, c m * ψ m x) = c n := by
  unfold l2inner
  have hpt : ∀ x, conj (ψ n x) * (∑ m ∈ s, c m * ψ m x)
      = ∑ m ∈ s, c m * (conj (ψ n x) * ψ m x) := by
    intro x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  simp only [hpt]
  rw [integral_finsetSum s (fun m hm => (hint n hn m hm).const_mul (c m))]
  have hterm : ∀ m ∈ s, ∫ x, c m * (conj (ψ n x) * ψ m x)
      = c m * (if n = m then 1 else 0) := fun m hm => by
    rw [integral_const_mul, horth n hn m hm]
  rw [Finset.sum_congr rfl hterm]
  simp [hn]

/-- Helper: orthonormal expansion gives `∫ (Σ a_n ψ_n)* (Σ b_m ψ_m) dx = Σ a_n* b_n`. -/
theorem inner_superposition {ι : Type*} [DecidableEq ι] (s : Finset ι) (ψ : ι → ℝ → ℂ)
    (a b : ι → ℂ)
    (horth : ∀ n ∈ s, ∀ m ∈ s, ∫ x, conj (ψ n x) * ψ m x = if n = m then 1 else 0)
    (hint : ∀ n ∈ s, ∀ m ∈ s, Integrable (fun x => conj (ψ n x) * ψ m x)) :
    ∫ x, conj (∑ n ∈ s, a n * ψ n x) * (∑ m ∈ s, b m * ψ m x)
      = ∑ n ∈ s, conj (a n) * b n := by
  have hexp : ∀ x, conj (∑ n ∈ s, a n * ψ n x) * (∑ m ∈ s, b m * ψ m x)
      = ∑ n ∈ s, ∑ m ∈ s, (conj (a n) * b m) * (conj (ψ n x) * ψ m x) := by
    intro x
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [map_mul]
    ring
  simp only [hexp]
  have hint2 : ∀ n ∈ s, Integrable
      (fun x => ∑ m ∈ s, (conj (a n) * b m) * (conj (ψ n x) * ψ m x)) := by
    intro n hn
    exact integrable_finsetSum s (fun m hm => (hint n hn m hm).const_mul _)
  rw [integral_finsetSum s (fun n hn => hint2 n hn)]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [integral_finsetSum s (fun m hm => (hint n hn m hm).const_mul _)]
  have hterm : ∀ m ∈ s, ∫ x, (conj (a n) * b m) * (conj (ψ n x) * ψ m x)
      = conj (a n) * b m * (if n = m then 1 else 0) := fun m hm => by
    rw [integral_const_mul, horth n hn m hm]
  rw [Finset.sum_congr rfl hterm]
  simp [hn]

/-- Griffiths Eq. (2.20): if `Ψ(x,0) = Σ c_n ψ_n` is normalized and the `ψ_n` are orthonormal,
then `Σ |c_n|² = 1`. -/
theorem eq_2_20 {ι : Type*} [DecidableEq ι] (s : Finset ι) (ψ : ι → ℝ → ℂ) (c : ι → ℂ)
    (horth : ∀ n ∈ s, ∀ m ∈ s, ∫ x, conj (ψ n x) * ψ m x = if n = m then 1 else 0)
    (hint : ∀ n ∈ s, ∀ m ∈ s, Integrable (fun x => conj (ψ n x) * ψ m x))
    (hnorm : ∫ x, normSq (∑ n ∈ s, c n * ψ n x) = 1) :
    ∑ n ∈ s, normSq (c n) = 1 := by
  have h := inner_superposition s ψ c c horth hint
  have key : (∫ x, ((normSq (∑ n ∈ s, c n * ψ n x) : ℝ) : ℂ))
      = ∑ n ∈ s, ((normSq (c n) : ℝ) : ℂ) := by
    have hpt : ∀ x, ((normSq (∑ n ∈ s, c n * ψ n x) : ℝ) : ℂ)
        = conj (∑ n ∈ s, c n * ψ n x) * (∑ m ∈ s, c m * ψ m x) := fun x => normSq_eq_conj_mul_self
    simp only [hpt]
    rw [h]
    simp only [normSq_eq_conj_mul_self]
  rw [integral_ofReal_complex, hnorm] at key
  exact_mod_cast key.symm

/-- Helper: `Ĥ(Σ_n f_n) = Σ_n Ĥ f_n` for finitely many `C²` functions. -/
theorem hamiltonian_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ n ∈ s, ContDiff ℝ 2 (f n)) (ħ m : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    hamiltonian ħ m V (fun y => ∑ n ∈ s, f n y) x = ∑ n ∈ s, hamiltonian ħ m V (f n) x := by
  have hd1 : ∀ y, HasDerivAt (fun z => ∑ n ∈ s, f n z) (∑ n ∈ s, deriv (f n) y) y := fun y =>
    HasDerivAt.fun_sum (fun n hn => ((hf n hn).differentiable (by norm_num) y).hasDerivAt)
  have hfun1 : deriv (fun z => ∑ n ∈ s, f n z) = fun y => ∑ n ∈ s, deriv (f n) y :=
    funext fun y => (hd1 y).deriv
  have hd2 : HasDerivAt (fun z => ∑ n ∈ s, deriv (f n) z)
      (∑ n ∈ s, deriv (deriv (f n)) x) x :=
    HasDerivAt.fun_sum (fun n hn =>
      (((hf n hn).deriv' (n := 1)).differentiable (by norm_num) x).hasDerivAt)
  simp only [hamiltonian]
  rw [hfun1, hd2.deriv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Griffiths Eq. (2.21): `⟨H⟩ = ∫ Ψ* Ĥ Ψ dx = Σ_n |c_n|² E_n` for `Ψ = Σ c_n ψ_n` with `ψ_n`
orthonormal solutions of the time-independent equation with energies `E_n`. -/
theorem eq_2_21 {ħ m : ℝ} {V : ℝ → ℝ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ψ : ι → ℝ → ℂ) (c : ι → ℂ) (E : ι → ℝ)
    (hψ : ∀ n ∈ s, ContDiff ℝ 2 (ψ n)) (hH : ∀ n ∈ s, TISE ħ m V (ψ n) (E n))
    (horth : ∀ n ∈ s, ∀ m ∈ s, ∫ x, conj (ψ n x) * ψ m x = if n = m then 1 else 0)
    (hint : ∀ n ∈ s, ∀ m ∈ s, Integrable (fun x => conj (ψ n x) * ψ m x)) :
    ∫ x, conj (∑ n ∈ s, c n * ψ n x)
        * hamiltonian ħ m V (fun y => ∑ n ∈ s, c n * ψ n y) x
      = ∑ n ∈ s, (normSq (c n) : ℂ) * (E n : ℂ) := by
  have hHΨ : ∀ x, hamiltonian ħ m V (fun y => ∑ n ∈ s, c n * ψ n y) x
      = ∑ n ∈ s, (c n * (E n : ℂ)) * ψ n x := by
    intro x
    rw [hamiltonian_finset_sum s (fun n y => c n * ψ n y)
      (fun n hn => contDiff_const.mul (hψ n hn)) ħ m V x]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    simp only [hamiltonian_const_mul]
    rw [hH n hn x]
    ring
  simp only [hHΨ]
  rw [inner_superposition s ψ c (fun n => c n * (E n : ℂ)) horth hint]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [normSq_eq_conj_mul_self]
  ring

/-! ## Problem 2.1 -/

namespace Problem2_1

/-- `|e^z|² = e^{2 Re z}`. -/
theorem normSq_exp_eq (z : ℂ) : normSq (exp z) = Real.exp (2 * z.re) := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, sq, ← Real.exp_add]
  congr 1
  ring

/-- The real part of `−iEt/ħ` is `(Im E) t/ħ`. -/
theorem re_exp_arg (ħ : ℝ) (E : ℂ) (t : ℝ) : (-I * E * t / ħ).re = E.im * t / ħ := by
  rw [Complex.div_ofReal_re]
  simp

/-- Griffiths Problem 2.1(a). Let `ψ` be normalizable (`ψ` integrable square, `∫|ψ|² ≠ 0`),
and let `Ψ(x,t) = ψ(x) e^{−iEt/ħ}` with a complex separation constant `E`. If the norm
`∫|Ψ(x,t)|² dx` is conserved in time (Griffiths Eq. 1.20), then `Im E = 0`, i.e. `E` is real. -/
theorem energy_real {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : ℝ → ℂ) (E : ℂ)
    (_hψ : Integrable (fun x => normSq (ψ x)))
    (hne : ∫ x, normSq (ψ x) ≠ 0)
    (hcons : ∀ t : ℝ, ∫ x, normSq (ψ x * exp (-I * E * t / ħ)) = ∫ x, normSq (ψ x)) :
    E.im = 0 := by
  have hpt : ∀ t : ℝ, ∀ x, normSq (ψ x * exp (-I * E * t / ħ))
      = normSq (ψ x) * Real.exp (2 * (E.im * t / ħ)) := by
    intro t x
    rw [Complex.normSq_mul, normSq_exp_eq, re_exp_arg]
  have h1 := hcons ħ
  simp only [hpt] at h1
  rw [integral_mul_const] at h1
  have hE : E.im * ħ / ħ = E.im := by field_simp
  rw [hE] at h1
  have h2 : Real.exp (2 * E.im) = 1 := by
    apply mul_left_cancel₀ hne
    rw [mul_one]
    exact h1
  have h3 : 2 * E.im = 0 := (Real.exp_eq_one_iff _).mp h2
  linarith

/-- Helper: `Ĥ` of the complex conjugate: `Ĥ(ψ̄) = conj(Ĥψ)` for real `V`, `ħ`, `m`. -/
theorem hamiltonian_conj {ħ m : ℝ} (V : ℝ → ℝ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    hamiltonian ħ m V (fun y => conj (ψ y)) x = conj (hamiltonian ħ m V ψ x) := by
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv ψ) := (hψ.deriv' (n := 1)).differentiable (by norm_num)
  have hfun : deriv (fun y => conj (ψ y)) = fun y => conj (deriv ψ y) :=
    funext fun y => ((hd1 y).hasDerivAt.star).deriv
  have hdd : deriv (deriv (fun y => conj (ψ y))) x = conj (deriv (deriv ψ) x) := by
    rw [hfun]
    exact ((hd2 x).hasDerivAt.star).deriv
  simp only [hamiltonian]
  rw [hdd]
  simp only [map_add, map_neg, map_mul, map_div₀, map_pow, map_ofNat, Complex.conj_ofReal]

/-- Helper: `Ĥ(a f + b g) = a Ĥf + b Ĥg` for `C²` functions `f, g` and constants `a, b`. -/
theorem hamiltonian_lincomb {ħ m : ℝ} (V : ℝ → ℝ) {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (a b : ℂ) (x : ℝ) :
    hamiltonian ħ m V (fun y => a * f y + b * g y) x
      = a * hamiltonian ħ m V f x + b * hamiltonian ħ m V g x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := (hf.deriv' (n := 1)).differentiable (by norm_num)
  have hg2 : Differentiable ℝ (deriv g) := (hg.deriv' (n := 1)).differentiable (by norm_num)
  have hd1 : ∀ y, HasDerivAt (fun z => a * f z + b * g z) (a * deriv f y + b * deriv g y) y :=
    fun y => ((hf1 y).hasDerivAt.const_mul a).add ((hg1 y).hasDerivAt.const_mul b)
  have hfun1 : deriv (fun z => a * f z + b * g z) = fun y => a * deriv f y + b * deriv g y :=
    funext fun y => (hd1 y).deriv
  have hd2 : HasDerivAt (fun z => a * deriv f z + b * deriv g z)
      (a * deriv (deriv f) x + b * deriv (deriv g) x) x :=
    ((hf2 x).hasDerivAt.const_mul a).add ((hg2 x).hasDerivAt.const_mul b)
  simp only [hamiltonian]
  rw [hfun1, hd2.deriv]
  ring

/-- Griffiths Problem 2.1(b). If `ψ` solves the time-independent equation with real energy `E`,
then `ψ = u + i w` where `u = Re ψ` and `w = Im ψ` are real-valued solutions with the same
energy. So one may always take the time-independent wave function to be real. -/
theorem real_solutions {ħ m : ℝ} {V : ℝ → ℝ} {ψ : ℝ → ℂ} {E : ℝ} (hψ : ContDiff ℝ 2 ψ)
    (h : TISE ħ m V ψ E) :
    ∃ u w : ℝ → ℂ, (∀ x, (u x).im = 0) ∧ (∀ x, (w x).im = 0) ∧
      TISE ħ m V u E ∧ TISE ħ m V w E ∧ ∀ x, ψ x = u x + I * w x := by
  have hcc : ContDiff ℝ 2 (fun y => conj (ψ y)) := Complex.conjCLE.contDiff.comp hψ
  have hu_eq : ∀ z : ℂ, ((z.re : ℝ) : ℂ) = (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * conj z := by
    intro z
    apply Complex.ext <;> simp <;> ring
  have hw_eq : ∀ z : ℂ, ((z.im : ℝ) : ℂ) = (-I / 2 : ℂ) * z + (I / 2 : ℂ) * conj z := by
    intro z
    apply Complex.ext <;> simp <;> ring
  have hu : (fun y => ((ψ y).re : ℂ)) = fun y => (1 / 2 : ℂ) * ψ y + (1 / 2 : ℂ) * conj (ψ y) :=
    funext fun y => hu_eq _
  have hw : (fun y => ((ψ y).im : ℂ)) = fun y => (-I / 2 : ℂ) * ψ y + (I / 2 : ℂ) * conj (ψ y) :=
    funext fun y => hw_eq _
  refine ⟨fun y => ((ψ y).re : ℂ), fun y => ((ψ y).im : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro x
    simp
  · intro x
    show hamiltonian ħ m V (fun y => ((ψ y).re : ℂ)) x = (E : ℂ) * ((ψ x).re : ℂ)
    rw [hu, hu_eq (ψ x), hamiltonian_lincomb V hψ hcc, hamiltonian_conj V hψ x, h x]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  · intro x
    show hamiltonian ħ m V (fun y => ((ψ y).im : ℂ)) x = (E : ℂ) * ((ψ x).im : ℂ)
    rw [hw, hw_eq (ψ x), hamiltonian_lincomb V hψ hcc, hamiltonian_conj V hψ x, h x]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  · intro x
    show ψ x = ((ψ x).re : ℂ) + I * ((ψ x).im : ℂ)
    have := Complex.re_add_im (ψ x)
    linear_combination (-1 : ℂ) * this

/-- Griffiths Problem 2.1(c). If `V` is even and `ψ` solves the time-independent equation, then
`ψ = u + v` with `u` even and `v` odd solutions with the same energy. So one may take the
solution to be either even or odd. -/
theorem even_odd_solutions {ħ m : ℝ} {V : ℝ → ℝ} {ψ : ℝ → ℂ} {E : ℝ}
    (hV : ∀ x, V (-x) = V x) (hψ : ContDiff ℝ 2 ψ) (h : TISE ħ m V ψ E) :
    ∃ u v : ℝ → ℂ, (∀ x, u (-x) = u x) ∧ (∀ x, v (-x) = -v x) ∧
      TISE ħ m V u E ∧ TISE ħ m V v E ∧ ∀ x, ψ x = u x + v x := by
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv ψ) := (hψ.deriv' (n := 1)).differentiable (by norm_num)
  have hrefl : ContDiff ℝ 2 (fun y => ψ (-y)) := hψ.comp contDiff_neg
  have hder1 : ∀ y, HasDerivAt (fun z => ψ (-z)) (-deriv ψ (-y)) y := by
    intro y
    have h1 := (hd1 (-y)).hasDerivAt.scomp y (hasDerivAt_neg y)
    simpa [Function.comp_def] using h1
  have hder2 : ∀ y, HasDerivAt (fun z => -deriv ψ (-z)) (deriv (deriv ψ) (-y)) y := by
    intro y
    have h1 := ((hd2 (-y)).hasDerivAt.scomp y (hasDerivAt_neg y)).neg
    convert h1 using 1
    · funext z
      simp [Function.comp_def]
    · simp
  have hdd : ∀ x, deriv (deriv (fun z => ψ (-z))) x = deriv (deriv ψ) (-x) := by
    intro x
    have hfun : deriv (fun z => ψ (-z)) = fun y => -deriv ψ (-y) :=
      funext fun y => (hder1 y).deriv
    rw [hfun]
    exact (hder2 x).deriv
  have hrefl_tise : ∀ y, hamiltonian ħ m V (fun z => ψ (-z)) y = (E : ℂ) * ψ (-y) := by
    intro y
    have hh : hamiltonian ħ m V ψ (-y) = (E : ℂ) * ψ (-y) := h (-y)
    simp only [hamiltonian] at hh ⊢
    rw [hdd y, ← hV y]
    linear_combination hh
  refine ⟨fun y => (1 / 2 : ℂ) * ψ y + (1 / 2 : ℂ) * ψ (-y),
    fun y => (1 / 2 : ℂ) * ψ y + (-1 / 2 : ℂ) * ψ (-y), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    show (1 / 2 : ℂ) * ψ (-x) + (1 / 2 : ℂ) * ψ (-(-x)) = (1 / 2 : ℂ) * ψ x + (1 / 2 : ℂ) * ψ (-x)
    rw [neg_neg]
    ring
  · intro x
    show (1 / 2 : ℂ) * ψ (-x) + (-1 / 2 : ℂ) * ψ (-(-x))
      = -((1 / 2 : ℂ) * ψ x + (-1 / 2 : ℂ) * ψ (-x))
    rw [neg_neg]
    ring
  · intro x
    have key := hamiltonian_lincomb (ħ := ħ) (m := m) V hψ hrefl (1 / 2) (1 / 2) x
    show hamiltonian ħ m V (fun y => (1 / 2 : ℂ) * ψ y + (1 / 2 : ℂ) * ψ (-y)) x
      = (E : ℂ) * ((1 / 2 : ℂ) * ψ x + (1 / 2 : ℂ) * ψ (-x))
    rw [key, h x, hrefl_tise x]
    ring
  · intro x
    have key := hamiltonian_lincomb (ħ := ħ) (m := m) V hψ hrefl (1 / 2) (-1 / 2) x
    show hamiltonian ħ m V (fun y => (1 / 2 : ℂ) * ψ y + (-1 / 2 : ℂ) * ψ (-y)) x
      = (E : ℂ) * ((1 / 2 : ℂ) * ψ x + (-1 / 2 : ℂ) * ψ (-x))
    rw [key, h x, hrefl_tise x]
    ring
  · intro x
    show ψ x = ((1 / 2 : ℂ) * ψ x + (1 / 2 : ℂ) * ψ (-x))
      + ((1 / 2 : ℂ) * ψ x + (-1 / 2 : ℂ) * ψ (-x))
    ring

end Problem2_1

/-! ## Problem 2.2 -/

namespace Problem2_2

/-- `|z|² = Re(z̄ z)`. -/
theorem normSq_eq_re_conj_mul (z : ℂ) : normSq z = (conj z * z).re := by
  rw [← normSq_eq_conj_mul_self]
  simp

/-- Helper: real part of a derivative of a complex function of a real variable. -/
theorem hasDerivAt_re {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun y => (g y).re) g'.re x := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  convert this using 1
  · funext y
    simp
  · simp

/-- `G_ψ(y) = ψ̄'(y) ψ(y) + ψ̄(y) ψ'(y)`; its real part is `d|ψ|²/dy`. -/
def Gfun (ψ : ℝ → ℂ) (y : ℝ) : ℂ := conj (deriv ψ y) * ψ y + conj (ψ y) * deriv ψ y

theorem hasDerivAt_Fbase {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    HasDerivAt (fun y => conj (ψ y) * ψ y) (Gfun ψ x) x := by
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  exact ((hd1 x).hasDerivAt.star).mul (hd1 x).hasDerivAt

theorem hasDerivAt_Gfun {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    HasDerivAt (Gfun ψ)
      ((conj (deriv (deriv ψ) x) * ψ x + conj (deriv ψ x) * deriv ψ x)
        + (conj (deriv ψ x) * deriv ψ x + conj (ψ x) * deriv (deriv ψ) x)) x := by
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv ψ) := (hψ.deriv' (n := 1)).differentiable (by norm_num)
  have hA := ((hd2 x).hasDerivAt.star).mul (hd1 x).hasDerivAt
  have hB := ((hd1 x).hasDerivAt.star).mul (hd2 x).hasDerivAt
  exact hA.add hB

/-- If `ψ'' = q ψ` with `q ≥ 0`, then the second derivative of `|ψ|²` is nonnegative. -/
theorem deriv_deriv_F_nonneg {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) {q : ℝ → ℝ}
    (hq : ∀ x, 0 ≤ q x) (hode : ∀ x, deriv (deriv ψ) x = (q x : ℂ) * ψ x) (x : ℝ) :
    0 ≤ deriv (deriv (fun y => (conj (ψ y) * ψ y).re)) x := by
  have hdF : deriv (fun y => (conj (ψ y) * ψ y).re) = fun z => (Gfun ψ z).re :=
    funext fun z => (hasDerivAt_re (hasDerivAt_Fbase hψ z)).deriv
  rw [hdF, (hasDerivAt_re (hasDerivAt_Gfun hψ x)).deriv]
  rw [hode x]
  have e1 : ((normSq (ψ x) : ℝ) : ℂ) = conj (ψ x) * ψ x := normSq_eq_conj_mul_self
  have e2 : ((normSq (deriv ψ x) : ℝ) : ℂ) = conj (deriv ψ x) * deriv ψ x := normSq_eq_conj_mul_self
  have hval : (conj ((q x : ℂ) * ψ x) * ψ x + conj (deriv ψ x) * deriv ψ x
      + (conj (deriv ψ x) * deriv ψ x + conj (ψ x) * ((q x : ℂ) * ψ x)))
      = ((2 * q x * normSq (ψ x) + 2 * normSq (deriv ψ x) : ℝ) : ℂ) := by
    push_cast
    rw [e1, e2, map_mul, Complex.conj_ofReal]
    ring
  rw [hval, Complex.ofReal_re]
  have h1 : 0 ≤ 2 * q x * normSq (ψ x) := mul_nonneg (mul_nonneg (by norm_num) (hq x))
    (Complex.normSq_nonneg _)
  have h2 : 0 ≤ 2 * normSq (deriv ψ x) := mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  linarith

/-- Helper (real analysis): a `C²`-type nonnegative function with `F'' ≥ 0` that is integrable on
`ℝ` vanishes everywhere. -/
theorem convex_nonneg_integrable_zero {F : ℝ → ℝ} (hd1 : Differentiable ℝ F)
    (hd2 : Differentiable ℝ (deriv F)) (h2 : ∀ x, 0 ≤ deriv (deriv F) x)
    (hnn : ∀ x, 0 ≤ F x) (hint : Integrable F) (x0 : ℝ) : F x0 = 0 := by
  by_contra hne
  have hpos : 0 < F x0 := lt_of_le_of_ne (hnn x0) (Ne.symm hne)
  have hmono : Monotone (deriv F) := monotone_of_deriv_nonneg hd2 h2
  have hcont : Continuous F := hd1.continuous
  rcases le_total 0 (deriv F x0) with hb | hb
  · have hup : ∀ y, x0 ≤ y → F x0 ≤ F y := by
      intro y hy
      rcases hy.eq_or_lt with h | h
      · rw [← h]
      · obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope F h hcont.continuousOn
          hd1.differentiableOn
        have hdc0 : 0 ≤ deriv F c := le_trans hb (hmono hc.1.le)
        have hyx : 0 < y - x0 := sub_pos.mpr h
        have key : F y - F x0 = deriv F c * (y - x0) := by
          rw [hdc, div_mul_cancel₀ _ (ne_of_gt hyx)]
        nlinarith [mul_nonneg hdc0 hyx.le]
    have hI : IntegrableOn (fun _ : ℝ => F x0) (Set.Ici x0) := by
      refine Integrable.mono' hint.integrableOn aestronglyMeasurable_const ?_
      refine (ae_restrict_iff' measurableSet_Ici).mpr (Filter.Eventually.of_forall fun y hy => ?_)
      rw [Real.norm_of_nonneg hpos.le]
      exact hup y hy
    rw [integrableOn_const_iff] at hI
    rcases hI with h | h
    · exact (ne_of_gt hpos) (by simpa using h)
    · simp [Real.volume_Ici] at h
  · have hdown : ∀ y, y ≤ x0 → F x0 ≤ F y := by
      intro y hy
      rcases hy.eq_or_lt with h | h
      · rw [h]
      · obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope F h hcont.continuousOn
          hd1.differentiableOn
        have hdc0 : deriv F c ≤ 0 := le_trans (hmono hc.2.le) hb
        have hxy : 0 < x0 - y := sub_pos.mpr h
        have key : F x0 - F y = deriv F c * (x0 - y) := by
          rw [hdc, div_mul_cancel₀ _ (ne_of_gt hxy)]
        nlinarith [mul_nonneg (neg_nonneg.mpr hdc0) hxy.le]
    have hI : IntegrableOn (fun _ : ℝ => F x0) (Set.Iic x0) := by
      refine Integrable.mono' hint.integrableOn aestronglyMeasurable_const ?_
      refine (ae_restrict_iff' measurableSet_Iic).mpr (Filter.Eventually.of_forall fun y hy => ?_)
      rw [Real.norm_of_nonneg hpos.le]
      exact hdown y hy
    rw [integrableOn_const_iff] at hI
    rcases hI with h | h
    · exact (ne_of_gt hpos) (by simpa using h)
    · simp [Real.volume_Iic] at h

/-- Griffiths Problem 2.2. Let `V(x) ≥ V₀` for all `x` (for example `V₀ = V_min`), `m > 0`,
and let `ψ` be a nonzero normalizable (square integrable) `C²` solution of the time-independent
Schrödinger equation with real energy `E`. Then `E > V₀`. -/
theorem energy_gt_min {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m) {V : ℝ → ℝ} (V0 : ℝ)
    (hV0 : ∀ x, V0 ≤ V x) {ψ : ℝ → ℂ} {E : ℝ} (hψ : ContDiff ℝ 2 ψ) (h : TISE ħ m V ψ E)
    (hint : Integrable (fun x => normSq (ψ x))) (hne : ∃ x, ψ x ≠ 0) :
    V0 < E := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨x1, hx1⟩ := hne
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hode : ∀ x, deriv (deriv ψ) x
      = ((2 * m / ħ ^ 2 * (V x - E) : ℝ) : ℂ) * ψ x := by
    intro x
    have hK : (2 * (m : ℂ) / (ħ : ℂ) ^ 2) * ((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) = 1 := by
      field_simp
    have hh : hamiltonian ħ m V ψ x = (E : ℂ) * ψ x := h x
    simp only [hamiltonian] at hh
    push_cast
    linear_combination (-(2 * (m : ℂ) / (ħ : ℂ) ^ 2)) * hh
      + (-(deriv (deriv ψ) x)) * hK
  have hq : ∀ x, 0 ≤ 2 * m / ħ ^ 2 * (V x - E) := by
    intro x
    have h1 : 0 ≤ 2 * m / ħ ^ 2 := div_nonneg (by linarith) (sq_nonneg ħ)
    have h2 : 0 ≤ V x - E := by linarith [hV0 x]
    exact mul_nonneg h1 h2
  have hdd := deriv_deriv_F_nonneg hψ hq hode
  have hd1 : Differentiable ℝ (fun y => (conj (ψ y) * ψ y).re) := fun y =>
    (hasDerivAt_re (hasDerivAt_Fbase hψ y)).differentiableAt
  have hdF : deriv (fun y => (conj (ψ y) * ψ y).re) = fun z => (Gfun ψ z).re :=
    funext fun z => (hasDerivAt_re (hasDerivAt_Fbase hψ z)).deriv
  have hd2 : Differentiable ℝ (deriv (fun y => (conj (ψ y) * ψ y).re)) := by
    rw [hdF]
    intro y
    exact (hasDerivAt_re (hasDerivAt_Gfun hψ y)).differentiableAt
  have hnn : ∀ y, 0 ≤ (conj (ψ y) * ψ y).re := fun y => by
    rw [← normSq_eq_re_conj_mul]
    exact Complex.normSq_nonneg _
  have hfeq : (fun y => (conj (ψ y) * ψ y).re) = fun y => normSq (ψ y) :=
    funext fun y => (normSq_eq_re_conj_mul _).symm
  have hint' : Integrable (fun y => (conj (ψ y) * ψ y).re) := by
    rw [hfeq]
    exact hint
  have hzero := convex_nonneg_integrable_zero hd1 hd2 hdd hnn hint' x1
  have hpos : 0 < normSq (ψ x1) := Complex.normSq_pos.mpr hx1
  rw [normSq_eq_re_conj_mul] at hpos
  linarith

end Problem2_2

end Griffiths.Ch2

end
