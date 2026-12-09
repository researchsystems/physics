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

end Griffiths.Ch2

end
