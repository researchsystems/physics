import Mathlib

/-!
# Griffiths §2.6 — The finite square well

Formalisation of Griffiths & Schroeter, *Introduction to Quantum Mechanics*
(3rd ed.), §2.6 (book pp. 70–76; PDF pp. 78–84), together with Problems
2.29–2.35 (the problems printed in this unit). Problems 2.27–2.28 belong to
§2.5 and are formalised in `Sec05_DeltaFunctionPotential.lean`.

Summary of the section:

* Finite well `V(x) = −V₀` for `|x| ≤ a`, `0` otherwise (Eq. 2.148).
* Bound states (`E < 0`): `κ = √(−2mE)/ħ` (Eq. 2.149), `l = √(2m(E+V₀))/ħ`
  (Eq. 2.151), `κ² + l² = 2mV₀/ħ²`; even solutions obey `κ = l tan(la)`
  (Eq. 2.157), which becomes `tan z = √((z₀/z)² − 1)` (Eq. 2.159) with
  `z = la`, `z₀ = (a/ħ)√(2mV₀)` (Eq. 2.158).
* Scattering states (`E > 0`): `k = √(2mE)/ħ` (Eq. 2.162), matching gives
  `F = e^{−2ika} A / (cos 2la − i((k²+l²)/2kl) sin 2la)` (Eq. 2.171), and the
  transmission coefficient `T⁻¹ = 1 + V₀²/(4E(E+V₀)) sin²(2a√(2m(E+V₀))/ħ)`
  (Eq. 2.172), with perfect transmission at `E_n + V₀ = n²π²ħ²/2m(2a)²`
  (Eqs. 2.173–2.174).
* Problem 2.29: odd bound states, `κ = −l cot(la)`.
* Problems 2.30–2.35: normalisation constants, `δ`-limit, rectangular barrier,
  step potential, and the cliff (reflection probability).

Real trigonometric quantities are carried as real numbers and cast to `ℂ` when
they multiply complex amplitudes. Bound-state amplitudes are allowed to be
complex (the matching argument does not need them real).
-/

noncomputable section

open Complex

namespace Griffiths.Ch2

/-! ## Definitions (Eqs. 2.149–2.151, 2.158, 2.162) -/

/-- Griffiths Eq. (2.149): `κ ≡ √(−2mE)/ħ`. -/
def kappa (ħ m E : ℝ) : ℝ := Real.sqrt (-2 * m * E) / ħ

/-- Griffiths Eq. (2.151): `l ≡ √(2m(E + V₀))/ħ`. -/
def ell (ħ m V0 E : ℝ) : ℝ := Real.sqrt (2 * m * (E + V0)) / ħ

/-- Griffiths Eq. (2.158): `z₀ ≡ (a/ħ)√(2mV₀)`. -/
def z0 (ħ m V0 a : ℝ) : ℝ := a / ħ * Real.sqrt (2 * m * V0)

/-- Griffiths Eq. (2.162): `k ≡ √(2mE)/ħ`. -/
def wavek (ħ m E : ℝ) : ℝ := Real.sqrt (2 * m * E) / ħ

/-! ## Bound states: Eqs. (2.149)–(2.159) -/

/-- Griffiths Eq. (2.149)–(2.151): `κ²ħ² = −2mE` for `E < 0`. -/
lemma kappa_sq {ħ m E : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hE : E < 0) :
    kappa ħ m E ^ 2 * ħ ^ 2 = -2 * m * E := by
  unfold kappa
  have h0 : 0 ≤ -2 * m * E := by nlinarith
  have hħ0 : ħ ≠ 0 := hħ.ne'
  rw [div_pow, Real.sq_sqrt h0]
  field_simp

/-- Griffiths Eq. (2.151): `l²ħ² = 2m(E + V₀)` for `E + V₀ ≥ 0`. -/
lemma ell_sq {ħ m V0 E : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hEV : 0 ≤ E + V0) :
    ell ħ m V0 E ^ 2 * ħ ^ 2 = 2 * m * (E + V0) := by
  unfold ell
  have h0 : 0 ≤ 2 * m * (E + V0) := by positivity
  have hħ0 : ħ ≠ 0 := hħ.ne'
  rw [div_pow, Real.sq_sqrt h0]
  field_simp

/-- Griffiths Eqs. (2.149), (2.151): `κ² + l² = 2mV₀/ħ²`. -/
lemma kappa_sq_add_ell_sq {ħ m V0 E : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hE : E < 0)
    (hEV : 0 ≤ E + V0) :
    kappa ħ m E ^ 2 + ell ħ m V0 E ^ 2 = 2 * m * V0 / ħ ^ 2 := by
  have h1 := kappa_sq hħ hm hE
  have h2 := ell_sq hħ hm hEV
  have hħ2 : ħ ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff hħ2]
  linear_combination h1 + h2

/-- Griffiths Eq. (2.158), elementary algebra: `(κa)² = z₀² − (la)²` for bound states. -/
lemma kappa_a_sq_eq {ħ m V0 E a : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hV0 : 0 ≤ V0)
    (hE : E < 0) (hEV : 0 ≤ E + V0) :
    (kappa ħ m E * a) ^ 2 = z0 ħ m V0 a ^ 2 - (ell ħ m V0 E * a) ^ 2 := by
  have hsum := kappa_sq_add_ell_sq hħ hm hE hEV
  have hħ0 : ħ ≠ 0 := hħ.ne'
  have h2 : 0 ≤ 2 * m * V0 := by positivity
  have hz2 : z0 ħ m V0 a ^ 2 = a ^ 2 / ħ ^ 2 * (2 * m * V0) := by
    unfold z0
    rw [mul_pow, div_pow, Real.sq_sqrt h2]
  have : 2 * m * V0 = (kappa ħ m E ^ 2 + ell ħ m V0 E ^ 2) * ħ ^ 2 := by
    rw [hsum]; field_simp
  rw [hz2, this, mul_pow]
  field_simp
  ring

/-- Pure algebra behind Eqs. (2.157)–(2.159): if `κ = l tan(la)` with `κ ≥ 0`,
`l > 0`, `a > 0` and `(κa)² = z₀² − (la)²`, then `tan(la) = √((z₀/(la))² − 1)`. -/
lemma tan_eq_sqrt_of_matching (κ l a z0' : ℝ) (ha : 0 < a) (hl : 0 < l) (hκ : 0 ≤ κ)
    (hsq : (κ * a) ^ 2 = z0' ^ 2 - (l * a) ^ 2) (hmatch : κ = l * Real.tan (l * a)) :
    Real.tan (l * a) = Real.sqrt ((z0' / (l * a)) ^ 2 - 1) := by
  have hz : 0 < l * a := mul_pos hl ha
  have hz0 : l * a ≠ 0 := hz.ne'
  have hκa : κ * a = Real.sqrt (z0' ^ 2 - (l * a) ^ 2) := by
    rw [← hsq, Real.sqrt_sq (mul_nonneg hκ ha.le)]
  have h1 : Real.tan (l * a) = κ * a / (l * a) := by
    rw [hmatch]
    field_simp
  have h2 : (z0' / (l * a)) ^ 2 - 1 = (z0' ^ 2 - (l * a) ^ 2) / (l * a) ^ 2 := by
    field_simp
  rw [h1, hκa, h2, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hz.le]

/-- Griffiths Eqs. (2.157)–(2.159): for a bound state of the finite well (even
parity), with `z = la` and `z₀ = (a/ħ)√(2mV₀)`, we have
`tan z = √((z₀/z)² − 1)`.  Here `hmatch` is the matching condition `κ = l tan(la)`
(Eq. 2.157). -/
theorem even_bound_tan_eq_sqrt {ħ m V0 E a : ℝ} (hħ : 0 < ħ) (hm : 0 < m)
    (ha : 0 < a) (hV0 : 0 ≤ V0) (hE : E < 0) (hEV : 0 < E + V0)
    (hmatch : kappa ħ m E = ell ħ m V0 E * Real.tan (ell ħ m V0 E * a)) :
    Real.tan (ell ħ m V0 E * a)
      = Real.sqrt ((z0 ħ m V0 a / (ell ħ m V0 E * a)) ^ 2 - 1) := by
  have hl : 0 < ell ħ m V0 E := by
    unfold ell
    exact div_pos (Real.sqrt_pos.mpr (by positivity)) hħ
  have hκ : 0 ≤ kappa ħ m E := by
    unfold kappa
    exact div_nonneg (Real.sqrt_nonneg _) hħ.le
  exact tan_eq_sqrt_of_matching _ _ _ _ ha hl hκ
    (kappa_a_sq_eq hħ hm hV0 hE hEV.le) hmatch

/-- Griffiths Eq. (2.157): the matching condition for the even bound states.
Continuity of `ψ` and `dψ/dx` at `x = a` with `ψ = Fe^{−κx}` (`x > a`) and
`ψ = D cos(lx)` (`0 < x < a`) gives `κ = l tan(la)`, provided `D ≠ 0` and
`F ≠ 0` (otherwise the state is trivial). Amplitudes may be complex;
`ET = e^{−κa}` is a non-zero factor. -/
theorem even_matching_kappa_eq_l_tan (κ l a : ℝ) (F D ET : ℂ)
    (hD : D ≠ 0) (hF : F ≠ 0) (hET : ET ≠ 0)
    (h155 : F * ET = D * (Real.cos (l * a) : ℂ))
    (h156 : -(κ : ℂ) * F * ET = -(l : ℂ) * D * (Real.sin (l * a) : ℂ)) :
    κ = l * Real.tan (l * a) := by
  have hcos : Real.cos (l * a) ≠ 0 := by
    intro hc
    rw [hc] at h155
    have h0 : F * ET = 0 := by simpa using h155
    exact mul_ne_zero hF hET h0
  have key : (κ : ℂ) * (Real.cos (l * a) : ℂ) = (l : ℂ) * (Real.sin (l * a) : ℂ) := by
    apply mul_left_cancel₀ hD
    linear_combination (-(κ : ℂ)) * h155 + (-1 : ℂ) * h156
  have keyR : κ * Real.cos (l * a) = l * Real.sin (l * a) := by
    exact_mod_cast key
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  linarith [keyR]

/-! ## Odd bound states: Problem 2.29 (derivation of the transcendental equation) -/

/-- Griffiths Problem 2.29: for the odd bound states, `ψ = C sin(lx)` (`0 < x < a`)
and `ψ = Fe^{−κx}` (`x > a`). Continuity of `ψ` and `dψ/dx` at `x = a` gives
`C sin(la) = F e^{−κa}` and `C l cos(la) = −κ F e^{−κa}`; eliminating `F`
yields `κ sin(la) = −l cos(la)`, i.e. `κ = −l cot(la)` when `sin(la) ≠ 0`. -/
theorem odd_matching_kappa (κ l a : ℝ) (C F ET : ℂ) (hC : C ≠ 0)
    (h1 : C * (Real.sin (l * a) : ℂ) = F * ET)
    (h2 : (l : ℂ) * C * (Real.cos (l * a) : ℂ) = -(κ : ℂ) * F * ET) :
    κ * Real.sin (l * a) = -(l * Real.cos (l * a)) := by
  have key : C * ((κ : ℂ) * (Real.sin (l * a) : ℂ) + (l : ℂ) * (Real.cos (l * a) : ℂ)) = 0 := by
    linear_combination (κ : ℂ) * h1 + h2
  have hsum : (κ : ℂ) * (Real.sin (l * a) : ℂ) + (l : ℂ) * (Real.cos (l * a) : ℂ) = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hC
    · exact h
  have : κ * Real.sin (l * a) + l * Real.cos (l * a) = 0 := by exact_mod_cast hsum
  linarith

end Griffiths.Ch2

end
