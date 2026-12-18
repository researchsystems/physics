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

/-! ## Definitions (Eqs. 2.148–2.151, 2.158, 2.162) -/

/-- Griffiths Eq. (2.148): the finite square well `V(x) = −V₀` for `−a ≤ x ≤ a`, and `0`
for `|x| > a`. -/
def finiteWellV (V0 a : ℝ) (x : ℝ) : ℝ := if |x| ≤ a then -V0 else 0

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

/-! ## Scattering states: Problem 2.32, Eqs. (2.170)–(2.171) -/

/-- Griffiths Eqs. (2.166)–(2.169) and Problem 2.32, algebraic core. Here `s`, `c`
stand for `sin(la)`, `cos(la)`, `e = e^{ika}`, `E' = e^{−ika}`, with `s² + c² = 1`
and `e E' = 1`. The matching equations are
`E'A + eB = −Cs + Dc` (2.166), `ik(E'A − eB) = l(Cc + Ds)` (2.167),
`Cs + Dc = Fe` (2.168), `l(Cc − Ds) = ikFe` (2.169).
Conclusions: `2iklB = 2F(k² − l²)sc` (Eq. 2.170, with `sin 2la = 2sc`) and
`F(kl(c² − s²) − i(k² + l²)sc) = kl E'² A`, i.e. Eq. (2.171) multiplied by `kl`. -/
theorem scatter_matching_core (k l s c A B C D F e E' : ℂ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1) (he : e * E' = 1)
    (h166 : E' * A + e * B = -C * s + D * c)
    (h167 : I * k * (E' * A - e * B) = l * (C * c + D * s))
    (h168 : C * s + D * c = F * e)
    (h169 : l * (C * c - D * s) = I * k * F * e) :
    2 * I * k * l * B = 2 * F * (k ^ 2 - l ^ 2) * (s * c) ∧
    F * (k * l * (c ^ 2 - s ^ 2) - I * (k ^ 2 + l ^ 2) * (s * c)) = k * l * (E' ^ 2 * A) := by
  have he0 : e ≠ 0 := by
    intro h
    rw [h, zero_mul] at he
    exact zero_ne_one he
  have hP : l * C = F * e * (l * s + I * k * c) := by
    linear_combination (l * s) * h168 + c * h169 - (l * C) * hsc
  have hQ : l * D = F * e * (l * c - I * k * s) := by
    linear_combination (l * c) * h168 - s * h169 - (l * D) * hsc
  have hB1 : 2 * I * k * l * (e * B) = F * e * (2 * (k ^ 2 - l ^ 2) * (s * c)) := by
    linear_combination (l * I * k) * h166 - l * h167 + (-(I * k * s) - l * c) * hP
      + (I * k * c - l * s) * hQ + (-(2 * F * e * k ^ 2 * s * c)) * Complex.I_sq
  have hB : 2 * I * k * l * B = 2 * F * (k ^ 2 - l ^ 2) * (s * c) := by
    apply mul_left_cancel₀ he0
    linear_combination hB1
  have key1 : 2 * I * k * A * E' = I * k * (-C * s + D * c) + l * (C * c + D * s) := by
    linear_combination (I * k) * h166 + h167
  have key2 : 2 * I * k * l * (E' * A)
      = F * e * (2 * I * k * l * (c ^ 2 - s ^ 2) + 2 * (k ^ 2 + l ^ 2) * (s * c)) := by
    linear_combination l * key1 + (l * c - I * k * s) * hP + (I * k * c + l * s) * hQ
      + (-(2 * F * e * k ^ 2 * s * c)) * Complex.I_sq
  have key3 : k * l * (E' * A)
      = F * e * (k * l * (c ^ 2 - s ^ 2) - I * (k ^ 2 + l ^ 2) * (s * c)) := by
    apply mul_left_cancel₀ (show (2 * I : ℂ) ≠ 0 by simp)
    linear_combination key2 + (2 * F * e * (k ^ 2 + l ^ 2) * (s * c)) * Complex.I_sq
  have key4 : F * (k * l * (c ^ 2 - s ^ 2) - I * (k ^ 2 + l ^ 2) * (s * c))
      = k * l * (E' ^ 2 * A) := by
    linear_combination (-E') * key3
      + (-(F * (k * l * (c ^ 2 - s ^ 2) - I * (k ^ 2 + l ^ 2) * (s * c)))) * he
  exact ⟨hB, key4⟩

/-- Griffiths Eq. (2.171) (Problem 2.32), in the form used for the finite well:
writing `E' = e^{−ika}` (so `E'² = e^{−2ika}`), `s = sin la`, `c = cos la`, and
`D₊ ≡ cos 2la − i((k²+l²)/2kl) sin 2la = c² − s² − i((k²+l²)/(2kl))·2sc`, the
transmitted amplitude satisfies `F·D₊ = E'² A`. -/
theorem transmitted_amplitude_eq_2_171 (k l s c A F E' : ℂ) (hk : k ≠ 0) (hl : l ≠ 0)
    (hEq : F * (k * l * (c ^ 2 - s ^ 2) - I * (k ^ 2 + l ^ 2) * (s * c))
      = k * l * (E' ^ 2 * A)) :
    F * (c ^ 2 - s ^ 2 - I * ((k ^ 2 + l ^ 2) / (2 * k * l)) * (2 * s * c))
      = E' ^ 2 * A := by
  have h2 : (c ^ 2 - s ^ 2 - I * ((k ^ 2 + l ^ 2) / (2 * k * l)) * (2 * s * c))
      = (k * l * (c ^ 2 - s ^ 2) - I * (k ^ 2 + l ^ 2) * (s * c)) / (k * l) := by
    field_simp
  rw [h2, ← mul_div_assoc, hEq]
  field_simp

/-! ## Transmission coefficient: Eq. (2.172), Eqs. (2.173)–(2.174) -/

/-- Real algebra behind Eq. (2.172): with `k² = 2mE/ħ²`, `l² = 2m(E+V₀)/ħ²` one has
`(l² − k²)² E(E+V₀) = (kl)² V₀²` (`hkey`), and then
`(kl(c² − s²))² + (k²+l²)²(sc)² = (kl)²(1 + V₀²/(E(E+V₀)) (sc)²)` when `s² + c² = 1`. -/
lemma transmission_denominator (k l s c V0 E : ℝ) (hE : 0 < E) (hEV : 0 < E + V0)
    (hsc : s ^ 2 + c ^ 2 = 1)
    (hkey : (l ^ 2 - k ^ 2) ^ 2 * (E * (E + V0)) = (k * l) ^ 2 * V0 ^ 2) :
    (k * l * (c ^ 2 - s ^ 2)) ^ 2 + (-(k ^ 2 + l ^ 2) * (s * c)) ^ 2
      = (k * l) ^ 2 * (1 + V0 ^ 2 / (E * (E + V0)) * (s * c) ^ 2) := by
  have hEE : E * (E + V0) ≠ 0 := (mul_pos hE hEV).ne'
  have hq : (k * l) ^ 2 * V0 ^ 2 / (E * (E + V0)) = (l ^ 2 - k ^ 2) ^ 2 := by
    rw [div_eq_iff hEE]
    linear_combination -hkey
  have hR : (k * l) ^ 2 * (1 + V0 ^ 2 / (E * (E + V0)) * (s * c) ^ 2)
      = (k * l) ^ 2 + (l ^ 2 - k ^ 2) ^ 2 * (s * c) ^ 2 := by
    rw [← hq]
    ring
  rw [hR]
  linear_combination (k * l) ^ 2 * (s ^ 2 + c ^ 2 + 1) * hsc

/-- The modulus of `e^{−ika}` is one for real `k, a`. -/
lemma normSq_exp_neg_I_mul (k a : ℝ) :
    Complex.normSq (Complex.exp (-(I * (k : ℂ) * (a : ℂ)))) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
  simp

/-- Griffiths Eq. (2.172), with the amplitudes of Eqs. (2.166)–(2.169) (`A` incident,
`B` reflected, `F` transmitted) and `k = √(2mE)/ħ`, `l = √(2m(E+V₀))/ħ` (Eqs. 2.162,
2.164), the transmission coefficient `T = |F|²/|A|²` satisfies
`T⁻¹ = 1 + V₀²/(4E(E+V₀)) · sin²(2a·l)`, with `2a·l = (2a/ħ)√(2m(E+V₀))`.
Here `hk2`, `hl2` are the defining relations of `k` and `l`. -/
theorem transmission_eq_2_172 (ħ m V0 E a k l : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (ha : 0 < a)
    (hV0 : 0 < V0) (hE : 0 < E) (hk : 0 < k) (hl : 0 < l)
    (hk2 : k ^ 2 * ħ ^ 2 = 2 * m * E) (hl2 : l ^ 2 * ħ ^ 2 = 2 * m * (E + V0))
    (A B C D F : ℂ) (hA : A ≠ 0)
    (h166 : Complex.exp (-(I * (k : ℂ) * (a : ℂ))) * A
        + Complex.exp (I * (k : ℂ) * (a : ℂ)) * B
        = -C * (Real.sin (l * a) : ℂ) + D * (Real.cos (l * a) : ℂ))
    (h167 : I * (k : ℂ) * (Complex.exp (-(I * (k : ℂ) * (a : ℂ))) * A
        - Complex.exp (I * (k : ℂ) * (a : ℂ)) * B)
        = (l : ℂ) * (C * (Real.cos (l * a) : ℂ) + D * (Real.sin (l * a) : ℂ)))
    (h168 : C * (Real.sin (l * a) : ℂ) + D * (Real.cos (l * a) : ℂ)
        = F * Complex.exp (I * (k : ℂ) * (a : ℂ)))
    (h169 : (l : ℂ) * (C * (Real.cos (l * a) : ℂ) - D * (Real.sin (l * a) : ℂ))
        = I * (k : ℂ) * F * Complex.exp (I * (k : ℂ) * (a : ℂ))) :
    Complex.normSq F / Complex.normSq A
      = 1 / (1 + V0 ^ 2 / (4 * E * (E + V0)) * Real.sin (2 * (l * a)) ^ 2) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have he : Complex.exp (I * (k : ℂ) * (a : ℂ)) * Complex.exp (-(I * (k : ℂ) * (a : ℂ))) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hsc : Real.sin (l * a) ^ 2 + Real.cos (l * a) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hsc' : (Real.sin (l * a) : ℂ) ^ 2 + (Real.cos (l * a) : ℂ) ^ 2 = 1 := by
    exact_mod_cast hsc
  obtain ⟨-, hF⟩ := scatter_matching_core (k : ℂ) (l : ℂ) (Real.sin (l * a) : ℂ)
    (Real.cos (l * a) : ℂ) A B C D F (Complex.exp (I * (k : ℂ) * (a : ℂ)))
    (Complex.exp (-(I * (k : ℂ) * (a : ℂ)))) hk0 hl0 hsc' he h166 h167 h168 h169
  have hkey : (l ^ 2 - k ^ 2) ^ 2 * (E * (E + V0)) = (k * l) ^ 2 * V0 ^ 2 := by
    have hk' : k ^ 2 = 2 * m * E / ħ ^ 2 := by
      rw [eq_div_iff (by positivity)]
      linarith
    have hl' : l ^ 2 = 2 * m * (E + V0) / ħ ^ 2 := by
      rw [eq_div_iff (by positivity)]
      linarith
    have e1 : (k * l) ^ 2 = k ^ 2 * l ^ 2 := by ring
    rw [e1, hk', hl']
    field_simp
    ring
  have hN := transmission_denominator k l (Real.sin (l * a)) (Real.cos (l * a)) V0 E hE
    (by linarith) hsc hkey
  -- modulus of the matching identity (Eq. 2.171)
  have hD : ((k : ℂ) * (l : ℂ) * ((Real.cos (l * a) : ℂ) ^ 2 - (Real.sin (l * a) : ℂ) ^ 2)
      - I * ((k : ℂ) ^ 2 + (l : ℂ) ^ 2) * ((Real.sin (l * a) : ℂ) * (Real.cos (l * a) : ℂ)))
      = (((k * l * (Real.cos (l * a) ^ 2 - Real.sin (l * a) ^ 2) : ℝ)) : ℂ)
        + (((-(k ^ 2 + l ^ 2) * (Real.sin (l * a) * Real.cos (l * a)) : ℝ)) : ℂ) * I := by
    push_cast
    ring
  have hnorm : Complex.normSq F * ((k * l * (Real.cos (l * a) ^ 2 - Real.sin (l * a) ^ 2)) ^ 2
      + (-(k ^ 2 + l ^ 2) * (Real.sin (l * a) * Real.cos (l * a))) ^ 2)
      = (k * l) ^ 2 * Complex.normSq A := by
    have h := congrArg Complex.normSq hF
    rw [hD] at h
    simp only [Complex.normSq_mul, Complex.normSq_add_mul_I, map_pow, Complex.normSq_ofReal,
      normSq_exp_neg_I_mul, one_pow, one_mul] at h
    linear_combination h
  have hA2 : Complex.normSq A ≠ 0 := (Complex.normSq_pos.mpr hA).ne'
  have hkl2 : (k * l) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_pos hk hl).ne'
  have hEV0 : E + V0 ≠ 0 := (by linarith : (0 : ℝ) < E + V0).ne'
  have hEE : E * (E + V0) ≠ 0 := (mul_pos hE (by linarith : (0 : ℝ) < E + V0)).ne'
  have hsin : Real.sin (2 * (l * a)) ^ 2 = 4 * (Real.sin (l * a) * Real.cos (l * a)) ^ 2 := by
    rw [Real.sin_two_mul]
    ring
  have hX0 : 0 ≤ V0 ^ 2 / (E * (E + V0)) * (Real.sin (l * a) * Real.cos (l * a)) ^ 2 :=
    mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos hE (by linarith : (0 : ℝ) < E + V0)).le)
      (sq_nonneg _)
  have hden : 1 + V0 ^ 2 / (4 * E * (E + V0)) * Real.sin (2 * (l * a)) ^ 2
      = 1 + V0 ^ 2 / (E * (E + V0)) * (Real.sin (l * a) * Real.cos (l * a)) ^ 2 := by
    rw [hsin]
    field_simp
  rw [hden, div_eq_div_iff hA2 (ne_of_gt (by linarith))]
  apply mul_left_cancel₀ hkl2
  linear_combination hnorm - (Complex.normSq F) * hN

/-- Griffiths Eqs. (2.173)–(2.174): `sin(2la) = 0`, i.e. `2a·l = nπ`, with
`2a·l = (2a/ħ)√(2m(E+V₀))`. Equivalently the perfect-transmission condition
(Eq. 2.173) reads `(2a/ħ)√(2m(E+V₀)) = nπ`. -/
theorem sin_two_ell_a_eq_zero_iff (ħ m V0 E a : ℝ) :
    Real.sin (2 * (ell ħ m V0 E * a)) = 0
      ↔ ∃ n : ℤ, 2 * a / ħ * Real.sqrt (2 * m * (E + V0)) = n * Real.pi := by
  have h : 2 * (ell ħ m V0 E * a) = 2 * a / ħ * Real.sqrt (2 * m * (E + V0)) := by
    unfold ell
    ring
  rw [h, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, hn.symm⟩

/-- Griffiths Eqs. (2.173)–(2.174): the energies with perfect transmission
(`T = 1`) are `E_n + V₀ = n²π²ħ²/(2m(2a)²)` for an integer `n`, under the standing
hypotheses `ħ, m, a > 0` and `E + V₀ ≥ 0`. -/
theorem perfect_transmission_energies (ħ m V0 E a : ℝ) (hħ : 0 < ħ) (hm : 0 < m)
    (ha : 0 < a) (hEV : 0 ≤ E + V0) :
    (∃ n : ℤ, 2 * a / ħ * Real.sqrt (2 * m * (E + V0)) = n * Real.pi)
      ↔ ∃ n : ℤ, E + V0 = (n : ℝ) ^ 2 * Real.pi ^ 2 * ħ ^ 2 / (2 * m * (2 * a) ^ 2) := by
  have hsq : (2 * a / ħ * Real.sqrt (2 * m * (E + V0))) ^ 2
      = 4 * a ^ 2 * (2 * m * (E + V0)) / ħ ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * m) hEV)]
    ring
  have hm2 : 2 * m * (2 * a) ^ 2 ≠ 0 :=
    (mul_pos (by linarith : (0 : ℝ) < 2 * m) (pow_pos (by linarith : (0 : ℝ) < 2 * a) 2)).ne'
  have hħ2 : ħ ^ 2 ≠ 0 := (pow_pos hħ 2).ne'
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (2 * a / ħ * Real.sqrt (2 * m * (E + V0))) ^ 2 = ((n : ℝ) * Real.pi) ^ 2 := by
      rw [hn]
    rw [hsq, div_eq_iff hħ2] at h2
    rw [eq_div_iff hm2]
    linear_combination h2
  · rintro ⟨n, hn⟩
    have hy2 : (2 * a / ħ * Real.sqrt (2 * m * (E + V0))) ^ 2 = ((n : ℝ) * Real.pi) ^ 2 := by
      rw [hsq, hn]
      field_simp
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with h | h
    · exact ⟨n, h⟩
    · exact ⟨-n, by push_cast; linarith⟩

/-! ## Problems 2.31, 2.34, 2.35: step and cliff -/

/-- Griffiths Problem 2.34/2.35 (matching at a discontinuity at `x = 0`): from continuity
of `ψ` (`A + B = F`) and of `dψ/dx` (`k₁(A − B) = k₂F`), the reflected amplitude is
`B = A(k₁ − k₂)/(k₁ + k₂)`, and `|B|²/|A|² = ((k₁ − k₂)/(k₁ + k₂))²`. -/
theorem step_ratio_sq (k1 k2 : ℝ) (A B F : ℂ) (hA : A ≠ 0) (hsum : k1 + k2 ≠ 0)
    (hBC1 : A + B = F) (hBC2 : (k1 : ℂ) * (A - B) = (k2 : ℂ) * F) :
    Complex.normSq B / Complex.normSq A = ((k1 - k2) / (k1 + k2)) ^ 2 := by
  have hsumC : (k1 : ℂ) + k2 ≠ 0 := by exact_mod_cast hsum
  have hB' : B * ((k1 : ℂ) + k2) = A * ((k1 : ℂ) - k2) := by
    linear_combination (k2 : ℂ) * hBC1 - hBC2
  have hB : B = A * (((k1 - k2) / (k1 + k2) : ℝ) : ℂ) := by
    rw [show (((k1 - k2) / (k1 + k2) : ℝ) : ℂ) = ((k1 : ℂ) - k2) / ((k1 : ℂ) + k2) by
      push_cast; ring]
    rw [mul_div_assoc', eq_div_iff hsumC]
    linear_combination hB'
  have hA2 : Complex.normSq A ≠ 0 := (Complex.normSq_pos.mpr hA).ne'
  rw [hB, Complex.normSq_mul, Complex.normSq_ofReal, mul_div_cancel_left₀ _ hA2]
  ring

/-- Griffiths Problem 2.35(a),(c): a particle of energy `E = V₀/3` approaching the drop
`V = −V₀` (region `x > 0`) has reflection probability `R = 1/9`. Here `k₁ = √(2mE)/ħ`
and `k₂ = √(2m(E+V₀))/ħ = 2k₁` (Eqs. 2.162, 2.164 style); the matching conditions at `x = 0`
are `A + B = F` and `ik₁(A − B) = ik₂F`. Problem 2.35(c) (neutron, `E = 4 MeV`, `V₀ = 12 MeV`)
is the same case, so its transmission probability is `1 − R = 8/9`. -/
theorem cliff_reflection_eq_one_ninth (ħ m V0 E : ℝ) (hħ : 0 < ħ) (hm : 0 < m)
    (hE : 0 < E) (hV : E = V0 / 3) (A B F : ℂ) (hA : A ≠ 0) (hBC1 : A + B = F)
    (hBC2 : I * (wavek ħ m E : ℂ) * (A - B) = I * (ell ħ m V0 E : ℂ) * F) :
    Complex.normSq B / Complex.normSq A = 1 / 9 := by
  have hV' : V0 = 3 * E := by linarith
  have hell : ell ħ m V0 E = 2 * wavek ħ m E := by
    unfold ell wavek
    rw [hV', show 2 * m * (E + 3 * E) = 2 ^ 2 * (2 * m * E) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hkpos : 0 < wavek ħ m E := by
    unfold wavek
    exact div_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hm) hE)) hħ
  have hBC2' : (wavek ħ m E : ℂ) * (A - B) = ((2 * wavek ħ m E : ℝ) : ℂ) * F := by
    have h : I * ((wavek ħ m E : ℂ) * (A - B)) = I * ((ell ħ m V0 E : ℂ) * F) := by
      linear_combination hBC2
    have h' := mul_left_cancel₀ I_ne_zero h
    rw [hell] at h'
    exact h'
  have hr := step_ratio_sq (wavek ħ m E) (2 * wavek ħ m E) A B F hA
    (by linarith) hBC1 hBC2'
  rw [hr]
  have hne : wavek ħ m E + 2 * wavek ħ m E ≠ 0 := by linarith
  have hq : (wavek ħ m E - 2 * wavek ħ m E) / (wavek ħ m E + 2 * wavek ħ m E) = -1 / 3 := by
    rw [div_eq_iff hne]
    ring
  rw [hq]
  norm_num

/-- Griffiths Problem 2.34(a): for the step `V = 0` (`x ≤ 0`), `V = V₀` (`x > 0`) with
`E < V₀`, the transmitted wave is `F e^{−κ₂x}` with `κ₂ = √(2m(V₀−E))/ħ` (`x > 0`).
Continuity of `ψ` and `dψ/dx` at `0` gives `A + B = F` and `ik₁(A − B) = −κ₂F`, and then
`|B|² = |A|²`: the reflection probability is `R = 1` (total reflection). -/
theorem step_below_total_reflection (k1 κ2 : ℝ) (A B F : ℂ) (hk1 : 0 < k1) (hA : A ≠ 0)
    (hBC1 : A + B = F) (hBC2 : I * (k1 : ℂ) * (A - B) = -(κ2 : ℂ) * F) :
    Complex.normSq B = Complex.normSq A := by
  have hB' : B * (I * (k1 : ℂ) - κ2) = A * (I * (k1 : ℂ) + κ2) := by
    linear_combination (-1 : ℂ) * hBC2 - (κ2 : ℂ) * hBC1
  have e1 : I * (k1 : ℂ) - κ2 = ((-κ2 : ℝ) : ℂ) + ((k1 : ℝ) : ℂ) * I := by
    push_cast
    ring
  have e2 : I * (k1 : ℂ) + κ2 = ((κ2 : ℝ) : ℂ) + ((k1 : ℝ) : ℂ) * I := by
    push_cast
    ring
  have h := congrArg Complex.normSq hB'
  rw [Complex.normSq_mul, Complex.normSq_mul, e1, e2, Complex.normSq_add_mul_I,
    Complex.normSq_add_mul_I] at h
  have hpos : (-κ2) ^ 2 + k1 ^ 2 ≠ 0 := by
    have : 0 < (-κ2) ^ 2 + k1 ^ 2 := by nlinarith [sq_nonneg κ2]
    exact this.ne'
  have h2 : Complex.normSq B * ((-κ2) ^ 2 + k1 ^ 2) = Complex.normSq A * ((-κ2) ^ 2 + k1 ^ 2) := by
    have e3 : κ2 ^ 2 + k1 ^ 2 = (-κ2) ^ 2 + k1 ^ 2 := by ring
    rw [e3] at h
    linear_combination h
  exact mul_right_cancel₀ hpos h2

/-- Griffiths Problem 2.34(c),(d): for `E > V₀` the step gives the transmission (Eq. 2.175)
`T = √((E−V₀)/E)·|F|²/|A|² = 4k₁k₂/(k₁+k₂)²`, and `T + R = 1` with `R = ((k₁−k₂)/(k₁+k₂))²`.
Here `k₂ = √(2m(E−V₀))/ħ` is the wave number to the right of the step. -/
theorem step_transmission_and_sum (k1 k2 : ℝ) (A B F : ℂ) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (hA : A ≠ 0) (hBC1 : A + B = F) (hBC2 : (k1 : ℂ) * (A - B) = (k2 : ℂ) * F) :
    (k2 / k1) * (Complex.normSq F / Complex.normSq A) = 4 * k1 * k2 / (k1 + k2) ^ 2 ∧
      ((k1 - k2) / (k1 + k2)) ^ 2 + 4 * k1 * k2 / (k1 + k2) ^ 2 = 1 := by
  have hsum : k1 + k2 ≠ 0 := (by linarith : (0 : ℝ) < k1 + k2).ne'
  have hsumC : (k1 : ℂ) + k2 ≠ 0 := by exact_mod_cast hsum
  have hB' : B * ((k1 : ℂ) + k2) = A * ((k1 : ℂ) - k2) := by
    linear_combination (k2 : ℂ) * hBC1 - hBC2
  have hF' : F * (((k1 + k2 : ℝ)) : ℂ) = ((2 * k1 : ℝ) : ℂ) * A := by
    push_cast
    linear_combination (-((k1 : ℂ) + k2)) * hBC1 + hB'
  have h := congrArg Complex.normSq hF'
  simp only [Complex.normSq_mul, Complex.normSq_ofReal] at h
  have hA2 : Complex.normSq A ≠ 0 := (Complex.normSq_pos.mpr hA).ne'
  have hratio : Complex.normSq F / Complex.normSq A = 4 * k1 ^ 2 / (k1 + k2) ^ 2 := by
    rw [div_eq_div_iff hA2 (pow_ne_zero 2 hsum)]
    linear_combination h
  constructor
  · rw [hratio]
    field_simp
  · field_simp
    ring

/-- Griffiths Eq. (2.175): `√((E−V₀)/E) = k₂/k₁` for `E > V₀`, with `k = √(2mE)/ħ`
(Eq. 2.162) and `k₂ = √(2m(E−V₀))/ħ`. This identifies the factor in Eq. (2.175) with the
ratio of wave numbers used in Problem 2.34(c). -/
theorem sqrt_ratio_eq_wavek_ratio (ħ m E V0 : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hE : 0 < E)
    (hEV : 0 < E - V0) :
    Real.sqrt ((E - V0) / E) = wavek ħ m (E - V0) / wavek ħ m E := by
  unfold wavek
  rw [div_div_div_cancel_right₀ hħ.ne', ← Real.sqrt_div' _ (mul_pos (mul_pos two_pos hm) hE).le]
  congr 1
  field_simp

/-! ## Problem 2.31: the delta-function limit -/

/-- Griffiths Problem 2.31: with `aV₀ = α/2` held fixed as `a → 0` (the delta-well limit of
the finite well), `z₀² = m a α/ħ²`, so `z₀ → 0` (the well becomes weak). -/
theorem z0_sq_delta_limit (ħ m a α : ℝ) (hħ : 0 < ħ) (hm : 0 ≤ m) (ha : 0 < a) (hα : 0 ≤ α) :
    z0 ħ m (α / (2 * a)) a ^ 2 = m * a * α / ħ ^ 2 := by
  have h2 : 0 ≤ 2 * m * (α / (2 * a)) :=
    mul_nonneg (by linarith) (div_nonneg hα (by linarith))
  unfold z0
  rw [mul_pow, div_pow, Real.sq_sqrt h2]
  field_simp

/-! ## Solutions in the outer regions: Eqs. (2.150), (2.153) -/

/-- Griffiths Eqs. (2.149)–(2.150), (2.153): the exponential solutions `ψ = Be^{±κx}`
satisfy `d²ψ/dx² = κ²ψ` (the outer-region equation, `−(ħ²/2m)ψ'' = Eψ` with
`κ² = −2mE/ħ²`). Here `ψ(x) = B exp(κx)` with real `κ`. -/
lemma exp_solves_outer_ode (κ : ℝ) (B : ℂ) (x : ℝ) :
    deriv (deriv (fun y : ℝ => B * Complex.exp (((κ * y : ℝ)) : ℂ))) x
      = (κ : ℂ) ^ 2 * (B * Complex.exp (((κ * x : ℝ)) : ℂ)) := by
  have hl : ∀ y : ℝ, HasDerivAt (fun y : ℝ => κ * y) κ y := fun y => by
    simpa using (hasDerivAt_id y).const_mul κ
  have hf : ∀ y : ℝ, HasDerivAt (fun y : ℝ => B * Complex.exp (((κ * y : ℝ)) : ℂ))
      (B * (Complex.exp (((κ * y : ℝ)) : ℂ) * (κ : ℂ))) y := fun y => by
    have hc := ((hl y).ofReal_comp).cexp
    exact hc.const_mul B
  have hd : deriv (fun y : ℝ => B * Complex.exp (((κ * y : ℝ)) : ℂ))
      = fun y : ℝ => B * (Complex.exp (((κ * y : ℝ)) : ℂ) * (κ : ℂ)) := by
    funext y
    exact (hf y).deriv
  have hg : ∀ y : ℝ, HasDerivAt (fun y : ℝ => B * (Complex.exp (((κ * y : ℝ)) : ℂ) * (κ : ℂ)))
      (B * (Complex.exp (((κ * y : ℝ)) : ℂ) * (κ : ℂ) * (κ : ℂ))) y := fun y => by
    have hc := ((hl y).ofReal_comp).cexp
    exact (hc.mul_const (κ : ℂ)).const_mul B
  rw [hd, (hg x).deriv]
  ring

/-- Griffiths Eqs. (2.152), (2.163): `ψ = C sin(lx) + D cos(lx)` satisfies
`d²ψ/dx² = −l²ψ`, the inner-region equation `−(ħ²/2m)ψ'' − V₀ψ = Eψ` with `l² = 2m(E+V₀)/ħ²`. -/
lemma trig_solves_inner_ode (l : ℝ) (C D : ℂ) (x : ℝ) :
    deriv (deriv (fun y : ℝ => C * ((Real.sin (l * y) : ℝ) : ℂ)
        + D * ((Real.cos (l * y) : ℝ) : ℂ))) x
      = -((l : ℂ) ^ 2) * (C * ((Real.sin (l * x) : ℝ) : ℂ) + D * ((Real.cos (l * x) : ℝ) : ℂ)) := by
  have hs : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Real.sin (l * y)) (Real.cos (l * y) * l) y :=
    fun y => by simpa using ((hasDerivAt_id y).const_mul l).sin
  have hc : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Real.cos (l * y)) (-Real.sin (l * y) * l) y :=
    fun y => by simpa using ((hasDerivAt_id y).const_mul l).cos
  have hf : ∀ y : ℝ, HasDerivAt
      (fun y : ℝ => C * ((Real.sin (l * y) : ℝ) : ℂ) + D * ((Real.cos (l * y) : ℝ) : ℂ))
      (C * ((Real.cos (l * y) * l : ℝ) : ℂ) + D * ((-Real.sin (l * y) * l : ℝ) : ℂ)) y :=
    fun y => (((hs y).ofReal_comp).const_mul C).add (((hc y).ofReal_comp).const_mul D)
  have hd : deriv (fun y : ℝ => C * ((Real.sin (l * y) : ℝ) : ℂ)
        + D * ((Real.cos (l * y) : ℝ) : ℂ))
      = fun y : ℝ => C * ((Real.cos (l * y) * l : ℝ) : ℂ)
        + D * ((-Real.sin (l * y) * l : ℝ) : ℂ) := by
    funext y
    exact (hf y).deriv
  have hg : ∀ y : ℝ, HasDerivAt
      (fun y : ℝ => C * ((Real.cos (l * y) * l : ℝ) : ℂ) + D * ((-Real.sin (l * y) * l : ℝ) : ℂ))
      (C * ((-Real.sin (l * y) * l * l : ℝ) : ℂ) + D * ((-(Real.cos (l * y) * l) * l : ℝ) : ℂ)) y :=
    fun y => (((((hc y).mul_const l).ofReal_comp).const_mul C)).add
      (((((hs y).neg).mul_const l).ofReal_comp).const_mul D)
  rw [hd, (hg x).deriv]
  push_cast
  ring

/-- Griffiths Problem 2.35(c): with `E = 4 MeV`, `V₀ = 12 MeV` (so `E = V₀/3`), the
reflection probability is `R = 1/9` (by Problem 2.35(a)), and the probability of
transmission (absorption) is `T = 1 − R = 8/9`. -/
theorem problem_2_35c_transmission : (1 : ℝ) - 1 / 9 = 8 / 9 := by
  norm_num

/-! ## Statement-only items

The following are claims whose proofs need asymptotic or graphical analysis, or
integrals not yet available in the library in convenient form. They are recorded as
`Prop`s so that the claims are type-checked; they are not proved. -/

/-- The even wave function of Eq. (2.154), `ψ(x) = Fe^{−κ|x|}` for `|x| > a` and
`ψ(x) = D cos(lx)` for `|x| ≤ a`. -/
def evenWF (κ l a : ℝ) (D F : ℂ) (x : ℝ) : ℂ :=
  if a < |x| then F * Complex.exp (-(κ : ℂ) * ((|x| : ℝ) : ℂ)) else D * (Real.cos (l * x) : ℂ)

/-- Griffiths Problem 2.30 (statement only; the integral evaluation is not formalised
here). For the even bound state with `Fe^{−κa} = D cos(la)`, normalisation
`∫|ψ|² dx = 1` is equivalent to `|D|²(a + sin(2la)/(2l) + cos²(la)/κ) = 1`. -/
def eq_problem_2_30_statement : Prop :=
  ∀ (κ l a : ℝ) (D F : ℂ), 0 < κ → 0 < l → 0 < a →
    F * Complex.exp (-(κ : ℂ) * (a : ℂ)) = D * (Real.cos (l * a) : ℂ) →
      ((∫ x, Complex.normSq (evenWF κ l a D F x)) = 1
        ↔ Complex.normSq D * (a + Real.sin (2 * l * a) / (2 * l)
            + Real.cos (l * a) ^ 2 / κ) = 1)

/-- Griffiths Eq. (2.160) (statement only; the proof is an asymptotic analysis of
`tan z = √((z₀/z)² − 1)` as `z₀ → ∞`). For odd `n`, the even-state root lies just below
`nπ/2` and `E_n + V₀ → n²π²ħ²/(2m(2a)²)` in the limit of a deep, wide well. -/
def eq_2_160_statement : Prop :=
  ∀ n : ℕ, Odd n → ∀ ε > 0, ∃ Z : ℝ, ∀ z0 : ℝ, Z ≤ z0 →
    ∃ z : ℝ, (n * Real.pi / 2 - ε < z ∧ z < n * Real.pi / 2) ∧ 0 < z ∧ z < z0 ∧
      Real.tan z = Real.sqrt ((z0 / z) ^ 2 - 1)

/-- Griffiths Problem 2.29 (question part, statement only): an odd root of
`−z cot z = √(z₀² − z²)` with `0 < z < z₀` exists exactly when `z₀ > π/2`; so there is not
always an odd bound state (for `z₀ ≤ π/2` there is none). -/
def problem_2_29_odd_existence_statement : Prop :=
  ∀ z0 : ℝ, 0 < z0 →
    ((∃ z : ℝ, 0 < z ∧ z < z0 ∧ Real.sin z ≠ 0 ∧
        -z * Real.cos z / Real.sin z = Real.sqrt (z0 ^ 2 - z ^ 2)) ↔ Real.pi / 2 < z0)

end Griffiths.Ch2

end
