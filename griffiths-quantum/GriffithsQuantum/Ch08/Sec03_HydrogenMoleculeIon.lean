import Mathlib

/-!
# The hydrogen molecule ion (Griffiths & Schroeter, §8.3)

Section 8.3 applies the variational principle to the hydrogen molecule ion `H₂⁺`:
one electron in the Coulomb field of two protons a distance `R` apart (Eq. 8.36).
The trial state is the LCAO combination `ψ = A[ψ₀(r) + ψ₀(r')]` (Eq. 8.38) built
from hydrogen ground states `ψ₀(r) = (πa³)^{-1/2} e^{-r/a}` (Eq. 8.37). The
calculation produces the overlap integral `I` (Eqs. 8.40–8.43), the normalization
`|A|² = 1/(2(1+I))` (Eq. 8.44), the expectation value `⟨H⟩` (Eqs. 8.45, 8.50), the
direct and exchange integrals `D`, `X` (Eqs. 8.46–8.49), the proton–proton
repulsion (Eq. 8.51), and the dimensionless total energy `F(x)`, `x = R/a` (Eq. 8.52).

This file formalises the algebra of the trial state for an arbitrary complex inner
product space `E` (e.g. `L²(ℝ³)`), in which `p = ψ₀(r)` and `q = ψ₀(r')` are
vectors, `H` is a linear operator obeying the eigen-relations of Eq. (8.45), and
the matrix elements `⟨p|u⟩`, `⟨p|v⟩` (with `u = (1/r')p`, `v = (1/r)q`) enter as
values. The reflection symmetry of the two protons gives `⟨q|v⟩ = ⟨p|u⟩` and
`⟨q|u⟩ = ⟨p|v⟩`, which are stated as hypotheses. The closed forms of `I`, `D`, `X`
(Eqs. 8.43, 8.48, 8.49) enter the energy formulas as the functions
`h2OverlapClosed`, `h2DirectClosed`, `h2ExchangeClosed`. The total-energy function
`F(x)` (Eq. 8.52), its Problem 8.10 analogue `F₋(x)`, and the bonding and
no-bonding statements are proved about explicit real functions.

Status of individual items is recorded in the docstrings and in the final report.
-/

noncomputable section

open Complex MeasureTheory Set Real Finset
open scoped InnerProductSpace ComplexConjugate

namespace Griffiths.Ch8

/-! ## Algebra of the trial state (Eqs. 8.38, 8.39, 8.44, 8.45, 8.50) -/

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Griffiths Eq. (8.39): the normalization integral of the trial state
`Ψ = A(p + q)` is `⟨Ψ|Ψ⟩ = |A|² (⟨p|p⟩ + ⟨q|q⟩ + 2⟨p|q⟩)`, here with `⟨p|p⟩ = ⟨q|q⟩ = 1`
(each `ψ₀` is normalized) and `⟨p|q⟩ = I` (Eq. 8.40, real). -/
theorem h2_normalization_8_39 (A : ℂ) (p q : E) (I : ℝ)
    (hpp : ⟪p, p⟫_ℂ = 1) (hqq : ⟪q, q⟫_ℂ = 1) (hpq : ⟪p, q⟫_ℂ = (I : ℂ)) :
    ⟪A • (p + q), A • (p + q)⟫_ℂ = ((Complex.normSq A * (2 + 2 * I) : ℝ) : ℂ) := by
  have hqp : ⟪q, p⟫_ℂ = (I : ℂ) := by
    rw [← inner_conj_symm, hpq, Complex.conj_ofReal]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hpp, hqq,
    hpq, hqp]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  ring

/-- Griffiths Eq. (8.44): `|A|² = 1/(2(1 + I))` once the trial state is normalized. -/
theorem h2_normalization_8_44 (A : ℂ) (p q : E) (I : ℝ)
    (hpp : ⟪p, p⟫_ℂ = 1) (hqq : ⟪q, q⟫_ℂ = 1) (hpq : ⟪p, q⟫_ℂ = (I : ℂ))
    (hI : 1 + I ≠ 0) (hnorm : ⟪A • (p + q), A • (p + q)⟫_ℂ = 1) :
    Complex.normSq A = 1 / (2 * (1 + I)) := by
  rw [h2_normalization_8_39 A p q I hpp hqq hpq] at hnorm
  have h : Complex.normSq A * (2 + 2 * I) = 1 := by exact_mod_cast hnorm
  field_simp
  linarith

/-- Griffiths Eq. (8.45): the expectation value of the Hamiltonian in the normalized
trial state `Ψ = A(p + q)` is `⟨H⟩ = E₁ − 2|A|² K (⟨p|u⟩ + ⟨p|v⟩)`, with
`K = e²/4πε₀`, `Hp = E₁p − Ku`, `Hq = E₁q − Kv` (the eigen-relations obtained from
`(−ħ²/2m)∇² − K/r` acting on `ψ₀`), and the reflection symmetry
`⟨q|v⟩ = ⟨p|u⟩`, `⟨q|u⟩ = ⟨p|v⟩`. -/
theorem h2_expectation_8_45 (Hop : E →ₗ[ℂ] E) (A : ℂ) (p q u v : E) (E1 K : ℝ)
    (hHp : Hop p = (E1 : ℂ) • p - (K : ℂ) • u)
    (hHq : Hop q = (E1 : ℂ) • q - (K : ℂ) • v)
    (hnorm : ⟪A • (p + q), A • (p + q)⟫_ℂ = 1)
    (hqv : ⟪q, v⟫_ℂ = ⟪p, u⟫_ℂ) (hqu : ⟪q, u⟫_ℂ = ⟪p, v⟫_ℂ) :
    ⟪A • (p + q), Hop (A • (p + q))⟫_ℂ
      = (E1 : ℂ) - 2 * (Complex.normSq A : ℂ) * (K : ℂ) * (⟪p, u⟫_ℂ + ⟪p, v⟫_ℂ) := by
  rw [map_smul, map_add, hHp, hHq, Complex.normSq_eq_conj_mul_self]
  have hn := hnorm
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right] at hn
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_sub_right, hqv, hqu]
  linear_combination (E1 : ℂ) * hn

/-- Griffiths Eqs. (8.45), (8.50): for the bonding state `ψ = A[ψ₀(r) + ψ₀(r')]`
(Eq. 8.38), with `I` the overlap (Eq. 8.40), `E₁ = −K/2a` (Eqs. 4.70, 4.72) and the
matrix elements `⟨p|u⟩ = D/a`, `⟨p|v⟩ = X/a` (Eqs. 8.46, 8.47),
`⟨H⟩ = E₁[1 + 2(D + X)/(1 + I)]`. -/
theorem h2_energy_8_50 (Hop : E →ₗ[ℂ] E) (A : ℂ) (p q u v : E) (I E1 K a Dv Xv : ℝ)
    (ha : a ≠ 0) (hI : 1 + I ≠ 0)
    (hpp : ⟪p, p⟫_ℂ = 1) (hqq : ⟪q, q⟫_ℂ = 1) (hpq : ⟪p, q⟫_ℂ = (I : ℂ))
    (hHp : Hop p = (E1 : ℂ) • p - (K : ℂ) • u)
    (hHq : Hop q = (E1 : ℂ) • q - (K : ℂ) • v)
    (hnorm : ⟪A • (p + q), A • (p + q)⟫_ℂ = 1)
    (hqv : ⟪q, v⟫_ℂ = ⟪p, u⟫_ℂ) (hqu : ⟪q, u⟫_ℂ = ⟪p, v⟫_ℂ)
    (hpu : ⟪p, u⟫_ℂ = ((Dv / a : ℝ) : ℂ)) (hpv : ⟪p, v⟫_ℂ = ((Xv / a : ℝ) : ℂ))
    (hE1 : E1 = -K / (2 * a)) :
    ⟪A • (p + q), Hop (A • (p + q))⟫_ℂ
      = ((E1 * (1 + 2 * (Dv + Xv) / (1 + I)) : ℝ) : ℂ) := by
  have hn := h2_normalization_8_44 A p q I hpp hqq hpq hI hnorm
  rw [h2_expectation_8_45 Hop A p q u v E1 K hHp hHq hnorm hqv hqu, hpu, hpv, hn]
  have hK : K = -2 * a * E1 := by
    rw [hE1]
    field_simp
  have key : E1 - 2 * (1 / (2 * (1 + I))) * K * (Dv / a + Xv / a)
      = E1 * (1 + 2 * (Dv + Xv) / (1 + I)) := by
    rw [hK]
    field_simp
    ring
  rw [← key]
  push_cast
  ring

/-- Problem 8.10 (energy): the anti-bonding state `ψ = A[ψ₀(r) − ψ₀(r')]` (Eq. 8.53)
gives `⟨H⟩₋ = E₁[1 + 2(D − X)/(1 − I)]`, with `|A|² = 1/(2(1 − I))`. This is the
bonding computation with `q` replaced by `−q` (so `v` by `−v`, and `I` by `−I`). -/
theorem h2_energy_8_50_minus (Hop : E →ₗ[ℂ] E) (A : ℂ) (p q u v : E) (I E1 K a Dv Xv : ℝ)
    (ha : a ≠ 0) (hI : 1 - I ≠ 0)
    (hpp : ⟪p, p⟫_ℂ = 1) (hqq : ⟪q, q⟫_ℂ = 1) (hpq : ⟪p, q⟫_ℂ = (I : ℂ))
    (hHp : Hop p = (E1 : ℂ) • p - (K : ℂ) • u)
    (hHq : Hop q = (E1 : ℂ) • q - (K : ℂ) • v)
    (hnorm : ⟪A • (p - q), A • (p - q)⟫_ℂ = 1)
    (hqv : ⟪q, v⟫_ℂ = ⟪p, u⟫_ℂ) (hqu : ⟪q, u⟫_ℂ = ⟪p, v⟫_ℂ)
    (hpu : ⟪p, u⟫_ℂ = ((Dv / a : ℝ) : ℂ)) (hpv : ⟪p, v⟫_ℂ = ((Xv / a : ℝ) : ℂ))
    (hE1 : E1 = -K / (2 * a)) :
    ⟪A • (p - q), Hop (A • (p - q))⟫_ℂ
      = ((E1 * (1 + 2 * (Dv - Xv) / (1 - I)) : ℝ) : ℂ) := by
  have hqq' : ⟪-q, -q⟫_ℂ = 1 := by
    rw [inner_neg_left, inner_neg_right, neg_neg, hqq]
  have hpq' : ⟪p, -q⟫_ℂ = ((-I : ℝ) : ℂ) := by
    rw [inner_neg_right, hpq]
    push_cast
    rfl
  have hHq' : Hop (-q) = (E1 : ℂ) • (-q) - (K : ℂ) • (-v) := by
    rw [map_neg, hHq]
    simp only [smul_neg]
    abel
  have hqv' : ⟪-q, -v⟫_ℂ = ⟪p, u⟫_ℂ := by
    rw [inner_neg_left, inner_neg_right, neg_neg, hqv]
  have hpv' : ⟪p, -v⟫_ℂ = -⟪p, v⟫_ℂ := by rw [inner_neg_right]
  have hqu' : ⟪-q, u⟫_ℂ = ⟪p, -v⟫_ℂ := by
    rw [hpv', inner_neg_left, hqu]
  have hI2 : 1 + -I ≠ 0 := by rw [← sub_eq_add_neg]; exact hI
  rw [sub_eq_add_neg p q] at hnorm ⊢
  have hn := h2_normalization_8_44 A p (-q) (-I) hpp hqq' hpq' hI2 hnorm
  rw [h2_expectation_8_45 Hop A p (-q) u (-v) E1 K hHp hHq' hnorm hqv' hqu', hpu, hpv', hpv, hn]
  have hK : K = -2 * a * E1 := by
    rw [hE1]
    field_simp
  have key : E1 - 2 * (1 / (2 * (1 + -I))) * K * (Dv / a + -(Xv / a))
      = E1 * (1 + 2 * (Dv - Xv) / (1 - I)) := by
    rw [hK, sub_eq_add_neg 1 I]
    field_simp
    ring
  rw [← key]
  push_cast
  ring

end Algebra

/-! ## Closed forms of the overlap, direct and exchange integrals, and `F(x)` -/

/-- The overlap integral in closed form, Griffiths Eq. (8.43), with `x = R/a`:
`I = e^{−x} (1 + x + x²/3)`. -/
def h2OverlapClosed (x : ℝ) : ℝ := Real.exp (-x) * (1 + x + x ^ 2 / 3)

/-- The direct integral in closed form, Griffiths Eq. (8.48), with `x = R/a`:
`D = a/R − (1 + a/R) e^{−2R/a}`, written as `D = 1/x − (1 + 1/x) e^{−2x}`. -/
def h2DirectClosed (x : ℝ) : ℝ := 1 / x - (1 + 1 / x) * Real.exp (-2 * x)

/-- The exchange integral in closed form, Griffiths Eq. (8.49), with `x = R/a`:
`X = (1 + R/a) e^{−R/a} = (1 + x) e^{−x}`. -/
def h2ExchangeClosed (x : ℝ) : ℝ := (1 + x) * Real.exp (-x)

/-- Griffiths Eq. (8.52): the total energy of the bonding trial state, in units of
`−E₁`, as a function of `x = R/a`:
`F(x) = −1 + (2/x) [ (1 − (2/3)x²) e^{−x} + (1 + x) e^{−2x} ] / [ 1 + (1 + x + x²/3) e^{−x} ]`. -/
def h2F (x : ℝ) : ℝ :=
  -1 + (2 / x) * ((1 - (2 / 3) * x ^ 2) * Real.exp (-x) + (1 + x) * Real.exp (-2 * x))
    / (1 + (1 + x + x ^ 2 / 3) * Real.exp (-x))

/-- Problem 8.10: the analogue `F₋(x)` of Eq. (8.52) for the anti-bonding trial state
`ψ = A[ψ₀(r) − ψ₀(r')]` (Eq. 8.53), in units of `−E₁`, as a function of `x = R/a`. -/
def h2Fminus (x : ℝ) : ℝ :=
  -1 + (2 / x) * (((2 / 3) * x ^ 2 - 1) * Real.exp (-x) + (1 + x) * Real.exp (-2 * x))
    / (1 - (1 + x + x ^ 2 / 3) * Real.exp (-x))

/-- For `x > 0` the overlap is below one: `I(x) = e^{−x}(1 + x + x²/3) < 1`. -/
theorem h2OverlapClosed_lt_one {x : ℝ} (hx : 0 < x) : h2OverlapClosed x < 1 := by
  have hq := Real.quadratic_le_exp_of_nonneg hx.le
  have hpos : 0 < Real.exp (-x) := Real.exp_pos _
  have h1 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hP : 1 + x + x ^ 2 / 3 < Real.exp x := by nlinarith [sq_pos_of_pos hx]
  have := mul_lt_mul_of_pos_left hP hpos
  unfold h2OverlapClosed
  linarith

/-- Auxiliary inequality `(1 + x) e^{−x} ≥ 1 − x²/2` for `x ≥ 0`. -/
theorem h2_aux_exp_ineq {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ (1 + x) * Real.exp (-x) := by
  set g : ℝ → ℝ := fun t => (1 + t) * Real.exp (-t) - 1 + t ^ 2 / 2 with hg
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * (1 - Real.exp (-t))) t := by
    intro t
    have hA : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have hB : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hC := ((hA.mul hB).sub_const 1).add ((hasDerivAt_pow 2 t).div_const 2)
    exact hC.congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      have ht0 : 0 < t := ht
      have : Real.exp (-t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith
      exact mul_nonneg ht0.le (by linarith)
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [hg] at this
  norm_num at this
  linarith

/-- Griffiths Eq. (8.52) (bonding), derived from Eqs. (8.50), (8.51) in units of `−E₁`:
for `a, R, K > 0`, `E₁ = −K/(2a)` and `x = R/a`, the total energy
`E₁(1 + 2(D+X)/(1+I)) + K/R` divided by `−E₁` equals `F(x)`, with the closed forms of
Eqs. (8.43), (8.48), (8.49). -/
theorem h2F_eq_energy (a R K E1 : ℝ) (ha : 0 < a) (hR : 0 < R) (hK : 0 < K) (x : ℝ)
    (hx : 0 < x) (hxR : x = R / a) (hE1 : E1 = -K / (2 * a)) :
    (E1 * (1 + 2 * (h2DirectClosed x + h2ExchangeClosed x) / (1 + h2OverlapClosed x))
        + K / R) / (-E1) = h2F x := by
  have hane : a ≠ 0 := ha.ne'
  have hR' : R = x * a := by
    rw [hxR]
    field_simp
  have hK' : K = -2 * a * E1 := by
    rw [hE1]
    field_simp
  have hE1neg : E1 < 0 := by
    rw [hE1]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hE1ne : E1 ≠ 0 := hE1neg.ne
  have hP : 0 < 1 + x + x ^ 2 / 3 := by nlinarith [sq_nonneg x]
  have hIc : 1 + (1 + x + x ^ 2 / 3) * Real.exp (-x) ≠ 0 := by
    have : 0 < (1 + x + x ^ 2 / 3) * Real.exp (-x) := mul_pos hP (Real.exp_pos _)
    linarith
  have hxne : x ≠ 0 := hx.ne'
  subst hR'
  unfold h2F h2DirectClosed h2ExchangeClosed h2OverlapClosed
  rw [mul_comm (Real.exp (-x)) (1 + x + x ^ 2 / 3), hK']
  set Ic := (1 + x + x ^ 2 / 3) * Real.exp (-x) with hIcdef
  field_simp
  rw [hIcdef]
  ring

/-- Problem 8.10 (energy): for the anti-bonding state, `(E₁[1 + 2(D−X)/(1−I)] + K/R)/(−E₁)`
equals `F₋(x)`, with the closed forms of Eqs. (8.43), (8.48), (8.49). -/
theorem h2Fminus_eq_energy (a R K E1 : ℝ) (ha : 0 < a) (hR : 0 < R) (hK : 0 < K) (x : ℝ)
    (hx : 0 < x) (hxR : x = R / a) (hE1 : E1 = -K / (2 * a)) :
    (E1 * (1 + 2 * (h2DirectClosed x - h2ExchangeClosed x) / (1 - h2OverlapClosed x))
        + K / R) / (-E1) = h2Fminus x := by
  have hane : a ≠ 0 := ha.ne'
  have hR' : R = x * a := by
    rw [hxR]
    field_simp
  have hK' : K = -2 * a * E1 := by
    rw [hE1]
    field_simp
  have hE1neg : E1 < 0 := by
    rw [hE1]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hE1ne : E1 ≠ 0 := hE1neg.ne
  have hIc : 1 - (1 + x + x ^ 2 / 3) * Real.exp (-x) ≠ 0 := by
    have := h2OverlapClosed_lt_one hx
    unfold h2OverlapClosed at this
    intro h
    have h' : (1 + x + x ^ 2 / 3) * Real.exp (-x) = 1 := by linarith
    linarith [mul_comm (Real.exp (-x)) (1 + x + x ^ 2 / 3)]
  have hxne : x ≠ 0 := hx.ne'
  subst hR'
  unfold h2Fminus h2DirectClosed h2ExchangeClosed h2OverlapClosed
  rw [mul_comm (Real.exp (-x)) (1 + x + x ^ 2 / 3), hK']
  set Ic := (1 + x + x ^ 2 / 3) * Real.exp (-x) with hIcdef
  field_simp
  rw [hIcdef]
  ring

/-- Griffiths Eq. (8.52) bonding statement: the energy dips below `−1` (the energy of a
neutral hydrogen atom plus a free proton, in units of `−E₁`) at `x = 2`, so there is a
bound state: `F(2) < −1`. -/
theorem h2F_two_lt_neg_one : h2F 2 < -1 := by
  have hexp2 : (5 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
    linarith
  have hmul : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]; norm_num
  have htpos : 0 < Real.exp (-2) := Real.exp_pos _
  have ht5 : Real.exp (-2) ≤ 1 / 5 := by nlinarith
  have h4 : Real.exp (-2 * 2) = Real.exp (-2) * Real.exp (-2) := by
    rw [← Real.exp_add]; norm_num
  unfold h2F
  rw [h4]
  set t := Real.exp (-2) with ht
  have hnum : (1 - 2 / 3 * (2 : ℝ) ^ 2) * t + (1 + 2) * (t * t) < 0 := by nlinarith
  have hden : 0 < 1 + (1 + 2 + (2 : ℝ) ^ 2 / 3) * t := by nlinarith
  have hfrac : (2 / (2 : ℝ)) * ((1 - 2 / 3 * (2 : ℝ) ^ 2) * t + (1 + 2) * (t * t))
      / (1 + (1 + 2 + (2 : ℝ) ^ 2 / 3) * t) < 0 := by
    apply div_neg_of_neg_of_pos _ hden
    norm_num
    linarith
  linarith

/-- Problem 8.10: for the anti-bonding state, `F₋(x) ≥ −1` for every `x > 0`, i.e. there
is no evidence of bonding (the energy never drops below that of a neutral atom plus a
free proton). The proof: `F₋(x) + 1 = (2/x) N(x)/(1 − I)` with
`N(x) = e^{−x}[(2/3)x² − 1 + (1 + x)e^{−x}] ≥ e^{−x} x²/6 ≥ 0`. -/
theorem h2Fminus_ge_neg_one {x : ℝ} (hx : 0 < x) : -1 ≤ h2Fminus x := by
  have hN : 0 ≤ ((2 / 3) * x ^ 2 - 1) * Real.exp (-x) + (1 + x) * Real.exp (-2 * x) := by
    have h2 : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]; ring_nf
    have hg := h2_aux_exp_ineq hx.le
    have hpos := Real.exp_pos (-x)
    rw [h2]
    have hfac : ((2 / 3) * x ^ 2 - 1) * Real.exp (-x) + (1 + x) * (Real.exp (-x) * Real.exp (-x))
        = Real.exp (-x) * (((2 / 3) * x ^ 2 - 1) + (1 + x) * Real.exp (-x)) := by ring
    rw [hfac]
    apply mul_nonneg hpos.le
    nlinarith [sq_nonneg x]
  have hden : 0 < 1 - (1 + x + x ^ 2 / 3) * Real.exp (-x) := by
    have := h2OverlapClosed_lt_one hx
    unfold h2OverlapClosed at this
    linarith [mul_comm (Real.exp (-x)) (1 + x + x ^ 2 / 3)]
  unfold h2Fminus
  have hnonneg : 0 ≤ (2 / x) * (((2 / 3) * x ^ 2 - 1) * Real.exp (-x)
      + (1 + x) * Real.exp (-2 * x)) / (1 - (1 + x + x ^ 2 / 3) * Real.exp (-x)) :=
    div_nonneg (mul_nonneg (div_pos two_pos hx).le hN) hden.le
  linarith

end Griffiths.Ch8
