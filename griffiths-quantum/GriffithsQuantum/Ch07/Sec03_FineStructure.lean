import Mathlib
import GriffithsQuantum.Core.Basic
import GriffithsQuantum.Core.Hilbert
import GriffithsQuantum.Core.Constants

/-!
# Section 7.3: The fine structure of hydrogen (Griffiths & Schroeter, 3rd ed.)

Formalisation of the text of Section 7.3 (book pp. 295–304; Eqs. (7.43)–(7.69),
Table 7.1) and of Problems 7.14–7.22 that appear in it.

Contents, in order:
* Eqs. (7.43)–(7.44) and Table 7.1: the Bohr Hamiltonian, the fine structure
  constant, the hierarchy of corrections.
* §7.3.1 (relativistic correction): Eqs. (7.45)–(7.58), Problems 7.14(a), 7.15–7.17.
* §7.3.2 (spin–orbit coupling): Eqs. (7.59)–(7.69), Problems 7.18–7.20.
* Problems 7.21 and 7.22.

Conventions. Energies and masses are real; `ħ, m, c, e, ε₀` are real parameters
with positivity hypotheses where needed. Operators on a complex inner product
space `H` are `H →ₗ[ℂ] H` (as in `Quantum.Hilbert`). For hydrogen states
`ψ_{nℓm}(r,θ,φ) = R(r) Y(θ,φ)` with `∫|Y|² dΩ = 1`, the expectation value of a
function `g(r)` is the radial integral `⟨g⟩ = ∫₀^∞ R(r)² g(r) r² dr`
(`radExp`).
-/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace Griffiths.Ch7

/-! ## Definitions (Eqs. 7.43, 7.44, 4.70, 4.72) -/

/-- Griffiths Eq. (7.44): the fine structure constant `α = e²/(4π ε₀ ħ c)`. -/
def fineStructureConst (e ε₀ ħ c : ℝ) : ℝ := e ^ 2 / (4 * Real.pi * ε₀ * ħ * c)

/-- The Coulomb combination `k = e²/(4π ε₀)`, so that the hydrogen potential is
`V(r) = −k/r` (Griffiths Eq. (7.43)). -/
def coulombK (e ε₀ : ℝ) : ℝ := e ^ 2 / (4 * Real.pi * ε₀)

/-- Griffiths Eq. (4.72): the Bohr radius `a = 4π ε₀ ħ²/(m e²)`. -/
def bohrRadius (e ε₀ ħ m : ℝ) : ℝ := 4 * Real.pi * ε₀ * ħ ^ 2 / (m * e ^ 2)

/-- Griffiths Eq. (4.70): the Bohr energies `E_n = −(m e⁴)/(2 (4πε₀)² ħ² n²)`. -/
def bohrEnergy (e ε₀ ħ m : ℝ) (n : ℕ) : ℝ :=
  -(m * e ^ 4) / (2 * (4 * Real.pi * ε₀) ^ 2 * ħ ^ 2 * (n : ℝ) ^ 2)

/-- Radial part of the Laplacian, `∇²f = (1/r²) d/dr (r² df/dr)`, for a function of
`r` alone (Griffiths Eq. (4.13) for radial functions). -/
def radLap (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (fun s : ℝ => (s : ℂ) ^ 2 * deriv f s) r / (r : ℂ) ^ 2

/-- Griffiths Eq. (7.43) acting on radial functions:
`H_Bohr f = −(ħ²/2m) ∇²f − (k/r) f` with `k = e²/(4πε₀)`. -/
def bohrHam (ħ m k : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  -((ħ : ℂ) ^ 2 / (2 * m)) * radLap f r - ((k / r : ℝ) : ℂ) * f r

/-- Griffiths Table 7.1: the scale of the Bohr energies, `α² mc²`. -/
def orderBohr (α mc2 : ℝ) : ℝ := α ^ 2 * mc2

/-- Griffiths Table 7.1: the scale of the fine structure, `α⁴ mc²`. -/
def orderFine (α mc2 : ℝ) : ℝ := α ^ 4 * mc2

/-- Griffiths Table 7.1: the scale of the Lamb shift, `α⁵ mc²`. -/
def orderLamb (α mc2 : ℝ) : ℝ := α ^ 5 * mc2

/-- Griffiths Table 7.1: the scale of the hyperfine splitting, `(m/m_p) α⁴ mc²`. -/
def orderHyperfine (α mc2 m mp : ℝ) : ℝ := (m / mp) * α ^ 4 * mc2

/-- Griffiths Table 7.1 (hierarchy of corrections): the fine structure is smaller than
the Bohr energies by `α²`, the Lamb shift is smaller than the fine structure by `α`,
and the hyperfine splitting is smaller than the fine structure by `m/m_p`. -/
theorem table71_hierarchy (α mc2 m mp : ℝ) :
    orderFine α mc2 = α ^ 2 * orderBohr α mc2 ∧
    orderLamb α mc2 = α * orderFine α mc2 ∧
    orderHyperfine α mc2 m mp = (m / mp) * orderFine α mc2 := by
  unfold orderFine orderBohr orderLamb orderHyperfine
  exact ⟨by ring, by ring, by ring⟩

/-! ## Eq. (7.44) numerical value -/

/-- Griffiths Eq. (7.44): `α ≈ 1/137.036`. Evaluating the definition with the
4-significant-figure constants of `Quantum.Constants` gives a value in `(7.29, 7.30) × 10⁻³`
(the approximation `≈ 1/137.036` is a numerical statement, so only this bracket is
formalised). -/
theorem fineStructureConst_numeric :
    7.29e-3 < fineStructureConst Quantum.Constants.elementaryCharge
        Quantum.Constants.epsilon0 Quantum.Constants.hbar Quantum.Constants.c ∧
    fineStructureConst Quantum.Constants.elementaryCharge
        Quantum.Constants.epsilon0 Quantum.Constants.hbar Quantum.Constants.c < 7.30e-3 := by
  unfold fineStructureConst Quantum.Constants.elementaryCharge Quantum.Constants.epsilon0
    Quantum.Constants.hbar Quantum.Constants.c
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    norm_num
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    norm_num
    nlinarith

/-! ## §7.3.1 The relativistic correction -/

/-- Griffiths Eq. (7.47): the relativistic kinetic energy
`T = mc²/√(1 − (v/c)²) − mc²`. -/
def relKinetic (m c v : ℝ) : ℝ := m * c ^ 2 / Real.sqrt (1 - (v / c) ^ 2) - m * c ^ 2

/-- Griffiths Eq. (7.48): the relativistic momentum `p = mv/√(1 − (v/c)²)`. -/
def relMomentum (m c v : ℝ) : ℝ := m * v / Real.sqrt (1 - (v / c) ^ 2)

/-- Griffiths Eq. (7.45): the classical kinetic energy `T = ½ m v² = p²/2m`
(with `p = mv`). -/
theorem classical_kinetic_eq (m v : ℝ) (hm : m ≠ 0) :
    (1 / 2) * m * v ^ 2 = (m * v) ^ 2 / (2 * m) := by
  field_simp

/-- The momentum operator (one-dimensional, Griffiths Eq. 1.38) applied twice gives
`p̂² ψ = −ħ² ψ''`. This is the content of the canonical substitution `p → −iħ∇`
used in Eq. (7.46). -/
theorem pOp_pOp (ħ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    Quantum.pOp ħ (Quantum.pOp ħ ψ) x = -((ħ : ℂ) ^ 2) * deriv (deriv ψ) x := by
  unfold Quantum.pOp
  have h : deriv (fun y => (-Complex.I * (ħ : ℂ)) * deriv ψ y) x
      = (-Complex.I * (ħ : ℂ)) * deriv (deriv ψ) x := by
    rw [deriv_const_mul_field']
  rw [h]
  linear_combination ((ħ : ℂ) ^ 2 * deriv (deriv ψ) x) * Complex.I_sq

/-- Griffiths Eq. (7.46): the kinetic energy operator `T = −(ħ²/2m) ∇²` (one-dimensional
form), written as `T ψ = (1/2m) p̂² ψ` with `p̂ = −iħ d/dx`. -/
theorem kinetic_eq_pOp (ħ m : ℝ) (hm : m ≠ 0) (ψ : ℝ → ℂ) (x : ℝ) :
    -((ħ : ℂ) ^ 2 / (2 * m)) * deriv (deriv ψ) x
      = (2 * (m : ℂ))⁻¹ * Quantum.pOp ħ (Quantum.pOp ħ ψ) x := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [pOp_pOp]
  field_simp

/-- Griffiths Eq. (7.49): `T = √(p²c² + m²c⁴) − mc²`, derived from Eqs. (7.47)–(7.48)
for `|v| < c` and `m ≥ 0`. -/
theorem relKinetic_eq_sqrt {m c v : ℝ} (hm : 0 ≤ m) (hc : 0 < c) (hv : |v| < c) :
    relKinetic m c v = Real.sqrt ((relMomentum m c v) ^ 2 * c ^ 2 + m ^ 2 * c ^ 4) - m * c ^ 2 := by
  have h1 : v ^ 2 < c ^ 2 := by
    have := sq_abs v
    nlinarith [abs_nonneg v]
  have hs : 0 < 1 - (v / c) ^ 2 := by
    rw [div_pow, sub_pos, div_lt_one (by positivity)]
    exact h1
  have hs0 : 0 < Real.sqrt (1 - (v / c) ^ 2) := Real.sqrt_pos.2 hs
  have hs2 : Real.sqrt (1 - (v / c) ^ 2) ^ 2 = 1 - (v / c) ^ 2 := Real.sq_sqrt hs.le
  set s := Real.sqrt (1 - (v / c) ^ 2) with hs_def
  have hs2' : s ^ 2 * c ^ 2 = c ^ 2 - v ^ 2 := by
    rw [hs2]
    field_simp
  have key' : (m * v) ^ 2 * c ^ 2 + m ^ 2 * c ^ 4 * s ^ 2 = m ^ 2 * c ^ 4 := by
    linear_combination (m ^ 2 * c ^ 2) * hs2'
  have hsq : (m * v / s) ^ 2 * s ^ 2 = (m * v) ^ 2 := by
    field_simp
  have key : (relMomentum m c v) ^ 2 * c ^ 2 + m ^ 2 * c ^ 4 = (m * c ^ 2 / s) ^ 2 := by
    unfold relMomentum
    have hs2ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0.ne'
    rw [div_pow (m * c ^ 2) s 2, eq_div_iff hs2ne]
    linear_combination (c ^ 2) * hsq + key'
  unfold relKinetic
  rw [← hs_def, key, Real.sqrt_sq (div_nonneg (mul_nonneg hm (sq_nonneg c)) hs0.le)]

/-- Elementary polynomial inequality behind the expansion (7.50): for `t ≥ 1`,
`t − 1 − (t²−1)/2 + (t²−1)²/8 = (t−1)³(t+3)/8` and this lies between `0` and
`(t²−1)³/16`. -/
theorem series_poly_bounds {t : ℝ} (ht : 1 ≤ t) :
    t - 1 - (t ^ 2 - 1) / 2 + (t ^ 2 - 1) ^ 2 / 8 = (t - 1) ^ 3 * (t + 3) / 8 ∧
    0 ≤ (t - 1) ^ 3 * (t + 3) / 8 ∧
    (t - 1) ^ 3 * (t + 3) / 8 ≤ (t ^ 2 - 1) ^ 3 / 16 := by
  have hA : t - 1 - (t ^ 2 - 1) / 2 + (t ^ 2 - 1) ^ 2 / 8 = (t - 1) ^ 3 * (t + 3) / 8 := by
    ring
  have h0 : 0 ≤ t - 1 := by linarith
  refine ⟨hA, ?_, ?_⟩
  · have : 0 ≤ t + 3 := by linarith
    positivity
  · have hd : (t ^ 2 - 1) ^ 3 / 16 - (t - 1) ^ 3 * (t + 3) / 8
        = (t - 1) ^ 4 * (t ^ 2 + 4 * t + 5) / 16 := by ring
    have : 0 ≤ (t - 1) ^ 4 * (t ^ 2 + 4 * t + 5) / 16 := by
      have : 0 ≤ t ^ 2 + 4 * t + 5 := by nlinarith
      positivity
    linarith

/-- Griffiths Eq. (7.50): the expansion of the relativistic kinetic energy,
`T = p²/2m − p⁴/(8m³c²) + ⋯`. The `⋯` is made precise: the difference between the exact
`T` and the two-term expansion is bounded by `p⁶/(16 m⁵ c⁴)`, for every momentum `p`. -/
theorem relKinetic_series_bound {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (p : ℝ) :
    |Real.sqrt (p ^ 2 * c ^ 2 + m ^ 2 * c ^ 4) - m * c ^ 2
        - (p ^ 2 / (2 * m) - p ^ 4 / (8 * m ^ 3 * c ^ 2))|
      ≤ p ^ 6 / (16 * m ^ 5 * c ^ 4) := by
  set t := Real.sqrt (1 + p ^ 2 / (m ^ 2 * c ^ 2)) with ht_def
  have hy : 0 ≤ p ^ 2 / (m ^ 2 * c ^ 2) := by positivity
  have ht2 : t ^ 2 = 1 + p ^ 2 / (m ^ 2 * c ^ 2) := Real.sq_sqrt (by linarith)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : 1 ≤ t := by nlinarith
  have hyt : t ^ 2 - 1 = p ^ 2 / (m ^ 2 * c ^ 2) := by linarith
  set M := m * c ^ 2 with hM
  have hMpos : 0 < M := by positivity
  have hsqrt : Real.sqrt (p ^ 2 * c ^ 2 + m ^ 2 * c ^ 4) = M * t := by
    have e : p ^ 2 * c ^ 2 + m ^ 2 * c ^ 4 = (M * t) ^ 2 := by
      rw [mul_pow, ht2, hM]
      field_simp
      ring
    rw [e]
    exact Real.sqrt_sq (by positivity)
  have hA : p ^ 2 / (2 * m) = M * (t ^ 2 - 1) / 2 := by
    rw [hyt, hM]
    field_simp
  have hB : p ^ 4 / (8 * m ^ 3 * c ^ 2) = M * (t ^ 2 - 1) ^ 2 / 8 := by
    rw [hyt, hM]
    field_simp
  obtain ⟨hpoly, hnn, hle⟩ := series_poly_bounds ht1
  have hkey : Real.sqrt (p ^ 2 * c ^ 2 + m ^ 2 * c ^ 4) - m * c ^ 2
        - (p ^ 2 / (2 * m) - p ^ 4 / (8 * m ^ 3 * c ^ 2))
      = M * ((t - 1) ^ 3 * (t + 3) / 8) := by
    rw [hsqrt, hA, hB, ← hpoly, hM]
    ring
  rw [hkey, abs_of_nonneg (mul_nonneg hMpos.le hnn)]
  have hfin : M * ((t ^ 2 - 1) ^ 3 / 16) = p ^ 6 / (16 * m ^ 5 * c ^ 4) := by
    rw [hyt, hM]
    field_simp
  calc M * ((t - 1) ^ 3 * (t + 3) / 8) ≤ M * ((t ^ 2 - 1) ^ 3 / 16) :=
        mul_le_mul_of_nonneg_left hle hMpos.le
    _ = p ^ 6 / (16 * m ^ 5 * c ^ 4) := hfin

/-- Griffiths Eq. (7.51): the lowest-order relativistic correction to the Hamiltonian,
`H'_r = −p⁴/(8m³c²)`, as an operator built from `P2 = p̂²`. -/
def relPerturbation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m c : ℝ) (P2 : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  (-(1 / (8 * (m : ℂ) ^ 3 * (c : ℂ) ^ 2))) • (P2 * P2)

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Griffiths Eq. (7.52), first equality: `E_r¹ = ⟨H'_r⟩ = −(1/8m³c²) ⟨ψ|p⁴ψ⟩`. -/
theorem relFirstOrder_expect_eq (m c : ℝ) (P2 : H →ₗ[ℂ] H) (ψ : H) :
    Quantum.expect (relPerturbation m c P2) ψ
      = -(1 / (8 * (m : ℂ) ^ 3 * (c : ℂ) ^ 2)) * ⟪ψ, P2 (P2 ψ)⟫_ℂ := by
  unfold Quantum.expect relPerturbation
  simp [LinearMap.smul_apply, inner_smul_right]

/-- Griffiths Eq. (7.52), second equality: `⟨ψ|p⁴ψ⟩ = ⟨p²ψ|p²ψ⟩`, using that `p̂²` is
Hermitian (Griffiths Problem 7.18 for the hydrogen states). -/
theorem relFirstOrder_expect_eq_sq (m c : ℝ) {P2 : H →ₗ[ℂ] H} (hP2 : Quantum.IsHermitian P2)
    (ψ : H) :
    Quantum.expect (relPerturbation m c P2) ψ
      = -(1 / (8 * (m : ℂ) ^ 3 * (c : ℂ) ^ 2)) * ⟪P2 ψ, P2 ψ⟫_ℂ := by
  rw [relFirstOrder_expect_eq, hP2 ψ (P2 ψ)]

/-- Griffiths Eq. (7.54): with the Schrödinger equation in the form `p²ψ = 2m(E − V)ψ`
(Eq. 7.53), the first-order shift is
`E_r¹ = −(1/2mc²) [E² − 2E⟨V⟩ + ⟨V²⟩]`. Here `V` is a Hermitian operator, `ψ` is
normalized, and `⟨·⟩` is `Quantum.expect`. -/
theorem relFirstOrder_TISE {P2 V : H →ₗ[ℂ] H} (hP2 : Quantum.IsHermitian P2)
    (hV : Quantum.IsHermitian V) {ψ : H} (hψ : ‖ψ‖ = 1) {m c E : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hT : P2 ψ = (2 * (m : ℂ)) • ((E : ℂ) • ψ - V ψ)) :
    Quantum.expect (relPerturbation m c P2) ψ
      = -(1 / (2 * (m : ℂ) * (c : ℂ) ^ 2))
        * ((E : ℂ) ^ 2 - 2 * (E : ℂ) * Quantum.expect V ψ + Quantum.expect (V * V) ψ) := by
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  rw [relFirstOrder_expect_eq_sq m c hP2 ψ, hT]
  have hw : ⟪(E : ℂ) • ψ - V ψ, (E : ℂ) • ψ - V ψ⟫_ℂ
      = (E : ℂ) ^ 2 - 2 * (E : ℂ) * Quantum.expect V ψ + Quantum.expect (V * V) ψ := by
    have hVsym : ⟪V ψ, ψ⟫_ℂ = Quantum.expect V ψ := by
      unfold Quantum.expect
      exact (hV ψ ψ).symm
    have hVV : ⟪V ψ, V ψ⟫_ℂ = Quantum.expect (V * V) ψ := by
      unfold Quantum.expect
      exact (hV ψ (V ψ)).symm
    have hψV : ⟪ψ, V ψ⟫_ℂ = Quantum.expect V ψ := rfl
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hψψ, hVsym, hVV, hψV]
    ring
  rw [inner_smul_left, inner_smul_right, hw]
  have hconj : (starRingEnd ℂ) (2 * (m : ℂ)) = 2 * (m : ℂ) := by
    have h2c : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
    rw [map_mul, Complex.conj_ofReal, h2c]
  rw [hconj]
  field_simp
  ring

end Hilbert

/-! ## Eq. (7.53) and the radial hydrogen expectation values (§7.3.1) -/

/-- Griffiths Eq. (7.53): the Schrödinger equation in the form `p²ψ = 2m(E − V)ψ`,
written with `p̂²ψ = p̂(p̂ψ)` in one dimension. -/
theorem pOp_sq_eq_tise (ħ m : ℝ) (hm : m ≠ 0) {V : ℝ → ℝ} {ψ : ℝ → ℂ} {E : ℝ}
    (h : Quantum.TISE ħ m V ψ E) (x : ℝ) :
    Quantum.pOp ħ (Quantum.pOp ħ ψ) x = 2 * (m : ℂ) * ((E : ℂ) - (V x : ℂ)) * ψ x := by
  rw [pOp_pOp]
  have hx := h x
  unfold Quantum.hamiltonian at hx
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have e1 : (ħ : ℂ) ^ 2 / (2 * m) * (2 * m) = (ħ : ℂ) ^ 2 :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hm')
  linear_combination (2 * (m : ℂ)) * hx + (deriv (deriv ψ) x) * e1

/-- Radial expectation value `⟨g⟩ = ∫₀^∞ R(r)² g(r) r² dr` of a function of `r` in a
hydrogen state `ψ = R(r) Y(θ,φ)` with `∫|Y|² dΩ = 1` (the angular integral is `1`). -/
def radExp (R g : ℝ → ℝ) : ℝ := ∫ r in Ioi (0 : ℝ), R r ^ 2 * g r * r ^ 2

/-- `∫₀^∞ r^m e^{−b r} dr = m!/b^{m+1}` for `b > 0`. -/
theorem integral_pow_mul_exp_nat {m : ℕ} {b : ℝ} (hb : 0 < b) :
    ∫ r in Ioi (0 : ℝ), r ^ m * Real.exp (-b * r) = (m.factorial : ℝ) / b ^ (m + 1) := by
  have hq : (-1 : ℝ) < (m : ℝ) := by
    have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (m : ℝ)) (b := b) one_pos hq hb
  have e1 : ∫ r in Ioi (0 : ℝ), r ^ m * Real.exp (-b * r)
      = ∫ r in Ioi (0 : ℝ), r ^ (m : ℝ) * Real.exp (-b * r ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
    simp [Real.rpow_natCast, Real.rpow_one]
  have hg : Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := by
    exact_mod_cast Real.Gamma_nat_eq_factorial m
  have hb1 : b ^ (-((m : ℝ) + 1)) = (b ^ (m + 1))⁻¹ := by
    rw [Real.rpow_neg hb.le, show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [e1, h]
  simp only [div_one, mul_one]
  rw [hb1, hg]
  ring

/-- Integrability of `r^m e^{−b r}` on `(0,∞)` for `b > 0`. -/
theorem integrableOn_pow_mul_exp_nat {m : ℕ} {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => r ^ m * Real.exp (-b * r)) (Ioi 0) := by
  have hq : (-1 : ℝ) < (m : ℝ) := by
    have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (m : ℝ)) (b := b) hq one_pos hb
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast, Real.rpow_one]

/-- Griffiths Eq. (7.55): the expansion of `⟨(E − V)²⟩` for `V = −k/r` in radial form. The
hypotheses are the integrability side conditions for the three pieces. -/
theorem radial_expansion_eq_755 (R : ℝ → ℝ) {m c E k : ℝ} (_hm : m ≠ 0) (_hc : c ≠ 0)
    (hi0 : IntegrableOn (fun r => R r ^ 2 * 1 * r ^ 2) (Ioi 0))
    (hi1 : IntegrableOn (fun r => R r ^ 2 * (1 / r) * r ^ 2) (Ioi 0))
    (hi2 : IntegrableOn (fun r => R r ^ 2 * (1 / r ^ 2) * r ^ 2) (Ioi 0))
    {Er : ℝ} (hEr : Er = -(1 / (2 * m * c ^ 2)) * radExp R (fun r => (E - (-k / r)) ^ 2)) :
    Er = -(1 / (2 * m * c ^ 2)) *
      (E ^ 2 * radExp R (fun _ => 1) + 2 * E * k * radExp R (fun r => 1 / r)
        + k ^ 2 * radExp R (fun r => 1 / r ^ 2)) := by
  have hpt : ∀ r ∈ Ioi (0 : ℝ), R r ^ 2 * (E - (-k / r)) ^ 2 * r ^ 2
      = E ^ 2 * (R r ^ 2 * 1 * r ^ 2) + 2 * E * k * (R r ^ 2 * (1 / r) * r ^ 2)
        + k ^ 2 * (R r ^ 2 * (1 / r ^ 2) * r ^ 2) := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    field_simp
    ring
  have i0 : IntegrableOn (fun x => E ^ 2 * (R x ^ 2 * 1 * x ^ 2)) (Ioi 0) := hi0.const_mul _
  have i1 : IntegrableOn (fun x => 2 * E * k * (R x ^ 2 * (1 / x) * x ^ 2)) (Ioi 0) :=
    hi1.const_mul _
  have i2 : IntegrableOn (fun x => k ^ 2 * (R x ^ 2 * (1 / x ^ 2) * x ^ 2)) (Ioi 0) :=
    hi2.const_mul _
  have i01 : IntegrableOn (fun x => E ^ 2 * (R x ^ 2 * 1 * x ^ 2)
      + 2 * E * k * (R x ^ 2 * (1 / x) * x ^ 2)) (Ioi 0) := i0.add i1
  unfold radExp at hEr ⊢
  rw [hEr]
  simp only
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add i01 i2, integral_add i0 i1,
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- Griffiths Problem 7.15 (Eq. 7.56), via the virial theorem: from `2⟨T⟩ = −⟨V⟩`,
`E_n = ⟨T⟩ + ⟨V⟩` and `⟨V⟩ = −k⟨1/r⟩`, one gets `⟨1/r⟩ = 1/(n²a)`. -/
theorem expect_inv_r_eq_756 (e ε₀ ħ m : ℝ) (n : ℕ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (he : e ≠ 0)
    (hε : ε₀ ≠ 0) (hn : n ≠ 0) (T V E A : ℝ)
    (hvir : 2 * T = -V) (hE : E = T + V)
    (hV : V = -(coulombK e ε₀) * A) (hEn : E = bohrEnergy e ε₀ ħ m n) :
    A = 1 / ((n : ℝ) ^ 2 * bohrRadius e ε₀ ħ m) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hV2 : V = 2 * E := by linarith
  have key : -(coulombK e ε₀) * A = 2 * bohrEnergy e ε₀ ħ m n := by
    rw [← hEn, ← hV, hV2]
  have hk : coulombK e ε₀ ≠ 0 := by
    unfold coulombK
    exact div_ne_zero (pow_ne_zero 2 he) (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hε)
  have hA : A = -(2 * bohrEnergy e ε₀ ħ m n) / coulombK e ε₀ := by
    field_simp
    linarith
  rw [hA]
  unfold bohrEnergy coulombK bohrRadius
  field_simp

/-- Griffiths Eq. (4.70)/(7.43): the identity `k/a = −2 E_n n²` linking the Coulomb
constant, the Bohr radius and the Bohr energies. -/
theorem coulombK_eq_bohr (e ε₀ ħ m : ℝ) (n : ℕ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (he : e ≠ 0)
    (hε : ε₀ ≠ 0) (hn : n ≠ 0) :
    coulombK e ε₀ = -2 * bohrEnergy e ε₀ ħ m n * (n : ℝ) ^ 2 * bohrRadius e ε₀ ħ m := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold coulombK bohrEnergy bohrRadius
  field_simp

/-- Griffiths Eq. (7.14a)/(4.70): the Bohr energies in terms of the fine structure constant
and the rest energy, `E_n = −α² mc²/(2n²)`. (Problem 7.14(a).) -/
theorem bohrEnergy_alpha (e ε₀ ħ m c : ℝ) (n : ℕ) (hħ : ħ ≠ 0) (hc : c ≠ 0)
    (hε : ε₀ ≠ 0) (hn : n ≠ 0) :
    bohrEnergy e ε₀ ħ m n
      = -((fineStructureConst e ε₀ ħ c) ^ 2 * (m * c ^ 2)) / (2 * (n : ℝ) ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold bohrEnergy fineStructureConst
  field_simp

/-- Griffiths Eq. (7.69) numerical value: `α²mc²/2 ≈ 13.6 eV` with `α = 1/137.036` and
`mc² = 511 keV`. -/
theorem ground_state_energy_numeric :
    (27 / 2 : ℝ) < (1000 / 137036) ^ 2 * 511000 / 2 ∧ (1000 / 137036 : ℝ) ^ 2 * 511000 / 2 < 137 / 10 := by
  constructor <;> norm_num

/-- Griffiths Eq. (7.58), from Eq. (7.55) with the expectation values (7.56) and (7.57):
`E_r¹ = −(E_n²/2mc²) (4n/(ℓ+½) − 3)`. The hypotheses `hA`, `hB` are the values (7.56) and
(7.57) of `⟨1/r⟩` and `⟨1/r²⟩` in the state `ψ_{nℓm}`. -/
theorem relativistic_shift_758 (e ε₀ ħ m c : ℝ) (n ℓ : ℕ) (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (he : e ≠ 0) (hε : ε₀ ≠ 0) (hn : n ≠ 0) (hc : c ≠ 0) (_hℓ : (ℓ : ℝ) + 1 / 2 ≠ 0)
    {Er A B : ℝ}
    (hEr : Er = -(1 / (2 * m * c ^ 2)) *
      (bohrEnergy e ε₀ ħ m n ^ 2 + 2 * bohrEnergy e ε₀ ħ m n * coulombK e ε₀ * A
        + coulombK e ε₀ ^ 2 * B))
    (hA : A = 1 / ((n : ℝ) ^ 2 * bohrRadius e ε₀ ħ m))
    (hB : B = 1 / (((ℓ : ℝ) + 1 / 2) * (n : ℝ) ^ 3 * bohrRadius e ε₀ ħ m ^ 2)) :
    Er = -(bohrEnergy e ε₀ ħ m n ^ 2 / (2 * m * c ^ 2))
      * (4 * (n : ℝ) / ((ℓ : ℝ) + 1 / 2) - 3) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have ha : bohrRadius e ε₀ ħ m ≠ 0 := by
    unfold bohrRadius
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hε) (pow_ne_zero 2 hħ))
      (mul_ne_zero hm (pow_ne_zero 2 he))
  have hk := coulombK_eq_bohr e ε₀ ħ m n hħ hm he hε hn
  rw [hEr, hA, hB, hk]
  field_simp
  ring

/-! ## Problem 7.16: the state `ψ_321` and the moments `⟨r^s⟩` -/

/-- The radial wave function of `ψ_321` (Griffiths Table 4.? / Problem 4.52):
`R_32(r) = (4/(81√30)) a^{−3/2} (r/a)² e^{−r/3a}`, with `a^{3/2}` written `a √a`. -/
def R32 (a : ℝ) (r : ℝ) : ℝ :=
  4 / (81 * Real.sqrt 30) * (r / a) ^ 2 * Real.exp (-r / (3 * a)) / (a * Real.sqrt a)

/-- Problem 7.16 (normalization check, `s = 0`): `⟨r⁰⟩ = ∫ R_32² r² dr = 1`. -/
theorem R32_normalized {a : ℝ} (ha : 0 < a) : radExp (R32 a) (fun _ => 1) = 1 := by
  have hb : (0 : ℝ) < 2 / (3 * a) := by positivity
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have h30 : Real.sqrt 30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  have hfun : ∀ r ∈ Ioi (0 : ℝ), R32 a r ^ 2 * 1 * r ^ 2
      = (16 / (6561 * 30 * a ^ 7)) * (r ^ 6 * Real.exp (-(2 / (3 * a)) * r)) := by
    intro r hr
    have hexp : Real.exp (-r / (3 * a)) ^ 2 = Real.exp (-(2 / (3 * a)) * r) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hden : (a * Real.sqrt a) ^ 2 = a ^ 3 := by
      rw [mul_pow, hs]
      ring
    have hR : R32 a r ^ 2 = (4 / (81 * Real.sqrt 30)) ^ 2 * (r / a) ^ 4
        * Real.exp (-r / (3 * a)) ^ 2 / a ^ 3 := by
      unfold R32
      rw [div_pow, hden]
      ring
    rw [hR, hexp, div_pow, mul_pow, h30]
    field_simp
    ring
  unfold radExp
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
    integral_pow_mul_exp_nat (m := 6) hb, show (2 / (3 * a)) ^ (6 + 1) = 2 ^ 7 / (3 ^ 7 * a ^ 7) by ring]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp
  norm_num [Nat.factorial]

/-! ## Explicit hydrogen states `ψ_100, ψ_200, ψ_210, ψ_321` and Eqs. (7.56), (7.57), (7.66) -/

/-- Radial function of `ψ_100`: `R_10(r) = 2 a^{−3/2} e^{−r/a}` (with `a^{3/2} = a√a`). -/
def R10 (a r : ℝ) : ℝ := 2 / (a * Real.sqrt a) * Real.exp (-r / a)

/-- Radial function of `ψ_200`: `R_20(r) = (2 − r/a) e^{−r/2a} / (2√2 a^{3/2})`. -/
def R20 (a r : ℝ) : ℝ :=
  (2 - r / a) * Real.exp (-r / (2 * a)) / (2 * Real.sqrt 2 * (a * Real.sqrt a))

/-- Radial function of `ψ_210`: `R_21(r) = (r/a) e^{−r/2a} / (2√6 a^{3/2})`. -/
def R21 (a r : ℝ) : ℝ :=
  (r / a) * Real.exp (-r / (2 * a)) / (2 * Real.sqrt 6 * (a * Real.sqrt a))

/-- Griffiths Problem 7.16 (Eq. 7.56 check): `⟨1/r⟩ = 1/a` for `ψ_100` (`n = 1`). -/
theorem R10_inv_r {a : ℝ} (ha : 0 < a) : radExp (R10 a) (fun r => 1 / r) = 1 / (1 ^ 2 * a) := by
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hden : (a * Real.sqrt a) ^ 2 = a ^ 3 := by rw [mul_pow, hs]; ring
  have hfun : ∀ r ∈ Ioi (0 : ℝ), R10 a r ^ 2 * (1 / r) * r ^ 2
      = (4 / a ^ 3) * (r ^ 1 * Real.exp (-(2 / a) * r)) := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hexp : Real.exp (-r / a) ^ 2 = Real.exp (-(2 / a) * r) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    unfold R10
    rw [mul_pow, div_pow, hden, hexp]
    field_simp
    ring
  unfold radExp
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
    integral_pow_mul_exp_nat (m := 1) (by positivity)]
  have ha0 : a ≠ 0 := ha.ne'
  norm_num [Nat.factorial]
  field_simp
  ring

/-- Griffiths Problem 7.16 (normalization of `ψ_100`): `∫ R_10² r² dr = 1`. -/
theorem R10_normalized {a : ℝ} (ha : 0 < a) : radExp (R10 a) (fun _ => 1) = 1 := by
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hden : (a * Real.sqrt a) ^ 2 = a ^ 3 := by rw [mul_pow, hs]; ring
  have hfun : ∀ r ∈ Ioi (0 : ℝ), R10 a r ^ 2 * 1 * r ^ 2
      = (4 / a ^ 3) * (r ^ 2 * Real.exp (-(2 / a) * r)) := by
    intro r _
    have hexp : Real.exp (-r / a) ^ 2 = Real.exp (-(2 / a) * r) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    unfold R10
    rw [mul_pow, div_pow, hden, hexp]
    ring
  unfold radExp
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
    integral_pow_mul_exp_nat (m := 2) (by positivity)]
  have ha0 : a ≠ 0 := ha.ne'
  norm_num [Nat.factorial]
  field_simp
  ring

/-- Griffiths Eq. (7.57) for `ψ_100` (`n = 1`, `ℓ = 0`): `⟨1/r²⟩ = 1/((ℓ+½) n³ a²) = 2/a²`. -/
theorem R10_inv_r2 {a : ℝ} (ha : 0 < a) :
    radExp (R10 a) (fun r => 1 / r ^ 2) = 1 / ((0 + 1 / 2) * 1 ^ 3 * a ^ 2) := by
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hden : (a * Real.sqrt a) ^ 2 = a ^ 3 := by rw [mul_pow, hs]; ring
  have hfun : ∀ r ∈ Ioi (0 : ℝ), R10 a r ^ 2 * (1 / r ^ 2) * r ^ 2
      = (4 / a ^ 3) * (r ^ 0 * Real.exp (-(2 / a) * r)) := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hexp : Real.exp (-r / a) ^ 2 = Real.exp (-(2 / a) * r) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    unfold R10
    rw [mul_pow, div_pow, hden, hexp]
    field_simp
    ring
  unfold radExp
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
    integral_pow_mul_exp_nat (m := 0) (by positivity)]
  have ha0 : a ≠ 0 := ha.ne'
  norm_num [Nat.factorial]
  field_simp
  ring

/-- Griffiths Eq. (7.57) for `ψ_200` (`n = 2`, `ℓ = 0`): `⟨1/r²⟩ = 1/((ℓ+½) n³ a²) = 1/(4a²)`. -/
theorem R20_inv_r2 {a : ℝ} (ha : 0 < a) :
    radExp (R20 a) (fun r => 1 / r ^ 2) = 1 / ((0 + 1 / 2) * 2 ^ 3 * a ^ 2) := by
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : (2 * Real.sqrt 2 * (a * Real.sqrt a)) ^ 2 = 8 * a ^ 3 := by
    calc (2 * Real.sqrt 2 * (a * Real.sqrt a)) ^ 2
        = 4 * Real.sqrt 2 ^ 2 * (a ^ 2 * Real.sqrt a ^ 2) := by ring
      _ = 8 * a ^ 3 := by rw [hs2, hs]; ring
  have hfun : ∀ r ∈ Ioi (0 : ℝ), R20 a r ^ 2 * (1 / r ^ 2) * r ^ 2
      = (1 / (2 * a ^ 3)) * (r ^ 0 * Real.exp (-(1 / a) * r))
        + (-(1 / (2 * a ^ 4))) * (r ^ 1 * Real.exp (-(1 / a) * r))
        + (1 / (8 * a ^ 5)) * (r ^ 2 * Real.exp (-(1 / a) * r)) := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hexp : Real.exp (-r / (2 * a)) ^ 2 = Real.exp (-(1 / a) * r) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
      ring
    unfold R20
    rw [div_pow, mul_pow, hexp, hden]
    field_simp
    ring
  unfold radExp
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  have ha1 : (0 : ℝ) < 1 / a := by positivity
  have i0 : IntegrableOn (fun x : ℝ => 1 / (2 * a ^ 3) * (x ^ 0 * Real.exp (-(1 / a) * x))) (Ioi 0) :=
    (integrableOn_pow_mul_exp_nat (m := 0) ha1).const_mul _
  have i1 : IntegrableOn (fun x : ℝ => -(1 / (2 * a ^ 4)) * (x ^ 1 * Real.exp (-(1 / a) * x))) (Ioi 0) :=
    (integrableOn_pow_mul_exp_nat (m := 1) ha1).const_mul _
  have i2 : IntegrableOn (fun x : ℝ => 1 / (8 * a ^ 5) * (x ^ 2 * Real.exp (-(1 / a) * x))) (Ioi 0) :=
    (integrableOn_pow_mul_exp_nat (m := 2) ha1).const_mul _
  have i01 : IntegrableOn (fun x : ℝ => 1 / (2 * a ^ 3) * (x ^ 0 * Real.exp (-(1 / a) * x))
      + -(1 / (2 * a ^ 4)) * (x ^ 1 * Real.exp (-(1 / a) * x))) (Ioi 0) := i0.add i1
  rw [integral_add i01 i2, integral_add i0 i1,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_pow_mul_exp_nat (m := 0) ha1, integral_pow_mul_exp_nat (m := 1) ha1,
    integral_pow_mul_exp_nat (m := 2) ha1]
  have ha0 : a ≠ 0 := ha.ne'
  norm_num [Nat.factorial]
  field_simp
  ring

/-- Griffiths Eq. (7.57) for `ψ_210` (`n = 2`, `ℓ = 1`): `⟨1/r²⟩ = 1/((ℓ+½) n³ a²) = 1/(12a²)`. -/
theorem R21_inv_r2 {a : ℝ} (ha : 0 < a) :
    radExp (R21 a) (fun r => 1 / r ^ 2) = 1 / ((1 + 1 / 2) * 2 ^ 3 * a ^ 2) := by
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hden : (2 * Real.sqrt 6 * (a * Real.sqrt a)) ^ 2 = 24 * a ^ 3 := by
    calc (2 * Real.sqrt 6 * (a * Real.sqrt a)) ^ 2
        = 4 * Real.sqrt 6 ^ 2 * (a ^ 2 * Real.sqrt a ^ 2) := by ring
      _ = 24 * a ^ 3 := by rw [hs6, hs]; ring
  have hfun : ∀ r ∈ Ioi (0 : ℝ), R21 a r ^ 2 * (1 / r ^ 2) * r ^ 2
      = (1 / (24 * a ^ 5)) * (r ^ 2 * Real.exp (-(1 / a) * r)) := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hexp : Real.exp (-r / (2 * a)) ^ 2 = Real.exp (-(1 / a) * r) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
      ring
    unfold R21
    rw [div_pow, mul_pow, hexp, hden]
    field_simp
  unfold radExp
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
    integral_pow_mul_exp_nat (m := 2) (by positivity)]
  have ha0 : a ≠ 0 := ha.ne'
  norm_num [Nat.factorial]
  field_simp
  ring

/-- Griffiths Eq. (7.66) for `ψ_210` (`n = 2`, `ℓ = 1`): `⟨1/r³⟩ = 1/(ℓ(ℓ+½)(ℓ+1) n³ a³) = 1/(24a³)`. -/
theorem R21_inv_r3 {a : ℝ} (ha : 0 < a) :
    radExp (R21 a) (fun r => 1 / r ^ 3)
      = 1 / (1 * (1 + 1 / 2) * (1 + 1) * 2 ^ 3 * a ^ 3) := by
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hden : (2 * Real.sqrt 6 * (a * Real.sqrt a)) ^ 2 = 24 * a ^ 3 := by
    calc (2 * Real.sqrt 6 * (a * Real.sqrt a)) ^ 2
        = 4 * Real.sqrt 6 ^ 2 * (a ^ 2 * Real.sqrt a ^ 2) := by ring
      _ = 24 * a ^ 3 := by rw [hs6, hs]; ring
  have hfun : ∀ r ∈ Ioi (0 : ℝ), R21 a r ^ 2 * (1 / r ^ 3) * r ^ 2
      = (1 / (24 * a ^ 5)) * (r ^ 1 * Real.exp (-(1 / a) * r)) := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hexp : Real.exp (-r / (2 * a)) ^ 2 = Real.exp (-(1 / a) * r) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
      ring
    unfold R21
    rw [div_pow, mul_pow, hexp, hden]
    field_simp
  unfold radExp
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
    integral_pow_mul_exp_nat (m := 1) (by positivity)]
  have ha0 : a ≠ 0 := ha.ne'
  norm_num [Nat.factorial]
  field_simp

/-- Radial function of `ψ_321`: `R_32(r) = (4/(81√30)) a^{−3/2} (r/a)² e^{−r/3a}`. -/
theorem R32_sq_eq {a : ℝ} (ha : 0 < a) (r : ℝ) :
    R32 a r ^ 2 = (16 / (6561 * 30 * a ^ 7)) * (r ^ 4 * Real.exp (-(2 / (3 * a)) * r)) := by
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have h30 : Real.sqrt 30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  have hexp : Real.exp (-r / (3 * a)) ^ 2 = Real.exp (-(2 / (3 * a)) * r) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hden : (a * Real.sqrt a) ^ 2 = a ^ 3 := by
    rw [mul_pow, hs]
    ring
  have hR : R32 a r ^ 2 = (4 / (81 * Real.sqrt 30)) ^ 2 * (r / a) ^ 4
      * Real.exp (-r / (3 * a)) ^ 2 / a ^ 3 := by
    unfold R32
    rw [div_pow, hden]
    ring
  rw [hR, hexp, div_pow, mul_pow, h30]
  field_simp
  ring

/-- Griffiths Problem 7.16 (Eq. 7.56 check for `ψ_321`, `n = 3`): `⟨1/r⟩ = 1/(9a) = 1/(n²a)`. -/
theorem R32_inv_r {a : ℝ} (ha : 0 < a) :
    radExp (R32 a) (fun r => 1 / r) = 1 / (3 ^ 2 * a) := by
  have hfun : ∀ r ∈ Ioi (0 : ℝ), R32 a r ^ 2 * (1 / r) * r ^ 2
      = (16 / (6561 * 30 * a ^ 7)) * (r ^ 5 * Real.exp (-(2 / (3 * a)) * r)) := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    rw [R32_sq_eq ha r]
    field_simp
  unfold radExp
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
    integral_pow_mul_exp_nat (m := 5) (by positivity)]
  have ha0 : a ≠ 0 := ha.ne'
  norm_num [Nat.factorial]
  field_simp
  ring

/-- Griffiths Problem 7.16 (Eq. 7.57 check for `ψ_321`, `n = 3`, `ℓ = 2`):
`⟨1/r²⟩ = 1/((ℓ+½) n³ a²) = 2/(135 a²)`. -/
theorem R32_inv_r2 {a : ℝ} (ha : 0 < a) :
    radExp (R32 a) (fun r => 1 / r ^ 2) = 1 / ((2 + 1 / 2) * 3 ^ 3 * a ^ 2) := by
  have hfun : ∀ r ∈ Ioi (0 : ℝ), R32 a r ^ 2 * (1 / r ^ 2) * r ^ 2
      = (16 / (6561 * 30 * a ^ 7)) * (r ^ 4 * Real.exp (-(2 / (3 * a)) * r)) := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    rw [R32_sq_eq ha r]
    field_simp
  unfold radExp
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
    integral_pow_mul_exp_nat (m := 4) (by positivity)]
  have ha0 : a ≠ 0 := ha.ne'
  norm_num [Nat.factorial]
  field_simp
  ring

/-- Griffiths Problem 7.16 (Eq. 7.66 check for `ψ_321`, `n = 3`, `ℓ = 2`):
`⟨1/r³⟩ = 1/(ℓ(ℓ+½)(ℓ+1) n³ a³) = 1/(405 a³)`. -/
theorem R32_inv_r3 {a : ℝ} (ha : 0 < a) :
    radExp (R32 a) (fun r => 1 / r ^ 3) = 1 / (2 * (2 + 1 / 2) * (2 + 1) * 3 ^ 3 * a ^ 3) := by
  have hfun : ∀ r ∈ Ioi (0 : ℝ), R32 a r ^ 2 * (1 / r ^ 3) * r ^ 2
      = (16 / (6561 * 30 * a ^ 7)) * (r ^ 3 * Real.exp (-(2 / (3 * a)) * r)) := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    rw [R32_sq_eq ha r]
    field_simp
  unfold radExp
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
    integral_pow_mul_exp_nat (m := 3) (by positivity)]
  have ha0 : a ≠ 0 := ha.ne'
  norm_num [Nat.factorial]
  field_simp
  ring

/-! ## General hydrogen states: statements only -/

/-- A hydrogen radial function `R(r)` of quantum numbers `(n, ℓ)`: it is normalized,
`∫₀^∞ R² r² dr = 1`, and solves the radial Schrödinger equation with
`V = −k/r`, energy `E_n` and centrifugal term `ℓ(ℓ+1)ħ²/(2mr²)` (Griffiths Eq. 4.? with
`ψ = R(r) Y`). -/
def IsHydrogenRadial (e ε₀ ħ m : ℝ) (n ℓ : ℕ) (R : ℝ → ℝ) : Prop :=
  radExp R (fun _ => 1) = 1 ∧
  ∀ r ∈ Ioi (0 : ℝ),
    -(ħ ^ 2 / (2 * m)) * (deriv (fun s : ℝ => s ^ 2 * deriv R s) r / r ^ 2)
      + (ℓ * (ℓ + 1) * ħ ^ 2 / (2 * m * r ^ 2) - coulombK e ε₀ / r) * R r
      = bohrEnergy e ε₀ ħ m n * R r

/-- Griffiths Eq. (7.56) for all hydrogen states (statement only: the general proof needs the
radial eigenfunctions, i.e. Problem 4.48 / the virial theorem, and is not formalised here). -/
def expect_inv_r_general_statement : Prop :=
  ∀ (e ε₀ ħ m : ℝ) (n ℓ : ℕ) (R : ℝ → ℝ), 0 < ħ → 0 < m → 0 < e → 0 < ε₀ → 1 ≤ n → ℓ < n →
    IsHydrogenRadial e ε₀ ħ m n ℓ R →
    radExp R (fun r => 1 / r) = 1 / ((n : ℝ) ^ 2 * bohrRadius e ε₀ ħ m)

/-- Griffiths Eq. (7.57) for all hydrogen states (statement only; see Problem 7.42). -/
def expect_inv_r2_general_statement : Prop :=
  ∀ (e ε₀ ħ m : ℝ) (n ℓ : ℕ) (R : ℝ → ℝ), 0 < ħ → 0 < m → 0 < e → 0 < ε₀ → 1 ≤ n → ℓ < n →
    IsHydrogenRadial e ε₀ ħ m n ℓ R →
    radExp R (fun r => 1 / r ^ 2) = 1 / (((ℓ : ℝ) + 1 / 2) * (n : ℝ) ^ 3 * bohrRadius e ε₀ ħ m ^ 2)

/-- Griffiths Eq. (7.66) for all hydrogen states with `ℓ ≥ 1` (statement only; the case
`ℓ = 0` is divergent and excluded, see the text after Eq. 7.66). -/
def expect_inv_r3_general_statement : Prop :=
  ∀ (e ε₀ ħ m : ℝ) (n ℓ : ℕ) (R : ℝ → ℝ), 0 < ħ → 0 < m → 0 < e → 0 < ε₀ → 1 ≤ ℓ → ℓ < n →
    IsHydrogenRadial e ε₀ ħ m n ℓ R →
    radExp R (fun r => 1 / r ^ 3)
      = 1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1 / 2) * ((ℓ : ℝ) + 1) * (n : ℝ) ^ 3 * bohrRadius e ε₀ ħ m ^ 3)

end Griffiths.Ch7
