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

end Griffiths.Ch7
