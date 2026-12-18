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
def hydrogenBohrEnergy (e ε₀ ħ m : ℝ) (n : ℕ) : ℝ :=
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
    (hV : V = -(coulombK e ε₀) * A) (hEn : E = hydrogenBohrEnergy e ε₀ ħ m n) :
    A = 1 / ((n : ℝ) ^ 2 * bohrRadius e ε₀ ħ m) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hV2 : V = 2 * E := by linarith
  have key : -(coulombK e ε₀) * A = 2 * hydrogenBohrEnergy e ε₀ ħ m n := by
    rw [← hEn, ← hV, hV2]
  have hk : coulombK e ε₀ ≠ 0 := by
    unfold coulombK
    exact div_ne_zero (pow_ne_zero 2 he) (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hε)
  have hA : A = -(2 * hydrogenBohrEnergy e ε₀ ħ m n) / coulombK e ε₀ := by
    field_simp
    linarith
  rw [hA]
  unfold hydrogenBohrEnergy coulombK bohrRadius
  field_simp

/-- Griffiths Eq. (4.70)/(7.43): the identity `k/a = −2 E_n n²` linking the Coulomb
constant, the Bohr radius and the Bohr energies. -/
theorem coulombK_eq_bohr (e ε₀ ħ m : ℝ) (n : ℕ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (he : e ≠ 0)
    (hε : ε₀ ≠ 0) (hn : n ≠ 0) :
    coulombK e ε₀ = -2 * hydrogenBohrEnergy e ε₀ ħ m n * (n : ℝ) ^ 2 * bohrRadius e ε₀ ħ m := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold coulombK hydrogenBohrEnergy bohrRadius
  field_simp

/-- Griffiths Problem 7.14(a) / Eq. (4.70): the Bohr energies in terms of the fine structure
constant and the rest energy, `E_n = −α² mc²/(2n²)`. -/
theorem bohrEnergy_alpha (e ε₀ ħ m c : ℝ) (n : ℕ) (hħ : ħ ≠ 0) (hc : c ≠ 0)
    (hε : ε₀ ≠ 0) (hn : n ≠ 0) :
    hydrogenBohrEnergy e ε₀ ħ m n
      = -((fineStructureConst e ε₀ ħ c) ^ 2 * (m * c ^ 2)) / (2 * (n : ℝ) ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold hydrogenBohrEnergy fineStructureConst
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
      (hydrogenBohrEnergy e ε₀ ħ m n ^ 2 + 2 * hydrogenBohrEnergy e ε₀ ħ m n * coulombK e ε₀ * A
        + coulombK e ε₀ ^ 2 * B))
    (hA : A = 1 / ((n : ℝ) ^ 2 * bohrRadius e ε₀ ħ m))
    (hB : B = 1 / (((ℓ : ℝ) + 1 / 2) * (n : ℝ) ^ 3 * bohrRadius e ε₀ ħ m ^ 2)) :
    Er = -(hydrogenBohrEnergy e ε₀ ħ m n ^ 2 / (2 * m * c ^ 2))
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

/-- The radial wave function of `ψ_321` (the hydrogen radial functions of Chapter 4; Problem 4.52):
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

/-- Squared radial function of `ψ_321`: `R_32(r)² = (16/(6561·30·a⁷)) r⁴ e^{−2r/(3a)}`
(the square of `R_32(r) = (4/(81√30)) a^{−3/2} (r/a)² e^{−r/3a}`). -/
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
`V = −k/r`, energy `E_n` and centrifugal term `ℓ(ℓ+1)ħ²/(2mr²)` (the radial equation of Chapter 4, with
`ψ = R(r) Y`). The regularity hypothesis `ContDiffOn ℝ 2 R (Ioi 0)` (a standard side condition)
makes the `deriv`s in the radial equation the classical derivatives on `(0, ∞)`; without it
Lean's junk value `deriv = 0` at non-differentiable points would allow spurious solutions. -/
def IsHydrogenRadial (e ε₀ ħ m : ℝ) (n ℓ : ℕ) (R : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 R (Ioi (0 : ℝ)) ∧
  radExp R (fun _ => 1) = 1 ∧
  ∀ r ∈ Ioi (0 : ℝ),
    -(ħ ^ 2 / (2 * m)) * (deriv (fun s : ℝ => s ^ 2 * deriv R s) r / r ^ 2)
      + (ℓ * (ℓ + 1) * ħ ^ 2 / (2 * m * r ^ 2) - coulombK e ε₀ / r) * R r
      = hydrogenBohrEnergy e ε₀ ħ m n * R r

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

/-! ## §7.3.2 Spin–orbit coupling (Eqs. 7.59–7.69; Problems 7.20, 7.21) -/

/-- Dot product of two vectors in `ℝ³` (components indexed by `Fin 3`). -/
def dot3Fin (u v : Fin 3 → ℝ) : ℝ := ∑ i, u i * v i

/-- Griffiths Eq. (7.59): the energy of a magnetic dipole `μ` in a field `B`, `H = −μ·B`. -/
def dipoleEnergy (μ B : Fin 3 → ℝ) : ℝ := -dot3Fin μ B

/-- Griffiths Eq. (7.60): `B = μ₀I/(2r)` with `I = e/T` and `L = 2πmr²/T` gives
`B = (1/4πε₀)(e/(m c² r³)) L`, using `μ₀ ε₀ c² = 1`. -/
theorem magneticField_760 {μ0 ε0 c e m r T B I L : ℝ} (hμ : μ0 * ε0 * c ^ 2 = 1)
    (hε : ε0 ≠ 0) (hc : c ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) (hT : T ≠ 0)
    (hB : B = μ0 * I / (2 * r)) (hI : I = e / T) (hL : L = 2 * Real.pi * m * r ^ 2 / T) :
    B = (1 / (4 * Real.pi * ε0)) * (e / (m * c ^ 2 * r ^ 3)) * L := by
  subst hB hI hL
  have hμ0 : μ0 = 1 / (ε0 * c ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hε (pow_ne_zero 2 hc))]
    rw [← hμ]
    ring
  rw [hμ0]
  field_simp
  ring

/-- Griffiths §7.3.2 (ring of charge): `μ = qπr²/T` and `S = 2πmr²/T`, so `μ = (q/2m) S`
(Eq. 7.61); the gyromagnetic ratio `μ/S = q/2m` does not depend on `r`. -/
theorem ring_gyromagnetic_761 {q m r T : ℝ} (hm : m ≠ 0) (hr : r ≠ 0) (hT : T ≠ 0) :
    q * Real.pi * r ^ 2 / T = (q / (2 * m)) * (2 * Real.pi * m * r ^ 2 / T) := by
  field_simp

/-- Griffiths Eq. (7.62): the electron's magnetic moment is twice the classical value,
`μ_e = 2 (q/2m) S` with `q = −e`, i.e. `μ_e = −(e/m) S`. -/
theorem electron_moment_762 (e m S : ℝ) : (2 : ℝ) * ((-e) / (2 * m)) * S = -(e / m) * S := by
  ring

/-- Griffiths Eq. (7.63) (before the Thomas factor): `H_so = −μ_e·B` with `μ_e = −(e/m)S` and
`B = (1/4πε₀)(e/(mc²r³)) L` equals `(e²/(4πε₀)) (1/(m²c²r³)) S·L`. -/
theorem spinOrbit_H_763 {e ε0 m c r : ℝ} (S L μ B : Fin 3 → ℝ) (hm : m ≠ 0) (hc : c ≠ 0)
    (hr : r ≠ 0) (hε : ε0 ≠ 0)
    (hμ : ∀ i, μ i = -(e / m) * S i)
    (hB : ∀ i, B i = (1 / (4 * Real.pi * ε0)) * (e / (m * c ^ 2 * r ^ 3)) * L i) :
    dipoleEnergy μ B
      = (e ^ 2 / (4 * Real.pi * ε0)) * (1 / (m ^ 2 * c ^ 2 * r ^ 3)) * dot3Fin S L := by
  have hsum : ∑ i, μ i * B i
      = -((e ^ 2 / (4 * Real.pi * ε0)) * (1 / (m ^ 2 * c ^ 2 * r ^ 3))) * ∑ i, S i * L i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hμ i, hB i]
    field_simp
  unfold dipoleEnergy dot3Fin
  rw [hsum]
  ring

/-- Griffiths Eq. (7.63): the Thomas precession factor `½` gives
`H'_so = (e²/8πε₀) (1/(m²c²r³)) S·L`. -/
theorem thomas_763 (e ε0 m c r : ℝ) (S L : Fin 3 → ℝ) :
    (1 / 2) * ((e ^ 2 / (4 * Real.pi * ε0)) * (1 / (m ^ 2 * c ^ 2 * r ^ 3))) * dot3Fin S L
      = (e ^ 2 / (8 * Real.pi * ε0)) * (1 / (m ^ 2 * c ^ 2 * r ^ 3)) * dot3Fin S L := by
  ring

section SpinOrbitOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The "dot product" `A·B = Σᵢ Aᵢ Bᵢ` of two vector operators. -/
def opDot (A B : Fin 3 → (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H := ∑ i, A i * B i

/-- Griffiths Eq. (7.64): the total angular momentum `J = L + S`. -/
def totalJ (L S : Fin 3 → (H →ₗ[ℂ] H)) : Fin 3 → (H →ₗ[ℂ] H) := fun i => L i + S i

/-- Griffiths Eq. (7.65) (first step): `J² = L² + S² + 2 L·S` when the components of `L` and
`S` commute (they act on different degrees of freedom). -/
theorem J2_expansion_765 (L S : Fin 3 → (H →ₗ[ℂ] H)) (hcomm : ∀ i j, L i * S j = S j * L i) :
    opDot (totalJ L S) (totalJ L S) = opDot L L + opDot S S + (2 : ℂ) • opDot L S := by
  have hsl : ∀ i, S i * L i = L i * S i := fun i => (hcomm i i).symm
  rw [two_smul ℂ]
  unfold opDot totalJ
  simp only [Fin.sum_univ_three, add_mul, mul_add, hsl]
  abel

/-- Griffiths Eq. (7.65): `L·S = ½ (J² − L² − S²)`, in the form `2 L·S = J² − L² − S²`. -/
theorem LS_from_J_765 (L S : Fin 3 → (H →ₗ[ℂ] H)) (hcomm : ∀ i j, L i * S j = S j * L i) :
    (2 : ℂ) • opDot L S = opDot (totalJ L S) (totalJ L S) - opDot L L - opDot S S := by
  rw [J2_expansion_765 L S hcomm]
  abel

/-- Griffiths Eq. (7.65) on eigenstates: if `ψ` is an eigenstate of `J²`, `L²`, `S²` with
eigenvalues `cJ, cL, cS`, then `L·S ψ = ½ (cJ − cL − cS) ψ`. -/
theorem LS_eigen_765 (L S : Fin 3 → (H →ₗ[ℂ] H)) (hcomm : ∀ i j, L i * S j = S j * L i)
    {ψ : H} {cJ cL cS : ℂ}
    (hJ : opDot (totalJ L S) (totalJ L S) ψ = cJ • ψ)
    (hL : opDot L L ψ = cL • ψ) (hS : opDot S S ψ = cS • ψ) :
    opDot L S ψ = ((cJ - cL - cS) / 2) • ψ := by
  have h := congrArg (fun T : H →ₗ[ℂ] H => T ψ) (LS_from_J_765 L S hcomm)
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, hJ, hL, hS] at h
  have h2 : (2 : ℂ) • opDot L S ψ = (cJ - cL - cS) • ψ := by
    rw [h, sub_smul, sub_smul]
  calc opDot L S ψ = (1 / 2 : ℂ) • ((2 : ℂ) • opDot L S ψ) := by
        rw [smul_smul]
        norm_num
    _ = ((cJ - cL - cS) / 2) • ψ := by
        rw [h2, smul_smul]
        congr 1
        ring

end SpinOrbitOperators

/-- Griffiths Eq. (7.65) eigenvalues: `L·S` has eigenvalues `(ħ²/2)[j(j+1) − ℓ(ℓ+1) − s(s+1)]`
with `s = 1/2`. Here the arithmetic of the coefficient. -/
theorem LS_eigenvalue_coefficient (ħ j ℓ : ℝ) :
    ((ħ : ℂ) ^ 2 * (j * (j + 1)) - (ħ : ℂ) ^ 2 * (ℓ * (ℓ + 1)) - (ħ : ℂ) ^ 2 * (3 / 4)) / 2
      = (ħ : ℂ) ^ 2 / 2 * (j * (j + 1) - ℓ * (ℓ + 1) - 3 / 4) := by
  ring

/-- Spin–orbit first-order energy (Griffiths Eq. 7.67 inputs): `E_so¹ = ⟨H'_so⟩`, with
`⟨S·L⟩ = (ħ²/2)[j(j+1) − ℓ(ℓ+1) − 3/4]` (Eq. 7.65, `s = 1/2`) and
`⟨1/r³⟩ = 1/(ℓ(ℓ+½)(ℓ+1)n³a³)` (Eq. 7.66). -/
def Eso (e ε₀ ħ m c : ℝ) (n : ℕ) (ℓ j : ℝ) : ℝ :=
  (e ^ 2 / (8 * Real.pi * ε₀)) * (1 / (m ^ 2 * c ^ 2))
    * ((ħ ^ 2 / 2) * (j * (j + 1) - ℓ * (ℓ + 1) - 3 / 4))
    * (1 / (ℓ * (ℓ + 1 / 2) * (ℓ + 1) * (n : ℝ) ^ 3 * bohrRadius e ε₀ ħ m ^ 3))

/-- Griffiths Eq. (7.67): `E_so¹ = (E_n²/mc²) · n[j(j+1) − ℓ(ℓ+1) − 3/4] / (ℓ(ℓ+½)(ℓ+1))`,
for `ℓ ≠ 0`. -/
theorem Eso_767 (e ε₀ ħ m c : ℝ) (n : ℕ) (ℓ j : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (he : e ≠ 0)
    (hε : ε₀ ≠ 0) (hc : c ≠ 0) (hn : n ≠ 0) (hℓ : ℓ ≠ 0) (_hℓ2 : ℓ + 1 / 2 ≠ 0)
    (hℓ1 : ℓ + 1 ≠ 0) :
    Eso e ε₀ ħ m c n ℓ j
      = (hydrogenBohrEnergy e ε₀ ħ m n) ^ 2 / (m * c ^ 2)
        * ((n : ℝ) * (j * (j + 1) - ℓ * (ℓ + 1) - 3 / 4) / (ℓ * (ℓ + 1 / 2) * (ℓ + 1))) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold Eso hydrogenBohrEnergy bohrRadius
  field_simp
  ring

/-- The fine-structure energy of Griffiths Eq. (7.58) (relativistic correction), written
with the Bohr energy: `E_r¹ = −(E_n²/2mc²)(4n/(ℓ+½) − 3)`. -/
def Er (e ε₀ ħ m c : ℝ) (n : ℕ) (ℓ : ℝ) : ℝ :=
  -(hydrogenBohrEnergy e ε₀ ħ m n ^ 2 / (2 * m * c ^ 2)) * (4 * (n : ℝ) / (ℓ + 1 / 2) - 3)

/-- The spin–orbit shift for `j = ℓ + ½` written in simplified form, for every real `ℓ`.
This is a formal device, not the physical spin–orbit energy: for `ℓ ≠ 0` it equals
`Eso_767` at `j = ℓ + ½` (Eq. 7.67), while at `ℓ = 0` it is the limit `ℓ → 0` of that
simplified expression (cf. Griffiths footnote 18), whereas the physical spin–orbit energy
at `ℓ = 0` is zero (`L = 0`). It stands in for the Darwin-term compensation there. -/
def esoPlus (e ε₀ ħ m c : ℝ) (n : ℕ) (ℓ : ℝ) : ℝ :=
  hydrogenBohrEnergy e ε₀ ħ m n ^ 2 / (m * c ^ 2) * ((n : ℝ) / ((ℓ + 1 / 2) * (ℓ + 1)))

/-- Griffiths Problem 7.20, case `j = ℓ + ½` (for `ℓ > 0`, from Eq. 7.67 with `ℓ ≠ 0`):
`E_r¹ + E_so¹ = (E_n²/2mc²) (3 − 4n/(j+½))`. -/
theorem fineStructure_plus_720 (e ε₀ ħ m c : ℝ) (n : ℕ) (ℓ : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (he : e ≠ 0) (hε : ε₀ ≠ 0) (hc : c ≠ 0) (hn : n ≠ 0) (hℓ : 0 < ℓ) :
    Er e ε₀ ħ m c n ℓ + Eso e ε₀ ħ m c n ℓ (ℓ + 1 / 2)
      = hydrogenBohrEnergy e ε₀ ħ m n ^ 2 / (2 * m * c ^ 2) * (3 - 4 * (n : ℝ) / (ℓ + 1)) := by
  have hℓ0 : ℓ ≠ 0 := ne_of_gt hℓ
  have hℓ2 : ℓ + 1 / 2 ≠ 0 := by linarith
  have hℓ1 : ℓ + 1 ≠ 0 := by linarith
  rw [Eso_767 e ε₀ ħ m c n ℓ (ℓ + 1 / 2) hħ hm he hε hc hn hℓ0 hℓ2 hℓ1]
  have hX : (ℓ + 1 / 2) * ((ℓ + 1 / 2) + 1) - ℓ * (ℓ + 1) - 3 / 4 = ℓ := by ring
  rw [hX]
  unfold Er
  have hm' : m ≠ 0 := hm
  field_simp
  ring

/-- Griffiths Problem 7.20, case `j = ℓ − ½` (for `ℓ ≥ 1`): `E_r¹ + E_so¹ = (E_n²/2mc²)
(3 − 4n/(j+½))` with `j + ½ = ℓ`. -/
theorem fineStructure_minus_720 (e ε₀ ħ m c : ℝ) (n : ℕ) (ℓ : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (he : e ≠ 0) (hε : ε₀ ≠ 0) (hc : c ≠ 0) (hn : n ≠ 0) (hℓ : 1 ≤ ℓ) :
    Er e ε₀ ħ m c n ℓ + Eso e ε₀ ħ m c n ℓ (ℓ - 1 / 2)
      = hydrogenBohrEnergy e ε₀ ħ m n ^ 2 / (2 * m * c ^ 2) * (3 - 4 * (n : ℝ) / ℓ) := by
  have hℓ0 : ℓ ≠ 0 := by linarith
  have hℓ2 : ℓ + 1 / 2 ≠ 0 := by linarith
  have hℓ1 : ℓ + 1 ≠ 0 := by linarith
  rw [Eso_767 e ε₀ ħ m c n ℓ (ℓ - 1 / 2) hħ hm he hε hc hn hℓ0 hℓ2 hℓ1]
  have hX : (ℓ - 1 / 2) * ((ℓ - 1 / 2) + 1) - ℓ * (ℓ + 1) - 3 / 4 = -(ℓ + 1) := by ring
  rw [hX]
  unfold Er
  have hℓ' : ℓ ≠ 0 := hℓ0
  field_simp
  ring

/-- Griffiths Eq. (7.68) for `j = ℓ + ½` with the simplified spin–orbit term `esoPlus`,
for all `ℓ ≥ 0`. For `ℓ = 0` the statement holds only by the definition of `esoPlus`
(the formal `ℓ → 0` limit); the physical spin–orbit term vanishes there. -/
theorem fineStructure_plus_all_768 (e ε₀ ħ m c : ℝ) (n : ℕ) (ℓ : ℝ) (hm : m ≠ 0) (hc : c ≠ 0)
    (hℓ : 0 ≤ ℓ) :
    Er e ε₀ ħ m c n ℓ + esoPlus e ε₀ ħ m c n ℓ
      = hydrogenBohrEnergy e ε₀ ħ m n ^ 2 / (2 * m * c ^ 2) * (3 - 4 * (n : ℝ) / (ℓ + 1)) := by
  have hA : ℓ + 1 / 2 ≠ 0 := by linarith
  have hB : ℓ + 1 ≠ 0 := by linarith
  unfold Er esoPlus
  field_simp
  ring

/-- Griffiths Eq. (7.68): the complete fine-structure correction `E_fs¹ = E_r¹ + E_so¹` equals
`(E_n²/2mc²)(3 − 4n/(j+½))` for the branch `j = ℓ + ½` (this theorem only). The branch
`j = ℓ − ½` is `fineStructure_minus_720`; that both branches give the same value for the same
`j` is `fineStructure_same_j_degenerate`. -/
theorem fineStructure_plus_768_in_j (e ε₀ ħ m c : ℝ) (n : ℕ) (ℓ : ℝ) (hm : m ≠ 0)
    (hc : c ≠ 0) (hℓ : 0 ≤ ℓ) :
    Er e ε₀ ħ m c n ℓ + esoPlus e ε₀ ħ m c n ℓ
      = hydrogenBohrEnergy e ε₀ ħ m n ^ 2 / (2 * m * c ^ 2) * (3 - 4 * (n : ℝ) / ((ℓ + 1 / 2) + 1 / 2)) := by
  have h := fineStructure_plus_all_768 e ε₀ ħ m c n ℓ hm hc hℓ
  have hh : (ℓ + 1 / 2) + 1 / 2 = ℓ + 1 := by ring
  rw [hh]
  exact h

/-- Degeneracy in `j` (Griffiths Eq. 7.68, the content of the `j`-dependence): the level with
`j = ℓ + ½` (orbital `ℓ`) and the level with `j = (ℓ+1) − ½ = ℓ + ½` (orbital `ℓ + 1`) have
the same fine-structure energy, for every `ℓ ≥ 0`. The left side uses `esoPlus` (see its
docstring for `ℓ = 0`); the right side uses the physical spin–orbit term `Eso` at `j = ℓ + ½`
for orbital `ℓ + 1`. Both sides equal `(E_n²/2mc²)(3 − 4n/(ℓ+1))`. -/
theorem fineStructure_same_j_degenerate (e ε₀ ħ m c : ℝ) (n : ℕ) (ℓ : ℝ) (hħ : ħ ≠ 0)
    (hm : m ≠ 0) (he : e ≠ 0) (hε : ε₀ ≠ 0) (hc : c ≠ 0) (hn : n ≠ 0) (hℓ : 0 ≤ ℓ) :
    Er e ε₀ ħ m c n ℓ + esoPlus e ε₀ ħ m c n ℓ
      = Er e ε₀ ħ m c n (ℓ + 1) + Eso e ε₀ ħ m c n (ℓ + 1) (ℓ + 1 / 2) := by
  have h1 := fineStructure_plus_all_768 e ε₀ ħ m c n ℓ hm hc hℓ
  have h2 := fineStructure_minus_720 e ε₀ ħ m c n (ℓ + 1) hħ hm he hε hc hn (by linarith)
  have hj : ℓ + 1 - 1 / 2 = ℓ + 1 / 2 := by ring
  rw [hj] at h2
  linarith

/-- Griffiths Eq. (7.69): the energy levels of hydrogen including fine structure,
`E_nj = E_n [1 + (α²/n²)(n/(j+½) − 3/4)]` with `E_n = −α²mc²/(2n²)`, written in terms of
`α` and `mc²`. -/
theorem fineStructure_769 (α mc2 : ℝ) (n : ℕ) (j : ℝ) (hmc : mc2 ≠ 0) (hn : n ≠ 0)
    (_hj : j + 1 / 2 ≠ 0) :
    (-(α ^ 2 * mc2) / (2 * (n : ℝ) ^ 2))
        + ((-(α ^ 2 * mc2) / (2 * (n : ℝ) ^ 2)) ^ 2 / (2 * mc2)) * (3 - 4 * (n : ℝ) / (j + 1 / 2))
      = -(α ^ 2 * mc2) / (2 * (n : ℝ) ^ 2)
        * (1 + (α ^ 2 / (n : ℝ) ^ 2) * ((n : ℝ) / (j + 1 / 2) - 3 / 4)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  ring

/-! ## Problem 7.21: the Balmer line `n = 3 → 2` -/

/-- Fine-structure shift of level `(n, j)` in units of `α⁴mc²`: `(3 − 4n/(j+½))/(8n⁴)`, from
`E_fs = (E_n²/2mc²)(3 − 4n/(j+½))` and `E_n = −α²mc²/(2n²)`. -/
def fsCoeff (n : ℕ) (j : ℝ) : ℝ := (3 - 4 * (n : ℝ) / (j + 1 / 2)) / (8 * (n : ℝ) ^ 4)

/-- Problem 7.21 (exact values): the fine-structure coefficients of the `n = 3` and `n = 2`
levels, `E_fs = α⁴mc² · fsCoeff`, in the form needed for the transitions: `j = 1/2, 3/2, 5/2`
for `n = 3` and `j = 1/2, 3/2` for `n = 2`. -/
theorem fsCoeff_values :
    fsCoeff 3 (1 / 2) = -1 / 72 ∧ fsCoeff 3 (3 / 2) = -1 / 216 ∧ fsCoeff 3 (5 / 2) = -1 / 648 ∧
    fsCoeff 2 (1 / 2) = -5 / 128 ∧ fsCoeff 2 (3 / 2) = -1 / 128 := by
  unfold fsCoeff
  norm_num

/-- Problem 7.21 (selection rule `Δj = 0, ±1`): the five allowed transitions
`n=3, j → n=2, j'` with `j, j'` in the lists above; their fine-structure contributions to the
photon energy, in units of `α⁴mc²`, are `fsCoeff 3 j − fsCoeff 2 j'`. The transitions in order
of increasing photon energy are
`(j,j') = (1/2,3/2), (3/2,3/2), (5/2,3/2), (1/2,1/2), (3/2,1/2)`. -/
theorem balmer_lines_ordering :
    fsCoeff 3 (1 / 2) - fsCoeff 2 (3 / 2) < fsCoeff 3 (3 / 2) - fsCoeff 2 (3 / 2) ∧
    fsCoeff 3 (3 / 2) - fsCoeff 2 (3 / 2) < fsCoeff 3 (5 / 2) - fsCoeff 2 (3 / 2) ∧
    fsCoeff 3 (5 / 2) - fsCoeff 2 (3 / 2) < fsCoeff 3 (1 / 2) - fsCoeff 2 (1 / 2) ∧
    fsCoeff 3 (1 / 2) - fsCoeff 2 (1 / 2) < fsCoeff 3 (3 / 2) - fsCoeff 2 (1 / 2) := by
  unfold fsCoeff
  norm_num

/-- Problem 7.21 (spacings): the differences between adjacent transition energies of
`balmer_lines_ordering`, in units of `α⁴mc²`, are `1/108, 1/324, 49/2592, 1/108`
(the Hz conversions with `α⁴mc²/h ≈ 3.50·10¹¹ Hz` are numerical and not formalised). -/
theorem balmer_fs_spacings :
    (fsCoeff 3 (3 / 2) - fsCoeff 2 (3 / 2)) - (fsCoeff 3 (1 / 2) - fsCoeff 2 (3 / 2)) = 1 / 108 ∧
    (fsCoeff 3 (5 / 2) - fsCoeff 2 (3 / 2)) - (fsCoeff 3 (3 / 2) - fsCoeff 2 (3 / 2)) = 1 / 324 ∧
    (fsCoeff 3 (1 / 2) - fsCoeff 2 (1 / 2)) - (fsCoeff 3 (5 / 2) - fsCoeff 2 (3 / 2))
      = 49 / 2592 ∧
    (fsCoeff 3 (3 / 2) - fsCoeff 2 (1 / 2)) - (fsCoeff 3 (1 / 2) - fsCoeff 2 (1 / 2)) = 1 / 108 := by
  unfold fsCoeff
  norm_num

/-- Problem 7.21 (Bohr part): the red Balmer line `E_3 − E_2 = 13.6 eV (1/4 − 1/9)`,
i.e. `5/36` of the Rydberg energy `13.6 eV`. -/
theorem balmer_bohr_energy :
    (-(13.6 : ℝ) / 3 ^ 2) - (-(13.6 : ℝ) / 2 ^ 2) = 13.6 * (5 / 36) := by
  norm_num

/-! ## Problem 7.22 (exact Dirac formula) and Problem 7.17 (statements) -/

/-- Griffiths Problem 7.22: the exact (Dirac) fine-structure energy
`E_nj = mc² { [1 + (α/(n − (j+½) + √((j+½)² − α²)))²]^{−1/2} − 1 }`, with `δ = j + ½`. -/
def diracEnergy (mc2 α : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  mc2 * ((1 + (α / ((n : ℝ) - δ + Real.sqrt (δ ^ 2 - α ^ 2))) ^ 2) ^ (-(1 / 2 : ℝ)) - 1)

/-- Griffiths Problem 7.22, the claim to be checked (statement only): expanding the exact
Dirac energy to order `α⁴` gives the fine-structure formula (7.69),
`E_nj ≈ −(α²mc²/2n²)[1 + (α²/n²)(n/(j+½) − 3/4)]`. The difference of the two sides is
`O(α⁶)`, so `(exact − (7.69))/α⁴ → 0` as `α → 0`. -/
def dirac_expansion_statement : Prop :=
  ∀ (mc2 : ℝ) (n : ℕ) (δ : ℝ), 0 < mc2 → 1 ≤ n → 0 < δ → δ ≤ (n : ℝ) →
    Filter.Tendsto
      (fun α : ℝ => (diracEnergy mc2 α n δ
        - (-(α ^ 2 * mc2) / (2 * (n : ℝ) ^ 2))
          * (1 + (α ^ 2 / (n : ℝ) ^ 2) * ((n : ℝ) / δ - 3 / 4))) / α ^ 4)
      (nhdsWithin 0 {0}ᶜ) (nhds 0)

/-- Griffiths Problem 7.17 (statement only): for a one-dimensional harmonic oscillator
eigenstate `ψ_n` (normalized, `E_n = (n + ½)ħω`), the expectation value of `p⁴` is
`⟨p⁴⟩ = (3/4)(2n² + 2n + 1)(mħω)²`, so the lowest-order relativistic correction
`E_r¹ = −⟨p⁴⟩/(8m³c²)` is `−(3ħ²ω²/32mc²)(2n² + 2n + 1)`. The smoothness hypothesis
`ContDiff ℝ ∞ ψ` makes the iterated `deriv`s in `p̂⁴` classical. The proof needs Hermite-function
moments or ladder operators and is not formalised here. -/
def sho_p4_statement : Prop :=
  ∀ (ħ m ω : ℝ) (n : ℕ) (ψ : ℝ → ℂ), 0 < ħ → 0 < m → 0 < ω → ContDiff ℝ (⊤ : ℕ∞) ψ →
    Quantum.TISE ħ m (fun x => m * ω ^ 2 * x ^ 2 / 2) ψ ((n + 1 / 2) * ħ * ω) →
    Quantum.l2inner ψ ψ = 1 →
    Quantum.l2inner ψ
        (Quantum.pOp ħ (Quantum.pOp ħ (Quantum.pOp ħ (Quantum.pOp ħ ψ))))
      = (3 / 4) * (2 * (n : ℂ) ^ 2 + 2 * n + 1) * ((m : ℂ) * ħ * ω) ^ 2

/-! ## Problem 7.18: hermiticity of `p̂²` on radial functions -/

/-- Radial part of `p̂²` for `ℓ = 0` states: `p̂² = −ħ² (1/r²) d/dr (r² d/dr)` (Griffiths
Problem 7.18, Eq. 4.13). -/
def radP2 (ħ : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(ħ ^ 2) * (deriv (fun s : ℝ => s ^ 2 * deriv g s) r / r ^ 2)

/-- Griffiths Problem 7.18 (integration by parts): Green's identity for the radial operator
`(r² g')'` on `[a, b]`:
`∫ f (r²g')' − ∫ g (r²f')' = [r²(f g' − g f')]_a^b`. -/
theorem radial_green_718 {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (a b : ℝ) :
    (∫ r in a..b, f r * deriv (fun s : ℝ => s ^ 2 * deriv g s) r)
      - (∫ r in a..b, g r * deriv (fun s : ℝ => s ^ 2 * deriv f s) r)
      = b ^ 2 * (f b * deriv g b - g b * deriv f b)
        - a ^ 2 * (f a * deriv g a - g a * deriv f a) := by
  have hdg : ContDiff ℝ 1 (deriv g) := hg.deriv' (n := 1)
  have hdf : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  have hWg : ContDiff ℝ 1 (fun s : ℝ => s ^ 2 * deriv g s) := (contDiff_id.pow 2).mul hdg
  have hWf : ContDiff ℝ 1 (fun s : ℝ => s ^ 2 * deriv f s) := (contDiff_id.pow 2).mul hdf
  have hf1 : ∀ x ∈ uIcc a b, HasDerivAt f (deriv f x) x := fun x _ =>
    ((hf.differentiable (by norm_num)) x).hasDerivAt
  have hg1 : ∀ x ∈ uIcc a b, HasDerivAt g (deriv g x) x := fun x _ =>
    ((hg.differentiable (by norm_num)) x).hasDerivAt
  have hWg1 : ∀ x ∈ uIcc a b, HasDerivAt (fun s : ℝ => s ^ 2 * deriv g s)
      (deriv (fun s : ℝ => s ^ 2 * deriv g s) x) x := fun x _ =>
    ((hWg.differentiable (by norm_num)) x).hasDerivAt
  have hWf1 : ∀ x ∈ uIcc a b, HasDerivAt (fun s : ℝ => s ^ 2 * deriv f s)
      (deriv (fun s : ℝ => s ^ 2 * deriv f s) x) x := fun x _ =>
    ((hWf.differentiable (by norm_num)) x).hasDerivAt
  have hi1 : IntervalIntegrable (deriv f) MeasureTheory.volume a b :=
    (hdf.continuous).intervalIntegrable a b
  have hi2 : IntervalIntegrable (deriv g) MeasureTheory.volume a b :=
    (hdg.continuous).intervalIntegrable a b
  have hi3 : IntervalIntegrable (deriv (fun s : ℝ => s ^ 2 * deriv g s)) MeasureTheory.volume a b :=
    (hWg.continuous_deriv (by norm_num)).intervalIntegrable a b
  have hi4 : IntervalIntegrable (deriv (fun s : ℝ => s ^ 2 * deriv f s)) MeasureTheory.volume a b :=
    (hWf.continuous_deriv (by norm_num)).intervalIntegrable a b
  have e1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf1 hWg1 hi1 hi3
  have e2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg1 hWf1 hi2 hi4
  have e3 : (∫ x in a..b, deriv f x * (x ^ 2 * deriv g x))
      = ∫ x in a..b, deriv g x * (x ^ 2 * deriv f x) := by
    congr 1
    funext x
    ring
  linear_combination e1 - e2 - e3

/-- The boundary term `r² (f g' − g f')` vanishes at the origin for `C¹` functions:
`r² (f g' − g f') → 0` as `r → 0⁺` (Griffiths Problem 7.18, "the boundary term vanishes"). -/
theorem radial_boundary_zero {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Filter.Tendsto (fun r : ℝ => r ^ 2 * (f r * deriv g r - g r * deriv f r))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hc : Continuous (fun r : ℝ => f r * deriv g r - g r * deriv f r) :=
    (hf.continuous.mul (hg.continuous_deriv le_rfl)).sub (hg.continuous.mul (hf.continuous_deriv le_rfl))
  have ht : Filter.Tendsto (fun r : ℝ => r ^ 2 * (f r * deriv g r - g r * deriv f r))
      (nhds 0) (nhds (0 ^ 2 * (f 0 * deriv g 0 - g 0 * deriv f 0))) :=
    ((continuous_pow 2).tendsto 0).mul (hc.tendsto 0)
  simp only [zero_pow two_ne_zero, zero_mul] at ht
  exact ht.mono_left nhdsWithin_le_nhds

/-- Griffiths Problem 7.18(a) for the two `ℓ = 0` states `ψ_100` and `ψ_200`
(radial functions `R_10`, `R_20`): the boundary term `r²(R_10 R_20' − R_20 R_10')` vanishes at
the origin, so the integration by parts of `p̂²` produces no surface term there. -/
theorem R10_R20_boundary_zero {a : ℝ} :
    Filter.Tendsto
      (fun r : ℝ => r ^ 2 * (R10 a r * deriv (R20 a) r - R20 a r * deriv (R10 a) r))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h10 : ContDiff ℝ 1 (R10 a) := by
    unfold R10
    fun_prop
  have h20 : ContDiff ℝ 1 (R20 a) := by
    unfold R20
    fun_prop
  exact radial_boundary_zero h10 h20

/-- Griffiths Problem 7.18 (hermiticity of `p̂²` on radial functions, finite interval):
with the `4πr²` measure of the `ℓ = 0` radial integrals of Chapter 4,
`∫ 4πr² f (p̂²g) − ∫ 4πr² (p̂²f) g = −4πħ² [r²(fg' − gf')]_a^b` for `0 < a ≤ b`. -/
theorem radial_p2_hermitian_718 (ħ : ℝ) {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ r in a..b, 4 * Real.pi * r ^ 2 * (f r * radP2 ħ g r))
      - (∫ r in a..b, 4 * Real.pi * r ^ 2 * (radP2 ħ f r * g r))
      = -(4 * Real.pi * ħ ^ 2) * (b ^ 2 * (f b * deriv g b - g b * deriv f b)
        - a ^ 2 * (f a * deriv g a - g a * deriv f a)) := by
  have hpos : ∀ x ∈ uIcc a b, x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact ne_of_gt (lt_of_lt_of_le ha hx.1)
  have e1 : (∫ r in a..b, 4 * Real.pi * r ^ 2 * (f r * radP2 ħ g r))
      = -(4 * Real.pi * ħ ^ 2) * ∫ r in a..b, f r * deriv (fun s : ℝ => s ^ 2 * deriv g s) r := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 := hpos x hx
    simp only [radP2]
    field_simp
  have e2 : (∫ r in a..b, 4 * Real.pi * r ^ 2 * (radP2 ħ f r * g r))
      = -(4 * Real.pi * ħ ^ 2) * ∫ r in a..b, g r * deriv (fun s : ℝ => s ^ 2 * deriv f s) r := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 := hpos x hx
    simp only [radP2]
    field_simp
  rw [e1, e2, ← mul_sub, radial_green_718 hf hg a b]

/-! ## Problem 7.18(b): the fourth power `p̂⁴` (radial, away from the origin) -/

/-- Radial Laplacian on real radial functions, `(1/r²) d/dr (r² df/dr)` (Griffiths Eq. 4.13). -/
def radLapR (f : ℝ → ℝ) (r : ℝ) : ℝ := deriv (fun s : ℝ => s ^ 2 * deriv f s) r / r ^ 2

/-- Griffiths Problem 7.18(b), the part of `∇⁴ e^{−kr} = (−4k³/r + k⁴) e^{−kr} + 8πk δ³(r)`
away from the origin: for `r > 0`, `(radial ∇²)² e^{−kr} = (k⁴ − 4k³/r) e^{−kr}`. (The
`δ³(r)` term is supported at the origin and is not formalised; it is a distributional
statement.) -/
theorem laplacian_sq_exp_718 {k r : ℝ} (hr : 0 < r) :
    radLapR (radLapR (fun s => Real.exp (-k * s))) r
      = (k ^ 4 - 4 * k ^ 3 / r) * Real.exp (-k * r) := by
  have hF : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-k * t)) (Real.exp (-k * s) * (-k)) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => -k * t) (-k) s := by
      simpa using (hasDerivAt_id s).const_mul (-k)
    exact h1.exp
  have hdF : ∀ s : ℝ, deriv (fun t : ℝ => Real.exp (-k * t)) s = Real.exp (-k * s) * (-k) :=
    fun s => (hF s).deriv
  -- first application: radLapR F = (k² − 2k/s) e^{−ks} for s > 0
  have L1 : ∀ s : ℝ, 0 < s →
      radLapR (fun t : ℝ => Real.exp (-k * t)) s = (k ^ 2 - 2 * k / s) * Real.exp (-k * s) := by
    intro s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hfun : (fun t : ℝ => t ^ 2 * deriv (fun u : ℝ => Real.exp (-k * u)) t)
        = fun t : ℝ => (-k * t ^ 2) * Real.exp (-k * t) := by
      funext t
      rw [hdF t]
      ring
    have hd : HasDerivAt (fun t : ℝ => t ^ 2 * deriv (fun u : ℝ => Real.exp (-k * u)) t)
        ((k ^ 2 * s ^ 2 - 2 * k * s) * Real.exp (-k * s)) s := by
      rw [hfun]
      have h2 : HasDerivAt (fun t : ℝ => -k * t ^ 2) (-k * (2 * s)) s := by
        simpa using (hasDerivAt_pow 2 s).const_mul (-k)
      have h3 := h2.mul (hF s)
      convert h3 using 1
      ring
    unfold radLapR
    rw [hd.deriv]
    field_simp
  -- derivative of H(s) = (k² − 2k/s) e^{−ks} for s > 0
  have hH : ∀ s : ℝ, 0 < s → HasDerivAt (fun t : ℝ => (k ^ 2 - 2 * k / t) * Real.exp (-k * t))
      ((2 * k / s ^ 2 - k ^ 3 + 2 * k ^ 2 / s) * Real.exp (-k * s)) s := by
    intro s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have h4 : HasDerivAt (fun t : ℝ => k ^ 2 - 2 * k / t) (2 * k / s ^ 2) s := by
      have h5 := ((hasDerivAt_inv hs0).const_mul (2 * k)).const_sub (k ^ 2)
      convert h5 using 1
      · funext t
        ring
      · field_simp
    have h6 := h4.mul (hF s)
    convert h6 using 1
    field_simp
    ring
  -- radLapR F agrees with H on (0, ∞)
  have hG : (fun t : ℝ => radLapR (fun u : ℝ => Real.exp (-k * u)) t)
      =ᶠ[nhds r] fun t : ℝ => (k ^ 2 - 2 * k / t) * Real.exp (-k * t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact L1 t ht
  have hGd := hG.deriv
  have hGG : (fun t : ℝ => t ^ 2 * deriv (fun u : ℝ => radLapR (fun v : ℝ => Real.exp (-k * v)) u) t)
      =ᶠ[nhds r] fun t : ℝ => t ^ 2 * deriv (fun u : ℝ => (k ^ 2 - 2 * k / u) * Real.exp (-k * u)) t := by
    filter_upwards [hGd] with t ht
    rw [ht]
  have hval1 : deriv (fun t : ℝ => t ^ 2 * deriv (fun u : ℝ => radLapR (fun v : ℝ => Real.exp (-k * v)) u) t) r
      = deriv (fun t : ℝ => t ^ 2 * deriv (fun u : ℝ => (k ^ 2 - 2 * k / u) * Real.exp (-k * u)) t) r :=
    hGG.deriv_eq
  -- second derivative: s² H'(s) = e^{−ks} (2k − k³s² + 2k²s) for s > 0
  have hQ : (fun t : ℝ => t ^ 2 * deriv (fun u : ℝ => (k ^ 2 - 2 * k / u) * Real.exp (-k * u)) t)
      =ᶠ[nhds r] fun t : ℝ => Real.exp (-k * t) * (2 * k - k ^ 3 * t ^ 2 + 2 * k ^ 2 * t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    rw [(hH t ht).deriv]
    field_simp
  have hQd : deriv (fun t : ℝ => t ^ 2 * deriv (fun u : ℝ => (k ^ 2 - 2 * k / u) * Real.exp (-k * u)) t) r
      = deriv (fun t : ℝ => Real.exp (-k * t) * (2 * k - k ^ 3 * t ^ 2 + 2 * k ^ 2 * t)) r :=
    hQ.deriv_eq
  have hQ' : HasDerivAt (fun t : ℝ => Real.exp (-k * t) * (2 * k - k ^ 3 * t ^ 2 + 2 * k ^ 2 * t))
      (Real.exp (-k * r) * (k ^ 4 * r ^ 2 - 4 * k ^ 3 * r)) r := by
    have a1 : HasDerivAt (fun t : ℝ => 2 * k - k ^ 3 * t ^ 2) (-(k ^ 3 * (2 * r))) r := by
      have h := ((hasDerivAt_pow 2 r).const_mul (k ^ 3)).const_sub (2 * k)
      convert h using 1
      norm_num
    have a2 : HasDerivAt (fun t : ℝ => 2 * k ^ 2 * t) (2 * k ^ 2) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * k ^ 2)
    have hp : HasDerivAt (fun t : ℝ => 2 * k - k ^ 3 * t ^ 2 + 2 * k ^ 2 * t)
        (-(k ^ 3 * (2 * r)) + 2 * k ^ 2) r := a1.add a2
    have hm := (hF r).mul hp
    convert hm using 1
    ring
  rw [show radLapR (radLapR (fun s => Real.exp (-k * s))) r
      = deriv (fun s : ℝ => s ^ 2 * deriv (fun t : ℝ => radLapR (fun u : ℝ => Real.exp (-k * u)) t) s) r
        / r ^ 2 from rfl]
  rw [hval1, hQd, hQ'.deriv]
  field_simp

/-! ## Problem 7.19: commutators of `L·S` -/

/-- Angular momentum relations for vector operators `L`, `S` on `H` (Griffiths Eqs. 4.99,
4.134): `[L_i, L_j] = iħ ε_{ijk} L_k` and `[S_i, S_j] = iħ ε_{ijk} S_k`, with `[L_i, S_j] = 0`.
Written out for the three independent pairs. -/
def AngMomRelations (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ħ : ℝ)
    (L S : Fin 3 → (H →ₗ[ℂ] H)) : Prop :=
  ⁅L 0, L 1⁆ = (Complex.I * ħ) • L 2 ∧ ⁅L 1, L 2⁆ = (Complex.I * ħ) • L 0 ∧
    ⁅L 2, L 0⁆ = (Complex.I * ħ) • L 1 ∧
  ⁅S 0, S 1⁆ = (Complex.I * ħ) • S 2 ∧ ⁅S 1, S 2⁆ = (Complex.I * ħ) • S 0 ∧
    ⁅S 2, S 0⁆ = (Complex.I * ħ) • S 1 ∧
  ∀ i j, ⁅L i, S j⁆ = 0

/-! Helper identities for the Lie bracket on endomorphisms (`Ring.lie_def`). -/

theorem lie_skew_r {R : Type*} [Ring R] (a b : R) : ⁅a, b⁆ = -⁅b, a⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

theorem lie_add_r {R : Type*} [Ring R] (a b c : R) : ⁅a, b + c⁆ = ⁅a, b⁆ + ⁅a, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

theorem add_lie_r {R : Type*} [Ring R] (a b c : R) : ⁅a + b, c⁆ = ⁅a, c⁆ + ⁅b, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

theorem lie_self_r {R : Type*} [Ring R] (a : R) : ⁅a, a⁆ = 0 := by
  simp only [Ring.lie_def, sub_self]

theorem lie_mul_left_gen {R : Type*} [Ring R] (a b c : R) :
    ⁅a * b, c⁆ = a * ⁅b, c⁆ + ⁅a, c⁆ * b := by
  simp only [Ring.lie_def]; noncomm_ring

theorem lie_mul_right_gen {R : Type*} [Ring R] (a b c : R) :
    ⁅a, b * c⁆ = b * ⁅a, c⁆ + ⁅a, b⁆ * c := by
  simp only [Ring.lie_def]; noncomm_ring

/-- Griffiths Problem 7.19: with the angular momentum relations, the commutators of `L·S` with
`L`, `S`, `J`, `L²`, `S²`, `J²` are
(a) `[L·S, L_k] = iħ (L×S)_k`, (b) `[L·S, S_k] = iħ (S×L)_k`, (c) `[L·S, J_k] = 0`,
(d) `[L·S, L²] = 0`, (e) `[L·S, S²] = 0`, (f) `[L·S, J²] = 0`. Here
`(A×B)_k = A_{k+1} B_{k+2} − A_{k+2} B_{k+1}` (indices mod 3). Proved from the commutation
relations by a noncommutative-ring computation: the Leibniz rule for brackets, normal ordering
with `S` to the right of `L` (`L`, `S` commute), and formal cancellation. -/
theorem problem719 (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ħ : ℝ)
    (L S : Fin 3 → (H →ₗ[ℂ] H)) (h : AngMomRelations H ħ L S) :
    (∀ k : Fin 3, ⁅opDot L S, L k⁆ = (Complex.I * ħ) •
        (L (k + 1) * S (k + 2) - L (k + 2) * S (k + 1))) ∧
    (∀ k : Fin 3, ⁅opDot L S, S k⁆ = (Complex.I * ħ) •
        (S (k + 1) * L (k + 2) - S (k + 2) * L (k + 1))) ∧
    (∀ k : Fin 3, ⁅opDot L S, L k + S k⁆ = 0) ∧
    ⁅opDot L S, opDot L L⁆ = 0 ∧
    ⁅opDot L S, opDot S S⁆ = 0 ∧
    ⁅opDot L S, opDot (totalJ L S) (totalJ L S)⁆ = 0 := by
  obtain ⟨hL01, hL12, hL20, hS01, hS12, hS20, hLS⟩ := h
  have hcomm : ∀ i j, L i * S j = S j * L i := fun i j => by
    have h1 := hLS i j
    rw [Ring.lie_def, sub_eq_zero] at h1
    exact h1
  have hSL : ∀ i j, ⁅S j, L i⁆ = 0 := fun i j => by
    have h1 := lie_skew_r (S j) (L i)
    rw [hLS i j, neg_zero] at h1
    exact h1
  have hnorm : ∀ i j x, S j * (L i * x) = L i * (S j * x) := fun i j x => by
    rw [← mul_assoc, ← hcomm, mul_assoc]
  have e01 : ⁅L 1, L 0⁆ = -((Complex.I * ħ) • L 2) := by rw [lie_skew_r, hL01]
  have e12 : ⁅L 2, L 1⁆ = -((Complex.I * ħ) • L 0) := by rw [lie_skew_r, hL12]
  have e20 : ⁅L 0, L 2⁆ = -((Complex.I * ħ) • L 1) := by rw [lie_skew_r, hL20]
  have f01 : ⁅S 1, S 0⁆ = -((Complex.I * ħ) • S 2) := by rw [lie_skew_r, hS01]
  have f12 : ⁅S 2, S 1⁆ = -((Complex.I * ħ) • S 0) := by rw [lie_skew_r, hS12]
  have f20 : ⁅S 0, S 2⁆ = -((Complex.I * ħ) • S 1) := by rw [lie_skew_r, hS20]
  have pa0 : ⁅opDot L S, L 0⁆ = (Complex.I * ħ) • (L 1 * S 2 - L 2 * S 1) := by
    simp only [opDot, Fin.sum_univ_three, add_lie_r, lie_add_r, lie_mul_left_gen, hSL,
      lie_self_r, hL01, e01, hL20, mul_zero, zero_mul, zero_add, add_zero, smul_mul_assoc,
      neg_mul]
    module
  have pa1 : ⁅opDot L S, L 1⁆ = (Complex.I * ħ) • (L 2 * S 0 - L 0 * S 2) := by
    simp only [opDot, Fin.sum_univ_three, add_lie_r, lie_add_r, lie_mul_left_gen, hSL,
      lie_self_r, hL12, e12, hL01, mul_zero, zero_mul, zero_add, add_zero, smul_mul_assoc,
      neg_mul]
    module
  have pa2 : ⁅opDot L S, L 2⁆ = (Complex.I * ħ) • (L 0 * S 1 - L 1 * S 0) := by
    simp only [opDot, Fin.sum_univ_three, add_lie_r, lie_add_r, lie_mul_left_gen, hSL,
      lie_self_r, hL20, e20, hL12, mul_zero, zero_mul, zero_add, add_zero, smul_mul_assoc,
      neg_mul]
    module
  have pa : ∀ k : Fin 3, ⁅opDot L S, L k⁆ = (Complex.I * ħ) •
      (L (k + 1) * S (k + 2) - L (k + 2) * S (k + 1)) := by
    intro k
    fin_cases k
    exacts [pa0, pa1, pa2]
  have pb0 : ⁅opDot L S, S 0⁆ = (Complex.I * ħ) • (S 1 * L 2 - S 2 * L 1) := by
    simp only [opDot, Fin.sum_univ_three, add_lie_r, lie_add_r, lie_mul_left_gen, hLS,
      lie_self_r, hS01, f01, hS20, mul_zero, zero_mul, zero_add, add_zero, smul_mul_assoc,
      neg_mul, mul_neg, mul_smul_comm, ← hcomm]
    module
  have pb1 : ⁅opDot L S, S 1⁆ = (Complex.I * ħ) • (S 2 * L 0 - S 0 * L 2) := by
    simp only [opDot, Fin.sum_univ_three, add_lie_r, lie_add_r, lie_mul_left_gen, hLS,
      lie_self_r, hS12, f12, hS01, mul_zero, zero_mul, zero_add, add_zero, smul_mul_assoc,
      neg_mul, mul_neg, mul_smul_comm, ← hcomm]
    module
  have pb2 : ⁅opDot L S, S 2⁆ = (Complex.I * ħ) • (S 0 * L 1 - S 1 * L 0) := by
    simp only [opDot, Fin.sum_univ_three, add_lie_r, lie_add_r, lie_mul_left_gen, hLS,
      lie_self_r, hS20, f20, hS12, mul_zero, zero_mul, zero_add, add_zero, smul_mul_assoc,
      neg_mul, mul_neg, mul_smul_comm, ← hcomm]
    module
  have pb : ∀ k : Fin 3, ⁅opDot L S, S k⁆ = (Complex.I * ħ) •
      (S (k + 1) * L (k + 2) - S (k + 2) * L (k + 1)) := by
    intro k
    fin_cases k
    exacts [pb0, pb1, pb2]
  have pc : ∀ k : Fin 3, ⁅opDot L S, L k + S k⁆ = 0 := by
    intro k
    rw [lie_add_r, pa k, pb k]
    simp only [← hcomm]
    module
  have pd : ⁅opDot L S, opDot L L⁆ = 0 := by
    rw [show opDot L L = L 0 * L 0 + L 1 * L 1 + L 2 * L 2 by
      simp [opDot, Fin.sum_univ_three]]
    simp only [lie_add_r, lie_mul_right_gen, pa0, pa1, pa2,
      mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub,
      mul_assoc, hnorm, ← hcomm]
    module
  have pe : ⁅opDot L S, opDot S S⁆ = 0 := by
    rw [show opDot S S = S 0 * S 0 + S 1 * S 1 + S 2 * S 2 by
      simp [opDot, Fin.sum_univ_three]]
    simp only [lie_add_r, lie_mul_right_gen, pb0, pb1, pb2,
      mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub,
      mul_assoc, hnorm, ← hcomm]
    module
  have pf : ⁅opDot L S, opDot (totalJ L S) (totalJ L S)⁆ = 0 := by
    rw [J2_expansion_765 L S hcomm, lie_add_r, lie_add_r, pd, pe, Ring.lie_def]
    simp only [smul_mul_assoc, mul_smul_comm, sub_self, add_zero]
  exact ⟨pa, pb, pc, pd, pe, pf⟩

end Griffiths.Ch7
