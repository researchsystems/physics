import Mathlib

/-!
# The Zeeman effect (Griffiths & Schroeter, §7.4)

Formalisation of Section 7.4 of Griffiths & Schroeter, *Introduction to Quantum Mechanics*
(3rd ed.), together with Problems 7.23–7.30 printed in that section.

Contents:

* **Zeeman Hamiltonian** (Eqs. 7.70–7.74): the magnetic moments (7.71), (7.72), the Zeeman
  Hamiltonian (7.73) in component and `ℝ³` vector form, and the weak-field expectation (7.74).
* **Weak field** (§7.4.1): projection formulae (7.75)–(7.76), the Landé `g_J` (7.78) and footnote 24,
  the energy `g_J μ_B B m_j` (7.79), the Bohr magneton definition (7.80), the ground-state
  splitting (7.81).
* **Strong field** (§7.4.2): Eq. (7.83), the fine-structure formula (7.86) with its derivation
  (Problem 7.26), the `ℓ = 0` convention (Problem 7.28).
* **Intermediate field** (§7.4.3): the perturbation (7.87), the `n = 2` secular problem: the
  printed matrix `−W` (Problem 7.29, proved as a matrix identity in the `ψ₁…ψ₈` basis), the
  characteristic equations of the two `2 × 2` blocks and the eigenvalues (7.88), Table 7.2.
* **Problems 7.24, 7.27, 7.28, 7.29** are proved. **Problem 7.26** is proved from the
  expectation values (7.58), (7.63), (7.66), (7.85), taken as hypotheses.
* **Partial / not formalised:** Problem 7.23 (only the closed form of the internal field, Eq. 7.60,
  as `internalFieldMag`; numerical estimate not formalised), Problem 7.25 (only the algebraic core of
  the Wigner–Eckart proportionality, `problem7_25_core`), Eq. (7.77), Eq. (7.80)'s numerical value,
  Problem 7.30 (needs Wigner–Eckart and an 18-dimensional eigenproblem), the diagrams Figs. 7.10
  and 7.11, and the qualitative weak/strong-field limits of Table 7.2.

Conventions: energies are real; `e`, `ħ`, `m`, `c`, `ε₀`, `B` are real parameters with
non-vanishing hypotheses where needed. `Ry` is the Rydberg energy 13.6 eV and `α` the fine-structure
constant. Where the book's argument uses an expectation value of an operator in an eigenstate, the
value is a real parameter and the algebra after it is proved.
-/

noncomputable section

open Real

namespace Griffiths.Ch7

/-! ## 1. Definitions -/

/-- Griffiths Eq. (7.80): the Bohr magneton `μ_B = eħ/2m`. -/
def bohrMagneton (e ħ m : ℝ) : ℝ := e * ħ / (2 * m)

/-- Griffiths Eq. (7.71): spin magnetic moment `μ_s = −(e/m) S`
(one Cartesian component of the vector equation). -/
def spinMoment (e m S : ℝ) : ℝ := -(e / m) * S

/-- Griffiths Eq. (7.72): orbital magnetic moment `μ_l = −(e/2m) L`
(one Cartesian component of the vector equation). -/
def orbitalMoment (e m L : ℝ) : ℝ := -(e / (2 * m)) * L

/-- Griffiths Eq. (7.69) (restated, it lies outside this section): the
fine-structure energy `E_nj = E_n [1 + (α²/n²)(n/(j+½) − ¾)]` with
`E_n = −Ry/n²`, where `Ry = 13.6 eV`. -/
def finestructureEnergy (Ry α n j : ℝ) : ℝ :=
  (-(Ry / n ^ 2)) * (1 + α ^ 2 / n ^ 2 * (n / (j + 1 / 2) - 3 / 4))

/-- The Landé g-factor, the bracket of Griffiths Eq. (7.78):
`g_J = 1 + [j(j+1) − ℓ(ℓ+1) + s(s+1)] / [2j(j+1)]`. -/
def landeG (j ℓ s : ℝ) : ℝ :=
  1 + (j * (j + 1) - ℓ * (ℓ + 1) + s * (s + 1)) / (2 * j * (j + 1))

/-- Griffiths Eq. (7.84)–(7.86) bracket for the strong-field fine-structure
energy: `3/(4n) − [ℓ(ℓ+1) − m_ℓ m_s] / [ℓ(ℓ+½)(ℓ+1)]`. -/
def fsBracket (n ℓ mℓ ms : ℝ) : ℝ :=
  3 / (4 * n) - (ℓ * (ℓ + 1) - mℓ * ms) / (ℓ * (ℓ + 1 / 2) * (ℓ + 1))

/-- Griffiths Eq. (7.86): the fine-structure energy of the state `|n ℓ m_ℓ m_s⟩`,
`E¹_fs = (13.6 eV/n³) α² {3/(4n) − [ℓ(ℓ+1) − m_ℓ m_s]/[ℓ(ℓ+½)(ℓ+1)]}`.
(For ℓ = 0 the bracket is indeterminate; its correct value is `1`, see Problem 7.28.) -/
def fsStrongEnergy (Ry α n ℓ mℓ ms : ℝ) : ℝ :=
  Ry / n ^ 3 * α ^ 2 * fsBracket n ℓ mℓ ms

/-- Griffiths Eq. (7.83): energy of `|n ℓ m_ℓ m_s⟩` in a strong field,
`E = −13.6 eV/n² + μ_B B_ext (m_ℓ + 2 m_s)`. -/
def strongFieldEnergy (Ry n μB B mℓ ms : ℝ) : ℝ :=
  -(Ry / n ^ 2) + μB * B * (mℓ + 2 * ms)

/-- Griffiths Eq. (7.87): the intermediate-field perturbation `H' = H'_Z + H'_fs`. -/
def intermediatePerturbation (HZ Hfs : ℝ) : ℝ := HZ + Hfs

/-! ## 2. The Zeeman Hamiltonian (§7.4 and §7.4.1) -/

/-- Griffiths Eqs. (7.70)–(7.73). For `B_ext = B ẑ`, the Zeeman Hamiltonian
`H'_Z = −(μ_l + μ_s)·B_ext` has z-component `−(μ_lz + μ_sz) B`, and this equals
`(e/2m)(L_z + 2S_z) B`. -/
theorem zeeman_eq_7_73 (e m B Lz Sz : ℝ) :
    -(orbitalMoment e m Lz + spinMoment e m Sz) * B
      = (e / (2 * m)) * (Lz + 2 * Sz) * B := by
  unfold orbitalMoment spinMoment
  ring

/-- Griffiths Eq. (7.74): the weak-field first-order energy with `B_ext = B ẑ`,
`E¹_Z = (e/2m) B k̂·⟨L + 2S⟩`. Here the z-component expectation values
`⟨L_z⟩`, `⟨S_z⟩` are the real numbers `Lz`, `Sz`. -/
theorem zeeman_eq_7_74 (e m B Lz Sz : ℝ) :
    -(orbitalMoment e m Lz + spinMoment e m Sz) * B
      = (e / (2 * m)) * B * (Lz + 2 * Sz) := by
  unfold orbitalMoment spinMoment
  ring

/-- Griffiths Eq. (7.79): `E¹_Z = μ_B g_J B_ext m_j`, obtained from Eq. (7.74)
with `⟨J_z⟩ = ħ m_j` and Eq. (7.78) in the form `⟨L+2S⟩_z = g_J ⟨J_z⟩`. -/
theorem zeeman_eq_7_79 (e ħ m B g mj : ℝ) :
    (e / (2 * m)) * B * (g * (ħ * mj)) = bohrMagneton e ħ m * g * B * mj := by
  unfold bohrMagneton
  ring

/-- Griffiths Eq. (7.80): `μ_B = eħ/2m` (symbolic definition). -/
theorem bohrMagneton_def (e ħ m : ℝ) : bohrMagneton e ħ m = e * ħ / (2 * m) := rfl

/-- Griffiths Eq. (7.80), numerical value `μ_B = 5.788 × 10⁻⁵ eV/T`: in SI units, with
`ħ = 1.054571817 × 10⁻³⁴ J s` and `m_e = 9.1093837015 × 10⁻³¹ kg`, the quotient `μ_B / e`
(joules to electron-volts) equals `ħ/2m_e`, which lies in `(5.787, 5.789) × 10⁻⁵`. -/
theorem bohrMagneton_numeric (e : ℝ) (he : e ≠ 0) :
    bohrMagneton e (1.054571817e-34 : ℝ) (9.1093837015e-31 : ℝ) / e
        = (1.054571817e-34 : ℝ) / (2 * (9.1093837015e-31 : ℝ)) ∧
    (5.787e-5 : ℝ) < (1.054571817e-34 : ℝ) / (2 * (9.1093837015e-31 : ℝ)) ∧
    (1.054571817e-34 : ℝ) / (2 * (9.1093837015e-31 : ℝ)) < (5.789e-5 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bohrMagneton
    field_simp
  · rw [lt_div_iff₀ (by norm_num)]
    norm_num
  · rw [div_lt_iff₀ (by norm_num)]
    norm_num

/-! ## 3. Vector algebra of the spin–orbit scalar product (Eqs. 7.75–7.76) -/

/-- Griffiths Eq. (7.76), vector form: with `L = J − S` (Griffiths' `L = J − S`),
`S·J = ½(‖J‖² + ‖S‖² − ‖L‖²)`. -/
theorem spin_dot_total_vec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L S J : V) (hLJS : L = J - S) :
    inner ℝ S J = (‖J‖ ^ 2 + ‖S‖ ^ 2 - ‖L‖ ^ 2) / 2 := by
  have h : ‖L‖ ^ 2 = ‖J‖ ^ 2 - 2 * inner ℝ J S + ‖S‖ ^ 2 := by
    rw [hLJS, norm_sub_sq_real]
  have hc : inner ℝ S J = inner ℝ J S := real_inner_comm J S
  linarith

/-- Griffiths Eq. (7.76), with the squared norms replaced by the eigenvalue formulas: for real
vectors `J`, `S`, `L` in an inner-product space (classical vectors, not operators) with
`J² = ħ²j(j+1)`, `S² = ħ²s(s+1)`, `L² = ħ²ℓ(ℓ+1)`, `S·J = (ħ²/2)[j(j+1) + s(s+1) − ℓ(ℓ+1)]`.
This is the algebraic core of the operator identity; the operator identity itself is not proved. -/
theorem spin_dot_total_eq_7_76 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ħ j s ℓ : ℝ) (L S J : V) (hLJS : L = J - S)
    (hJ : ‖J‖ ^ 2 = ħ ^ 2 * (j * (j + 1)))
    (hS : ‖S‖ ^ 2 = ħ ^ 2 * (s * (s + 1)))
    (hL : ‖L‖ ^ 2 = ħ ^ 2 * (ℓ * (ℓ + 1))) :
    inner ℝ S J = ħ ^ 2 / 2 * (j * (j + 1) + s * (s + 1) - ℓ * (ℓ + 1)) := by
  rw [spin_dot_total_vec L S J hLJS, hJ, hS, hL]
  ring

/-- Griffiths Eq. (7.75), projection identity (the time average over the precession about `J`
is not formalised; this is the algebra of the projection). With `P = (S·J / J²) J`:
(i) `P` is parallel to `J` and `P·J = S·J`, and (ii) the remainder `S − P` is orthogonal to `J`,
so the component of `S` perpendicular to `J` is the part that averages to zero. -/
theorem avg_spin_eq_7_75 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S J : V) (hJ : J ≠ 0) :
    inner ℝ ((inner ℝ S J / ‖J‖ ^ 2) • J) J = inner ℝ S J ∧
    inner ℝ (S - (inner ℝ S J / ‖J‖ ^ 2) • J) J = 0 := by
  have hn : ‖J‖ ≠ 0 := norm_ne_zero_iff.mpr hJ
  constructor
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
    ring

/-- Griffiths Eq. (7.78): with `⟨L + 2S⟩ = (1 + S·J/J²) ⟨J⟩` (because `L + 2S = J + S`),
the coefficient `1 + S·J/J²` equals the Landé factor `g_J`, using Eq. (7.76) for `S·J`
and `J² = ħ²j(j+1)`. -/
theorem landeCoeff_eq_7_78 (ħ j ℓ s SJ J2 : ℝ) (hħ : ħ ≠ 0)
    (hSJ : SJ = ħ ^ 2 / 2 * (j * (j + 1) + s * (s + 1) - ℓ * (ℓ + 1)))
    (hJ2 : J2 = ħ ^ 2 * (j * (j + 1))) :
    1 + SJ / J2 = landeG j ℓ s := by
  have hħ2 : ħ ^ 2 ≠ 0 := pow_ne_zero 2 hħ
  have key : SJ / J2 = (j * (j + 1) + s * (s + 1) - ℓ * (ℓ + 1)) / (2 * (j * (j + 1))) := by
    rw [hSJ, hJ2]
    field_simp
  unfold landeG
  rw [key]
  ring

/-- Griffiths footnote 24: for a single electron (`s = 1/2`) with `j = ℓ + 1/2`,
`g_J = (2j+1)/(2ℓ+1)`. -/
theorem landeG_upper (ℓ : ℕ) :
    landeG ((ℓ : ℝ) + 1 / 2) (ℓ : ℝ) (1 / 2)
      = (2 * ((ℓ : ℝ) + 1 / 2) + 1) / (2 * (ℓ : ℝ) + 1) := by
  have h1 : (ℓ : ℝ) + 1 / 2 ≠ 0 := by positivity
  have h2 : (ℓ : ℝ) + 1 / 2 + 1 ≠ 0 := by positivity
  have h3 : 2 * (ℓ : ℝ) + 1 ≠ 0 := by positivity
  unfold landeG
  field_simp
  ring

/-- Griffiths footnote 24: for a single electron with `j = ℓ − 1/2` (`ℓ ≥ 1`),
`g_J = (2j+1)/(2ℓ+1)`. -/
theorem landeG_lower (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    landeG ((ℓ : ℝ) - 1 / 2) (ℓ : ℝ) (1 / 2)
      = (2 * ((ℓ : ℝ) - 1 / 2) + 1) / (2 * (ℓ : ℝ) + 1) := by
  have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hpos : (0 : ℝ) < (ℓ : ℝ) - 1 / 2 := by linarith
  have h3 : 2 * (ℓ : ℝ) + 1 ≠ 0 := by positivity
  have h8 : 2 * ((ℓ : ℝ) - 1 / 2) * ((ℓ : ℝ) - 1 / 2 + 1) ≠ 0 :=
    (mul_pos (mul_pos two_pos hpos) (by linarith)).ne'
  unfold landeG
  rw [one_add_div h8, div_eq_div_iff h8 h3]
  ring

/-! ## 4. Weak-field ground state (§7.4.1, Eq. 7.81) -/

/-- Griffiths Eq. (7.81), first part: the fine-structure energy of the ground
state `n = 1, ℓ = 0, j = 1/2` is `−13.6 eV (1 + α²/4)`. -/
theorem groundState_fs_eq_7_81 (Ry α : ℝ) :
    finestructureEnergy Ry α 1 (1 / 2) = -Ry * (1 + α ^ 2 / 4) := by
  unfold finestructureEnergy
  ring

/-- The Landé factor of the ground state is `g_J = 2` (footnote 24 with `ℓ = 0`). -/
theorem landeG_ground : landeG (1 / 2) 0 (1 / 2) = 2 := by
  unfold landeG
  norm_num

/-- Griffiths Eq. (7.81): the weak-field split ground state
`−13.6 eV (1 + α²/4) ± μ_B B_ext`, the sign being that of `m_j = ±1/2`. -/
theorem groundState_eq_7_81 (Ry α μB B : ℝ) :
    finestructureEnergy Ry α 1 (1 / 2) + μB * landeG (1 / 2) 0 (1 / 2) * B * (1 / 2)
        = -Ry * (1 + α ^ 2 / 4) + μB * B ∧
    finestructureEnergy Ry α 1 (1 / 2) + μB * landeG (1 / 2) 0 (1 / 2) * B * (-(1 / 2))
        = -Ry * (1 + α ^ 2 / 4) - μB * B := by
  rw [groundState_fs_eq_7_81, landeG_ground]
  constructor <;> ring

/-! ## 5. Strong field (§7.4.2, Eq. 7.83) -/

/-- Griffiths Eq. (7.83), derived from the strong-field Zeeman Hamiltonian
`H'_Z = (e/2m) B_ext (L_z + 2S_z)` with `L_z = ħ m_ℓ`, `S_z = ħ m_s`: the Zeeman
energy is `μ_B B_ext (m_ℓ + 2 m_s)`. -/
theorem strong_zeeman_eq_7_83 (e ħ m B mℓ ms : ℝ) :
    (e / (2 * m)) * B * ((ħ * mℓ) + 2 * (ħ * ms))
      = bohrMagneton e ħ m * B * (mℓ + 2 * ms) := by
  unfold bohrMagneton
  ring

/-- Griffiths Eq. (7.83): the unperturbed strong-field energy `E_{nmℓms}` is the
Bohr energy plus the Zeeman energy `μ_B B(m_ℓ + 2m_s)`. -/
theorem strongFieldEnergy_eq_7_83 (Ry n e ħ m B mℓ ms : ℝ) :
    strongFieldEnergy Ry n (bohrMagneton e ħ m) B mℓ ms
      = -(Ry / n ^ 2) + (e / (2 * m)) * B * ((ħ * mℓ) + 2 * (ħ * ms)) := by
  unfold strongFieldEnergy
  rw [strong_zeeman_eq_7_83]

/-! ## 6. Intermediate field (§7.4.3)

Eq. (7.88) gives the eigenvalues of the 2 × 2 blocks. With
`γ = (α/8)² · 13.6 eV` and `β = μ_B B_ext` the block (in the basis of Problem 7.29)
has characteristic polynomial `λ² − λ(6γ − β) + (5γ² − (11/3)γβ)`. -/

/-- Griffiths Eq. (7.88): the eigenvalue `λ_σ = 3γ − β/2 + σ√(4γ² + (2/3)γβ + β²/4)`,
`σ = ±1`, of the first 2 × 2 block of the n = 2 intermediate-field matrix. -/
def eig788 (γ β σ : ℝ) : ℝ :=
  3 * γ - β / 2 + σ * Real.sqrt (4 * γ ^ 2 + 2 / 3 * γ * β + β ^ 2 / 4)

/-- The discriminant quantity in Eq. (7.88) is nonnegative for all real `γ, β`
(it equals `(β/2 + 2γ/3)² + 32γ²/9`). -/
theorem eig788_radicand_nonneg (γ β : ℝ) :
    0 ≤ 4 * γ ^ 2 + 2 / 3 * γ * β + β ^ 2 / 4 := by
  nlinarith [sq_nonneg (β / 2 + 2 * γ / 3), sq_nonneg γ]

/-- Griffiths Eq. (7.88): for `σ = ±1`, `λ_σ` is a root of the characteristic
equation `λ² − λ(6γ − β) + (5γ² − (11/3)γβ) = 0` of the 2 × 2 block. -/
theorem eig788_char (γ β σ : ℝ) (hσ : σ ^ 2 = 1) :
    eig788 γ β σ ^ 2 - eig788 γ β σ * (6 * γ - β) + (5 * γ ^ 2 - 11 / 3 * γ * β) = 0 := by
  unfold eig788
  have hD : Real.sqrt (4 * γ ^ 2 + 2 / 3 * γ * β + β ^ 2 / 4) ^ 2
      = 4 * γ ^ 2 + 2 / 3 * γ * β + β ^ 2 / 4 :=
    Real.sq_sqrt (eig788_radicand_nonneg γ β)
  linear_combination (Real.sqrt (4 * γ ^ 2 + 2 / 3 * γ * β + β ^ 2 / 4) ^ 2) * hσ + hD

/-- Griffiths Table 7.2: the eight n = 2 intermediate-field energies, with
`E₂` the unperturbed n = 2 energy, `γ = (α/8)² · 13.6 eV`, `β = μ_B B_ext`.
Entries `ε₁…ε₈` in the order of the table (index `i` is `εᵢ₊₁`). -/
def table72 (E2 γ β : ℝ) : Fin 8 → ℝ :=
  ![E2 - 5 * γ + β, E2 - 5 * γ - β, E2 - γ + 2 * β, E2 - γ - 2 * β,
    E2 - 3 * γ + β / 2 + Real.sqrt (4 * γ ^ 2 + 2 / 3 * γ * β + β ^ 2 / 4),
    E2 - 3 * γ + β / 2 - Real.sqrt (4 * γ ^ 2 + 2 / 3 * γ * β + β ^ 2 / 4),
    E2 - 3 * γ - β / 2 + Real.sqrt (4 * γ ^ 2 - 2 / 3 * γ * β + β ^ 2 / 4),
    E2 - 3 * γ - β / 2 - Real.sqrt (4 * γ ^ 2 - 2 / 3 * γ * β + β ^ 2 / 4)]

/-- Griffiths Table 7.2 in the zero-field limit `β = 0` (with `γ ≥ 0`): the entries
reduce to the fine-structure energies. The four `j = 3/2` levels sit at `E₂ − γ`
(entries 3, 4, 5, 7 of the table) and the four `j = 1/2` levels at `E₂ − 5γ`
(entries 1, 2, 6, 8). -/
theorem table72_zero_field (E2 γ : ℝ) (hγ : 0 ≤ γ) :
    table72 E2 γ 0 0 = E2 - 5 * γ ∧ table72 E2 γ 0 1 = E2 - 5 * γ ∧
    table72 E2 γ 0 2 = E2 - γ ∧ table72 E2 γ 0 3 = E2 - γ ∧
    table72 E2 γ 0 4 = E2 - γ ∧ table72 E2 γ 0 5 = E2 - 5 * γ ∧
    table72 E2 γ 0 6 = E2 - γ ∧ table72 E2 γ 0 7 = E2 - 5 * γ := by
  have h4 : Real.sqrt (4 * γ ^ 2 + 2 / 3 * γ * 0 + (0:ℝ) ^ 2 / 4) = 2 * γ := by
    rw [show 4 * γ ^ 2 + 2 / 3 * γ * 0 + (0:ℝ) ^ 2 / 4 = (2 * γ) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have h4' : Real.sqrt (4 * γ ^ 2 - 2 / 3 * γ * 0 + (0:ℝ) ^ 2 / 4) = 2 * γ := by
    rw [show 4 * γ ^ 2 - 2 / 3 * γ * 0 + (0:ℝ) ^ 2 / 4 = (2 * γ) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  simp only [table72, Matrix.cons_val, h4, h4']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring


/-! ## 7. Hydrogen n = 2 with fine structure and Zeeman splitting (Problems 7.24, 7.27, 7.28)

The book's `γ ≡ (α/8)² · 13.6 eV` (§7.4.3) is recorded as `gammaFS`. -/

/-- The book's `γ ≡ (α/8)² · 13.6 eV` (§7.4.3), with the energy scale `Ry = 13.6 eV`. -/
def gammaFS (Ry α : ℝ) : ℝ := (α / 8) ^ 2 * Ry

/-- Griffiths Eq. (7.58)-style Bohr energy `E_n = −Ry/n²`, with `Ry = 13.6 eV` a parameter. -/
def bohrEnergy (Ry n : ℝ) : ℝ := -(Ry / n ^ 2)

/-- Griffiths §7.4.3 / Table 7.2: the fine-structure correction `E_fs = E_{2j} − E_2` for `j = 1/2`
at `n = 2` equals `−5γ`. (The fine-structure energy Eq. 7.69 at `n = 2`.) -/
theorem fs_n2_j_half (Ry α : ℝ) :
    finestructureEnergy Ry α 2 (1 / 2) = bohrEnergy Ry 2 - 5 * gammaFS Ry α := by
  unfold finestructureEnergy bohrEnergy gammaFS
  ring

/-- Griffiths §7.4.3 / Table 7.2: the fine-structure correction at `n = 2`, `j = 3/2` equals `−γ`. -/
theorem fs_n2_j_threehalf (Ry α : ℝ) :
    finestructureEnergy Ry α 2 (3 / 2) = bohrEnergy Ry 2 - gammaFS Ry α := by
  unfold finestructureEnergy bohrEnergy gammaFS
  ring

/-- Landé factors used in Problem 7.24: `g_J(ℓ=0, j=1/2) = 2`. -/
theorem landeG_s_half : landeG (1 / 2) 0 (1 / 2) = 2 := landeG_ground

/-- Landé factor `g_J(ℓ=1, j=1/2) = 2/3` (footnote 24 with `ℓ = 1`, `j = ℓ − 1/2`). -/
theorem landeG_p_half : landeG (1 / 2) 1 (1 / 2) = 2 / 3 := by
  unfold landeG
  norm_num

/-- Landé factor `g_J(ℓ=1, j=3/2) = 4/3` (footnote 24 with `ℓ = 1`, `j = ℓ + 1/2`). -/
theorem landeG_p_threehalf : landeG (3 / 2) 1 (1 / 2) = 4 / 3 := by
  unfold landeG
  norm_num

/-- Weak-field energy of `|n=2, ℓ, j, m_j⟩` (Eqs. 7.69 and 7.79):
`E = E_{2j} + μ_B g_J B m_j`. -/
def n2WeakEnergy (Ry α μB B : ℝ) (ℓ : ℕ) (j mj : ℝ) : ℝ :=
  finestructureEnergy Ry α 2 j + μB * landeG j ℓ (1 / 2) * B * mj

/-- Griffiths Problem 7.24, `2s_{1/2}` (`ℓ = 0`, `j = 1/2`): the two states `m_j = ±1/2` have
energies `E₂ − 5γ ± μ_B B` (slopes `±1`). -/
theorem problem7_24_2s_up (Ry α μB B : ℝ) :
    n2WeakEnergy Ry α μB B 0 (1 / 2) (1 / 2) = bohrEnergy Ry 2 - 5 * gammaFS Ry α + μB * B := by
  simp only [n2WeakEnergy, Nat.cast_zero, Nat.cast_one]
  rw [fs_n2_j_half, landeG_s_half]
  ring

/-- Problem 7.24, `2s_{1/2}`, `m_j = −1/2`. -/
theorem problem7_24_2s_down (Ry α μB B : ℝ) :
    n2WeakEnergy Ry α μB B 0 (1 / 2) (-(1 / 2)) = bohrEnergy Ry 2 - 5 * gammaFS Ry α - μB * B := by
  simp only [n2WeakEnergy, Nat.cast_zero, Nat.cast_one]
  rw [fs_n2_j_half, landeG_s_half]
  ring

/-- Problem 7.24, `2p_{1/2}` (`ℓ = 1`, `j = 1/2`), `m_j = 1/2`: energy `E₂ − 5γ + (1/3) μ_B B`. -/
theorem problem7_24_2p12_up (Ry α μB B : ℝ) :
    n2WeakEnergy Ry α μB B 1 (1 / 2) (1 / 2)
      = bohrEnergy Ry 2 - 5 * gammaFS Ry α + 1 / 3 * μB * B := by
  simp only [n2WeakEnergy, Nat.cast_zero, Nat.cast_one]
  rw [fs_n2_j_half, landeG_p_half]
  ring

/-- Problem 7.24, `2p_{1/2}`, `m_j = −1/2`: energy `E₂ − 5γ − (1/3) μ_B B`. -/
theorem problem7_24_2p12_down (Ry α μB B : ℝ) :
    n2WeakEnergy Ry α μB B 1 (1 / 2) (-(1 / 2))
      = bohrEnergy Ry 2 - 5 * gammaFS Ry α - 1 / 3 * μB * B := by
  simp only [n2WeakEnergy, Nat.cast_zero, Nat.cast_one]
  rw [fs_n2_j_half, landeG_p_half]
  ring

/-- Problem 7.24, `2p_{3/2}` (`ℓ = 1`, `j = 3/2`), `m_j = 3/2`: energy `E₂ − γ + 2 μ_B B`. -/
theorem problem7_24_2p32_top (Ry α μB B : ℝ) :
    n2WeakEnergy Ry α μB B 1 (3 / 2) (3 / 2)
      = bohrEnergy Ry 2 - gammaFS Ry α + 2 * μB * B := by
  simp only [n2WeakEnergy, Nat.cast_zero, Nat.cast_one]
  rw [fs_n2_j_threehalf, landeG_p_threehalf]
  ring

/-- Problem 7.24, `2p_{3/2}`, `m_j = 1/2`: energy `E₂ − γ + (2/3) μ_B B`. -/
theorem problem7_24_2p32_half (Ry α μB B : ℝ) :
    n2WeakEnergy Ry α μB B 1 (3 / 2) (1 / 2)
      = bohrEnergy Ry 2 - gammaFS Ry α + 2 / 3 * μB * B := by
  simp only [n2WeakEnergy, Nat.cast_zero, Nat.cast_one]
  rw [fs_n2_j_threehalf, landeG_p_threehalf]
  ring

/-- Problem 7.24, `2p_{3/2}`, `m_j = −1/2`: energy `E₂ − γ − (2/3) μ_B B`. -/
theorem problem7_24_2p32_minus_half (Ry α μB B : ℝ) :
    n2WeakEnergy Ry α μB B 1 (3 / 2) (-(1 / 2))
      = bohrEnergy Ry 2 - gammaFS Ry α - 2 / 3 * μB * B := by
  simp only [n2WeakEnergy, Nat.cast_zero, Nat.cast_one]
  rw [fs_n2_j_threehalf, landeG_p_threehalf]
  ring

/-- Problem 7.24, `2p_{3/2}`, `m_j = −3/2`: energy `E₂ − γ − 2 μ_B B`. -/
theorem problem7_24_2p32_bottom (Ry α μB B : ℝ) :
    n2WeakEnergy Ry α μB B 1 (3 / 2) (-(3 / 2))
      = bohrEnergy Ry 2 - gammaFS Ry α - 2 * μB * B := by
  simp only [n2WeakEnergy, Nat.cast_zero, Nat.cast_one]
  rw [fs_n2_j_threehalf, landeG_p_threehalf]
  ring

/-- Griffiths Eq. (7.86) bracket, with the book's convention for `ℓ = 0` (Problem 7.28):
the indeterminate term `[ℓ(ℓ+1) − m_ℓ m_s]/[ℓ(ℓ+½)(ℓ+1)]` is taken to be `1`. -/
def fsStrongBracketN (n : ℝ) (ℓ : ℕ) (mℓ ms : ℝ) : ℝ :=
  if ℓ = 0 then 3 / (4 * n) - 1 else fsBracket n (ℓ : ℝ) mℓ ms

/-- Griffiths Eq. (7.86) with the `ℓ = 0` convention: the strong-field fine-structure energy
`E¹_fs = (Ry α²/n³)·{3/(4n) − [ℓ(ℓ+1) − m_ℓ m_s]/[ℓ(ℓ+½)(ℓ+1)]}`. -/
def fsStrongEnergyN (Ry α n : ℝ) (ℓ : ℕ) (mℓ ms : ℝ) : ℝ :=
  Ry / n ^ 3 * α ^ 2 * fsStrongBracketN n ℓ mℓ ms

/-- Griffiths Eq. (7.83) + (7.86): the total strong-field energy of `|n ℓ m_ℓ m_s⟩`,
the Bohr energy plus Zeeman energy plus fine-structure correction. -/
def strongTotalN (Ry α μB B n : ℝ) (ℓ : ℕ) (mℓ ms : ℝ) : ℝ :=
  strongFieldEnergy Ry n μB B mℓ ms + fsStrongEnergyN Ry α n ℓ mℓ ms

/-- Griffiths Problem 7.28: for `ℓ = 0` the weak-field result (Eqs. 7.69, 7.79 with `g_J = 2`,
`m_j = m_s`) and the strong-field formula (Eqs. 7.83, 7.86 with bracket `1`) coincide, for any
`n ≠ 0`. Both equal `−Ry/n² + (Ry α²/n³)(3/(4n) − 1) + 2 μ_B B m_s`. -/
theorem problem7_28_s_states (Ry α μB B n ms : ℝ) (hn : n ≠ 0) :
    finestructureEnergy Ry α n (1 / 2) + μB * landeG (1 / 2) 0 (1 / 2) * B * ms
      = strongTotalN Ry α μB B n 0 0 ms := by
  unfold strongTotalN strongFieldEnergy fsStrongEnergyN fsStrongBracketN finestructureEnergy
  rw [landeG_s_half]
  simp only [if_pos rfl]
  norm_num
  field_simp
  ring

/-- Griffiths Problem 7.27, `n = 2`, `ℓ = 0`, `m_ℓ = 0`, `m_s = 1/2`: strong-field energy
`E₂ + μ_B B − 5γ`. -/
theorem problem7_27_s_up (Ry α μB B : ℝ) :
    strongTotalN Ry α μB B 2 0 0 (1 / 2) = bohrEnergy Ry 2 + μB * B - 5 * gammaFS Ry α := by
  unfold strongTotalN strongFieldEnergy fsStrongEnergyN fsStrongBracketN bohrEnergy gammaFS
  norm_num
  ring

/-- Problem 7.27, `n = 2`, `ℓ = 0`, `m_s = −1/2`: `E₂ − μ_B B − 5γ`. -/
theorem problem7_27_s_down (Ry α μB B : ℝ) :
    strongTotalN Ry α μB B 2 0 0 (-(1 / 2)) = bohrEnergy Ry 2 - μB * B - 5 * gammaFS Ry α := by
  unfold strongTotalN strongFieldEnergy fsStrongEnergyN fsStrongBracketN bohrEnergy gammaFS
  norm_num
  ring

/-- Problem 7.27, `n = 2`, `ℓ = 1`, `(m_ℓ, m_s) = (1, 1/2)`: `E₂ + 2 μ_B B − γ`. -/
theorem problem7_27_p_11_up (Ry α μB B : ℝ) :
    strongTotalN Ry α μB B 2 1 1 (1 / 2) = bohrEnergy Ry 2 + 2 * μB * B - gammaFS Ry α := by
  unfold strongTotalN strongFieldEnergy fsStrongEnergyN fsStrongBracketN fsBracket bohrEnergy gammaFS
  norm_num
  ring

/-- Problem 7.27, `ℓ = 1`, `(m_ℓ, m_s) = (1, −1/2)`: `E₂ + 0·μ_B B − (11/3) γ`. -/
theorem problem7_27_p_11_down (Ry α μB B : ℝ) :
    strongTotalN Ry α μB B 2 1 1 (-(1 / 2)) = bohrEnergy Ry 2 - 11 / 3 * gammaFS Ry α := by
  unfold strongTotalN strongFieldEnergy fsStrongEnergyN fsStrongBracketN fsBracket bohrEnergy gammaFS
  norm_num
  ring

/-- Problem 7.27, `ℓ = 1`, `(m_ℓ, m_s) = (0, 1/2)`: `E₂ + μ_B B − (7/3) γ`. -/
theorem problem7_27_p_01_up (Ry α μB B : ℝ) :
    strongTotalN Ry α μB B 2 1 0 (1 / 2) = bohrEnergy Ry 2 + μB * B - 7 / 3 * gammaFS Ry α := by
  unfold strongTotalN strongFieldEnergy fsStrongEnergyN fsStrongBracketN fsBracket bohrEnergy gammaFS
  norm_num
  ring

/-- Problem 7.27, `ℓ = 1`, `(m_ℓ, m_s) = (0, −1/2)`: `E₂ − μ_B B − (7/3) γ`. -/
theorem problem7_27_p_01_down (Ry α μB B : ℝ) :
    strongTotalN Ry α μB B 2 1 0 (-(1 / 2)) = bohrEnergy Ry 2 - μB * B - 7 / 3 * gammaFS Ry α := by
  unfold strongTotalN strongFieldEnergy fsStrongEnergyN fsStrongBracketN fsBracket bohrEnergy gammaFS
  norm_num
  ring

/-- Problem 7.27, `ℓ = 1`, `(m_ℓ, m_s) = (−1, 1/2)`: `E₂ + 0·μ_B B − (11/3) γ`. -/
theorem problem7_27_p_m1_up (Ry α μB B : ℝ) :
    strongTotalN Ry α μB B 2 1 (-1) (1 / 2) = bohrEnergy Ry 2 - 11 / 3 * gammaFS Ry α := by
  unfold strongTotalN strongFieldEnergy fsStrongEnergyN fsStrongBracketN fsBracket bohrEnergy gammaFS
  norm_num
  ring

/-- Problem 7.27, `ℓ = 1`, `(m_ℓ, m_s) = (−1, −1/2)`: `E₂ − 2 μ_B B − γ`. -/
theorem problem7_27_p_m1_down (Ry α μB B : ℝ) :
    strongTotalN Ry α μB B 2 1 (-1) (-(1 / 2)) = bohrEnergy Ry 2 - 2 * μB * B - gammaFS Ry α := by
  unfold strongTotalN strongFieldEnergy fsStrongEnergyN fsStrongBracketN fsBracket bohrEnergy gammaFS
  norm_num
  ring


/-! ## 8. Problem 7.26: the strong-field fine-structure formula (Eq. 7.86) -/

/-- Griffiths Problem 7.26. Starting from the relativistic correction (Eq. 7.58),
`E¹_r = −(E_n²/2mc²)[4n/(ℓ+½) − 3]`, and the spin–orbit term (Eq. 7.63) with
`⟨1/r³⟩ = 1/[ℓ(ℓ+½)(ℓ+1) n³ a³]` (Eq. 7.66) and `S·L = ħ² m_ℓ m_s` (Eq. 7.85), the first-order
fine-structure energy `E¹_fs = E¹_r + E¹_so` is Eq. (7.86):
`(Ry α²/n³) {3/(4n) − [ℓ(ℓ+1) − m_ℓ m_s]/[ℓ(ℓ+½)(ℓ+1)]}` with `Ry = α² mc²/2`.
Here `α = e²/(4πε₀ħc)` (fine-structure constant) and `a = 4πε₀ħ²/(me²)` (Bohr radius, Eq. 4.72)
are given by their defining equations; `E_n = −Ry/n²` (Eq. 4.70). The expectation values of
Eqs. (7.58), (7.66) and (7.85) enter as hypotheses (they are earlier results of the book). -/
theorem problem7_26 (e ε₀ ħ m c α a n ℓ mℓ ms En Er Eso : ℝ)
    (he : e ≠ 0) (hε : ε₀ ≠ 0) (hħ : ħ ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0) (hn : n ≠ 0)
    (hℓ : ℓ ≠ 0) (hℓ1 : ℓ + 1 ≠ 0) (hℓ2 : ℓ + 1 / 2 ≠ 0)
    (hα : α = e ^ 2 / (4 * π * ε₀ * ħ * c))
    (ha : a = 4 * π * ε₀ * ħ ^ 2 / (m * e ^ 2))
    (hEn : En = -(α ^ 2 * m * c ^ 2 / 2) / n ^ 2)
    (hEr : Er = -(En ^ 2) / (2 * m * c ^ 2) * (4 * n / (ℓ + 1 / 2) - 3))
    (hEso : Eso = (e ^ 2 / (8 * π * ε₀)) * (1 / (m ^ 2 * c ^ 2))
        * (1 / (ℓ * (ℓ + 1 / 2) * (ℓ + 1) * n ^ 3 * a ^ 3)) * (ħ ^ 2 * mℓ * ms)) :
    Er + Eso = fsStrongEnergy (α ^ 2 * m * c ^ 2 / 2) α n ℓ mℓ ms := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  subst hα ha hEn hEr hEso
  unfold fsStrongEnergy fsBracket
  field_simp
  ring

/-! ## 9. Problem 7.29: the matrix `W` for n = 2 (Eq. 7.88 and the printed matrix)

Product basis `|ℓ m_ℓ m_s⟩` ordered as
`0: |0 0 ↑⟩, 1: |0 0 ↓⟩, 2: |1 1 ↑⟩, 3: |1 1 ↓⟩, 4: |1 0 ↑⟩, 5: |1 0 ↓⟩, 6: |1 −1 ↑⟩, 7: |1 −1 ↓⟩`.
The Zeeman operator `H'_Z = β (L_z + 2S_z)/ħ` is diagonal with entries `m_ℓ + 2m_s`. The fine-structure
operator is diagonal in the basis `ψ₁…ψ₈` of Griffiths §7.4.3 with eigenvalues `−5γ, −5γ, −γ, −γ, −γ, −5γ, −γ, −5γ`
(Eq. 7.68). The Clebsch–Gordan vectors `ψⱼ` are the columns of `psiMat`. -/

/-- Zeeman eigenvalues `m_ℓ + 2 m_s` (in units of `β = μ_B B_ext`) on the product basis. -/
def zeemanDiag : Fin 8 → ℝ := ![1, -1, 2, 0, 1, -1, 0, -2]

/-- Fine-structure eigenvalues (in units of `γ`) of `ψ₁…ψ₈` (Griffiths Eq. 7.68, n = 2). -/
def fsDiag : Fin 8 → ℝ := ![-5, -5, -1, -1, -1, -5, -1, -5]

/-- Clebsch–Gordan change of basis `ψⱼ = Σᵢ (psiMat a b) i j · |product state i⟩`, with
`a = √(2/3)`, `b = √(1/3)` (Griffiths §7.4.3). -/
def psiMat (a b : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, b, a, 0, 0;
     0, 0, 0, 0, a, -b, 0, 0;
     0, 0, 0, 0, 0, 0, a, b;
     0, 0, 0, 0, 0, 0, b, -a;
     0, 0, 0, 1, 0, 0, 0, 0]

/-- The printed matrix `−W` of Griffiths §7.4.3 (in the basis `ψ₁…ψ₈`), with `β = μ_B B_ext` and
`γ = (α/8)² · 13.6 eV`. -/
def printedNegW (β γ : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![5 * γ - β, 0, 0, 0, 0, 0, 0, 0;
     0, 5 * γ + β, 0, 0, 0, 0, 0, 0;
     0, 0, γ - 2 * β, 0, 0, 0, 0, 0;
     0, 0, 0, γ + 2 * β, 0, 0, 0, 0;
     0, 0, 0, 0, γ - 2 / 3 * β, √2 / 3 * β, 0, 0;
     0, 0, 0, 0, √2 / 3 * β, 5 * γ - 1 / 3 * β, 0, 0;
     0, 0, 0, 0, 0, 0, γ + 2 / 3 * β, √2 / 3 * β;
     0, 0, 0, 0, 0, 0, √2 / 3 * β, 5 * γ + 1 / 3 * β]

/-- Griffiths Problem 7.29 (algebraic core): for `a² = 2/3`, `b² = 1/3`, `ab = √2/3`, the printed
matrix `−W` equals `−β Pᵀ diag(m_ℓ+2m_s) P − γ diag(fsDiag)`. -/
theorem problem7_29_W_matrix_gen (β γ a b : ℝ) (ha2 : a ^ 2 = 2 / 3) (hb2 : b ^ 2 = 1 / 3)
    (hab : a * b = √2 / 3) :
    printedNegW β γ
      = -β • (Matrix.transpose (psiMat a b) * Matrix.diagonal zeemanDiag * psiMat a b)
        - γ • Matrix.diagonal fsDiag := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [printedNegW, psiMat, zeemanDiag, fsDiag, Matrix.mul_apply, Fin.sum_univ_eight,
      Matrix.diagonal] <;>
    first
      | ring1
      | (linear_combination β * hab)
      | (linear_combination (-β) * hab)
      | (linear_combination β * ha2)
      | (linear_combination (-β) * ha2)
      | (linear_combination β * hb2)
      | (linear_combination (-β) * hb2)

/-- Griffiths Problem 7.27 (counting): with fine structure ignored, the eight `n = 2` product
states have exactly five distinct Zeeman values `m_ℓ + 2m_s ∈ {2, 1, 0, −1, −2}` (the levels
`E₂ + μ_B B(m_ℓ+2m_s)`, degeneracies `1, 2, 2, 2, 1`). -/
theorem problem7_27_levels :
    (Finset.univ.image zeemanDiag : Finset ℝ) = {2, 1, 0, -1, -2} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> norm_num [zeemanDiag]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨2, by norm_num [zeemanDiag]⟩
    · exact ⟨0, by norm_num [zeemanDiag]⟩
    · exact ⟨3, by norm_num [zeemanDiag]⟩
    · exact ⟨1, by norm_num [zeemanDiag]⟩
    · exact ⟨7, by norm_num [zeemanDiag]⟩

/-- Problem 7.27: there are exactly five distinct Zeeman levels for `n = 2` when fine structure is
ignored. -/
theorem problem7_27_card : (Finset.univ.image zeemanDiag : Finset ℝ).card = 5 := by
  rw [problem7_27_levels]
  norm_num

/-- Griffiths Problem 7.29: the printed matrix `−W` of §7.4.3 is `−(H'_Z + H'_fs)` in the
`ψ₁…ψ₈` basis, with `H'_Z` and `H'_fs` as in `problem7_29_W_matrix_gen` and `a = √(2/3)`,
`b = √(1/3)`. -/
theorem problem7_29_W_matrix (β γ : ℝ) :
    printedNegW β γ
      = -β • (Matrix.transpose (psiMat (√(2 / 3)) (√(1 / 3)))
          * Matrix.diagonal zeemanDiag * psiMat (√(2 / 3)) (√(1 / 3)))
        - γ • Matrix.diagonal fsDiag := by
  have ha2 : (√(2 / 3) : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hb2 : (√(1 / 3) : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hab : √(2 / 3) * √(1 / 3) = √2 / 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    rw [show (2 / 3 : ℝ) * (1 / 3) = (√2 / 3) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    exact Real.sqrt_sq (by positivity)
  exact problem7_29_W_matrix_gen β γ _ _ ha2 hb2 hab

/-- Eq. (7.88), first block: the `2 × 2` block of `−W` on `(ψ₅, ψ₆)`, `[[γ − 2β/3, √2β/3],
[√2β/3, 5γ − β/3]]`, has `det(block − x) = λ² − x(6γ − β) + (5γ² − (11/3)γβ)`. -/
theorem block1_det_7_88 (β γ x : ℝ) :
    Matrix.det !![γ - 2 / 3 * β - x, √2 / 3 * β; √2 / 3 * β, 5 * γ - 1 / 3 * β - x]
      = x ^ 2 - x * (6 * γ - β) + (5 * γ ^ 2 - 11 / 3 * γ * β) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Matrix.det_fin_two_of]
  linear_combination (-(β ^ 2) / 9) * h2

/-- Eq. (7.88) second block: `[[γ + 2β/3, √2β/3], [√2β/3, 5γ + β/3]]` has characteristic polynomial
`λ² − x(6γ + β) + (5γ² + (11/3)γβ)`, the first block with `β → −β`. -/
theorem block2_det_7_88 (β γ x : ℝ) :
    Matrix.det !![γ + 2 / 3 * β - x, √2 / 3 * β; √2 / 3 * β, 5 * γ + 1 / 3 * β - x]
      = x ^ 2 - x * (6 * γ + β) + (5 * γ ^ 2 + 11 / 3 * γ * β) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Matrix.det_fin_two_of]
  linear_combination (-(β ^ 2) / 9) * h2

/-- Eq. (7.88): both eigenvalues `λ_σ = eig788 γ β σ` (σ = ±1) of the first block are roots of its
determinant equation. -/
theorem block1_eig_7_88 (β γ σ : ℝ) (hσ : σ ^ 2 = 1) :
    Matrix.det !![γ - 2 / 3 * β - eig788 γ β σ, √2 / 3 * β;
                  √2 / 3 * β, 5 * γ - 1 / 3 * β - eig788 γ β σ] = 0 := by
  rw [block1_det_7_88]
  exact eig788_char γ β σ hσ

/-- Eq. (7.88): the second block has eigenvalues `eig788 γ (−β) σ`. -/
theorem block2_eig_7_88 (β γ σ : ℝ) (hσ : σ ^ 2 = 1) :
    Matrix.det !![γ + 2 / 3 * β - eig788 γ (-β) σ, √2 / 3 * β;
                  √2 / 3 * β, 5 * γ + 1 / 3 * β - eig788 γ (-β) σ] = 0 := by
  rw [block2_det_7_88]
  have h := eig788_char γ (-β) σ hσ
  linear_combination h

/-- Griffiths Table 7.2, rows 5–6 in terms of the Eq. (7.88) eigenvalues: the table energies are
`E₂ − λ_σ` with `σ = −1` (entry 5) and `σ = +1` (entry 6). -/
theorem table72_block1 (E2 γ β : ℝ) :
    table72 E2 γ β 4 = E2 - eig788 γ β (-1) ∧ table72 E2 γ β 5 = E2 - eig788 γ β 1 := by
  unfold table72 eig788
  constructor <;> simp <;> ring


/-! ## 10. Vector form of the Zeeman Hamiltonian (Eqs. 7.70–7.73) -/

/-- Dot product of two vectors in `ℝ³` (components indexed by `Fin 3`). -/
def dot3 (a b : Fin 3 → ℝ) : ℝ := ∑ i, a i * b i

/-- Griffiths Eqs. (7.70)–(7.73), vector form: with `μ_l = −(e/2m) L` (Eq. 7.72) and
`μ_s = −(e/m) S` (Eq. 7.71), `H_Z = −(μ_l + μ_s)·B_ext = (e/2m)(L + 2S)·B_ext`. -/
theorem zeeman_eq_7_73_vec (e m : ℝ) (B L S : Fin 3 → ℝ) :
    dot3 (fun i => -(-(e / (2 * m)) * L i + -(e / m) * S i)) B
      = e / (2 * m) * dot3 (fun i => L i + 2 * S i) B := by
  unfold dot3
  simp only [Fin.sum_univ_three]
  ring

/-! ## 11. Wigner–Eckart proportionality (Problem 7.25, Eq. 7.82) and the Eq. 7.85 algebra -/

/-- Griffiths Problem 7.25 (algebraic core of Eq. 7.82). By the Wigner–Eckart theorem the matrix
elements of any vector operator `V` in an angular-momentum basis are `⟨i|V_q|k⟩ = red_V · C_{ik}`
with a common Clebsch–Gordan factor `C_{ik}`; similarly for `W`. If the reduced element of `W`
is nonzero, the two sets of matrix elements are proportional, `v_i = α w_i`, with
`α = red_V / red_W`. (The book's Eq. (7.82) is this statement for `W = J`, whose reduced matrix
element is nonzero.) The Wigner–Eckart input is taken as hypothesis. -/
theorem problem7_25_core {ι : Type*} (C : ι → ℂ) (redV redW : ℂ) (hW : redW ≠ 0)
    (v w : ι → ℂ) (hv : ∀ i, v i = redV * C i) (hw : ∀ i, w i = redW * C i) :
    ∃ α : ℂ, ∀ i, v i = α * w i := by
  refine ⟨redV / redW, fun i => ?_⟩
  rw [hv i, hw i]
  field_simp

/-- Griffiths Eq. (7.85), algebraic core: for a state that is an eigenstate of `L_z` and `S_z`
with `⟨L_x⟩ = ⟨L_y⟩ = ⟨S_x⟩ = ⟨S_y⟩ = 0` (as in the book), the expectation value of
`S·L = S_x L_x + S_y L_y + S_z L_z` is `⟨S_z⟩⟨L_z⟩ = ħ² m_ℓ m_s`. -/
theorem eq_7_85_expectation (ħ mℓ ms Sx Sy Sz Lx Ly Lz : ℝ)
    (hSx : Sx = 0) (hSy : Sy = 0) (hLx : Lx = 0) (hLy : Ly = 0)
    (hSz : Sz = ħ * ms) (hLz : Lz = ħ * mℓ) :
    Sx * Lx + Sy * Ly + Sz * Lz = ħ ^ 2 * mℓ * ms := by
  rw [hSx, hSy, hLx, hLy, hSz, hLz]
  ring

/-! ## 12. Items not formalised as theorems

Eq. (7.77) and Problem 7.30 require the Wigner–Eckart theorem, Clebsch–Gordan tables and a
general angular-momentum eigenbasis (Chapter 6 infrastructure not in this project), so they are
not formalised here; see the coverage list. The only algebraic core for Eq. (7.82) is
`problem7_25_core` above. -/

/-- Griffiths Problem 7.23 (estimate, formal closed form only): the internal field of Eq. (7.60),
`B_int = (1/4πε₀)(e/mc²r³) L`, has magnitude `e ħ √(ℓ(ℓ+1)) ⟨1/r³⟩ /(4πε₀ m c²)` with
`⟨1/r³⟩` from Eq. (7.66). The numerical estimate (≈ 12 T for hydrogen) is not formalised. -/
def internalFieldMag (e ε₀ ħ m c ℓ n a : ℝ) : ℝ :=
  e * ħ * Real.sqrt (ℓ * (ℓ + 1)) / (4 * π * ε₀ * m * c ^ 2)
    * (1 / (ℓ * (ℓ + 1 / 2) * (ℓ + 1) * n ^ 3 * a ^ 3))

end Griffiths.Ch7
