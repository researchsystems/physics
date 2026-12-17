import Mathlib

/-!
# The hydrogen molecule (Griffiths & Schroeter, §8.4)

Section 8.4 adds a second electron to the hydrogen molecule ion of §8.3 (protons
fixed at separation `R`). The Hamiltonian (Eq. 8.54) has six Coulomb terms. The
variational trial states are the Heitler–London states `ψ_s = A_s[ψ₀(r₁)ψ₀(r₂') +
s ψ₀(r₁')ψ₀(r₂)]`, `s = +1` (singlet, Eq. 8.55) and `s = −1` (triplet, Eq. 8.56).
Their normalization (Eqs. 8.58–8.60), electron kinetic energy (Eqs. 8.61–8.62),
electron–proton energy (Eq. 8.63), electron–electron energy (Eqs. 8.64–8.67), total
energy (Eq. 8.68) and exchange splitting (Eq. 8.69) are computed. The two-body
integrals `D₂`, `X₂` (Eqs. 8.65–8.66) and their closed forms (Eqs. 8.70–8.72) are
recorded. Problem 8.12 (antisymmetric state in molecular orbitals), Problem 8.13
(Eq. 8.63) and Problem 8.14 (`D₂` and the electron density `Φ`) are included.

## Formalisation strategy

* The hydrogen-atom eigen-relations, the overlap `I` (Eq. 8.43), the one-electron
  integrals `D`, `X` (Eqs. 8.46–8.49) and the reflection symmetry of the two protons
  are carried over from §8.3 as explicit hypotheses on an abstract complex inner
  product space `E` (e.g. `L²(ℝ⁶)`). This is the same convention as
  `Griffiths.Ch8` in `Sec03_HydrogenMoleculeIon.lean`. All energy identities of §8.4
  are then proved from these hypotheses by algebra.
* Quantities that are genuinely three-dimensional integrals (`D₂`, `X₂`, `Φ`, the
  normalization integrals) are given as Lean definitions over `EuclideanSpace ℝ (Fin 3)`.
  Statements that need the 3-D integration theory or the exponential integral (Eqs.
  8.70, 8.71 and Problem 8.14) are recorded as `_statement : Prop` definitions.
* Units: `g = e²/(4π ε₀ a)` is the Coulomb energy scale over the Bohr radius, and
  `E₁ = −g/2` is the hydrogen ground-state energy (Griffiths Eqs. 4.70, 4.72).
-/

noncomputable section

open MeasureTheory Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Griffiths.Ch8

/-! ## Setting -/

/-- Position space `ℝ³` for each electron. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Hydrogen ground state, Griffiths Eq. (8.37): `ψ₀(r) = (π a³)^{-1/2} e^{-r/a}`. -/
def groundState (a : ℝ) (r : Vec3) : ℝ :=
  Real.exp (-‖r‖ / a) / Real.sqrt (Real.pi * a ^ 3)

/-- Griffiths Eqs. (8.55) and (8.56): the trial state
`ψ_s(r₁, r₂) = A_s [ψ₀(r₁) ψ₀(r₂') + s ψ₀(r₁') ψ₀(r₂)]` with `s = +1` (symmetric
spatial state, singlet spin, Eq. 8.55) or `s = −1` (antisymmetric, triplet, Eq. 8.56).
The second proton sits at `Rv` (so `‖Rv‖ = R`), and `r₁' = r₁ − Rv`, `r₂' = r₂ − Rv`
are the distances of the electrons from it. -/
def trialState (a : ℝ) (Rv : Vec3) (s A : ℝ) (r1 r2 : Vec3) : ℝ :=
  A * (groundState a r1 * groundState a (r2 - Rv)
    + s * (groundState a (r1 - Rv) * groundState a r2))

/-- Griffiths Eq. (8.54), potential-energy part of the H₂ Hamiltonian:
`(e²/4π ε₀) (1/r₁₂ + 1/R − 1/r₁ − 1/r₁' − 1/r₂ − 1/r₂')`, with `K = e²/4π ε₀`.
The kinetic part `−(ħ²/2m)(∇₁² + ∇₂²)` is carried by the abstract operators below. -/
def h2Potential (K R r1 r1' r2 r2' r12 : ℝ) : ℝ :=
  K * (1 / r12 + 1 / R - 1 / r1 - 1 / r1' - 1 / r2 - 1 / r2')

/-- Griffiths Eq. (8.72): `Ĩ = e^{R/a} (1 − R/a + (1/3)(R/a)²)`, i.e. the overlap `I`
with the sign of `R` switched. -/
def itildeClosed (x : ℝ) : ℝ := Real.exp x * (1 - x + x ^ 2 / 3)

/-- Overlap integral closed form, Griffiths Eq. (8.43), with `x = R/a`:
`I = e^{-x} (1 + x + x²/3)`. -/
def overlapClosed (x : ℝ) : ℝ := Real.exp (-x) * (1 + x + x ^ 2 / 3)

/-- Griffiths Eq. (8.72): `Ĩ` is `I` with `R → −R`. -/
theorem itilde_eq_overlap_neg (x : ℝ) : itildeClosed x = overlapClosed (-x) := by
  unfold itildeClosed overlapClosed
  rw [neg_neg]
  ring

/-- Griffiths Eq. (4.70)/(4.72) as used in §8.4: the hydrogen ground-state energy
`E₁ = −ħ²/(2 m a²)` equals `−K/(2a)` with `K = e²/4π ε₀`, when the Bohr radius is
`a = 4π ε₀ ħ²/(m e²)`. -/
theorem groundEnergy_eq (ħ m e ε0 : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (he : e ≠ 0)
    (hε : ε0 ≠ 0) :
    -ħ ^ 2 / (2 * m * (4 * Real.pi * ε0 * ħ ^ 2 / (m * e ^ 2)) ^ 2)
      = -(e ^ 2 / (4 * Real.pi * ε0)) / (2 * (4 * Real.pi * ε0 * ħ ^ 2 / (m * e ^ 2))) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-! ## Two-electron algebra (Eqs. 8.58–8.69)

The abstract setting: `α = ψ₀(r₁)ψ₀(r₂')` and `β = ψ₀(r₁')ψ₀(r₂)` are the two
product orbitals of Eq. (8.55). Their inner products are `⟨α|α⟩ = ⟨β|β⟩ = 1` and
`⟨α|β⟩ = I²` (Eq. 8.40 squared). The operators are `W₁ = a/r₁`, `W₁' = a/r₁'`,
`W₁₂ = a/r₁₂` (multiplication operators, dimensionless), and the Hamiltonian pieces
enter through the hydrogen eigen-relations, e.g. `T₁ α = E₁ α + (K/r₁) α`.
-/

section TwoElectron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Griffiths Eqs. (8.58)–(8.59) (normalization expansion): for the trial vector
`A (α + s β)` with `s² = 1`, `⟨ψ|ψ⟩ = |A|² (2 + 2 s I²)`, where `⟨α|α⟩ = ⟨β|β⟩ = 1`
and `⟨α|β⟩ = I²` (Eq. 8.40). -/
theorem trial_inner_self (A : ℂ) (α β : E) (s ov : ℝ) (hs : s ^ 2 = 1)
    (hαα : ⟪α, α⟫_ℂ = 1) (hββ : ⟪β, β⟫_ℂ = 1) (hαβ : ⟪α, β⟫_ℂ = (ov : ℂ) ^ 2) :
    ⟪A • (α + (s : ℂ) • β), A • (α + (s : ℂ) • β)⟫_ℂ
      = (Complex.normSq A : ℂ) * (2 + 2 * (s : ℂ) * (ov : ℂ) ^ 2) := by
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hβα : ⟪β, α⟫_ℂ = (ov : ℂ) ^ 2 := by
    rw [← inner_conj_symm, hαβ, map_pow, Complex.conj_ofReal]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    hαα, hββ, hαβ, hβα, Complex.conj_ofReal]
  rw [Complex.normSq_eq_conj_mul_self]
  linear_combination ((starRingEnd ℂ) A * A) * hsC

/-- Griffiths Eq. (8.60): the normalization constant `|A_s|² = 1/(2(1 + s I²))`, obtained
from the normalization condition `⟨ψ|ψ⟩ = 1` of the trial state (Eq. 8.59). -/
theorem normSq_coeff_8_60 (A : ℂ) (α β : E) (s ov : ℝ) (hs : s ^ 2 = 1)
    (hαα : ⟪α, α⟫_ℂ = 1) (hββ : ⟪β, β⟫_ℂ = 1) (hαβ : ⟪α, β⟫_ℂ = (ov : ℂ) ^ 2)
    (hden : 1 + s * ov ^ 2 ≠ 0)
    (hnorm : ⟪A • (α + (s : ℂ) • β), A • (α + (s : ℂ) • β)⟫_ℂ = 1) :
    Complex.normSq A = 1 / (2 * (1 + s * ov ^ 2)) := by
  rw [trial_inner_self A α β s ov hs hαα hββ hαβ] at hnorm
  have h2 : ((Complex.normSq A * (2 + 2 * s * ov ^ 2) : ℝ) : ℂ) = 1 := by
    push_cast
    exact hnorm
  have h3 : Complex.normSq A * (2 + 2 * s * ov ^ 2) = 1 := by exact_mod_cast h2
  rw [eq_div_iff (mul_ne_zero two_ne_zero hden)]
  linear_combination h3

/-- Griffiths Eqs. (8.61)–(8.62), kinetic energy of electron 1 (in the abstract setting):
`⟨ψ|T₁|ψ⟩ = E₁ + (K/a)(1 + s I X)/(1 + s I²)`. Here `T₁ α = E₁ α + g W₁ α` and
`T₁ β = E₁ β + g W₁' β` with `g = K/a`; the one-electron integrals are
`⟨α|W₁ α⟩ = 1`, `⟨β|W₁' β⟩ = 1`, and the exchange-type matrix elements
`⟨α|W₁' β⟩ = ⟨β|W₁ α⟩ = X I` (Eqs. 8.46–8.47 with reflection symmetry). -/
theorem kinetic_8_62 (T1 W1 W1' : E →ₗ[ℂ] E) (A : ℂ) (α β : E) (s ov xx e1 g : ℝ)
    (hs : s ^ 2 = 1) (hαα : ⟪α, α⟫_ℂ = 1) (hββ : ⟪β, β⟫_ℂ = 1)
    (hαβ : ⟪α, β⟫_ℂ = (ov : ℂ) ^ 2)
    (hT1α : T1 α = (e1 : ℂ) • α + (g : ℂ) • W1 α)
    (hT1β : T1 β = (e1 : ℂ) • β + (g : ℂ) • W1' β)
    (hαW1α : ⟪α, W1 α⟫_ℂ = 1) (hββW1' : ⟪β, W1' β⟫_ℂ = 1)
    (hαW1'β : ⟪α, W1' β⟫_ℂ = (xx : ℂ) * (ov : ℂ))
    (hβW1α : ⟪β, W1 α⟫_ℂ = (xx : ℂ) * (ov : ℂ))
    (hden : 1 + s * ov ^ 2 ≠ 0)
    (hnorm : ⟪A • (α + (s : ℂ) • β), A • (α + (s : ℂ) • β)⟫_ℂ = 1) :
    ⟪A • (α + (s : ℂ) • β), T1 (A • (α + (s : ℂ) • β))⟫_ℂ
      = ((e1 + g * (1 + s * xx * ov) / (1 + s * ov ^ 2) : ℝ) : ℂ) := by
  have hβα : ⟪β, α⟫_ℂ = (ov : ℂ) ^ 2 := by
    rw [← inner_conj_symm, hαβ, map_pow, Complex.conj_ofReal]
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hdenC : (1 + (s : ℂ) * (ov : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden
  have hn := normSq_coeff_8_60 A α β s ov hs hαα hββ hαβ hden hnorm
  have key : ⟪A • (α + (s : ℂ) • β), T1 (A • (α + (s : ℂ) • β))⟫_ℂ
      = (Complex.normSq A : ℂ) * (2 * (e1 : ℂ) * (1 + (s : ℂ) * (ov : ℂ) ^ 2)
          + 2 * (g : ℂ) * (1 + (s : ℂ) * (xx : ℂ) * (ov : ℂ))) := by
    simp only [map_smul, map_add, hT1α, hT1β, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, hαα, hββ, hαβ, hβα, hαW1α, hββW1', hαW1'β, hβW1α,
      Complex.conj_ofReal]
    rw [Complex.normSq_eq_conj_mul_self]
    linear_combination ((starRingEnd ℂ) A * A * ((e1 : ℂ) + (g : ℂ))) * hsC
  rw [key, hn]
  push_cast
  field_simp

/-- Griffiths Eq. (8.63) (also Problem 8.13): electron–proton potential energy of
electron 1 with proton A, `⟨−(K/r₁)⟩ = −(1/2)(K/a)(1 + D + 2 s I X)/(1 + s I²)`.
Here `V = −g W₁` with `g = K/a`, `⟨β|W₁ β⟩ = D` is the direct integral (Eq. 8.46), and
`⟨α|W₁ β⟩ = ⟨β|W₁ α⟩ = I X`. -/
theorem electronProton_8_63 (V W1 : E →ₗ[ℂ] E) (A : ℂ) (α β : E) (s ov xx dd g : ℝ)
    (hs : s ^ 2 = 1) (hαα : ⟪α, α⟫_ℂ = 1) (hββ : ⟪β, β⟫_ℂ = 1)
    (hαβ : ⟪α, β⟫_ℂ = (ov : ℂ) ^ 2)
    (hV : V = (-(g : ℂ)) • W1)
    (hαW1α : ⟪α, W1 α⟫_ℂ = 1) (hββW1 : ⟪β, W1 β⟫_ℂ = (dd : ℂ))
    (hαW1β : ⟪α, W1 β⟫_ℂ = (xx : ℂ) * (ov : ℂ))
    (hβW1α : ⟪β, W1 α⟫_ℂ = (xx : ℂ) * (ov : ℂ))
    (hden : 1 + s * ov ^ 2 ≠ 0)
    (hnorm : ⟪A • (α + (s : ℂ) • β), A • (α + (s : ℂ) • β)⟫_ℂ = 1) :
    ⟪A • (α + (s : ℂ) • β), V (A • (α + (s : ℂ) • β))⟫_ℂ
      = ((-(1 / 2) * g * (1 + dd + 2 * s * xx * ov) / (1 + s * ov ^ 2) : ℝ) : ℂ) := by
  have hβα : ⟪β, α⟫_ℂ = (ov : ℂ) ^ 2 := by
    rw [← inner_conj_symm, hαβ, map_pow, Complex.conj_ofReal]
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hdenC : (1 + (s : ℂ) * (ov : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden
  have hn := normSq_coeff_8_60 A α β s ov hs hαα hββ hαβ hden hnorm
  have key : ⟪A • (α + (s : ℂ) • β), V (A • (α + (s : ℂ) • β))⟫_ℂ
      = (Complex.normSq A : ℂ) * ((-(g : ℂ)) * (1 + dd + 2 * (s : ℂ) * (xx : ℂ) * (ov : ℂ))) := by
    subst hV
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left,
      inner_smul_right, inner_add_left, inner_add_right, hαα, hββ, hαβ, hβα, hαW1α, hββW1,
      hαW1β, hβW1α, Complex.conj_ofReal]
    rw [Complex.normSq_eq_conj_mul_self]
    linear_combination ((starRingEnd ℂ) A * A * (-(g : ℂ)) * (dd : ℂ)) * hsC
  rw [key, hn]
  push_cast
  field_simp

/-- Griffiths Eqs. (8.64)–(8.67), electron–electron potential energy:
`⟨a/r₁₂⟩ = (D₂ + s X₂)/(1 + s I²)` in units of `K/a`; i.e.
`⟨V_ee⟩ = (K/a)(D₂ ± X₂)/(1 ± I²)`. Here `⟨α|W₁₂ α⟩ = ⟨β|W₁₂ β⟩ = D₂` (Eq. 8.65) and
`⟨α|W₁₂ β⟩ = ⟨β|W₁₂ α⟩ = X₂` (Eq. 8.66). -/
theorem electronElectron_8_67 (Vee W12 : E →ₗ[ℂ] E) (A : ℂ) (α β : E) (s ov d2 x2 g : ℝ)
    (hs : s ^ 2 = 1) (hαα : ⟪α, α⟫_ℂ = 1) (hββ : ⟪β, β⟫_ℂ = 1)
    (hαβ : ⟪α, β⟫_ℂ = (ov : ℂ) ^ 2)
    (hV : Vee = (g : ℂ) • W12)
    (hαW : ⟪α, W12 α⟫_ℂ = (d2 : ℂ)) (hβW : ⟪β, W12 β⟫_ℂ = (d2 : ℂ))
    (hαWβ : ⟪α, W12 β⟫_ℂ = (x2 : ℂ)) (hβWα : ⟪β, W12 α⟫_ℂ = (x2 : ℂ))
    (hden : 1 + s * ov ^ 2 ≠ 0)
    (hnorm : ⟪A • (α + (s : ℂ) • β), A • (α + (s : ℂ) • β)⟫_ℂ = 1) :
    ⟪A • (α + (s : ℂ) • β), Vee (A • (α + (s : ℂ) • β))⟫_ℂ
      = ((g * (d2 + s * x2) / (1 + s * ov ^ 2) : ℝ) : ℂ) := by
  have hβα : ⟪β, α⟫_ℂ = (ov : ℂ) ^ 2 := by
    rw [← inner_conj_symm, hαβ, map_pow, Complex.conj_ofReal]
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hdenC : (1 + (s : ℂ) * (ov : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden
  have hn := normSq_coeff_8_60 A α β s ov hs hαα hββ hαβ hden hnorm
  have key : ⟪A • (α + (s : ℂ) • β), Vee (A • (α + (s : ℂ) • β))⟫_ℂ
      = (Complex.normSq A : ℂ) * ((g : ℂ) * (2 * (d2 : ℂ) + 2 * (s : ℂ) * (x2 : ℂ))) := by
    subst hV
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left,
      inner_smul_right, inner_add_left, inner_add_right, hαW, hβW, hαWβ, hβWα,
      Complex.conj_ofReal]
    rw [Complex.normSq_eq_conj_mul_self]
    linear_combination ((starRingEnd ℂ) A * A * (g : ℂ) * (d2 : ℂ)) * hsC
  rw [key, hn]
  push_cast
  field_simp

/-- Griffiths Eq. (8.68), total energy of the singlet/triplet trial states. Two electrons
contribute twice the kinetic energy (Eq. 8.62), there are four electron–proton terms
(each Eq. 8.63), the electron–electron term is Eq. (8.67), and the proton–proton term
is `K/R = g a/R`. With `E₁ = −g/2` the sum equals
`⟨H⟩_s = 2E₁ [1 − a/R + (2D − D₂ + s(2 I X − X₂))/(1 + s I²)]`. -/
theorem totalEnergy_8_68 (g a R dd d2 x2 ov xx s e1 : ℝ) (hE1 : e1 = -g / 2) (hR : R ≠ 0)
    (hden : 1 + s * ov ^ 2 ≠ 0) :
    2 * (e1 + g * (1 + s * xx * ov) / (1 + s * ov ^ 2))
      + 4 * (-(1 / 2) * g * (1 + dd + 2 * s * xx * ov) / (1 + s * ov ^ 2))
      + g * (d2 + s * x2) / (1 + s * ov ^ 2) + g * a / R
    = 2 * e1 * (1 - a / R + (2 * dd - d2 + s * (2 * ov * xx - x2)) / (1 + s * ov ^ 2)) := by
  subst hE1
  field_simp
  ring

/-- Griffiths Eq. (8.69), exchange splitting `J = ⟨H⟩₊ − ⟨H⟩₋ = 4E₁[(D₂ − 2D)I² − (X₂ − 2IX)]/(1 − I⁴)`
in the Heitler–London approximation. Uses Eq. (8.68) at `s = ±1`. -/
theorem exchangeSplitting_8_69 (dd d2 x2 ov xx a R e1 : ℝ) (hR : R ≠ 0)
    (hI : ov ^ 2 ≠ 1) :
    2 * e1 * (1 - a / R + (2 * dd - d2 + 1 * (2 * ov * xx - x2)) / (1 + 1 * ov ^ 2))
      - 2 * e1 * (1 - a / R + (2 * dd - d2 + (-1) * (2 * ov * xx - x2)) / (1 + (-1) * ov ^ 2))
    = 4 * e1 * ((d2 - 2 * dd) * ov ^ 2 - (x2 - 2 * ov * xx)) / (1 - ov ^ 4) := by
  have h1 : (1 : ℝ) - ov ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hI)
  have h2 : (1 : ℝ) - ov ^ 4 ≠ 0 := by
    have : (1 : ℝ) - ov ^ 4 = (1 - ov ^ 2) * (1 + ov ^ 2) := by ring
    rw [this]
    exact mul_ne_zero h1 (by positivity)
  have h3 : (1 : ℝ) + ov ^ 2 ≠ 0 := by positivity
  rw [show (1 : ℝ) + 1 * ov ^ 2 = 1 + ov ^ 2 by ring,
    show (1 : ℝ) + (-1) * ov ^ 2 = 1 - ov ^ 2 by ring,
    show (1 : ℝ) * (2 * ov * xx - x2) = 2 * ov * xx - x2 by ring,
    show (-1 : ℝ) * (2 * ov * xx - x2) = -(2 * ov * xx - x2) by ring]
  field_simp
  ring

end TwoElectron

/-! ## Two-body integrals (Eqs. 8.65–8.66) and Eqs. (8.70)–(8.71) -/

/-- Griffiths Eq. (8.65): `D₂ = ∫∫ |ψ₀(r₁)|² (a/r₁₂) |ψ₀(r₂')|² d³r₁ d³r₂`, with
`r₂' = r₂ − Rv`. Electrostatic energy of the two charge clouds. -/
def d2Integral (a : ℝ) (Rv : Vec3) : ℝ :=
  ∫ r1 : Vec3, ∫ r2 : Vec3,
    groundState a r1 ^ 2 * (a / ‖r1 - r2‖) * groundState a (r2 - Rv) ^ 2

/-- Griffiths Eq. (8.66): `X₂ = ∫∫ ψ₀(r₁) ψ₀(r₁') (a/r₁₂) ψ₀(r₂) ψ₀(r₂') d³r₁ d³r₂`
(the exchange term, no classical counterpart). -/
def x2Integral (a : ℝ) (Rv : Vec3) : ℝ :=
  ∫ r1 : Vec3, ∫ r2 : Vec3,
    groundState a r1 * groundState a (r1 - Rv) * (a / ‖r1 - r2‖)
      * groundState a r2 * groundState a (r2 - Rv)

/-- Griffiths Eq. (8.70) closed form of `D₂` (with `x = R/a`):
`D₂ = a/R − e^{−2R/a} [ (1/6)(R/a)² + (3/4)(R/a) + 11/8 + a/R ]`. -/
def d2Closed (a R : ℝ) : ℝ :=
  a / R - Real.exp (-2 * R / a) * ((1 / 6) * (R / a) ^ 2 + (3 / 4) * (R / a) + 11 / 8 + a / R)

/-- Exponential integral `Ei(x) = −∫_{−x}^{∞} e^{−t}/t dt` (for `x < 0`), as used in
Griffiths Eq. (8.71). -/
def expIntEi (x : ℝ) : ℝ := -∫ t in Ioi (-x), Real.exp (-t) / t

/-- Griffiths Eq. (8.71) closed form of the exchange integral `X₂` (quoted in the book
from Sugiura; not derived there), with `x = R/a` and `Ĩ` from Eq. (8.72):
`X₂ = e^{−2R/a}[5/8 − (23/20)(R/a) − (3/5)(R/a)² − (1/15)(R/a)³]
  + (6a/5R) I² [γ + log(R/a) + (Ĩ/I)² Ei(−4R/a) − 2 (Ĩ/I) Ei(−2R/a)]`. -/
def x2Closed (a R : ℝ) : ℝ :=
  Real.exp (-2 * R / a) * (5 / 8 - (23 / 20) * (R / a) - (3 / 5) * (R / a) ^ 2
      - (1 / 15) * (R / a) ^ 3)
    + (6 * a / (5 * R)) * (overlapClosed (R / a)) ^ 2
      * (Real.eulerMascheroniConstant + Real.log (R / a)
        + (itildeClosed (R / a) / overlapClosed (R / a)) ^ 2 * expIntEi (-4 * R / a)
        - 2 * (itildeClosed (R / a) / overlapClosed (R / a)) * expIntEi (-2 * R / a))

/-- Griffiths Problem 8.14(b), Eq. (8.70) (statement only). The proof needs the
three-dimensional integral reduced to `r`, `θ` and the radial integral; this is not
formalised. -/
def problem8_14b_statement : Prop :=
  ∀ a : ℝ, 0 < a → ∀ Rv : Vec3, 0 < ‖Rv‖ → d2Integral a Rv = d2Closed a ‖Rv‖

/-- Griffiths Eq. (8.71) (statement only): the closed form of `X₂` quoted from Sugiura.
The proof needs the three-dimensional exchange integral and the exponential integral;
not formalised. -/
def eq8_71_statement : Prop :=
  ∀ a : ℝ, 0 < a → ∀ Rv : Vec3, 0 < ‖Rv‖ → x2Integral a Rv = x2Closed a ‖Rv‖

/-- Griffiths Problem 8.14(a) (statement only): the electron density potential
`Φ(r₂) = ∫ |ψ₀(r₁)|² (a/|r₁ − r₂|) d³r₁ = a/r₂ − (1 + a/r₂) e^{−2r₂/a}`. -/
def phiIntegral (a : ℝ) (r2 : Vec3) : ℝ :=
  ∫ r1 : Vec3, groundState a r1 ^ 2 * (a / ‖r1 - r2‖)

def problem8_14a_statement : Prop :=
  ∀ a : ℝ, 0 < a → ∀ r2 : Vec3, r2 ≠ 0 →
    phiIntegral a r2 = a / ‖r2‖ - (1 + a / ‖r2‖) * Real.exp (-2 * ‖r2‖ / a)

/-! ## Molecular orbitals and Problem 8.12 -/

namespace Problem8_12

/-- Bonding molecular orbital for one electron (Griffiths Eq. 8.38):
`φ₊(r) = (ψ₀(r) + ψ₀(r')) / √(2(1 + I))`, with `r' = r − Rv`. -/
def phiPlus (a : ℝ) (Rv : Vec3) (I : ℝ) (r : Vec3) : ℝ :=
  (groundState a r + groundState a (r - Rv)) / Real.sqrt (2 * (1 + I))

/-- Anti-bonding molecular orbital for one electron (Griffiths Eq. 8.53):
`φ₋(r) = (ψ₀(r) − ψ₀(r')) / √(2(1 − I))`. -/
def phiMinus (a : ℝ) (Rv : Vec3) (I : ℝ) (r : Vec3) : ℝ :=
  (groundState a r - groundState a (r - Rv)) / Real.sqrt (2 * (1 - I))

/-- Griffiths Problem 8.12: the antisymmetric trial state of Eq. (8.56), with normalization
`A₋ = 1/√(2(1 − I²))`, equals `(1/√2)[φ₋(r₁)φ₊(r₂) − φ₊(r₁)φ₋(r₂)]`. That is, one electron
sits in the bonding orbital and one in the anti-bonding orbital (the spatial part; the
spin part is the triplet state). The overall sign is fixed by Eq. (8.56). Requires
`−1 < I < 1` so that all square roots are of positive numbers. -/
theorem antisym_eq_molecular_orbitals (a : ℝ) (Rv : Vec3) (I : ℝ) (hI1 : -1 < I)
    (hI2 : I < 1) (r1 r2 : Vec3) :
    trialState a Rv (-1) (1 / Real.sqrt (2 * (1 - I ^ 2))) r1 r2
      = (1 / Real.sqrt 2) * (phiMinus a Rv I r1 * phiPlus a Rv I r2
          - phiPlus a Rv I r1 * phiMinus a Rv I r2) := by
  have hu : 0 < Real.sqrt (2 * (1 + I)) := Real.sqrt_pos.mpr (by linarith)
  have hv : 0 < Real.sqrt (2 * (1 - I)) := Real.sqrt_pos.mpr (by linarith)
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu2 : Real.sqrt (2 * (1 + I)) ^ 2 = 2 * (1 + I) := Real.sq_sqrt (by linarith)
  have hv2 : Real.sqrt (2 * (1 - I)) ^ 2 = 2 * (1 - I) := Real.sq_sqrt (by linarith)
  have hsq : Real.sqrt (2 * (1 - I ^ 2))
      = Real.sqrt (2 * (1 + I)) * Real.sqrt (2 * (1 - I)) / Real.sqrt 2 := by
    rw [show 2 * (1 - I ^ 2)
        = (Real.sqrt (2 * (1 + I)) * Real.sqrt (2 * (1 - I)) / Real.sqrt 2) ^ 2 by
          rw [div_pow, mul_pow, hu2, hv2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          ring]
    exact Real.sqrt_sq (by positivity)
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold trialState phiMinus phiPlus
  rw [hsq]
  field_simp
  rw [h22]
  ring

/-- Griffiths Eq. (8.57) (footnote 16): the bonding-orbital product state
`[ψ₀(r₁)+ψ₀(r₁')][ψ₀(r₂)+ψ₀(r₂')] / (2(1+I))` splits into the Heitler–London covalent part
(proportional to the singlet state `ψ₊` of Eq. 8.55, with `A₊ = 1/√(2(1+I²))`) plus the
ionic terms `ψ₀(r₁)ψ₀(r₂) + ψ₀(r₁')ψ₀(r₂')`, which are the two-electrons-on-one-proton
configurations that Heitler–London drops. -/
theorem eq8_57_covalent_ionic_split (a : ℝ) (Rv : Vec3) (I : ℝ) (hI1 : -1 < I)
    (r1 r2 : Vec3) :
    (groundState a r1 + groundState a (r1 - Rv)) * (groundState a r2 + groundState a (r2 - Rv))
        / (2 * (1 + I))
      = Real.sqrt (2 * (1 + I ^ 2)) / (2 * (1 + I))
          * trialState a Rv 1 (1 / Real.sqrt (2 * (1 + I ^ 2))) r1 r2
        + (groundState a r1 * groundState a r2
            + groundState a (r1 - Rv) * groundState a (r2 - Rv)) / (2 * (1 + I)) := by
  have hw : 0 < Real.sqrt (2 * (1 + I ^ 2)) := Real.sqrt_pos.mpr (by positivity)
  have hu : (1 + I) ≠ 0 := by intro h; linarith
  unfold trialState
  field_simp
  ring

end Problem8_12

end Griffiths.Ch8
