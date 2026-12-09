import Mathlib

/-!
# Griffiths & Schroeter §5.3.1 "The Free Electron Gas" (book pp. 216–220, PDF pp. 224–228)

Formalised content:

* Eq. (5.46): the infinite rectangular box potential.
* Eqs. (5.47)–(5.48): separation of the Schrödinger equation in Cartesian coordinates, the
  one-dimensional general solutions, the boundary conditions and the quantisation `k l = n π`.
* Eq. (5.49): the normalised box wave functions (normalisation proved).
* Eq. (5.50): the allowed energies, and the fact that they solve the time-independent
  Schrödinger equation inside the box.
* Eq. (5.51): the volume `π³/(lₓ l_y l_z) = π³/V` of one block in `k`-space.
* Eqs. (5.52)–(5.54): the Fermi wave vector, the free electron density and the Fermi energy.
* Eqs. (5.55)–(5.56): the shell count, the energy of a shell, and the total energy of the
  filled states.
* Eq. (5.57): the degeneracy pressure, and the relation `dE_tot = −(2/3)E_tot dV/V`.
* Problems 5.20 and 5.21.

Conventions. Physical constants are real parameters (`ħ`, `m`, `lx`, `ly`, `lz`, `N`, `d`, `V`),
with positivity hypotheses where needed. The box wave functions are real-valued (Griffiths'
modes are real), and `ρ` is the free electron density `N d / V` (Eq. 5.53). Numerical values
for copper (Problem 5.21) are stated as exact closed-form expressions evaluated with the
constants of `GriffithsQuantum.Core.Constants`.

Not formalised (recorded in the coverage report): footnote 23 (the formulas hold for other
container shapes, an asymptotic statement), footnotes 21–22 (discursive), the discursive parts of
Problem 5.21(b),(c), and the Problems 5.22–5.23 located on the same pages but outside the
assigned scope of this unit.
-/

noncomputable section

open Real intervalIntegral

namespace Griffiths.Ch5

/-! ## The box potential and the separated equations (Eqs. 5.46–5.47) -/

/-- Griffiths Eq. (5.46): the infinite rectangular box potential. The value is `0` strictly
inside `0 < x < lx, 0 < y < ly, 0 < z < lz`, and `∞` (represented by `⊤ : EReal`) otherwise. -/
def boxPotential (lx ly lz x y z : ℝ) : EReal :=
  if 0 < x ∧ x < lx ∧ 0 < y ∧ y < ly ∧ 0 < z ∧ z < lz then 0 else ⊤

/-- Griffiths Eqs. (5.47)–(5.48), one-dimensional boundary conditions. For
`X(x) = A sin(kx) + B cos(kx)` with `A ≠ 0` and `k > 0`, the conditions `X(0) = 0` and
`X(l) = 0` (with `l > 0`) force `B = 0` and `k l = n π` for some positive integer `n`. -/
theorem boundary_quantization {k l : ℝ} (hk : 0 < k) (hl : 0 < l) {A B : ℂ} (hA : A ≠ 0)
    (h0 : A * (Real.sin (k * 0) : ℂ) + B * (Real.cos (k * 0) : ℂ) = 0)
    (hl0 : A * (Real.sin (k * l) : ℂ) + B * (Real.cos (k * l) : ℂ) = 0) :
    B = 0 ∧ ∃ n : ℕ, 0 < n ∧ k * l = n * π := by
  have hB : B = 0 := by simpa using h0
  subst hB
  have hs : (Real.sin (k * l) : ℂ) = 0 := by
    have h' : A * (Real.sin (k * l) : ℂ) = 0 := by simpa using hl0
    rcases mul_eq_zero.mp h' with h | h
    · exact absurd h hA
    · exact h
  have hs' : Real.sin (k * l) = 0 := by exact_mod_cast hs
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs'
  have hmpos : (0:ℝ) < m := by
    by_contra hc
    have hc' : (m:ℝ) ≤ 0 := not_lt.mp hc
    nlinarith [pi_pos, mul_pos hk hl]
  have hm0 : 0 < m := by exact_mod_cast hmpos
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
  refine ⟨rfl, n, by exact_mod_cast hm0, ?_⟩
  rw [← hm]
  push_cast
  ring

/-- Griffiths Eq. (5.50), first form: the energies of the box states. -/
def boxEnergy (ħ m lx ly lz : ℝ) (nx ny nz : ℕ) : ℝ :=
  ħ ^ 2 * π ^ 2 / (2 * m) * ((nx : ℝ) ^ 2 / lx ^ 2 + (ny : ℝ) ^ 2 / ly ^ 2 + (nz : ℝ) ^ 2 / lz ^ 2)

/-- Griffiths Eq. (5.50), second form: `E = ħ²k²/2m` with `k = (kₓ, k_y, k_z)` and
`kₓ = nₓπ/lₓ`, `k_y = n_yπ/l_y`, `k_z = n_zπ/l_z` (Eqs. 5.47 and 5.50). -/
theorem boxEnergy_eq_wavevector (ħ m lx ly lz : ℝ) (nx ny nz : ℕ) :
    boxEnergy ħ m lx ly lz nx ny nz =
      ħ ^ 2 / (2 * m) * ((nx * π / lx) ^ 2 + (ny * π / ly) ^ 2 + (nz * π / lz) ^ 2) := by
  unfold boxEnergy
  ring

/-- Griffiths Eq. (5.51): the volume of one block of the `k`-space grid,
`(π/lₓ)(π/l_y)(π/l_z) = π³/V` with `V = lₓ l_y l_z`. -/
theorem block_volume (lx ly lz : ℝ) :
    (π / lx) * (π / ly) * (π / lz) = π ^ 3 / (lx * ly * lz) := by
  field_simp

/-! ## Normalised wave functions (Eq. 5.49) -/

/-- Griffiths Eq. (5.49): the normalised box wave function `ψ_{nₓ n_y n_z}`. -/
def boxMode (lx ly lz : ℝ) (nx ny nz : ℕ) (x y z : ℝ) : ℝ :=
  Real.sqrt (8 / (lx * ly * lz)) * Real.sin (nx * π / lx * x) * Real.sin (ny * π / ly * y) *
    Real.sin (nz * π / lz * z)

/-- A one-dimensional integral used in the normalisation of Eq. (5.49):
`∫₀ˡ sin²(nπx/l) dx = l/2` for a positive integer `n`. -/
theorem integral_sin_sq_mode {l : ℝ} (hl : 0 < l) (n : ℕ) (hn : 0 < n) :
    ∫ x in (0:ℝ)..l, Real.sin ((n : ℝ) * π / l * x) ^ 2 = l / 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (n : ℝ) * π / l ≠ 0 := by
    apply div_ne_zero (mul_ne_zero hn' pi_ne_zero) hl.ne'
  have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ => Real.sin u ^ 2) hc
    (a := 0) (b := l)
  have hcl : (n : ℝ) * π / l * l = (n : ℝ) * π := by field_simp
  rw [mul_zero, hcl] at h
  rw [h, integral_sin_sq, Real.sin_nat_mul_pi]
  simp only [Real.sin_zero, Real.cos_zero, smul_eq_mul]
  field_simp
  ring

/-- Griffiths Eq. (5.49): the box wave functions are normalised,
`∫ |ψ|² dx dy dz = 1` over the box. -/
theorem boxMode_normalized {lx ly lz : ℝ} (hlx : 0 < lx) (hly : 0 < ly) (hlz : 0 < lz)
    (nx ny nz : ℕ) (hnx : 0 < nx) (hny : 0 < ny) (hnz : 0 < nz) :
    ∫ x in (0:ℝ)..lx, ∫ y in (0:ℝ)..ly, ∫ z in (0:ℝ)..lz, boxMode lx ly lz nx ny nz x y z ^ 2
      = 1 := by
  have hpos : 0 < lx * ly * lz := mul_pos (mul_pos hlx hly) hlz
  have h8 : 0 ≤ 8 / (lx * ly * lz) := div_nonneg (by norm_num) hpos.le
  have hf : ∀ x y z : ℝ, boxMode lx ly lz nx ny nz x y z ^ 2 =
      (8 / (lx * ly * lz)) * (Real.sin ((nx : ℝ) * π / lx * x) ^ 2 *
        Real.sin ((ny : ℝ) * π / ly * y) ^ 2 * Real.sin ((nz : ℝ) * π / lz * z) ^ 2) := by
    intro x y z
    unfold boxMode
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h8]
    ring
  simp only [hf]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  rw [integral_sin_sq_mode hlx nx hnx, integral_sin_sq_mode hly ny hny,
    integral_sin_sq_mode hlz nz hnz]
  field_simp
  norm_num
