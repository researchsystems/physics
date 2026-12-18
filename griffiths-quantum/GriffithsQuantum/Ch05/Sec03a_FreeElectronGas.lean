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
modes are real), and `ρ` is the free electron density `N d / V` (Eq. 5.53). For Problem 5.21 the
copper constants are local copies of the values in `GriffithsQuantum.Core.Constants` (SI units),
so this file does not depend on the Core build. The numerical copper results (E_F, v_F, T_F and the
degeneracy pressure) are proved as bounds on the exact closed forms, using cube-root bracketing
of `k_F³ = 3ρπ²` and `π` bounds from Mathlib.

Not formalised (recorded in the coverage report): footnote 23 (the formulas hold for other
container shapes, an asymptotic statement), footnotes 21–22 (discursive), the discursive parts of
Problem 5.21(b),(c), and Problems 5.22–5.23 located on the same pages but outside the assigned
scope of this unit.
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

/-! ## Separation of variables and the Schrödinger equation (Eqs. 5.47, 5.50) -/

/-- Second partial derivative `∂²ψ/∂x²` of a function of three real variables. -/
def pdx2_3 (ψ : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := deriv (fun s => deriv (fun t => ψ t y z) s) x

/-- Second partial derivative `∂²ψ/∂y²` of a function of three real variables. -/
def pdy2_3 (ψ : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := deriv (fun s => deriv (fun t => ψ x t z) s) y

/-- Second partial derivative `∂²ψ/∂z²` of a function of three real variables. -/
def pdz2_3 (ψ : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := deriv (fun s => deriv (fun t => ψ x y t) s) z

/-- Griffiths Eq. (5.47) (separation step): for a product `X(x) Y(y) Z(z)`,
`∂²ψ/∂x² = X''(x) Y(y) Z(z)`. -/
theorem sep_pdx2 {X Y Z : ℝ → ℝ} (hX : Differentiable ℝ X) (hX' : Differentiable ℝ (deriv X))
    (x y z : ℝ) :
    pdx2_3 (fun a b c => X a * Y b * Z c) x y z = deriv (deriv X) x * Y y * Z z := by
  unfold pdx2_3
  have h1 : ∀ s, deriv (fun t => X t * Y y * Z z) s = deriv X s * Y y * Z z := fun s =>
    (((hX s).hasDerivAt.mul_const (Y y)).mul_const (Z z)).deriv
  simp only [h1]
  exact (((hX' x).hasDerivAt.mul_const (Y y)).mul_const (Z z)).deriv

/-- Griffiths Eq. (5.47) (separation step): `∂²ψ/∂y² = X(x) Y''(y) Z(z)`. -/
theorem sep_pdy2 {X Y Z : ℝ → ℝ} (hY : Differentiable ℝ Y) (hY' : Differentiable ℝ (deriv Y))
    (x y z : ℝ) :
    pdy2_3 (fun a b c => X a * Y b * Z c) x y z = X x * deriv (deriv Y) y * Z z := by
  unfold pdy2_3
  have h1 : ∀ s, deriv (fun t => X x * Y t * Z z) s = X x * deriv Y s * Z z := fun s =>
    (((hY s).hasDerivAt.const_mul (X x)).mul_const (Z z)).deriv
  simp only [h1]
  exact (((hY' y).hasDerivAt.const_mul (X x)).mul_const (Z z)).deriv

/-- Griffiths Eq. (5.47) (separation step): `∂²ψ/∂z² = X(x) Y(y) Z''(z)`. -/
theorem sep_pdz2 {X Y Z : ℝ → ℝ} (hZ : Differentiable ℝ Z) (hZ' : Differentiable ℝ (deriv Z))
    (x y z : ℝ) :
    pdz2_3 (fun a b c => X a * Y b * Z c) x y z = X x * Y y * deriv (deriv Z) z := by
  unfold pdz2_3
  have h1 : ∀ s, deriv (fun t => X x * Y y * Z t) s = X x * Y y * deriv Z s := fun s =>
    ((hZ s).hasDerivAt.const_mul (X x * Y y)).deriv
  simp only [h1]
  exact ((hZ' z).hasDerivAt.const_mul (X x * Y y)).deriv

/-- Griffiths Eqs. (5.47)–(5.50), separation of the time-independent Schrödinger equation: if
`X`, `Y`, `Z` satisfy the one-dimensional equations `−(ħ²/2m) X'' = Eₓ X` (and similarly for `Y`,
`Z`), then `ψ = X Y Z` satisfies `−(ħ²/2m) ∇²ψ = (Eₓ + E_y + E_z) ψ`. -/
theorem separable_TISE {ħ m Ex Ey Ez : ℝ} {X Y Z : ℝ → ℝ}
    (hX : Differentiable ℝ X) (hX' : Differentiable ℝ (deriv X))
    (hY : Differentiable ℝ Y) (hY' : Differentiable ℝ (deriv Y))
    (hZ : Differentiable ℝ Z) (hZ' : Differentiable ℝ (deriv Z))
    (eX : ∀ x, -(ħ ^ 2 / (2 * m)) * deriv (deriv X) x = Ex * X x)
    (eY : ∀ y, -(ħ ^ 2 / (2 * m)) * deriv (deriv Y) y = Ey * Y y)
    (eZ : ∀ z, -(ħ ^ 2 / (2 * m)) * deriv (deriv Z) z = Ez * Z z) (x y z : ℝ) :
    -(ħ ^ 2 / (2 * m)) * (pdx2_3 (fun a b c => X a * Y b * Z c) x y z +
      pdy2_3 (fun a b c => X a * Y b * Z c) x y z +
      pdz2_3 (fun a b c => X a * Y b * Z c) x y z) =
      (Ex + Ey + Ez) * (X x * Y y * Z z) := by
  rw [sep_pdx2 hX hX', sep_pdy2 hY hY', sep_pdz2 hZ hZ']
  linear_combination (Y y * Z z) * eX x + (X x * Z z) * eY y + (X x * Y y) * eZ z

/-- Derivative of a sine mode: `d/dt [K sin(a t)] = K a cos(a t)`. -/
theorem sin_mode_deriv (K a : ℝ) :
    deriv (fun t => K * Real.sin (a * t)) = fun t => K * a * Real.cos (a * t) := by
  funext t
  have h := (((hasDerivAt_id' t).const_mul a).sin).const_mul K
  rw [h.deriv]
  ring

/-- Second derivative of a sine mode: `d²/dt² [K sin(a t)] = −a² K sin(a t)`. -/
theorem sin_mode_second_deriv (K a x : ℝ) :
    deriv (deriv (fun t => K * Real.sin (a * t))) x = -(a ^ 2) * (K * Real.sin (a * x)) := by
  rw [sin_mode_deriv K a]
  have h2 := ((((hasDerivAt_id' x).const_mul a).cos).const_mul (K * a))
  rw [h2.deriv]
  ring

/-- Second derivative of a plain sine mode: `d²/dt² sin(a t) = −a² sin(a t)`. -/
theorem sin_second_deriv' (a x : ℝ) :
    deriv (deriv (fun t => Real.sin (a * t))) x = -(a ^ 2) * Real.sin (a * x) := by
  have h := sin_mode_second_deriv 1 a x
  simpa only [one_mul] using h

/-- Derivative of a plain sine mode: `d/dt sin(a t) = a cos(a t)`. -/
theorem sin_deriv' (a : ℝ) :
    deriv (fun t => Real.sin (a * t)) = fun t => a * Real.cos (a * t) := by
  have h := sin_mode_deriv 1 a
  simpa only [one_mul] using h

/-- Griffiths Eq. (5.47), general solution: `X(x) = A sin(kx) + B cos(kx)` (real constants `A`, `B`,
`k`) satisfies the one-dimensional equation `−(ħ²/2m) X'' = E X` with `E = ħ²k²/2m`. (This shows
the general solution is a solution; uniqueness of solutions is not formalised.) -/
theorem general_solution_ode (ħ m k A B x : ℝ) :
    -(ħ ^ 2 / (2 * m)) * deriv (deriv (fun t => A * Real.sin (k * t) + B * Real.cos (k * t))) x =
      ħ ^ 2 * k ^ 2 / (2 * m) * (A * Real.sin (k * x) + B * Real.cos (k * x)) := by
  have hs : ∀ t, HasDerivAt (fun s => Real.sin (k * s)) (Real.cos (k * t) * k) t := by
    intro t
    have h := ((hasDerivAt_id' t).const_mul k).sin
    convert h using 1
    ring
  have hc : ∀ t, HasDerivAt (fun s => Real.cos (k * s)) (-Real.sin (k * t) * k) t := by
    intro t
    have h := ((hasDerivAt_id' t).const_mul k).cos
    convert h using 1
    ring
  have hd1 : deriv (fun t => A * Real.sin (k * t) + B * Real.cos (k * t)) =
      fun t => A * (Real.cos (k * t) * k) + B * (-Real.sin (k * t) * k) := by
    funext t
    exact (((hs t).const_mul A).add ((hc t).const_mul B)).deriv
  have hd2 : ∀ t, HasDerivAt (fun t => A * (Real.cos (k * t) * k) + B * (-Real.sin (k * t) * k))
      (A * (-Real.sin (k * t) * k * k) + B * (-(Real.cos (k * t) * k) * k)) t := by
    intro t
    exact (((hc t).mul_const k).const_mul A).add ((((hs t).neg).mul_const k).const_mul B)
  rw [hd1, (hd2 x).deriv]
  ring

/-- Griffiths Eqs. (5.49)–(5.50): the box wave function `ψ_{nₓ n_y n_z}` solves the
time-independent Schrödinger equation inside the box with the energy `E_{nₓ n_y n_z}` of
Eq. (5.50): `−(ħ²/2m) ∇²ψ = E ψ`. -/
theorem boxMode_TISE (ħ m lx ly lz : ℝ) (nx ny nz : ℕ) (x y z : ℝ) :
    -(ħ ^ 2 / (2 * m)) * (pdx2_3 (fun a b c => boxMode lx ly lz nx ny nz a b c) x y z +
      pdy2_3 (fun a b c => boxMode lx ly lz nx ny nz a b c) x y z +
      pdz2_3 (fun a b c => boxMode lx ly lz nx ny nz a b c) x y z) =
      boxEnergy ħ m lx ly lz nx ny nz * boxMode lx ly lz nx ny nz x y z := by
  have hψ : (fun a b c => boxMode lx ly lz nx ny nz a b c) =
      (fun a b c => (Real.sqrt (8 / (lx * ly * lz)) * Real.sin ((nx : ℝ) * π / lx * a)) *
        Real.sin ((ny : ℝ) * π / ly * b) * Real.sin ((nz : ℝ) * π / lz * c)) := rfl
  rw [hψ]
  have hX : Differentiable ℝ (fun t => Real.sqrt (8 / (lx * ly * lz)) *
      Real.sin ((nx : ℝ) * π / lx * t)) := by fun_prop
  have hY : Differentiable ℝ (fun t => Real.sin ((ny : ℝ) * π / ly * t)) := by fun_prop
  have hZ : Differentiable ℝ (fun t => Real.sin ((nz : ℝ) * π / lz * t)) := by fun_prop
  have hX' : Differentiable ℝ (deriv (fun t => Real.sqrt (8 / (lx * ly * lz)) *
      Real.sin ((nx : ℝ) * π / lx * t))) := by
    rw [sin_mode_deriv]; fun_prop
  have hY' : Differentiable ℝ (deriv (fun t => Real.sin ((ny : ℝ) * π / ly * t))) := by
    rw [sin_deriv']; fun_prop
  have hZ' : Differentiable ℝ (deriv (fun t => Real.sin ((nz : ℝ) * π / lz * t))) := by
    rw [sin_deriv']; fun_prop
  have eX : ∀ t, -(ħ ^ 2 / (2 * m)) * deriv (deriv (fun s => Real.sqrt (8 / (lx * ly * lz)) *
      Real.sin ((nx : ℝ) * π / lx * s))) t =
      ħ ^ 2 / (2 * m) * ((nx : ℝ) * π / lx) ^ 2 *
        (Real.sqrt (8 / (lx * ly * lz)) * Real.sin ((nx : ℝ) * π / lx * t)) := by
    intro t
    rw [sin_mode_second_deriv]
    ring
  have eY : ∀ t, -(ħ ^ 2 / (2 * m)) * deriv (deriv (fun s => Real.sin ((ny : ℝ) * π / ly * s)))
      t = ħ ^ 2 / (2 * m) * ((ny : ℝ) * π / ly) ^ 2 * Real.sin ((ny : ℝ) * π / ly * t) := by
    intro t
    rw [sin_second_deriv']
    ring
  have eZ : ∀ t, -(ħ ^ 2 / (2 * m)) * deriv (deriv (fun s => Real.sin ((nz : ℝ) * π / lz * s)))
      t = ħ ^ 2 / (2 * m) * ((nz : ℝ) * π / lz) ^ 2 * Real.sin ((nz : ℝ) * π / lz * t) := by
    intro t
    rw [sin_second_deriv']
    ring
  have key := separable_TISE (Ex := ħ ^ 2 / (2 * m) * ((nx : ℝ) * π / lx) ^ 2)
    (Ey := ħ ^ 2 / (2 * m) * ((ny : ℝ) * π / ly) ^ 2)
    (Ez := ħ ^ 2 / (2 * m) * ((nz : ℝ) * π / lz) ^ 2)
    hX hX' hY hY' hZ hZ' eX eY eZ x y z
  have hE : boxEnergy ħ m lx ly lz nx ny nz =
      ħ ^ 2 / (2 * m) * ((nx : ℝ) * π / lx) ^ 2 + ħ ^ 2 / (2 * m) * ((ny : ℝ) * π / ly) ^ 2 +
        ħ ^ 2 / (2 * m) * ((nz : ℝ) * π / lz) ^ 2 := by
    unfold boxEnergy
    ring
  rw [hE]
  exact key

/-- Griffiths Eq. (5.48)–(5.49): the box wave function vanishes on the walls `x = 0` and `x = lₓ`
(for a positive integer `nₓ`). -/
theorem boxMode_vanish_walls (lx ly lz : ℝ) (nx ny nz : ℕ) (hnx : 0 < nx) (hlx : 0 < lx)
    (y z : ℝ) :
    boxMode lx ly lz nx ny nz 0 y z = 0 ∧ boxMode lx ly lz nx ny nz lx y z = 0 := by
  constructor
  · simp [boxMode]
  · have hl : (nx : ℝ) * π / lx * lx = (nx : ℝ) * π := by field_simp
    simp only [boxMode, hl, Real.sin_nat_mul_pi, mul_zero, zero_mul]

/-- Griffiths Eq. (5.48)–(5.49), the walls `y = 0` and `y = l_y` (for a positive integer `n_y`). -/
theorem boxMode_vanish_walls_y (lx ly lz : ℝ) (nx ny nz : ℕ) (hny : 0 < ny) (hly : 0 < ly)
    (x z : ℝ) :
    boxMode lx ly lz nx ny nz x 0 z = 0 ∧ boxMode lx ly lz nx ny nz x ly z = 0 := by
  constructor
  · simp [boxMode]
  · have hl : (ny : ℝ) * π / ly * ly = (ny : ℝ) * π := by field_simp
    simp only [boxMode, hl, Real.sin_nat_mul_pi, mul_zero, zero_mul]

/-- Griffiths Eq. (5.48)–(5.49), the walls `z = 0` and `z = l_z` (for a positive integer `n_z`). -/
theorem boxMode_vanish_walls_z (lx ly lz : ℝ) (nx ny nz : ℕ) (hnz : 0 < nz) (hlz : 0 < lz)
    (x y : ℝ) :
    boxMode lx ly lz nx ny nz x y 0 = 0 ∧ boxMode lx ly lz nx ny nz x y lz = 0 := by
  constructor
  · simp [boxMode]
  · have hl : (nz : ℝ) * π / lz * lz = (nz : ℝ) * π := by field_simp
    simp only [boxMode, hl, Real.sin_nat_mul_pi, mul_zero, zero_mul]

/-! ## The Fermi sphere, Fermi energy and total energy (Eqs. 5.51–5.57) -/

/-- Griffiths Eq. (5.53): the free electron density `ρ = N d / V`. -/
def freeDensity (N d V : ℝ) : ℝ := N * d / V

/-- Griffiths Eq. (5.52): the Fermi wave vector `k_F = (3ρπ²)^{1/3}`. -/
def fermiWaveVector (ρ : ℝ) : ℝ := (3 * ρ * π ^ 2) ^ ((1 : ℝ) / 3)

/-- Griffiths Eq. (5.54): the Fermi energy `E_F = (ħ²/2m)(3ρπ²)^{2/3}`. -/
def fermiEnergy (ħ m ρ : ℝ) : ℝ := ħ ^ 2 / (2 * m) * (3 * ρ * π ^ 2) ^ ((2 : ℝ) / 3)

/-- Griffiths Eq. (5.52), counting form. The octant of the Fermi sphere,
`(1/8)(4/3)π k_F³`, contains `N d / 2` states (two electrons per state), each occupying the volume
`π³/V` (Eq. 5.51). Hence `k_F³ = 3 (N d / V) π²`. -/
theorem fermi_counting {N d V kF : ℝ}
    (h : 1 / 8 * (4 / 3 * π * kF ^ 3) = N * d / 2 * (π ^ 3 / V)) :
    kF ^ 3 = 3 * (N * d / V) * π ^ 2 := by
  have hπ : π ≠ 0 := pi_ne_zero
  have key : π * kF ^ 3 = π * (3 * (N * d / V) * π ^ 2) := by
    linear_combination 6 * h
  exact mul_left_cancel₀ hπ key

/-- Griffiths Eq. (5.52): `k_F³ = 3ρπ²` for the Fermi wave vector. -/
theorem fermiWaveVector_cube {ρ : ℝ} (hρ : 0 ≤ ρ) :
    fermiWaveVector ρ ^ 3 = 3 * ρ * π ^ 2 := by
  unfold fermiWaveVector
  rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (mul_nonneg (by norm_num) hρ)
    (sq_nonneg π))]
  norm_num

/-- Griffiths Eq. (5.54): `E_F = ħ² k_F²/2m`. -/
theorem fermiEnergy_eq_sq (ħ m ρ : ℝ) (hρ : 0 ≤ ρ) :
    fermiEnergy ħ m ρ = ħ ^ 2 / (2 * m) * fermiWaveVector ρ ^ 2 := by
  unfold fermiEnergy
  congr 1
  rw [fermiWaveVector, ← Real.rpow_natCast ((3 * ρ * π ^ 2) ^ ((1 : ℝ) / 3)) 2,
    ← Real.rpow_mul (mul_nonneg (mul_nonneg (by norm_num) hρ) (sq_nonneg π))]
  norm_num

/-- Griffiths Eq. (5.55), shell count: the spin-degenerate number of states in a shell of
thickness `dk` is `2 · (1/8)(4πk²dk) / (π³/V) = (V/π²) k² dk`. (Returns the coefficient of `dk`.) -/
theorem shell_state_count {V k : ℝ} (hV : V ≠ 0) :
    2 * (1 / 8 * (4 * π * k ^ 2)) / (π ^ 3 / V) = V / π ^ 2 * k ^ 2 := by
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- Griffiths Eq. (5.55): the energy of the electrons in a shell of thickness `dk` is
`dE = (ħ²k²/2m) · (V/π²)k² dk = (ħ²k²V/(2mπ²)) k² dk`. (Coefficient of `dk`.) -/
theorem shell_energy_density (ħ m V k : ℝ) :
    ħ ^ 2 * k ^ 2 / (2 * m) * (V / π ^ 2 * k ^ 2) = ħ ^ 2 * k ^ 2 * V / (2 * m * π ^ 2) * k ^ 2 := by
  ring

/-- Griffiths Eq. (5.56), integrand: the total energy of the filled states, as an integral of the
shell energy `dE/dk = ħ²V k⁴/(2π²m)` over `0 ≤ k ≤ k_F`. -/
def totalEnergy (ħ m V kF : ℝ) : ℝ := ∫ k in (0 : ℝ)..kF, ħ ^ 2 * V / (2 * π ^ 2 * m) * k ^ 4

/-- Griffiths Eq. (5.56), first form: `E_tot = ħ² V k_F⁵ / (10π²m)`. -/
theorem totalEnergy_eq (ħ m V kF : ℝ) :
    totalEnergy ħ m V kF = ħ ^ 2 * V * kF ^ 5 / (10 * π ^ 2 * m) := by
  unfold totalEnergy
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [zero_pow (by norm_num : (4 + 1 : ℕ) ≠ 0), sub_zero]
  ring

/-- Helper: `V · (V^{5/3})⁻¹ = V^{−2/3}` for `V > 0`. -/
theorem vol_rpow {V : ℝ} (hV : 0 < V) :
    V * (V ^ ((5 : ℝ) / 3))⁻¹ = V ^ (-(2 : ℝ) / 3) := by
  have hp : 0 < V ^ ((5 : ℝ) / 3) := Real.rpow_pos_of_pos hV _
  have h1 : V ^ (-(2 : ℝ) / 3) * V ^ ((5 : ℝ) / 3) = V := by
    rw [← Real.rpow_add hV]
    norm_num
  calc V * (V ^ ((5 : ℝ) / 3))⁻¹ = (V ^ (-(2 : ℝ) / 3) * V ^ ((5 : ℝ) / 3)) *
        (V ^ ((5 : ℝ) / 3))⁻¹ := by rw [h1]
    _ = V ^ (-(2 : ℝ) / 3) := mul_inv_cancel_right₀ hp.ne' _

/-- Helper: `k_F⁵ = (3π²Nd)^{5/3} (V^{5/3})⁻¹`. -/
theorem fermiWaveVector_pow_five {N d V : ℝ} (hV : 0 < V) (hNd : 0 ≤ N * d) :
    fermiWaveVector (freeDensity N d V) ^ 5 =
      (3 * π ^ 2 * (N * d)) ^ ((5 : ℝ) / 3) * (V ^ ((5 : ℝ) / 3))⁻¹ := by
  unfold fermiWaveVector freeDensity
  have hx : 3 * (N * d / V) * π ^ 2 = (3 * π ^ 2 * (N * d)) * V⁻¹ := by ring
  have h1 : (0 : ℝ) ≤ 3 * π ^ 2 * (N * d) := mul_nonneg (by positivity) hNd
  have h2 : (0 : ℝ) ≤ 3 * (N * d / V) * π ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hNd hV.le)) (sq_nonneg π)
  rw [← Real.rpow_natCast, ← Real.rpow_mul h2, hx, Real.mul_rpow h1 (inv_nonneg.mpr hV.le),
    Real.inv_rpow hV.le]
  norm_num

/-- Griffiths Eq. (5.56), closed form in terms of `N d` and `V`:
`E_tot = ħ² (3π² N d)^{5/3} V^{−2/3} / (10 π² m)`. -/
theorem totalEnergy_closed (ħ m N d V : ℝ) (hV : 0 < V) (hNd : 0 ≤ N * d) :
    totalEnergy ħ m V (fermiWaveVector (freeDensity N d V)) =
      ħ ^ 2 * (3 * π ^ 2 * (N * d)) ^ ((5 : ℝ) / 3) * V ^ (-(2 : ℝ) / 3) / (10 * π ^ 2 * m) := by
  rw [totalEnergy_eq, fermiWaveVector_pow_five hV hNd]
  rw [show ħ ^ 2 * V * ((3 * π ^ 2 * (N * d)) ^ ((5 : ℝ) / 3) * (V ^ ((5 : ℝ) / 3))⁻¹) /
      (10 * π ^ 2 * m) = ħ ^ 2 * (3 * π ^ 2 * (N * d)) ^ ((5 : ℝ) / 3) *
        (V * (V ^ ((5 : ℝ) / 3))⁻¹) / (10 * π ^ 2 * m) by ring, vol_rpow hV]

/-- Griffiths Eq. (5.57) (derivative step): for `E(V) = C V^{−2/3}`, `dE/dV = −(2/3) E / V`. -/
theorem totalEnergy_deriv_V (C : ℝ) {V : ℝ} (hV : 0 < V) :
    HasDerivAt (fun v => C * v ^ (-(2 : ℝ) / 3)) (-(2 / 3) * (C * V ^ (-(2 : ℝ) / 3)) / V) V := by
  have h := (Real.hasDerivAt_rpow_const (x := V) (p := -(2 : ℝ) / 3) (Or.inl hV.ne')).const_mul C
  convert h using 1
  rw [Real.rpow_sub_one hV.ne']
  field_simp

/-- Griffiths Eq. (5.57): the degeneracy pressure `P = (2/3) E_tot / V` evaluated in the free
electron model, `P = ħ² (3π²)^{2/3} ρ^{5/3} / (5m)`, for `ρ ≥ 0` and `m > 0`. This is the
algebraic identity in terms of `k_F` and `ρ`; the link to the actual total energy as a function
of `V` is `degeneracyPressure_eq` and `degeneracyPressure_closed` below. -/
theorem pressure_closed (ħ m ρ : ℝ) (hm : 0 < m) (hρ : 0 ≤ ρ) :
    2 / 3 * (ħ ^ 2 * fermiWaveVector ρ ^ 5 / (10 * π ^ 2 * m)) =
      ħ ^ 2 * (3 * π ^ 2) ^ ((2 : ℝ) / 3) * ρ ^ ((5 : ℝ) / 3) / (5 * m) := by
  have hpos : 0 < 3 * π ^ 2 := by positivity
  have h53 : (3 * π ^ 2) ^ ((5 : ℝ) / 3) = (3 * π ^ 2) ^ ((2 : ℝ) / 3) * (3 * π ^ 2) := by
    rw [show (5 : ℝ) / 3 = 2 / 3 + 1 by norm_num, Real.rpow_add hpos, Real.rpow_one]
  have hk5 : fermiWaveVector ρ ^ 5 = (3 * π ^ 2) ^ ((5 : ℝ) / 3) * ρ ^ ((5 : ℝ) / 3) := by
    unfold fermiWaveVector
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (mul_nonneg (by norm_num) hρ)
      (sq_nonneg π)), show 3 * ρ * π ^ 2 = (3 * π ^ 2) * ρ by ring,
      Real.mul_rpow hpos.le hρ]
    norm_num
  rw [hk5, h53]
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- Griffiths Eq. (5.57), physical derivation: with `N`, `d` fixed, the total energy of the filled
states as a function of the volume, `V ↦ E_tot(V)` (with `k_F = (3π² N d / V)^{1/3}` through
`ρ = N d / V`), satisfies `dE_tot/dV = −(2/3) E_tot / V` for `V > 0` and `N d ≥ 0`. -/
theorem totalEnergy_hasDerivAt_V (ħ m N d V : ℝ) (hV : 0 < V) (hNd : 0 ≤ N * d) :
    HasDerivAt (fun v => totalEnergy ħ m v (fermiWaveVector (freeDensity N d v)))
      (-(2 / 3) * totalEnergy ħ m V (fermiWaveVector (freeDensity N d V)) / V) V := by
  set C : ℝ := ħ ^ 2 * (3 * π ^ 2 * (N * d)) ^ ((5 : ℝ) / 3) / (10 * π ^ 2 * m) with hC
  have hfun : (fun v => totalEnergy ħ m v (fermiWaveVector (freeDensity N d v))) =ᶠ[nhds V]
      (fun v => C * v ^ (-(2 : ℝ) / 3)) := by
    filter_upwards [eventually_gt_nhds hV] with v hv
    rw [totalEnergy_closed ħ m N d v hv hNd, hC]
    ring
  have hd := (totalEnergy_deriv_V C hV).congr_of_eventuallyEq hfun
  rw [totalEnergy_closed ħ m N d V hV hNd]
  convert hd using 1
  rw [hC]
  ring

/-- Griffiths Eq. (5.57): the degeneracy pressure of the electron gas, defined as
`P = −dE_tot/dV` (with `N`, `d` fixed) for the total energy of Eq. (5.56). -/
def degeneracyPressure (ħ m N d V : ℝ) : ℝ :=
  -deriv (fun v => totalEnergy ħ m v (fermiWaveVector (freeDensity N d v))) V

/-- Griffiths Eq. (5.57): `P = −dE_tot/dV = (2/3) E_tot / V` for the total energy of the filled
states, `V > 0`, `N d ≥ 0`. -/
theorem degeneracyPressure_eq (ħ m N d V : ℝ) (hV : 0 < V) (hNd : 0 ≤ N * d) :
    degeneracyPressure ħ m N d V =
      2 / 3 * totalEnergy ħ m V (fermiWaveVector (freeDensity N d V)) / V := by
  unfold degeneracyPressure
  rw [(totalEnergy_hasDerivAt_V ħ m N d V hV hNd).deriv]
  ring

/-- Griffiths Eq. (5.57): `P = ħ² (3π²)^{2/3} ρ^{5/3} / (5m)` with `ρ = N d / V`, obtained from
the derivative of the total energy, for `V > 0`, `N d ≥ 0` and `m > 0`. -/
theorem degeneracyPressure_closed (ħ m N d V : ℝ) (hm : 0 < m) (hV : 0 < V) (hNd : 0 ≤ N * d) :
    degeneracyPressure ħ m N d V =
      ħ ^ 2 * (3 * π ^ 2) ^ ((2 : ℝ) / 3) * (freeDensity N d V) ^ ((5 : ℝ) / 3) / (5 * m) := by
  have hρ : 0 ≤ freeDensity N d V := by unfold freeDensity; exact div_nonneg hNd hV.le
  rw [degeneracyPressure_eq ħ m N d V hV hNd, totalEnergy_eq, ← pressure_closed ħ m _ hm hρ]
  have hV' : V ≠ 0 := hV.ne'
  field_simp

/-! ## Problem 5.20 -/

namespace Problem5_20

/-- Griffiths Problem 5.20: the average energy per free electron is `E_tot/(N d) = (3/5) E_F`.
(The displayed answer in the book.) -/
theorem problem5_20_average_energy {ħ m N d V : ℝ} (hm : 0 < m) (hV : 0 < V) (hNd : 0 < N * d) :
    totalEnergy ħ m V (fermiWaveVector (freeDensity N d V)) / (N * d) =
      3 / 5 * fermiEnergy ħ m (freeDensity N d V) := by
  have hρ : 0 ≤ freeDensity N d V := (div_pos hNd hV).le
  have hcube := fermiWaveVector_cube hρ
  rw [totalEnergy_eq, fermiEnergy_eq_sq ħ m _ hρ]
  have hNd' : N * d = freeDensity N d V * V := by
    unfold freeDensity
    field_simp
  have h5 : fermiWaveVector (freeDensity N d V) ^ 5 =
      fermiWaveVector (freeDensity N d V) ^ 2 * (3 * freeDensity N d V * π ^ 2) := by
    rw [← hcube]
    ring
  rw [h5, hNd']
  have hπ : π ≠ 0 := pi_ne_zero
  have hρpos : freeDensity N d V ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hNd'
    linarith
  field_simp
  ring

end Problem5_20

/-! ## Problem 5.21: copper (closed forms) -/

namespace Problem5_21

/-- Numerical constants used for the copper estimates of Problem 5.21, copied from
`GriffithsQuantum.Core.Constants` (SI units): `ħ`, `m_e`, `e` (in J per eV), `k_B`, `c`. -/
def hbarSI : ℝ := 1.054573e-34
/-- Electron mass in kg (Core.Constants.electronMass). -/
def electronMassSI : ℝ := 9.109e-31
/-- One electron volt in joules (Core.Constants.eV). -/
def eVSI : ℝ := 1.602e-19
/-- Boltzmann constant in J/K (Core.Constants.boltzmann). -/
def boltzmannSI : ℝ := 1.381e-23
/-- Speed of light in m/s (Core.Constants.c). -/
def lightSpeedSI : ℝ := 2.998e8

/-- Avogadro's number in mol⁻¹ (CODATA value, as in `GriffithsQuantum.Core.Constants`). -/
def avogadroSI : ℝ := 6.02214076e23

/-- Griffiths Problem 5.21, setup: the free electron density of copper, with `d = 1` electron per
atom, `ρ = (mass density / molar mass) · N_A` with mass density `8.96 g/cm³ = 8.96 × 10³ kg/m³`,
molar mass `63.5 g/mol = 63.5 × 10⁻³ kg/mol`, and Avogadro's number `N_A`. -/
def copperDensity : ℝ := 8.96e3 / 63.5e-3 * avogadroSI

/-- Griffiths Problem 5.21(a): the Fermi energy of copper, `E_F = (ħ²/2m)(3ρπ²)^{2/3}`
(Eq. 5.54) with `ρ = copperDensity` (in joules). -/
def copperFermiEnergy : ℝ := fermiEnergy hbarSI electronMassSI copperDensity

/-- Griffiths Problem 5.21(a), exact form: `E_F(copper) = (ħ²/2m)(3π²ρ)^{2/3}`. -/
theorem copperFermiEnergy_closed :
    copperFermiEnergy = hbarSI ^ 2 / (2 * electronMassSI) *
      (3 * copperDensity * π ^ 2) ^ ((2 : ℝ) / 3) := rfl

/-- Griffiths Problem 5.21(a), numerical value. The printed text of Problem 5.21 gives no numerical
answer; this proposition states the bounds `7.0 < E_F/eV < 7.1` for the closed form above (proved in
`copper_EF_eV_value`; the computed value is about `7.05 eV`). -/
def copper_EF_eV_statement : Prop := 7.0 < copperFermiEnergy / eVSI ∧ copperFermiEnergy / eVSI < 7.1

/-- Griffiths Problem 5.21(b): the electron velocity `v_F` defined by `E_F = (1/2) m v²`,
i.e. `v_F = ħ k_F / m` with `k_F = (3ρπ²)^{1/3}`. -/
def copperVelocity : ℝ := hbarSI * fermiWaveVector copperDensity / electronMassSI

/-- Griffiths Problem 5.21(b), hint identity: `E_F = (1/2) m v_F²` for the copper electrons. -/
theorem copper_velocity_energy :
    copperFermiEnergy = 1 / 2 * electronMassSI * copperVelocity ^ 2 := by
  have hρ : 0 ≤ copperDensity := by unfold copperDensity avogadroSI; norm_num
  unfold copperFermiEnergy copperVelocity
  rw [fermiEnergy_eq_sq _ _ _ hρ]
  have hm : electronMassSI ≠ 0 := by unfold electronMassSI; norm_num
  field_simp

/-- Griffiths Problem 5.21(b), nonrelativistic check: `v_F / c < 1/100` for copper, so the
electrons are nonrelativistic (the computed `v_F` is about `1.57 × 10⁶ m/s`). -/
def copper_nonrelativistic_statement : Prop := copperVelocity / lightSpeedSI < 1 / 100

/-- Griffiths Problem 5.21(b), two-sided bracket for the computed Fermi velocity:
`1.5 × 10⁶ < v_F < 1.6 × 10⁶ m/s` (proved in `copper_velocity_value`). -/
def copper_velocity_statement : Prop := 1.5e6 < copperVelocity ∧ copperVelocity < 1.6e6

/-- Griffiths Problem 5.21(c): the Fermi temperature `T_F = E_F / k_B`. -/
def copperFermiTemperature : ℝ := copperFermiEnergy / boltzmannSI

/-- Griffiths Problem 5.21(c), identity: `k_B T_F = E_F`. -/
theorem copper_fermi_temperature_identity : boltzmannSI * copperFermiTemperature = copperFermiEnergy := by
  unfold copperFermiTemperature
  have hk : boltzmannSI ≠ 0 := by unfold boltzmannSI; norm_num
  field_simp

/-- Griffiths Problem 5.21(c), comparison: the melting point of copper, `1356 K`, lies far below
`T_F` (the computed `T_F` is about `8.2 × 10⁴ K`), so solid copper is cold. -/
def copper_cold_statement : Prop := 1356 < copperFermiTemperature

/-- Griffiths Problem 5.21(c), two-sided bracket for the computed Fermi temperature:
`8.0 × 10⁴ K < T_F < 8.4 × 10⁴ K` (proved in `copper_fermi_temperature_value`). -/
def copper_fermi_temperature_statement : Prop :=
  8.0e4 < copperFermiTemperature ∧ copperFermiTemperature < 8.4e4

/-- Griffiths Problem 5.21(d): the degeneracy pressure of copper in the electron gas model,
`P = ħ²(3π²)^{2/3} ρ^{5/3} / (5m)` (Eq. 5.57), in closed form. -/
theorem copper_degeneracy_pressure_closed :
    2 / 3 * (hbarSI ^ 2 * fermiWaveVector copperDensity ^ 5 / (10 * π ^ 2 * electronMassSI)) =
      hbarSI ^ 2 * (3 * π ^ 2) ^ ((2 : ℝ) / 3) * copperDensity ^ ((5 : ℝ) / 3) /
        (5 * electronMassSI) := by
  have hρ : 0 ≤ copperDensity := by unfold copperDensity avogadroSI; norm_num
  have hm : 0 < electronMassSI := by unfold electronMassSI; norm_num
  exact pressure_closed hbarSI electronMassSI copperDensity hm hρ

/-! ## Numerical bounds for copper (Problem 5.21) and further text claims -/

/-- Helper: if `y ≥ 0`, `y³ = Z`, `lo³ < Z < hi³` and `0 ≤ hi`, then `lo < y < hi`. -/
theorem y_between {y Z lo hi : ℝ} (hy : 0 ≤ y) (hy3 : y ^ 3 = Z) (h1 : lo ^ 3 < Z)
    (h2 : Z < hi ^ 3) (hhi : 0 ≤ hi) : lo < y ∧ y < hi := by
  constructor
  · by_contra h
    push_neg at h
    have := pow_le_pow_left₀ hy h 3
    linarith
  · by_contra h
    push_neg at h
    have := pow_le_pow_left₀ hhi h 3
    linarith

/-- The copper constant `ρ` is nonnegative. -/
theorem copperDensity_nonneg : 0 ≤ copperDensity := by
  unfold copperDensity avogadroSI
  norm_num

/-- Griffiths Problem 5.21(a), numerical value: `7.0 < E_F/eV < 7.1` for copper. -/
theorem copper_EF_eV_value : copper_EF_eV_statement := by
  unfold copper_EF_eV_statement
  rw [copperFermiEnergy_closed]
  have hπ1 : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hπ2 : π < (3.15 : ℝ) := Real.pi_lt_d2
  have hρ := copperDensity_nonneg
  have h3ρ : 0 ≤ 3 * copperDensity := by linarith
  have hX0 : 0 ≤ 3 * copperDensity * π ^ 2 := mul_nonneg h3ρ (sq_nonneg π)
  have hsq1 : (3.14 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) hπ1.le 2
  have hsq2 : π ^ 2 ≤ (3.15 : ℝ) ^ 2 := pow_le_pow_left₀ pi_pos.le hπ2.le 2
  have hXlo : 3 * copperDensity * (3.14 : ℝ) ^ 2 ≤ 3 * copperDensity * π ^ 2 :=
    mul_le_mul_of_nonneg_left hsq1 h3ρ
  have hXhi : 3 * copperDensity * π ^ 2 ≤ 3 * copperDensity * (3.15 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq2 h3ρ
  have hy0 : 0 ≤ (3 * copperDensity * π ^ 2) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hX0 _
  have hy3 : ((3 * copperDensity * π ^ 2) ^ ((2 : ℝ) / 3)) ^ 3 = (3 * copperDensity * π ^ 2) ^ 2 := by
    rw [← Real.rpow_natCast ((3 * copperDensity * π ^ 2) ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_mul hX0, show (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hc : hbarSI ^ 2 / (2 * electronMassSI) * (3 * copperDensity * π ^ 2) ^ ((2 : ℝ) / 3) /
      eVSI = (3 * copperDensity * π ^ 2) ^ ((2 : ℝ) / 3) * (hbarSI ^ 2 / (2 * electronMassSI) / eVSI) := by
    ring
  rw [hc]
  have hcpos : 0 < hbarSI ^ 2 / (2 * electronMassSI) / eVSI := by
    unfold hbarSI electronMassSI eVSI; norm_num
  have hlo3 : (7.0 / (hbarSI ^ 2 / (2 * electronMassSI) / eVSI)) ^ 3 <
      (3 * copperDensity * (3.14 : ℝ) ^ 2) ^ 2 := by
    unfold hbarSI electronMassSI eVSI copperDensity avogadroSI; norm_num
  have hhi3 : (3 * copperDensity * (3.15 : ℝ) ^ 2) ^ 2 <
      (7.1 / (hbarSI ^ 2 / (2 * electronMassSI) / eVSI)) ^ 3 := by
    unfold hbarSI electronMassSI eVSI copperDensity avogadroSI; norm_num
  have hZlo : (3 * copperDensity * (3.14 : ℝ) ^ 2) ^ 2 ≤ (3 * copperDensity * π ^ 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h3ρ (sq_nonneg _)) hXlo 2
  have hZhi : (3 * copperDensity * π ^ 2) ^ 2 ≤ (3 * copperDensity * (3.15 : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ hX0 hXhi 2
  have hbd := y_between hy0 hy3 (lt_of_lt_of_le hlo3 hZlo) (lt_of_le_of_lt hZhi hhi3)
    (by
      have : (0:ℝ) ≤ 7.1 / (hbarSI ^ 2 / (2 * electronMassSI) / eVSI) := by
        apply div_nonneg (by norm_num) hcpos.le
      exact this)
  obtain ⟨hl, hh⟩ := hbd
  constructor
  · have := (div_lt_iff₀ hcpos).mp hl
    linarith [mul_comm ((3 * copperDensity * π ^ 2) ^ ((2 : ℝ) / 3))
      (hbarSI ^ 2 / (2 * electronMassSI) / eVSI)]
  · have := (lt_div_iff₀ hcpos).mp hh
    linarith [mul_comm ((3 * copperDensity * π ^ 2) ^ ((2 : ℝ) / 3))
      (hbarSI ^ 2 / (2 * electronMassSI) / eVSI)]

/-- Griffiths Problem 5.21(b), numerical check: `v_F / c < 1/100` for copper. -/
theorem copper_nonrelativistic_value : copper_nonrelativistic_statement := by
  unfold copper_nonrelativistic_statement copperVelocity
  have hρ := copperDensity_nonneg
  have hk3 : fermiWaveVector copperDensity ^ 3 = 3 * copperDensity * π ^ 2 :=
    fermiWaveVector_cube hρ
  have hk0 : 0 ≤ fermiWaveVector copperDensity := by
    unfold fermiWaveVector
    exact Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ) (sq_nonneg π)) _
  have hπ2 : π < (3.15 : ℝ) := Real.pi_lt_d2
  have hπ0 : 0 < π := pi_pos
  have hX : 3 * copperDensity * π ^ 2 ≤ 3 * copperDensity * (3.15 : ℝ) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact pow_le_pow_left₀ hπ0.le hπ2.le 2
  have hkF : fermiWaveVector copperDensity < 1.4e10 := by
    by_contra h
    push_neg at h
    have h1 : (1.4e10 : ℝ) ^ 3 ≤ fermiWaveVector copperDensity ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h 3
    have hnum : 3 * copperDensity * (3.15 : ℝ) ^ 2 < (1.4e10 : ℝ) ^ 3 := by
      unfold copperDensity avogadroSI; norm_num
    linarith
  have hv : hbarSI * fermiWaveVector copperDensity / electronMassSI / lightSpeedSI < 1 / 100 := by
    unfold hbarSI electronMassSI lightSpeedSI
    have hk' : fermiWaveVector copperDensity < 1.4e10 := hkF
    have : 1.054573e-34 * fermiWaveVector copperDensity / 9.109e-31 / 2.998e8 <
        1.054573e-34 * 1.4e10 / 9.109e-31 / 2.998e8 := by
      apply div_lt_div_of_pos_right _ (by norm_num)
      apply div_lt_div_of_pos_right _ (by norm_num)
      exact mul_lt_mul_of_pos_left hk' (by norm_num)
    linarith [show 1.054573e-34 * (1.4e10 : ℝ) / 9.109e-31 / 2.998e8 < 1 / 100 by norm_num]
  exact hv

/-- Griffiths Problem 5.21(c), numerical comparison: `1356 K < T_F` for copper. -/
theorem copper_cold_value : copper_cold_statement := by
  unfold copper_cold_statement copperFermiTemperature
  have h7 : 7.0 < copperFermiEnergy / eVSI := (copper_EF_eV_value).1
  have heV : 0 < eVSI := by unfold eVSI; norm_num
  have hkB : 0 < boltzmannSI := by unfold boltzmannSI; norm_num
  have hE : 7.0 * eVSI < copperFermiEnergy := (lt_div_iff₀ heV).mp h7
  rw [lt_div_iff₀ hkB]
  have : (7.0 : ℝ) * eVSI > 1356 * boltzmannSI := by
    unfold eVSI boltzmannSI; norm_num
  linarith

/-- Griffiths Problem 5.21(b), numerical value: `1.5 × 10⁶ < v_F < 1.6 × 10⁶ m/s` for copper,
from `1.35 × 10¹⁰ < k_F < 1.37 × 10¹⁰ m⁻¹` and `v_F = ħ k_F / m`. -/
theorem copper_velocity_value : copper_velocity_statement := by
  unfold copper_velocity_statement copperVelocity
  have hρ := copperDensity_nonneg
  have hk3 : fermiWaveVector copperDensity ^ 3 = 3 * copperDensity * π ^ 2 :=
    fermiWaveVector_cube hρ
  have hk0 : 0 ≤ fermiWaveVector copperDensity := by
    unfold fermiWaveVector
    exact Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ) (sq_nonneg π)) _
  have hπ1 : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hπ2 : π < (3.15 : ℝ) := Real.pi_lt_d2
  have h3ρ : 0 ≤ 3 * copperDensity := by linarith
  have hXlo : 3 * copperDensity * (3.14 : ℝ) ^ 2 ≤ 3 * copperDensity * π ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hπ1.le 2) h3ρ
  have hXhi : 3 * copperDensity * π ^ 2 ≤ 3 * copperDensity * (3.15 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pi_pos.le hπ2.le 2) h3ρ
  have hkl : (1.35e10 : ℝ) < fermiWaveVector copperDensity ∧
      fermiWaveVector copperDensity < 1.37e10 := by
    apply y_between hk0 hk3
    · exact lt_of_lt_of_le (by unfold copperDensity avogadroSI; norm_num) hXlo
    · exact lt_of_le_of_lt hXhi (by unfold copperDensity avogadroSI; norm_num)
    · norm_num
  have hratio : hbarSI * fermiWaveVector copperDensity / electronMassSI =
      (hbarSI / electronMassSI) * fermiWaveVector copperDensity := by ring
  rw [hratio]
  have hpos : 0 ≤ hbarSI / electronMassSI := by unfold hbarSI electronMassSI; norm_num
  have ha : (1.5e6 : ℝ) < hbarSI / electronMassSI * 1.35e10 := by
    unfold hbarSI electronMassSI; norm_num
  have hb : hbarSI / electronMassSI * 1.37e10 < (1.6e6 : ℝ) := by
    unfold hbarSI electronMassSI; norm_num
  exact ⟨lt_of_lt_of_le ha (mul_le_mul_of_nonneg_left hkl.1.le hpos),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hkl.2.le hpos) hb⟩

/-- Griffiths Problem 5.21(c), numerical value: `8.0 × 10⁴ K < T_F < 8.4 × 10⁴ K` for copper,
from `7.0 < E_F/eV < 7.1` and `eV/k_B ≈ 1.16 × 10⁴ K`. -/
theorem copper_fermi_temperature_value : copper_fermi_temperature_statement := by
  unfold copper_fermi_temperature_statement copperFermiTemperature
  obtain ⟨h1, h2⟩ := copper_EF_eV_value
  have hkB : boltzmannSI ≠ 0 := by unfold boltzmannSI; norm_num
  have heV : eVSI ≠ 0 := by unfold eVSI; norm_num
  have hr : copperFermiEnergy / boltzmannSI =
      (copperFermiEnergy / eVSI) * (eVSI / boltzmannSI) := by
    field_simp
  rw [hr]
  have hq1 : (11500 : ℝ) < eVSI / boltzmannSI := by unfold eVSI boltzmannSI; norm_num
  have hq2 : eVSI / boltzmannSI < (11700 : ℝ) := by unfold eVSI boltzmannSI; norm_num
  have hqpos : 0 < eVSI / boltzmannSI := by linarith
  have hlo := mul_lt_mul_of_pos_right h1 hqpos
  have hhi := mul_lt_mul_of_pos_right h2 hqpos
  constructor
  · linarith
  · linarith

end Problem5_21

/-- Griffiths Eq. (5.52), counting form inverted: if the octant counting holds with
`k_F ≥ 0`, then `k_F = (3ρπ²)^{1/3}` with `ρ = N d / V`. -/
theorem fermiWaveVector_of_counting {N d V kF : ℝ} (hNd : 0 ≤ N * d) (hV : 0 < V) (hkF : 0 ≤ kF)
    (h : 1 / 8 * (4 / 3 * π * kF ^ 3) = N * d / 2 * (π ^ 3 / V)) :
    kF = fermiWaveVector (freeDensity N d V) := by
  have hc := fermi_counting h
  have hρ : 0 ≤ freeDensity N d V := by unfold freeDensity; exact div_nonneg hNd hV.le
  have hfw : 0 ≤ fermiWaveVector (freeDensity N d V) := by
    unfold fermiWaveVector
    exact Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ) (sq_nonneg π)) _
  have hcube := fermiWaveVector_cube hρ
  have heq : kF ^ 3 = fermiWaveVector (freeDensity N d V) ^ 3 := by
    rw [hcube]
    unfold freeDensity
    exact hc
  exact (pow_left_inj₀ hkF hfw (by norm_num)).mp heq

/-- Griffiths Eq. (5.50) and the ground-state discussion in §5.3.1: the lowest box state is
`ψ_{111}`; for any positive integers `n_x, n_y, n_z`, `E_{111} ≤ E_{n_x n_y n_z}`. -/
theorem ground_state_minimal {ħ m lx ly lz : ℝ} (hm : 0 < m) (nx ny nz : ℕ)
    (hnx : 0 < nx) (hny : 0 < ny) (hnz : 0 < nz) :
    boxEnergy ħ m lx ly lz 1 1 1 ≤ boxEnergy ħ m lx ly lz nx ny nz := by
  unfold boxEnergy
  have hC : 0 ≤ ħ ^ 2 * π ^ 2 / (2 * m) := div_nonneg (by positivity) (by linarith)
  apply mul_le_mul_of_nonneg_left _ hC
  have h1 : (1 : ℝ) ≤ nx := by exact_mod_cast hnx
  have h2 : (1 : ℝ) ≤ ny := by exact_mod_cast hny
  have h3 : (1 : ℝ) ≤ nz := by exact_mod_cast hnz
  have a1 : ((1 : ℕ) : ℝ) ^ 2 ≤ (nx : ℝ) ^ 2 := by
    simp only [Nat.cast_one]; nlinarith
  have a2 : ((1 : ℕ) : ℝ) ^ 2 ≤ (ny : ℝ) ^ 2 := by
    simp only [Nat.cast_one]; nlinarith
  have a3 : ((1 : ℕ) : ℝ) ^ 2 ≤ (nz : ℝ) ^ 2 := by
    simp only [Nat.cast_one]; nlinarith
  gcongr

namespace Problem5_21

/-- Griffiths Problem 5.21(d), closed form: the degeneracy pressure of copper,
`P = (2/3) ħ² k_F⁵ / (10π²m)` (Eq. 5.57 with `ρ = copperDensity`). -/
def copperPressure : ℝ :=
  2 / 3 * (hbarSI ^ 2 * fermiWaveVector copperDensity ^ 5 / (10 * π ^ 2 * electronMassSI))

/-- Griffiths Problem 5.21(d), numerical value: `3.7 × 10¹⁰ < P < 3.95 × 10¹⁰ N/m²` for copper
(the closed form gives about `3.8 × 10¹⁰ N/m²`). -/
def copper_pressure_statement : Prop := 3.7e10 < copperPressure ∧ copperPressure < 3.95e10

/-- Griffiths Problem 5.21(d), numerical value for copper; see `copper_pressure_statement`. -/
theorem copper_pressure_value : copper_pressure_statement := by
  unfold copper_pressure_statement copperPressure
  have hρ := copperDensity_nonneg
  have hk3 := fermiWaveVector_cube hρ
  have hk0 : 0 ≤ fermiWaveVector copperDensity := by
    unfold fermiWaveVector
    exact Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ) (sq_nonneg π)) _
  have hπ1 : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hπ2 : π < (3.15 : ℝ) := Real.pi_lt_d2
  have h3ρ : 0 ≤ 3 * copperDensity := by linarith
  have hsq1 : (3.14 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) hπ1.le 2
  have hsq2 : π ^ 2 ≤ (3.15 : ℝ) ^ 2 := pow_le_pow_left₀ pi_pos.le hπ2.le 2
  have hXlo : 3 * copperDensity * (3.14 : ℝ) ^ 2 ≤ 3 * copperDensity * π ^ 2 :=
    mul_le_mul_of_nonneg_left hsq1 h3ρ
  have hXhi : 3 * copperDensity * π ^ 2 ≤ 3 * copperDensity * (3.15 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq2 h3ρ
  have hX0 : 0 ≤ 3 * copperDensity * π ^ 2 := mul_nonneg h3ρ (sq_nonneg π)
  have hkl : (1.35e10 : ℝ) < fermiWaveVector copperDensity ∧
      fermiWaveVector copperDensity < 1.37e10 := by
    apply y_between hk0 hk3
    · exact lt_of_lt_of_le (by unfold copperDensity avogadroSI; norm_num) hXlo
    · exact lt_of_le_of_lt hXhi (by unfold copperDensity avogadroSI; norm_num)
    · norm_num
  have hπ0 : π ≠ 0 := pi_ne_zero
  have hm0 : electronMassSI ≠ 0 := by unfold electronMassSI; norm_num
  have hP : 2 / 3 * (hbarSI ^ 2 * fermiWaveVector copperDensity ^ 5 /
      (10 * π ^ 2 * electronMassSI)) =
      (hbarSI ^ 2 * (2 / 3) / (10 * electronMassSI)) *
        (fermiWaveVector copperDensity ^ 2 * (3 * copperDensity * π ^ 2)) / π ^ 2 := by
    rw [← hk3]
    field_simp
  rw [hP]
  have hq : (1.35e10 : ℝ) ^ 2 * (3 * copperDensity * (3.14 : ℝ) ^ 2) ≤
      fermiWaveVector copperDensity ^ 2 * (3 * copperDensity * π ^ 2) :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) hkl.1.le 2) hXlo
      (mul_nonneg h3ρ (sq_nonneg _)) (sq_nonneg _)
  have hq' : fermiWaveVector copperDensity ^ 2 * (3 * copperDensity * π ^ 2) ≤
      (1.37e10 : ℝ) ^ 2 * (3 * copperDensity * (3.15 : ℝ) ^ 2) :=
    mul_le_mul (pow_le_pow_left₀ hk0 hkl.2.le 2) hXhi hX0 (sq_nonneg _)
  have hc0 : 0 ≤ hbarSI ^ 2 * (2 / 3) / (10 * electronMassSI) := by
    unfold hbarSI electronMassSI; norm_num
  set c0 : ℝ := hbarSI ^ 2 * (2 / 3) / (10 * electronMassSI) with hc0def
  set q : ℝ := fermiWaveVector copperDensity ^ 2 * (3 * copperDensity * π ^ 2) with hqdef
  set qlo : ℝ := (1.35e10 : ℝ) ^ 2 * (3 * copperDensity * (3.14 : ℝ) ^ 2) with hqlodef
  set qhi : ℝ := (1.37e10 : ℝ) ^ 2 * (3 * copperDensity * (3.15 : ℝ) ^ 2) with hqhidef
  have hlowN : (3.7e10 : ℝ) < c0 * qlo / (3.15 : ℝ) ^ 2 := by
    rw [hc0def, hqlodef]
    unfold hbarSI electronMassSI copperDensity avogadroSI
    norm_num
  have hupN : c0 * qhi / (3.14 : ℝ) ^ 2 < (3.95e10 : ℝ) := by
    rw [hc0def, hqhidef]
    unfold hbarSI electronMassSI copperDensity avogadroSI
    norm_num
  have hl1 : c0 * qlo / (3.15 : ℝ) ^ 2 ≤ c0 * q / (3.15 : ℝ) ^ 2 := by
    gcongr
  have hl2 : c0 * q / (3.15 : ℝ) ^ 2 ≤ c0 * q / π ^ 2 := by
    gcongr
  have hu1 : c0 * q / π ^ 2 ≤ c0 * qhi / π ^ 2 := by
    gcongr
  have hu2 : c0 * qhi / π ^ 2 ≤ c0 * qhi / (3.14 : ℝ) ^ 2 := by
    gcongr
  exact ⟨lt_of_lt_of_le hlowN (le_trans hl1 hl2), lt_of_le_of_lt (le_trans hu1 hu2) hupN⟩

end Problem5_21
