import Mathlib
import GriffithsQuantum.Core.Basic

/-!
# Griffiths & Schroeter §6.1: Symmetries — introduction and transformations in space

Formalises Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.), §6.1
(book pp. 232–234, PDF pp. 240–242) and Problem 6.1.

* §6.1 (introduction, Figure 6.1): a symmetry is a transformation leaving the system
  unchanged. A square is unchanged by the rotations through `nπ/2` (`n ∈ ℤ`), a circle by
  every rotation, and a rotation through `π/6` does not leave the square unchanged.
* §6.1.1 (Figures 6.2–6.4): the translation operator (Eq. 6.1), the parity operator in one
  and three dimensions, and the rotation operator about the `z` axis in polar coordinates
  (Eq. 6.2).
* Problem 6.1: (a) parity = mirror reflection followed by a rotation; (b) parity in polar
  coordinates; (c) parity eigenvalue `(-1)^ℓ` of the hydrogenic orbitals `ψ_{nℓm}`, proved for
  all `ℓ, m` (`c_hydrogenic_parity_eigen`) from the Rodrigues form of the Legendre polynomials.
* Symmetry of a Hamiltonian (`IsSymmetryOf`, `H (T ψ) = T (H ψ)`): translation for a constant
  potential, parity for an even potential, and the rotations `nπ/2` for the square-well
  potential (the indicator function of the square).

Conventions. One-dimensional wave functions are `ℝ → ℂ`. Three-dimensional wave functions
are `ℝ × ℝ × ℝ → ℂ` in Cartesian coordinates `(x, y, z)`; their polar form is
`polarOf ψ r θ φ = ψ (sph r θ φ)`, where `sph r θ φ = (r sin θ cos φ, r sin θ sin φ, r cos θ)`.
Operators are defined, as in the book, by how they act on an arbitrary function.

Not part of this unit: Eqs. (6.3)–(6.4), Problem 6.2 and §6.2.1 (they belong to unit 6.2).
Not formalised: the figures (pictorial content, except the statements they illustrate, e.g.
`transl_moves_feature`, `polarOf_rotZ_moves_feature`), and footnote 1 (the dihedral group `D₄`
of the square's mirror symmetries, which is a remark, not a claim of the unit).
-/

noncomputable section

open Real

namespace Griffiths.Ch6

/-! ## §6.1.1 Translations: Eq. (6.1) -/

/-- Griffiths Eq. (6.1): the translation operator `T̂(a)` acts on a wave function by
`T̂(a) ψ(x) = ψ'(x) = ψ(x − a)`. -/
def transl (a : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := fun x => ψ (x - a)

/-- Griffiths Eq. (6.1), pointwise: `(T̂(a) ψ)(x) = ψ(x − a)`. -/
theorem transl_apply (a : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : transl a ψ x = ψ (x - a) := rfl

/-- Griffiths §6.1.1 and Figure 6.2: the value of the translated function at `x₀ + a` equals
the value of `ψ` at `x₀`. A feature of `ψ` at `x₀` is moved to `x₀ + a`, i.e. to the right
by `a`. -/
theorem transl_moves_feature (a x₀ : ℝ) (ψ : ℝ → ℂ) : transl a ψ (x₀ + a) = ψ x₀ := by
  simp [transl]

/-- Griffiths §6.1.1 (after Eq. 6.1): if `ψ` vanishes outside `S`, then the translated
function vanishes outside the translated set `S + a`; the function has been shifted to the
right by `a`. -/
theorem transl_support (a : ℝ) (ψ : ℝ → ℂ) (S : Set ℝ) (hψ : ∀ y ∉ S, ψ y = 0) :
    ∀ x ∉ (fun s => s + a) '' S, transl a ψ x = 0 := by
  intro x hx
  show ψ (x - a) = 0
  apply hψ
  intro hS
  exact hx ⟨x - a, hS, by simp⟩

/-- Consequence of Eq. (6.1): `T̂(a) T̂(b) = T̂(a + b)`. -/
theorem transl_transl (a b : ℝ) (ψ : ℝ → ℂ) :
    transl a (transl b ψ) = transl (a + b) ψ := by
  funext x
  show ψ (x - a - b) = ψ (x - (a + b))
  congr 1
  ring

/-- Consequence of Eq. (6.1): `T̂(0)` is the identity. -/
theorem transl_zero (ψ : ℝ → ℂ) : transl 0 ψ = ψ := by
  funext x
  show ψ (x - 0) = ψ x
  simp

/-! ## §6.1.1 Parity (inversion) -/

/-- Griffiths §6.1.1: the one-dimensional parity operator, `Π̂ψ(x) = ψ'(x) = ψ(−x)`. -/
def parity1 (ψ : ℝ → ℂ) : ℝ → ℂ := fun x => ψ (-x)

/-- Griffiths §6.1.1 (Figure 6.3): the value of `Π̂ψ` at `x` is the value of `ψ` at `−x`. -/
theorem parity1_apply (ψ : ℝ → ℂ) (x : ℝ) : parity1 ψ x = ψ (-x) := rfl

/-- Parity applied twice is the identity, `Π̂² = 1`. -/
theorem parity1_parity1 (ψ : ℝ → ℂ) : parity1 (parity1 ψ) = ψ := by
  funext x
  show ψ (- -x) = ψ x
  simp

/-- Griffiths §6.1.1: the three-dimensional parity operator changes the sign of all three
coordinates, `Π̂ψ(x, y, z) = ψ(−x, −y, −z)`. Points of `ℝ³` are written `v : ℝ × ℝ × ℝ`. -/
def parity3 (ψ : ℝ × ℝ × ℝ → ℂ) : ℝ × ℝ × ℝ → ℂ := fun v => ψ (-v)

/-- Griffiths §6.1.1, in explicit coordinates: `Π̂ψ(x, y, z) = ψ(−x, −y, −z)`. -/
theorem parity3_apply (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) :
    parity3 ψ (x, y, z) = ψ (-x, -y, -z) := rfl

/-- The three-dimensional parity operator is its own inverse. -/
theorem parity3_parity3 (ψ : ℝ × ℝ × ℝ → ℂ) : parity3 (parity3 ψ) = ψ := by
  funext v
  show ψ (- -v) = ψ v
  simp

/-! ## Reflections and rotations (used in Eq. (6.2) and Problem 6.1) -/

/-- Mirror reflection through the plane `z = 0`: `(x, y, z) ↦ (x, y, −z)`. -/
def mirrorZv (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (v.1, v.2.1, -v.2.2)

/-- Rotation of a point about the `z` axis through the angle `α` (counter-clockwise in the
`xy` plane). -/
def rotZv (α : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (cos α * v.1 - sin α * v.2.1, sin α * v.1 + cos α * v.2.1, v.2.2)

/-- Mirror reflection acting on wave functions: `M̂ψ(v) = ψ(mirrorZ v)`. -/
def mirrorZ (ψ : ℝ × ℝ × ℝ → ℂ) : ℝ × ℝ × ℝ → ℂ := fun v => ψ (mirrorZv v)

/-- Rotation about the `z` axis acting on wave functions, `R̂_z(α)ψ(v) = ψ(R_z(−α) v)`.
In polar coordinates this is Griffiths Eq. (6.2), see `polarOf_rotZ`. -/
def rotZ (α : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) : ℝ × ℝ × ℝ → ℂ := fun v => ψ (rotZv (-α) v)

/-- Composition of rotations of points: `R_z(α) R_z(β) = R_z(α + β)`. -/
theorem rotZv_comp (α β : ℝ) (v : ℝ × ℝ × ℝ) :
    rotZv α (rotZv β v) = rotZv (α + β) v := by
  obtain ⟨x, y, z⟩ := v
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [rotZv, cos_add, sin_add] <;> ring

/-- Composition of the rotation operators: `R̂_z(α) R̂_z(β) = R̂_z(α + β)`. -/
theorem rotZ_rotZ (α β : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) :
    rotZ α (rotZ β ψ) = rotZ (α + β) ψ := by
  funext v
  show ψ (rotZv (-β) (rotZv (-α) v)) = ψ (rotZv (-(α + β)) v)
  rw [rotZv_comp, show -β + -α = -(α + β) by ring]

/-! ## Polar coordinates and Griffiths Eq. (6.2) -/

/-- Cartesian coordinates of the point with polar coordinates `(r, θ, φ)`:
`x = r sin θ cos φ`, `y = r sin θ sin φ`, `z = r cos θ`. -/
def sph (r θ φ : ℝ) : ℝ × ℝ × ℝ := (r * sin θ * cos φ, r * sin θ * sin φ, r * cos θ)

/-- The polar-coordinate form `ψ(r, θ, φ)` of a Cartesian wave function `ψ(x, y, z)`. -/
def polarOf (ψ : ℝ × ℝ × ℝ → ℂ) (r θ φ : ℝ) : ℂ := ψ (sph r θ φ)

/-- Every point of `ℝ³` has polar coordinates (with `r ≥ 0`, `0 ≤ θ ≤ π`), so the polar
chart covers space. Used to pass from polar to Cartesian statements. -/
theorem sph_surjective (v : ℝ × ℝ × ℝ) : ∃ r θ φ : ℝ, sph r θ φ = v := by
  obtain ⟨x, y, z⟩ := v
  set ρ : ℝ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) with hρdef
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρsq : ρ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hbound : |z| ≤ ρ := Real.abs_le_sqrt (by nlinarith [sq_nonneg x, sq_nonneg y])
  have hzρ : ρ * (z / ρ) = z ∧ -1 ≤ z / ρ ∧ z / ρ ≤ 1 := by
    rcases hρ0.eq_or_lt with h0 | hpos
    · have hz0 : z = 0 := abs_nonpos_iff.mp (h0 ▸ hbound)
      rw [← h0, hz0]
      norm_num
    · have hne : ρ ≠ 0 := hpos.ne'
      refine ⟨by field_simp, ?_, ?_⟩
      · rw [le_div_iff₀ hpos]
        linarith [neg_abs_le z]
      · exact (div_le_one hpos).mpr (le_trans (le_abs_self z) hbound)
  obtain ⟨hzr, hlo, hhi⟩ := hzρ
  set θ : ℝ := Real.arccos (z / ρ) with hθ
  have hcos : Real.cos θ = z / ρ := Real.cos_arccos hlo hhi
  have hcz : ρ * Real.cos θ = z := by rw [hcos, hzr]
  set w : ℂ := ⟨x, y⟩ with hw
  have hw2 : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  have hs2 : (ρ * Real.sin θ) ^ 2 = ‖w‖ ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [hw2]
    linear_combination (ρ ^ 2) * h1 + hρsq - (ρ * Real.cos θ + z) * hcz
  have hs0 : 0 ≤ ρ * Real.sin θ := by
    rw [hθ, Real.sin_arccos]
    exact mul_nonneg hρ0 (Real.sqrt_nonneg _)
  have hst : ρ * Real.sin θ = ‖w‖ := by
    rw [← Real.sqrt_sq hs0, hs2, Real.sqrt_sq (norm_nonneg w)]
  refine ⟨ρ, θ, Complex.arg w, ?_⟩
  have hc := Complex.norm_mul_cos_arg w
  have hsn := Complex.norm_mul_sin_arg w
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show ρ * Real.sin θ * Real.cos (Complex.arg w) = x
    rw [hst]
    exact hc
  · show ρ * Real.sin θ * Real.sin (Complex.arg w) = y
    rw [hst]
    exact hsn
  · show ρ * Real.cos θ = z
    exact hcz

/-- Griffiths Eq. (6.2), in polar form: `R̂_z(α) ψ(r, θ, φ) = ψ(r, θ, φ − α)`. -/
theorem polarOf_rotZ (α : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (r θ φ : ℝ) :
    polarOf (rotZ α ψ) r θ φ = polarOf ψ r θ (φ - α) := by
  show ψ (rotZv (-α) (sph r θ φ)) = ψ (sph r θ (φ - α))
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [sph, rotZv, cos_sub, sin_sub] <;> ring

/-- Griffiths Figure 6.4 (text): if `ψ` has its peak at `φ₀`, the counter-clockwise rotated
function `R̂_z(α)ψ` has its peak at `φ₀ + α`. -/
theorem polarOf_rotZ_moves_feature (α φ₀ r θ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) :
    polarOf (rotZ α ψ) r θ (φ₀ + α) = polarOf ψ r θ φ₀ := by
  rw [polarOf_rotZ, add_sub_cancel_right]

/-- Reflection through the origin in polar coordinates:
`−sph r θ φ = sph r (π − θ) (φ + π)`. -/
theorem sph_neg (r θ φ : ℝ) : -sph r θ φ = sph r (π - θ) (φ + π) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [sph, sin_pi_sub, cos_pi_sub, sin_add_pi, cos_add_pi]

/-! ## Symmetries of the square and the circle (Figure 6.1) -/

/-- The square of Figure 6.1 (side 2, centred at the origin), as a set of points of the
plane `ℂ ≅ ℝ²`. -/
def square : Set ℂ := {z | |z.re| ≤ 1 ∧ |z.im| ≤ 1}

/-- The circle of Figure 6.1 (radius 1, centred at the origin), as a set of points of the
plane. -/
def disc : Set ℂ := {z | ‖z‖ ≤ 1}

/-- Rotation of the plane through the angle `α` (counter-clockwise): multiplication by
`e^{iα}`. -/
def rotPlane (α : ℝ) (z : ℂ) : ℂ := Complex.exp (α * Complex.I) * z

/-- Multiplication by `1`, `i`, `−1` or `−i` maps the square onto itself. -/
theorem mul_unit_mem_square {u z : ℂ}
    (hu : u = 1 ∨ u = Complex.I ∨ u = -1 ∨ u = -Complex.I) (hz : z ∈ square) :
    u * z ∈ square := by
  obtain ⟨h1, h2⟩ := hz
  rcases hu with rfl | rfl | rfl | rfl
  · simpa [square] using And.intro h1 h2
  · simpa [square, Complex.mul_re, Complex.mul_im] using And.intro h2 h1
  · simpa [square] using And.intro h1 h2
  · simpa [square, Complex.mul_re, Complex.mul_im] using And.intro h2 h1

/-- For integer `n`, the number `e^{i nπ/2}` is one of `1, i, −1, −i`. -/
theorem exp_quarter_mem (n : ℤ) :
    Complex.exp (((n : ℝ) * π / 2 : ℝ) * Complex.I) = 1 ∨
      Complex.exp (((n : ℝ) * π / 2 : ℝ) * Complex.I) = Complex.I ∨
      Complex.exp (((n : ℝ) * π / 2 : ℝ) * Complex.I) = -1 ∨
      Complex.exp (((n : ℝ) * π / 2 : ℝ) * Complex.I) = -Complex.I := by
  have hc : ((n % 4 : ℤ) : ℂ) + 4 * ((n / 4 : ℤ) : ℂ) = (n : ℂ) := by
    exact_mod_cast (by omega : n % 4 + 4 * (n / 4) = n)
  have hn : (((n : ℝ) * π / 2 : ℝ) : ℂ) * Complex.I
      = ((n % 4 : ℤ) : ℂ) * ((π : ℂ) / 2 * Complex.I)
        + ((n / 4 : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast
    rw [← hc]
    ring
  rw [hn, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> rw [h]
  · left
    simp
  · right; left
    rw [Int.cast_one, one_mul, Complex.exp_mul_I, Complex.cos_pi_div_two,
      Complex.sin_pi_div_two]
    ring
  · right; right; left
    have e : ((2 : ℤ) : ℂ) * ((π : ℂ) / 2 * Complex.I) = π * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_pi_mul_I]
  · right; right; right
    have e : ((3 : ℤ) : ℂ) * ((π : ℂ) / 2 * Complex.I) = π * Complex.I + (π : ℂ) / 2 * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_mul_I, Complex.cos_pi_div_two,
      Complex.sin_pi_div_two]
    ring

/-- Griffiths §6.1 (introduction): the square is unchanged by a rotation through `nπ/2`,
for every integer `n`. -/
theorem square_rot_quarter (n : ℤ) (z : ℂ) (hz : z ∈ square) :
    rotPlane ((n : ℝ) * π / 2) z ∈ square :=
  mul_unit_mem_square (exp_quarter_mem n) hz

/-- Griffiths §6.1 (introduction): a rotation through `π/6` does not leave the square
unchanged (the corner `1 + i` is moved outside it). -/
theorem rotPlane_pi_six_not_symmetry : ¬ ∀ z ∈ square, rotPlane (π / 6) z ∈ square := by
  intro h
  have hcorner : (1 + Complex.I) ∈ square := by
    simp [square]
  obtain ⟨-, h2⟩ := h _ hcorner
  have him : (rotPlane (π / 6) (1 + Complex.I)).im = Real.cos (π / 6) + Real.sin (π / 6) := by
    simp only [rotPlane, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im]
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have hgt : 1 < Real.cos (π / 6) + Real.sin (π / 6) := by
    rw [Real.cos_pi_div_six, Real.sin_pi_div_six]
    have h3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  rw [him, abs_of_pos (show (0 : ℝ) < Real.cos (π / 6) + Real.sin (π / 6) by linarith)] at h2
  linarith

/-- Griffiths §6.1 (introduction): the circle is unchanged by a rotation through any angle. -/
theorem rotPlane_mem_disc (α : ℝ) {z : ℂ} (hz : z ∈ disc) : rotPlane α z ∈ disc := by
  simp only [disc, Set.mem_ofPred_eq, rotPlane, norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul] at hz ⊢
  exact hz

/-- Griffiths §6.1, footnote 2: in two dimensions the parity `ψ(x, y) ↦ ψ(−x, −y)` is the
same as a rotation through `π`; in the plane, the rotation through `π` is `z ↦ −z`. -/
theorem rotPlane_pi (z : ℂ) : rotPlane π z = -z := by
  unfold rotPlane
  rw [Complex.exp_pi_mul_I]  -- ↑π * I form
  ring

/-! ## Symmetries of the Hamiltonian (§6.1 introduction) -/

/-- Griffiths §6.1 (introduction): a transformation `T` of wave functions is a symmetry of the
Hamiltonian `H` when `H` is unchanged by it, `H (T ψ) = T (H ψ)` for every wave function `ψ`. -/
def IsSymmetryOf (H T : (ℝ → ℂ) → (ℝ → ℂ)) : Prop := ∀ ψ, H (T ψ) = T (H ψ)

/-- The derivative commutes with translation: `(d/dx)[ψ(x − a)] = ψ'(x − a)`. -/
theorem deriv_transl (a : ℝ) (ψ : ℝ → ℂ) : deriv (transl a ψ) = transl a (deriv ψ) := by
  funext x
  show deriv (fun y => ψ (y - a)) x = deriv ψ (x - a)
  exact deriv_comp_sub_const (𝕜 := ℝ) (F := ℂ) (f := ψ) (a := a) (x := x)

/-- Griffiths §6.1 (introduction): the Hamiltonian with a constant potential `V₀` (a free
particle, shifted by `V₀`) is unchanged by every translation `T̂(a)`, so translation is a
symmetry of it. -/
theorem hamiltonian_const_isSymmetry_transl (ħ m V₀ : ℝ) (a : ℝ) :
    IsSymmetryOf (Quantum.hamiltonian ħ m (fun _ => V₀)) (transl a) := by
  intro ψ
  funext x
  have hdd : deriv (deriv (transl a ψ)) = transl a (deriv (deriv ψ)) := by
    rw [deriv_transl, deriv_transl]
  simp only [Quantum.hamiltonian]
  rw [hdd]
  rfl

/-- Griffiths §6.1 (introduction): a Hamiltonian with an even potential, `V(−x) = V(x)`, is
unchanged by the parity operator, so parity is a symmetry of it. -/
theorem hamiltonian_even_isSymmetry_parity (ħ m : ℝ) (V : ℝ → ℝ) (hV : ∀ x, V (-x) = V x) :
    IsSymmetryOf (Quantum.hamiltonian ħ m V) parity1 := by
  intro ψ
  funext x
  have h1 : deriv (parity1 ψ) = fun x => -(deriv ψ (-x)) :=
    funext fun x => deriv_comp_neg ψ x
  have hdd : deriv (deriv (parity1 ψ)) x = deriv (deriv ψ) (-x) := by
    rw [h1]
    show deriv (-(fun y => deriv ψ (-y))) x = deriv (deriv ψ) (-x)
    rw [deriv.neg, deriv_comp_neg (deriv ψ) x, neg_neg]
  simp only [Quantum.hamiltonian, parity1] at hdd ⊢
  rw [hdd, hV]

/-- Griffiths §6.1 (introduction): the square of Figure 6.1 is unchanged by a rotation through
`nπ/2`, so the potential of a two-dimensional square well (the indicator function of the square)
has the same rotational symmetry. -/
theorem square_well_rot_invariant (n : ℤ) (z : ℂ) :
    square.indicator (fun _ => (1 : ℝ)) (rotPlane ((n : ℝ) * π / 2) z)
      = square.indicator (fun _ => (1 : ℝ)) z := by
  have hinv : rotPlane (((-n : ℤ) : ℝ) * π / 2) (rotPlane ((n : ℝ) * π / 2) z) = z := by
    unfold rotPlane
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : ((((-n : ℤ) : ℝ) * π / 2 : ℝ) : ℂ) * Complex.I + (((n : ℝ) * π / 2 : ℝ) : ℂ) * Complex.I
        = 0 := by
      push_cast
      ring
    rw [h0, Complex.exp_zero, one_mul]
  have hiff : rotPlane ((n : ℝ) * π / 2) z ∈ square ↔ z ∈ square := by
    constructor
    · intro h
      have h2 := square_rot_quarter (-n) _ h
      rwa [hinv] at h2
    · exact square_rot_quarter n z
  by_cases hz : z ∈ square
  · rw [Set.indicator_of_mem (hiff.mpr hz), Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem (fun h => hz (hiff.mp h)), Set.indicator_of_notMem hz]

/-! ## Problem 6.1 -/

namespace Problem6_1

/-- Griffiths Problem 6.1(a): the three-dimensional parity operator is a mirror reflection
through the plane `z = 0`, followed by a rotation through `π` about the `z` axis:
`Π̂ψ = R̂_z(π) M̂ψ`. -/
theorem a_parity_eq_rotation_mirror (ψ : ℝ × ℝ × ℝ → ℂ) :
    parity3 ψ = rotZ π (mirrorZ ψ) := by
  funext v
  obtain ⟨x, y, z⟩ := v
  show ψ (-(x, y, z)) = ψ (mirrorZv (rotZv (-π) (x, y, z)))
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [mirrorZv, rotZv]

/-- Griffiths Problem 6.1(b): in polar coordinates the parity operator acts as
`Π̂ψ(r, θ, φ) = ψ(r, π − θ, φ + π)`. -/
theorem b_parity_polar (ψ : ℝ × ℝ × ℝ → ℂ) (r θ φ : ℝ) :
    polarOf (parity3 ψ) r θ φ = polarOf ψ r (π - θ) (φ + π) := by
  show ψ (-sph r θ φ) = ψ (sph r (π - θ) (φ + π))
  rw [sph_neg]

/-- Legendre-type parity of an angular factor `Θ(θ)` in the hydrogenic spherical harmonic
`Y_ℓ^m(θ, φ) = Θ(θ) e^{imφ}`: under `θ ↦ π − θ` it picks up `(−1)^{ℓ+|m|}`, as for the
associated Legendre functions `P_ℓ^{|m|}(cos θ) (sin θ)^{|m|}`. -/
def HasLegendreParity (ℓ : ℕ) (m : ℤ) (Θ : ℝ → ℂ) : Prop :=
  ∀ θ : ℝ, Θ (π - θ) = (-1 : ℂ) ^ (ℓ + m.natAbs) * Θ θ

/-- Sign bookkeeping: `(−1)^{ℓ+|m|} (−1)^m = (−1)^ℓ`. -/
theorem neg_one_zpow_natAbs_mul (ℓ : ℕ) (m : ℤ) :
    (-1 : ℂ) ^ (ℓ + m.natAbs) * (-1 : ℂ) ^ m = (-1 : ℂ) ^ ℓ := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simp only [Int.natAbs_natCast, zpow_natCast]
    rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  · simp only [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast]
    rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]

/-- Griffiths Problem 6.1(c), general form: if the angular factor of `ψ` has Legendre parity
`(ℓ, m)`, then `Π̂ψ(r, θ, φ) = (−1)^ℓ ψ(r, θ, φ)` for every radial function `R`, i.e. the
radial part plays no role in the parity. Here `ψ(r,θ,φ) = R(r) Θ(θ) e^{imφ}`. -/
theorem c_parity_eigen_polar (ℓ : ℕ) (m : ℤ) (R Θ : ℝ → ℂ) (ψ : ℝ × ℝ × ℝ → ℂ)
    (hΘ : HasLegendreParity ℓ m Θ)
    (hψ : ∀ r θ φ : ℝ, polarOf ψ r θ φ = R r * Θ θ * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I))
    (r θ φ : ℝ) :
    polarOf (parity3 ψ) r θ φ = (-1 : ℂ) ^ ℓ * polarOf ψ r θ φ := by
  have hexp : Complex.exp ((m : ℂ) * ((φ + π : ℝ) : ℂ) * Complex.I)
      = Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I) * (-1 : ℂ) ^ m := by
    have h : (m : ℂ) * ((φ + π : ℝ) : ℂ) * Complex.I
        = (m : ℂ) * (φ : ℂ) * Complex.I + (m : ℂ) * (π * Complex.I) := by
      push_cast
      ring
    rw [h, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [b_parity_polar, hψ, hψ, hΘ θ, hexp]
  linear_combination (R r * Θ θ * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)) *
    neg_one_zpow_natAbs_mul ℓ m

/-- Griffiths Problem 6.1(c), Cartesian form: `Π̂ψ = (−1)^ℓ ψ` at every point of `ℝ³`.
This is the eigenvalue statement `Π̂ψ_{nℓm} = (−1)^ℓ ψ_{nℓm}` for the stationary states
of any central potential (with `R` the radial part). -/
theorem c_parity_eigen (ℓ : ℕ) (m : ℤ) (R Θ : ℝ → ℂ) (ψ : ℝ × ℝ × ℝ → ℂ)
    (hΘ : HasLegendreParity ℓ m Θ)
    (hψ : ∀ r θ φ : ℝ, polarOf ψ r θ φ = R r * Θ θ * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I))
    (v : ℝ × ℝ × ℝ) :
    parity3 ψ v = (-1 : ℂ) ^ ℓ * ψ v := by
  obtain ⟨r, θ, φ, rfl⟩ := sph_surjective v
  exact c_parity_eigen_polar ℓ m R Θ ψ hΘ hψ r θ φ

/-- The Legendre parity holds for the `s`-state angular factor `Y_0^0 = const`. -/
theorem legendreParity_0_0 : HasLegendreParity 0 0 (fun _ => (1 : ℂ)) := by
  unfold HasLegendreParity
  intro θ
  simp

/-- The Legendre parity holds for `Y_1^0 ∝ cos θ` (the `2p_z` angular factor). -/
theorem legendreParity_1_0 : HasLegendreParity 1 0 (fun θ => ((Real.cos θ : ℝ) : ℂ)) := by
  unfold HasLegendreParity
  intro θ
  simp [Real.cos_pi_sub]

/-- The Legendre parity holds for `Y_1^{±1} ∝ sin θ e^{±iφ}` (the `2p_{±1}` angular factor). -/
theorem legendreParity_1_pm1 :
    HasLegendreParity 1 1 (fun θ => ((Real.sin θ : ℝ) : ℂ)) ∧
      HasLegendreParity 1 (-1) (fun θ => ((Real.sin θ : ℝ) : ℂ)) := by
  unfold HasLegendreParity
  constructor <;> intro θ <;> norm_num [Real.sin_pi_sub]

/-- The Legendre parity holds for `Y_2^0 ∝ 3cos²θ − 1`. -/
theorem legendreParity_2_0 :
    HasLegendreParity 2 0 (fun θ => ((3 * Real.cos θ ^ 2 - 1 : ℝ) : ℂ)) := by
  unfold HasLegendreParity
  intro θ
  simp [Real.cos_pi_sub]

/-- The Legendre parity holds for `Y_2^{±1} ∝ sin θ cos θ e^{±iφ}`. -/
theorem legendreParity_2_pm1 :
    HasLegendreParity 2 1 (fun θ => ((Real.sin θ * Real.cos θ : ℝ) : ℂ)) ∧
      HasLegendreParity 2 (-1) (fun θ => ((Real.sin θ * Real.cos θ : ℝ) : ℂ)) := by
  unfold HasLegendreParity
  constructor <;> intro θ <;> norm_num [Real.sin_pi_sub, Real.cos_pi_sub]

/-- The Legendre parity holds for `Y_2^{±2} ∝ sin² θ e^{±2iφ}`. -/
theorem legendreParity_2_pm2 :
    HasLegendreParity 2 2 (fun θ => ((Real.sin θ ^ 2 : ℝ) : ℂ)) ∧
      HasLegendreParity 2 (-2) (fun θ => ((Real.sin θ ^ 2 : ℝ) : ℂ)) := by
  unfold HasLegendreParity
  constructor <;> intro θ <;> norm_num [Real.sin_pi_sub]

/-- Griffiths Problem 6.1(c) for the explicit `2p_z` orbital angular factor `Y_1^0 ∝ cos θ`:
the parity eigenvalue is `−1`. -/
theorem c_parity_eigen_2p_z (R : ℝ → ℂ) (ψ : ℝ × ℝ × ℝ → ℂ)
    (hψ : ∀ r θ φ : ℝ, polarOf ψ r θ φ = R r * ((Real.cos θ : ℝ) : ℂ) *
      Complex.exp (((0 : ℤ) : ℂ) * (φ : ℂ) * Complex.I)) (v : ℝ × ℝ × ℝ) :
    parity3 ψ v = -ψ v := by
  have := c_parity_eigen 1 0 R (fun θ => ((Real.cos θ : ℝ) : ℂ)) ψ legendreParity_1_0 hψ v
  simpa using this

/-! ### General hydrogenic angular factors, all `ℓ` and `m` -/

/-- The Legendre polynomial `P_ℓ(x)` given by the Rodrigues formula
`P_ℓ(x) = (1 / (2^ℓ ℓ!)) dˡ/dxˡ (x² − 1)ˡ` (the standard Legendre polynomials that appear in
the hydrogenic angular functions `Y_ℓ^m`). -/
def legendreRodrigues (ℓ : ℕ) (x : ℝ) : ℝ :=
  (1 / (2 ^ ℓ * (ℓ.factorial : ℝ))) * iteratedDeriv ℓ (fun t : ℝ => (t ^ 2 - 1) ^ ℓ) x

/-- The polar angular factor of the hydrogenic orbital `Y_ℓ^m`, for the normalisation constant
`N`: `Θ(θ) = N (sin θ)^{|m|} · (dᵏ/dxᵏ P_ℓ)(cos θ)` with `k = |m|`. This is the associated
Legendre function `P_ℓ^{|m|}(cos θ) = (sin θ)^{|m|} (d/dx)^{|m|} P_ℓ(x)|_{x = cos θ}` times a
constant. The azimuthal factor `e^{imφ}` and the radial factor `R_{nℓ}(r)` are separate. -/
def hydrogenicAngular (ℓ : ℕ) (m : ℤ) (N θ : ℝ) : ℝ :=
  N * sin θ ^ m.natAbs * iteratedDeriv m.natAbs (legendreRodrigues ℓ) (cos θ)

/-- Parity of the `k`-th derivative of a function with a definite parity: if
`f(−x) = σ f(x)` with `σ = ±1`, then `f^{(k)}(−x) = (−1)^k σ f^{(k)}(x)`. -/
theorem iteratedDeriv_parity_pm1 (f : ℝ → ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hf : ∀ x, f (-x) = σ * f x) (k : ℕ) (x : ℝ) :
    iteratedDeriv k f (-x) = (-1 : ℝ) ^ k * σ * iteratedDeriv k f x := by
  have h1 : (fun y => f (-y)) = fun y => σ * f y := funext hf
  have h2 := iteratedDeriv_comp_neg k f x
  rw [h1] at h2
  have hs : ((-1 : ℝ) ^ k) * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  rcases hσ with rfl | rfl
  · simp only [one_mul, smul_eq_mul] at h2 ⊢
    linear_combination (-(-1 : ℝ) ^ k) * h2 - (iteratedDeriv k f (-x)) * hs
  · have h3 : iteratedDeriv k (fun y => (-1 : ℝ) * f y) x = -(iteratedDeriv k f x) := by
      have : (fun y => (-1 : ℝ) * f y) = -f := by funext y; simp
      rw [this, iteratedDeriv_neg]
    rw [h3, smul_eq_mul] at h2
    linear_combination (-(-1 : ℝ) ^ k) * h2 - (iteratedDeriv k f (-x)) * hs

/-- The Rodrigues Legendre polynomial has parity `(−1)^ℓ`: `P_ℓ(−x) = (−1)^ℓ P_ℓ(x)`. -/
theorem legendreRodrigues_neg (ℓ : ℕ) (x : ℝ) :
    legendreRodrigues ℓ (-x) = (-1 : ℝ) ^ ℓ * legendreRodrigues ℓ x := by
  have key := iteratedDeriv_parity_pm1 (fun t : ℝ => (t ^ 2 - 1) ^ ℓ) 1 (Or.inl rfl)
    (fun t => by simp) ℓ x
  unfold legendreRodrigues
  rw [key]
  ring

/-- The hydrogenic angular factor under `θ ↦ π − θ`: `Θ(π − θ) = (−1)^{ℓ+|m|} Θ(θ)`. -/
theorem hydrogenicAngular_pi_sub (ℓ : ℕ) (m : ℤ) (N θ : ℝ) :
    hydrogenicAngular ℓ m N (π - θ) = (-1 : ℝ) ^ (ℓ + m.natAbs) * hydrogenicAngular ℓ m N θ := by
  unfold hydrogenicAngular
  rw [Real.sin_pi_sub, Real.cos_pi_sub]
  have key := iteratedDeriv_parity_pm1 (legendreRodrigues ℓ) ((-1 : ℝ) ^ ℓ)
    (neg_one_pow_eq_or ℝ ℓ) (legendreRodrigues_neg ℓ) m.natAbs (cos θ)
  rw [key, pow_add]
  ring

/-- The hydrogenic angular factor (as a complex function) has Legendre parity `(ℓ, m)`. -/
theorem hasLegendreParity_hydrogenic (ℓ : ℕ) (m : ℤ) (N : ℝ) :
    HasLegendreParity ℓ m (fun θ => ((hydrogenicAngular ℓ m N θ : ℝ) : ℂ)) := by
  unfold HasLegendreParity
  intro θ
  show ((hydrogenicAngular ℓ m N (π - θ) : ℝ) : ℂ) = _
  rw [hydrogenicAngular_pi_sub]
  push_cast
  ring

/-- Griffiths Problem 6.1(c), for the hydrogenic orbitals of every `ℓ` and `m`. A stationary
state of a central potential has the form `ψ_{nℓm}(r,θ,φ) = R_{nℓ}(r) Θ(θ) e^{imφ}`, with
`Θ(θ) = hydrogenicAngular ℓ m N θ` (a constant `N`, which absorbs the normalisation constants
including `1/√(2π)`, and any `R_{nℓ}` being arbitrary). Then `Π̂ψ_{nℓm} = (−1)^ℓ ψ_{nℓm}`,
so the parity eigenvalue depends only on `ℓ`, not on `m` or on the radial function. The
hypothesis `|m| ≤ ℓ` is the usual range of `m`; the identity holds in any case. -/
theorem c_hydrogenic_parity_eigen (ℓ : ℕ) (m : ℤ) (N : ℝ) (_hm : m.natAbs ≤ ℓ)
    (R : ℝ → ℂ) (ψ : ℝ × ℝ × ℝ → ℂ)
    (hψ : ∀ r θ φ : ℝ, polarOf ψ r θ φ =
      R r * ((hydrogenicAngular ℓ m N θ : ℝ) : ℂ) * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I))
    (v : ℝ × ℝ × ℝ) :
    parity3 ψ v = (-1 : ℂ) ^ ℓ * ψ v :=
  c_parity_eigen ℓ m R (fun θ => ((hydrogenicAngular ℓ m N θ : ℝ) : ℂ)) ψ
    (hasLegendreParity_hydrogenic ℓ m N) hψ v

end Problem6_1

end Griffiths.Ch6
