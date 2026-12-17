import Mathlib

/-!
# Griffiths & Schroeter §5.3.2 "Band Structure" (book pp. 220–225, PDF pp. 228–233)

Formalised content (part 1 of the unit: Bloch's theorem, the Dirac comb, and the
fundamental band equation).

* Eq. (5.58): periodic potential; Eq. (5.59): the time-independent Schrödinger equation.
* Eq. (5.60): Bloch's condition `ψ(x+a) = e^{iqa} ψ(x)`; Eq. (5.61): `|ψ|²` is periodic.
* Eqs. (5.62)–(5.63): periodic boundary conditions `ψ(x+Na) = ψ(x)` force `q = 2πn/(Na)`.
* Eq. (5.64): the Dirac comb, spike positions `ja` are translation invariant under `a`.
* Eqs. (5.65)–(5.66): the wave number `k = √(2mE)/ħ`, and `A sin kx + B cos kx` solves the
  free equation between the spikes.
* Eq. (5.67): the form of `ψ` in the cell to the left of the origin, from Bloch's theorem.
* Eq. (5.68): continuity of `ψ` at the spike; Eq. (5.69): the derivative jump; Eq. (5.70):
  the consequence `A sin ka = (e^{iqa} − cos ka) B`; Eq. (5.71): the fundamental relation
  `cos(qa) = cos(ka) + (mα/ħ²k) sin(ka)`; Eqs. (5.72)–(5.73): `z`, `β`, `f(z)`.

Conventions. Physical constants `ħ, m, α, a` are real parameters (with non-vanishing
hypotheses where a division occurs). Wave functions are `ℝ → ℂ`. The spike at the origin is
represented by its matching conditions (continuity of `ψ` and the jump
`ψ'(0⁺) − ψ'(0⁻) = (2mα/ħ²) ψ(0)`, the integrated form of the delta function), as in the book.
The jump condition is taken as the hypothesis that encodes `V = α δ(x)`.

Problem parts are in the sections after the text items.
-/

noncomputable section

namespace Griffiths.Ch5

/-! ## Periodic potentials and Bloch's theorem (Eqs. 5.58–5.63) -/

/-- Griffiths Eq. (5.58): a periodic potential, `V (x + a) = V x`. -/
def IsPeriodicPot (a : ℝ) (V : ℝ → ℝ) : Prop := ∀ x, V (x + a) = V x

/-- Griffiths Eq. (5.59): the time-independent Schrödinger equation
`−(ħ²/2m) ψ'' + V ψ = E ψ`, for a differentiable wave function with differentiable
derivative (side condition making `deriv` meaningful). -/
def TISE59 (ħ m : ℝ) (V : ℝ → ℝ) (ψ : ℝ → ℂ) (E : ℝ) : Prop :=
  Differentiable ℝ ψ ∧ Differentiable ℝ (deriv ψ) ∧
    ∀ x, -(ħ ^ 2 / (2 * m)) * deriv (deriv ψ) x + (V x : ℂ) * ψ x = (E : ℂ) * ψ x

/-- Griffiths Eq. (5.60): Bloch's condition `ψ(x + a) = e^{iqa} ψ(x)` (for all `x`). -/
def BlochCond (a : ℝ) (q : ℂ) (ψ : ℝ → ℂ) : Prop :=
  ∀ x, ψ (x + a) = Complex.exp (Complex.I * q * (a : ℂ)) * ψ x

/-- Griffiths Eq. (5.61): if the Bloch factor is a pure phase (`q` real), then
`|ψ(x + a)|² = |ψ(x)|²`. -/
theorem abs_sq_periodic_of_bloch {a r : ℝ} {ψ : ℝ → ℂ} (h : BlochCond a (r : ℂ) ψ)
    (x : ℝ) : ‖ψ (x + a)‖ ^ 2 = ‖ψ x‖ ^ 2 := by
  rw [h x, norm_mul]
  have hphase : ‖Complex.exp (Complex.I * (r : ℂ) * (a : ℂ))‖ = 1 := by
    have e : Complex.I * (r : ℂ) * (a : ℂ) = ((r * a : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  rw [hphase, one_mul]

/-- Auxiliary: iterating Bloch's condition, `ψ(x + n a) = (e^{iqa})ⁿ ψ(x)` (Eq. 5.60 applied
`n` times). -/
theorem bloch_shift_nat {a : ℝ} {q : ℂ} {ψ : ℝ → ℂ} (h : BlochCond a q ψ) (x : ℝ) (n : ℕ) :
    ψ (x + n * a) = Complex.exp (Complex.I * q * (a : ℂ)) ^ n * ψ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x + ((n + 1 : ℕ) : ℝ) * a = (x + n * a) + a := by push_cast; ring
    rw [e, h, ih, pow_succ]
    ring

/-- Griffiths Eqs. (5.62)–(5.63): if `ψ(x + N a) = ψ(x)` (Eq. 5.62) and `ψ` obeys Bloch's
condition (Eq. 5.60) with a wave function that is not identically zero, then
`e^{iNqa} = 1`, so `q = 2πn/(Na)` for some integer `n`; in particular `q` is real. -/
theorem bloch_quantization {a : ℝ} {N : ℕ} (ha : a ≠ 0) (hN : N ≠ 0) {q : ℂ}
    {ψ : ℝ → ℂ} (h : BlochCond a q ψ) (hbc : ∀ x, ψ (x + N * a) = ψ x)
    (x₀ : ℝ) (hx₀ : ψ x₀ ≠ 0) :
    ∃ n : ℤ, q = ((2 * Real.pi * n / (N * a) : ℝ) : ℂ) := by
  have h1 := bloch_shift_nat h x₀ N
  rw [hbc] at h1
  have h2 : Complex.exp (Complex.I * q * (a : ℂ)) ^ N * ψ x₀ = 1 * ψ x₀ := by
    rw [one_mul]; exact h1.symm
  have h3 : Complex.exp (Complex.I * q * (a : ℂ)) ^ N = 1 := mul_right_cancel₀ hx₀ h2
  rw [← Complex.exp_nat_mul] at h3
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h3
  refine ⟨n, ?_⟩
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  push_cast
  rw [eq_div_iff (mul_ne_zero hNC haC)]
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination hn

/-- Griffiths Eq. (5.64) (Dirac comb): the spikes `x = j a` (`j ∈ ℤ`) of `V(x) = α Σ δ(x − ja)`
form a set invariant under translation by `a`; this is the periodicity Eq. (5.58) of the comb. -/
theorem comb_spikes_translation_invariant (a x : ℝ) :
    (∃ j : ℤ, x = j * a) ↔ (∃ j : ℤ, x + a = j * a) := by
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j + 1, by push_cast; ring⟩
  · rintro ⟨j, hj⟩
    exact ⟨j - 1, by push_cast; linear_combination hj⟩

/-! ## Free motion between the spikes (Eqs. 5.65–5.66) -/

/-- Griffiths Eq. (5.65): the wave number `k ≡ √(2mE)/ħ`. -/
def waveNumber (ħ m E : ℝ) : ℝ := Real.sqrt (2 * m * E) / ħ

/-- Griffiths Eq. (5.65) (inverted): for `E ≥ 0`, `E = ħ² k² / (2m)` with `k = √(2mE)/ħ`. -/
theorem energy_eq_waveNumber (ħ m E : ℝ) (hħ : ħ ≠ 0) (hm : 0 < m) (hE : 0 ≤ E) :
    E = ħ ^ 2 * (waveNumber ħ m E) ^ 2 / (2 * m) := by
  unfold waveNumber
  have h0 : 0 ≤ 2 * m * E := by positivity
  rw [div_pow, Real.sq_sqrt h0]
  field_simp

/-- The general solution `A sin(kx) + B cos(kx)` of Eq. (5.66), written with complex
coefficients. -/
def cellSol (A B : ℂ) (k : ℝ) (x : ℝ) : ℂ :=
  A * (Real.sin (k * x) : ℂ) + B * (Real.cos (k * x) : ℂ)

/-- Derivative of `cellSol` (auxiliary closed form `A k cos kx − B k sin kx`). -/
def cellSolD (A B : ℂ) (k : ℝ) (x : ℝ) : ℂ :=
  A * ((k : ℂ) * (Real.cos (k * x) : ℂ)) + B * ((-(k : ℂ)) * (Real.sin (k * x) : ℂ))

theorem hasDerivAt_sinC (k x : ℝ) :
    HasDerivAt (fun y : ℝ => (Real.sin (k * y) : ℂ)) ((k : ℂ) * (Real.cos (k * x) : ℂ)) x := by
  have h : HasDerivAt (fun y : ℝ => Real.sin (k * y)) (Real.cos (k * x) * (k * 1)) x :=
    ((hasDerivAt_id' x).const_mul k).sin
  convert h.ofReal_comp using 1
  push_cast
  ring

theorem hasDerivAt_cosC (k x : ℝ) :
    HasDerivAt (fun y : ℝ => (Real.cos (k * y) : ℂ)) ((-(k : ℂ)) * (Real.sin (k * x) : ℂ)) x := by
  have h : HasDerivAt (fun y : ℝ => Real.cos (k * y)) (-Real.sin (k * x) * (k * 1)) x :=
    ((hasDerivAt_id' x).const_mul k).cos
  convert h.ofReal_comp using 1
  push_cast
  ring

theorem hasDerivAt_cellSol (A B : ℂ) (k x : ℝ) :
    HasDerivAt (cellSol A B k) (cellSolD A B k x) x :=
  ((hasDerivAt_sinC k x).const_mul A).add ((hasDerivAt_cosC k x).const_mul B)

theorem hasDerivAt_cellSolD (A B : ℂ) (k x : ℝ) :
    HasDerivAt (cellSolD A B k)
      (A * ((k : ℂ) * ((-(k : ℂ)) * (Real.sin (k * x) : ℂ)))
        + B * ((-(k : ℂ)) * ((k : ℂ) * (Real.cos (k * x) : ℂ)))) x :=
  (((hasDerivAt_cosC k x).const_mul (k : ℂ)).const_mul A).add
    (((hasDerivAt_sinC k x).const_mul (-(k : ℂ))).const_mul B)

/-- Griffiths Eq. (5.66) with Eq. (5.65): `ψ'' = −k² ψ` for `ψ = A sin kx + B cos kx`. -/
theorem deriv_deriv_cellSol (A B : ℂ) (k x : ℝ) :
    deriv (deriv (cellSol A B k)) x = -((k : ℂ) ^ 2) * cellSol A B k x := by
  have hd : deriv (cellSol A B k) = cellSolD A B k :=
    funext fun y => (hasDerivAt_cellSol A B k y).deriv
  rw [hd, (hasDerivAt_cellSolD A B k x).deriv]
  simp only [cellSol]
  ring

/-- Griffiths Eqs. (5.65)–(5.66): `ψ = A sin kx + B cos kx` solves the Schrödinger equation
`−(ħ²/2m) ψ'' = E ψ` with `E = ħ²k²/(2m)` (the relation Eq. 5.65 between `E` and `k`). -/
theorem cellSol_solves_free (ħ m E k : ℝ) (A B : ℂ) (_hm : m ≠ 0) (hkE : E = ħ ^ 2 * k ^ 2 / (2 * m))
    (x : ℝ) :
    -(ħ ^ 2 / (2 * m)) * deriv (deriv (cellSol A B k)) x = (E : ℂ) * cellSol A B k x := by
  rw [deriv_deriv_cellSol, hkE]
  push_cast
  field_simp

/-! ## The cell to the left and the matching conditions (Eqs. 5.67–5.70) -/

/-- Griffiths Eq. (5.67): if `ψ = A sin kx + B cos kx` on `0 < x < a`, Bloch's theorem gives
`ψ(x) = e^{−iqa} [A sin k(x + a) + B cos k(x + a)]` on `−a < x < 0`. -/
theorem left_cell_form {a q k : ℝ} {A B : ℂ} {ψ : ℝ → ℂ}
    (h : BlochCond a (q : ℂ) ψ) (hcell : ∀ y, 0 < y → y < a → ψ y = cellSol A B k y)
    (x : ℝ) (hx1 : -a < x) (hx2 : x < 0) :
    ψ x = Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) * cellSol A B k (x + a) := by
  have h2 : ψ (x + a) = cellSol A B k (x + a) := hcell _ (by linarith) (by linarith)
  have h1 := h x
  rw [h2] at h1
  rw [h1, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- Griffiths Eq. (5.68): continuity of `ψ` at the spike. The right-hand cell gives
`ψ(0⁺) = B`, the left-hand cell (Eq. 5.67) gives `ψ(0⁻) = e^{−iqa}(A sin ka + B cos ka)`. -/
theorem eq_5_68 {a q k : ℝ} {A B : ℂ}
    (hcont : cellSol A B k 0 = Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) * cellSol A B k a) :
    B = Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) *
      (A * (Real.sin (k * a) : ℂ) + B * (Real.cos (k * a) : ℂ)) := by
  simpa [cellSol] using hcont

/-- Griffiths Eq. (5.69): the derivative jump at the spike, `ψ'(0⁺) − ψ'(0⁻) = (2mα/ħ²) ψ(0)`
(integrated form of `V = α δ(x)`; the book's sign convention for spikes). Here `ψ'(0⁻)` is
the derivative of the left-cell form `e^{−iqa} cellSol(x + a)` at `0`. -/
theorem eq_5_69 {ħ m α a q k : ℝ} {A B : ℂ}
    (hjump : cellSolD A B k 0 - Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) * cellSolD A B k a
      = ((2 * m * α / ħ ^ 2 : ℝ) : ℂ) * cellSol A B k 0) :
    (k : ℂ) * A - Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) *
        ((k : ℂ) * (A * (Real.cos (k * a) : ℂ) - B * (Real.sin (k * a) : ℂ)))
      = ((2 * m * α / ħ ^ 2 : ℝ) : ℂ) * B := by
  simp only [cellSolD, cellSol, mul_zero, Real.sin_zero, Real.cos_zero, Complex.ofReal_zero,
    Complex.ofReal_one, mul_one, add_zero] at hjump
  linear_combination hjump

/-- Griffiths Eq. (5.70): from Eq. (5.68), `A sin(ka) = (e^{iqa} − cos ka) B`. -/
theorem eq_5_70 {a q k : ℝ} {A B : ℂ}
    (hcont : B = Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) *
      (A * (Real.sin (k * a) : ℂ) + B * (Real.cos (k * a) : ℂ))) :
    A * (Real.sin (k * a) : ℂ) =
      (Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) - (Real.cos (k * a) : ℂ)) * B := by
  have hEF : Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) *
      Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (-Complex.exp (Complex.I * (q : ℂ) * (a : ℂ))) * hcont
    + (-(A * (Real.sin (k * a) : ℂ) + B * (Real.cos (k * a) : ℂ))) * hEF

/-! ## The fundamental band relation (Eq. 5.71) and its forms (Eqs. 5.72–5.73) -/

/-- Euler's formula for the Bloch phase: `cos(qa)` is the average of `e^{±iqa}`. -/
theorem ofReal_cos_mul_eq_exp (q a : ℝ) :
    (Real.cos (q * a) : ℂ) =
      (Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) +
        Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ)))) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

/-- Griffiths Eq. (5.71) (derived from the matching conditions Eqs. 5.68–5.69). Side conditions:
`B ≠ 0` (the book divides by `B` silently; the case `B = 0` occurs only at the band top, where
`sin(ka) = 0`, see `problem_5_24b_B_zero`) and `k ≠ 0` (to define `mα/(ħ²k)`):
`cos(qa) = cos(ka) + (mα/(ħ²k)) sin(ka)`. -/
theorem eq_5_71 {ħ m α a q k : ℝ} {A B : ℂ} (hħ : ħ ≠ 0) (hk : k ≠ 0) (hB : B ≠ 0)
    (hcont : B = Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) *
      (A * (Real.sin (k * a) : ℂ) + B * (Real.cos (k * a) : ℂ)))
    (hjump : (k : ℂ) * A - Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) *
        ((k : ℂ) * (A * (Real.cos (k * a) : ℂ) - B * (Real.sin (k * a) : ℂ)))
      = ((2 * m * α / ħ ^ 2 : ℝ) : ℂ) * B) :
    Real.cos (q * a) = Real.cos (k * a) + m * α / (ħ ^ 2 * k) * Real.sin (k * a) := by
  have hEF : Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) *
      Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hpy : (Real.cos (k * a) : ℂ) ^ 2 + (Real.sin (k * a) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (k * a)
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hP : ((2 * m * α / ħ ^ 2 : ℝ) : ℂ) =
      2 * ((m * α / (ħ ^ 2 * k) : ℝ) : ℂ) * (k : ℂ) := by
    have h1 : ħ ^ 2 ≠ 0 := pow_ne_zero 2 hħ
    push_cast
    field_simp
  have key : (Real.cos (q * a) : ℂ) = (Real.cos (k * a) : ℂ) +
      ((m * α / (ħ ^ 2 * k) : ℝ) : ℂ) * (Real.sin (k * a) : ℂ) := by
    rw [hP] at hjump
    rw [ofReal_cos_mul_eq_exp]
    generalize Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) = E at hEF ⊢
    generalize Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) = F at hEF hcont hjump ⊢
    generalize (Real.cos (k * a) : ℂ) = c at hpy hcont hjump ⊢
    generalize (Real.sin (k * a) : ℂ) = s at hpy hcont hjump ⊢
    have H1 : A * s = (E - c) * B := by
      linear_combination (-E) * hcont + (-(A * s + B * c)) * hEF
    have T : (k : ℂ) * B * (E + F - 2 * c)
        - 2 * ((m * α / (ħ ^ 2 * k) : ℝ) : ℂ) * (k : ℂ) * s * B = 0 := by
      linear_combination s * hjump + (-(k : ℂ) + F * k * c) * H1
        + (k : ℂ) * B * c * hEF - (k : ℂ) * B * F * hpy
    have h2 : (k : ℂ) * B * (E + F - 2 * c - 2 * ((m * α / (ħ ^ 2 * k) : ℝ) : ℂ) * s) = 0 := by
      linear_combination T
    have h3 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hk' hB)
    linear_combination h3 / 2
  exact_mod_cast key

/-- Griffiths Problem 5.26 (negative energies, `E < 0`, `κ ≡ √(−2mE)/ħ`): the cell solution is
`A sinh(κx) + B cosh(κx)`; the same matching conditions (continuity, and the jump
`ψ'(0⁺) − ψ'(0⁻) = (2mα/ħ²) ψ(0)`) give `cos(qa) = cosh(κa) + (mα/(ħ²κ)) sinh(κa)`. -/
theorem band_relation_negative_energy {ħ m α a q κ : ℝ} {A B : ℂ} (hħ : ħ ≠ 0) (hκ : κ ≠ 0)
    (hB : B ≠ 0)
    (hcont : B = Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) *
      (A * (Real.sinh (κ * a) : ℂ) + B * (Real.cosh (κ * a) : ℂ)))
    (hjump : (κ : ℂ) * A - Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) *
        ((κ : ℂ) * (A * (Real.cosh (κ * a) : ℂ) + B * (Real.sinh (κ * a) : ℂ)))
      = ((2 * m * α / ħ ^ 2 : ℝ) : ℂ) * B) :
    Real.cos (q * a) = Real.cosh (κ * a) + m * α / (ħ ^ 2 * κ) * Real.sinh (κ * a) := by
  have hEF : Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) *
      Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcsh : (Real.cosh (κ * a) : ℂ) ^ 2 - (Real.sinh (κ * a) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (κ * a)
  have hk' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hP : ((2 * m * α / ħ ^ 2 : ℝ) : ℂ) =
      2 * ((m * α / (ħ ^ 2 * κ) : ℝ) : ℂ) * (κ : ℂ) := by
    have h1 : ħ ^ 2 ≠ 0 := pow_ne_zero 2 hħ
    push_cast
    field_simp
  have key : (Real.cos (q * a) : ℂ) = (Real.cosh (κ * a) : ℂ) +
      ((m * α / (ħ ^ 2 * κ) : ℝ) : ℂ) * (Real.sinh (κ * a) : ℂ) := by
    rw [hP] at hjump
    rw [ofReal_cos_mul_eq_exp]
    generalize Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) = E at hEF ⊢
    generalize Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) = F at hEF hcont hjump ⊢
    generalize (Real.cosh (κ * a) : ℂ) = C at hcsh hcont hjump ⊢
    generalize (Real.sinh (κ * a) : ℂ) = S at hcsh hcont hjump ⊢
    have H1 : A * S = (E - C) * B := by
      linear_combination (-E) * hcont + (-(A * S + B * C)) * hEF
    have T : (κ : ℂ) * B * (E + F - 2 * C)
        - 2 * ((m * α / (ħ ^ 2 * κ) : ℝ) : ℂ) * (κ : ℂ) * S * B = 0 := by
      linear_combination S * hjump + (-(κ : ℂ) + F * κ * C) * H1
        + (κ : ℂ) * B * C * hEF - (κ : ℂ) * B * F * hcsh
    have h2 : (κ : ℂ) * B * (E + F - 2 * C - 2 * ((m * α / (ħ ^ 2 * κ) : ℝ) : ℂ) * S) = 0 := by
      linear_combination T
    have h3 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hk' hB)
    linear_combination h3 / 2
  exact_mod_cast key

/-- Griffiths Problem 5.26 (the `z`-form, `z ≡ −κa < 0`, `β ≡ mαa/ħ²`): the negative-energy
relation reads `cos(qa) = cosh z + β sinh(z)/z`. -/
theorem negEnergy_z_form {ħ m α a κ z : ℝ} (ha : a ≠ 0) (hħ : ħ ≠ 0) (hκ : κ ≠ 0)
    (hz : z = -(κ * a)) :
    Real.cosh (κ * a) + m * α / (ħ ^ 2 * κ) * Real.sinh (κ * a) =
      Real.cosh z + (m * α * a / ħ ^ 2) * (Real.sinh z / z) := by
  subst hz
  have hz0 : -(κ * a) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hκ ha)
  rw [Real.cosh_neg, Real.sinh_neg]
  field_simp

/-- Griffiths Eqs. (5.72)–(5.73): `f(z) ≡ cos z + β sin(z)/z`. The removable singularity at
`z = 0` is filled by its limit, `f(0) = 1 + β` (the book's value; Lean's `x/0 = 0` would give
`f(0) = 1`, which is wrong). -/
def bandF (β z : ℝ) : ℝ := if z = 0 then 1 + β else Real.cos z + β * Real.sin z / z

/-- `f(z) = cos z + β sin(z)/z` away from `z = 0`. -/
theorem bandF_eq {β z : ℝ} (hz : z ≠ 0) :
    bandF β z = Real.cos z + β * Real.sin z / z := if_neg hz

/-- The filled-in value at the removable singularity: `f(0) = 1 + β` (limit of Eq. 5.73). -/
theorem bandF_zero (β : ℝ) : bandF β 0 = 1 + β := if_pos rfl

/-- Griffiths Eq. (5.71) in the form `cos(qa) = f(z)` with `z = ka`, `β = mαa/ħ²` (Eqs. 5.72–5.73). -/
theorem eq_5_71_as_bandF {ħ m α a k : ℝ} (ha : a ≠ 0) (hħ : ħ ≠ 0) (hk : k ≠ 0) :
    Real.cos (k * a) + m * α / (ħ ^ 2 * k) * Real.sin (k * a) =
      bandF (m * α * a / ħ ^ 2) (k * a) := by
  have hka : k * a ≠ 0 := mul_ne_zero hk ha
  rw [bandF_eq hka]
  field_simp

/-- Griffiths text after Eq. (5.73) (forbidden energies): if `|f(z)| > 1` no real Bloch phase
exists, since `|cos(qa)| ≤ 1` by Eq. (5.71). -/
theorem forbidden_gap {β z : ℝ} (h : 1 < |bandF β z|) (a q : ℝ) :
    Real.cos (q * a) ≠ bandF β z := by
  intro hc
  have h1 := Real.abs_cos_le_one (q * a)
  rw [hc] at h1
  linarith

/-- Griffiths Fig. 5.5 (text): for `β = 10` the function `f` leaves `(−1, +1)`; in particular
`f(1) > 1`, so `z = 1` lies in a forbidden gap. -/
theorem bandF_one_gt : 1 < bandF 10 1 := by
  rw [bandF_eq one_ne_zero]
  have hc : 0 < Real.cos 1 := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_gt_three]
  have hs : (1:ℝ) - 1 ^ 3 / 6 < Real.sin 1 := Real.sin_gt_sub_cube (by norm_num)
  norm_num at hs ⊢
  linarith

/-- Griffiths Eqs. (5.65) and (5.72) (energy form): `E = ħ²k²/(2m)` written with `β = mαa/ħ²` and `α/a`:
`E = (α/a) (ka)² / (2β)`. -/
theorem energy_from_beta {ħ m α a k : ℝ} (ha : a ≠ 0) (hħ : ħ ≠ 0) (hm : m ≠ 0) (hα : α ≠ 0) :
    ħ ^ 2 * k ^ 2 / (2 * m) = (α / a) * (k * a) ^ 2 / (2 * (m * α * a / ħ ^ 2)) := by
  field_simp

/-! ## Problem 5.24 -/

/-- Griffiths Problem 5.24(a): using Eqs. 5.66 and 5.70, for `sin(ka) ≠ 0` the wave function on
`0 ≤ x ≤ a` is `C [sin kx + e^{−iqa} sin k(a − x)]` with `C = e^{iqa} B / sin(ka)`
(normalisation left free, as in the book). -/
theorem problem_5_24a {a q k : ℝ} {A B : ℂ} (hs : Real.sin (k * a) ≠ 0)
    (h70 : A * (Real.sin (k * a) : ℂ) =
      (Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) - (Real.cos (k * a) : ℂ)) * B) (x : ℝ) :
    cellSol A B k x =
      (Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) * B / (Real.sin (k * a) : ℂ)) *
        ((Real.sin (k * x) : ℂ) +
          Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) * (Real.sin (k * (a - x)) : ℂ)) := by
  have hsC : (Real.sin (k * a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hEF : Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) *
      Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsub : (Real.sin (k * (a - x)) : ℂ) =
      (Real.sin (k * a) : ℂ) * (Real.cos (k * x) : ℂ) - (Real.cos (k * a) : ℂ) * (Real.sin (k * x) : ℂ) := by
    rw [show k * (a - x) = k * a - k * x by ring, Real.sin_sub]
    push_cast
    ring
  unfold cellSol
  rw [hsub, div_mul_eq_mul_div, eq_div_iff hsC]
  linear_combination (Real.sin (k * x) : ℂ) * h70
    + ((Real.cos (k * a) : ℂ) * B * (Real.sin (k * x) : ℂ)
        - B * (Real.cos (k * x) : ℂ) * (Real.sin (k * a) : ℂ)) * hEF

/-- Griffiths Problem 5.24(b), first step: at the top of a band (`ka = jπ`, so `sin(ka) = 0`) the
matching conditions force `B = 0` when `α ≠ 0`; the 0/0 of part (a) is resolved by `B = 0`. -/
theorem problem_5_24b_B_zero {ħ m α a q k : ℝ} {A B : ℂ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (hα : α ≠ 0) (hs : Real.sin (k * a) = 0)
    (hcont : B = Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) *
      (A * (Real.sin (k * a) : ℂ) + B * (Real.cos (k * a) : ℂ)))
    (hjump : (k : ℂ) * A - Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) *
        ((k : ℂ) * (A * (Real.cos (k * a) : ℂ) - B * (Real.sin (k * a) : ℂ)))
      = ((2 * m * α / ħ ^ 2 : ℝ) : ℂ) * B) :
    B = 0 := by
  have hEF : Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) *
      Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hs' : (Real.sin (k * a) : ℂ) = 0 := by rw [hs]; simp
  rw [hs'] at hcont hjump
  have hP : ((2 * m * α / ħ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hm) hα)
      (pow_ne_zero 2 hħ))
  by_contra hB
  generalize Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) = E at hEF hcont
  generalize Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) = F at hEF hcont hjump
  generalize (Real.cos (k * a) : ℂ) = c at hcont hjump
  have H1 : (E - c) * B = 0 := by
    linear_combination E * hcont + B * c * hEF
  have hEc : E = c := by
    have := (mul_eq_zero.mp H1).resolve_right hB
    linear_combination this
  have hFc : F * c = 1 := by
    rw [← hEc]; linear_combination hEF
  have hPB : ((2 * m * α / ħ ^ 2 : ℝ) : ℂ) * B = 0 := by
    linear_combination (-1 : ℂ) * hjump + (-(k : ℂ) * A) * hFc
  exact hB ((mul_eq_zero.mp hPB).resolve_left hP)

/-- Griffiths Problem 5.24(b), second step: with `sin(ka) = 0` the wave function `A sin(kx)`
vanishes at both spikes `x = 0` and `x = a`. -/
theorem problem_5_24b_spike_values (k a : ℝ) (A : ℂ) (hs : Real.sin (k * a) = 0) :
    cellSol A 0 k 0 = 0 ∧ cellSol A 0 k a = 0 := by
  unfold cellSol
  simp [hs]

/-- Griffiths Problem 5.24(b) (top of the band, `ka = jπ`, `e^{iqa} = cos(ka) = ±1`): the wave
function `ψ = A sin kx` (the `B = 0` solution, the correct replacement of the indeterminate
`0/0` of part (a)) satisfies both matching conditions of Eqs. (5.68)–(5.69) at the spike for
every `α`: continuity `ψ(0) = e^{−iqa} ψ(a)` (both sides vanish) and the jump
`ψ'(0⁺) − e^{−iqa} ψ'(a⁻) = (2mα/ħ²) ψ(0) = 0`. -/
theorem problem_5_24b_matching {ħ m α a q k : ℝ} (A : ℂ) (hs : Real.sin (k * a) = 0)
    (hph : Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) = (Real.cos (k * a) : ℂ)) :
    cellSol A 0 k 0 = Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) * cellSol A 0 k a ∧
      cellSolD A 0 k 0 - Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) * cellSolD A 0 k a
        = ((2 * m * α / ħ ^ 2 : ℝ) : ℂ) * cellSol A 0 k 0 := by
  have hc2 : Real.cos (k * a) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (k * a)
    rw [hs] at this
    nlinarith
  have hc2C : (Real.cos (k * a) : ℂ) ^ 2 = 1 := by exact_mod_cast hc2
  have hEF : Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) *
      Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [hph] at hEF
  have hinv : Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ))) = (Real.cos (k * a) : ℂ) := by
    linear_combination (-Complex.exp (-(Complex.I * (q : ℂ) * (a : ℂ)))) * hc2C + (Real.cos (k * a) : ℂ) * hEF
  have hs' : (Real.sin (k * a) : ℂ) = 0 := by rw [hs]; simp
  constructor
  · simp [cellSol, hs']
  · rw [hinv]
    simp only [cellSolD, cellSol, hs', mul_zero, zero_mul, add_zero, zero_add]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, sub_zero]
    linear_combination (-(A * (k : ℂ))) * hc2C

/-! ## Problem 5.25 -/

/-- Numerical bracket for `π`, used for the band-bottom estimates. -/
theorem pi_bracket : (3.1415 : ℝ) < Real.pi ∧ Real.pi < 3.1416 :=
  ⟨Real.pi_gt_d4, Real.pi_lt_d4⟩

/-- Griffiths Problem 5.25 (tight bracket, `β = 10`): `f(2.62679) > 1`, with `t = π − 2.62679`
in `(0.514802, 0.514803)` from the six-digit bounds on `π`. -/
theorem bandF_262679_gt_one : 1 < bandF 10 2.62679 := by
  obtain ⟨hπ1, hπ2⟩ : (3.141592 : ℝ) < Real.pi ∧ Real.pi < 3.141593 :=
    ⟨Real.pi_gt_d6, Real.pi_lt_d6⟩
  have hcos := Real.cos_pi_sub (2.62679 : ℝ)
  have hsin := Real.sin_pi_sub (2.62679 : ℝ)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.pi - 2.62679 := ⟨_, rfl⟩
  rw [← ht] at hcos hsin
  have ht1 : (0.514802 : ℝ) < t := by linarith
  have ht2 : t < 0.514803 := by linarith
  have hsb := Real.sin_bound (x := t) (by rw [abs_le]; constructor <;> linarith)
  have hcb := Real.cos_bound (x := t) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_of_pos (by linarith : (0:ℝ) < t)] at hsb hcb
  have hsbd := abs_le.mp hsb
  have hcbd := abs_le.mp hcb
  have h2 : (0.514802 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht1.le 2
  have h3 : t ^ 3 ≤ (0.514803 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) ht2.le 3
  have h4 : t ^ 4 ≤ (0.514803 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) ht2.le 4
  have h5 : t ^ 5 ≤ (0.514803 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) ht2.le 5
  rw [bandF_eq (by norm_num)]
  rw [← hsin]
  norm_num at h2 h3 h4 h5 hsbd hcbd hcos ⊢
  linarith [hsbd.1, hsbd.2, hcbd.1, hcbd.2]

/-- Griffiths Problem 5.25 (tight bracket, `β = 10`): `f(2.6285) < 1`, with `t = π − 2.6285`
in `(0.513092, 0.513093)`. The cosine lower bound is obtained from the half angle
`u = t/2` via `cos t = 2 cos²u − 1` (Taylor error of `cos u` only), which is sharp enough. -/
theorem bandF_26285_lt_one : bandF 10 2.6285 < 1 := by
  obtain ⟨hπ1, hπ2⟩ : (3.141592 : ℝ) < Real.pi ∧ Real.pi < 3.141593 :=
    ⟨Real.pi_gt_d6, Real.pi_lt_d6⟩
  have hcos := Real.cos_pi_sub (2.6285 : ℝ)
  have hsin := Real.sin_pi_sub (2.6285 : ℝ)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.pi - 2.6285 := ⟨_, rfl⟩
  rw [← ht] at hcos hsin
  have ht1 : (0.513092 : ℝ) < t := by linarith
  have ht2 : t < 0.513093 := by linarith
  have hsb := Real.sin_bound (x := t) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_of_pos (by linarith : (0:ℝ) < t)] at hsb
  have hsbd := abs_le.mp hsb
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = t / 2 := ⟨_, rfl⟩
  have hu1 : (0.256546 : ℝ) < u := by linarith
  have hu2 : u < 0.2565465 := by linarith
  have hct : Real.cos t = 2 * Real.cos u ^ 2 - 1 := by
    rw [show t = 2 * u by rw [hu]; ring, Real.cos_two_mul]
  have hcb := Real.cos_bound (x := u) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_of_pos (by linarith : (0:ℝ) < u)] at hcb
  have hcbd := abs_le.mp hcb
  have hu2sq : u ^ 2 ≤ (0.2565465 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hu2.le 2
  have hu4 : u ^ 4 ≤ (0.2565465 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hu2.le 4
  norm_num at hu2sq hu4
  have hcu : (0.96686 : ℝ) ≤ Real.cos u := by linarith [hcbd.1]
  have hcu2 : (0.96686 : ℝ) ^ 2 ≤ Real.cos u ^ 2 := pow_le_pow_left₀ (by norm_num) hcu 2
  have hcost : (0.8696 : ℝ) < Real.cos t := by
    rw [hct]
    norm_num at hcu2
    linarith
  rw [bandF_eq (by norm_num)]
  rw [← hsin]
  have h2 : t ^ 2 ≤ (0.513093 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) ht2.le 2
  have h3 : (0.513092 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht1.le 3
  have h5 : t ^ 5 ≤ (0.513093 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) ht2.le 5
  norm_num at h2 h3 h5 hsbd hcos ⊢
  linarith [hsbd.1, hsbd.2]

/-- Griffiths Problem 5.25 (band bottom, `β = 10`): the first allowed band begins at `ka = z₀`
where `f(z₀) = 1` (`q = 0` in Eq. 5.71); the root lies in `(2.62679, 2.6285)`, proved by the
intermediate value theorem from `f(2.62679) > 1 > f(2.6285)`. -/
theorem problem_5_25_root : ∃ z₀ : ℝ, 2.62679 < z₀ ∧ z₀ < 2.6285 ∧ bandF 10 z₀ = 1 := by
  have hc : ContinuousOn (fun z : ℝ => bandF 10 z - 1) (Set.Icc 2.62679 2.6285) := by
    refine ContinuousOn.congr (f := fun z : ℝ => Real.cos z + 10 * Real.sin z / z - 1) ?_ ?_
    · refine ContinuousOn.sub ?_ continuousOn_const
      refine ContinuousOn.add (Real.continuous_cos.continuousOn) ?_
      refine ContinuousOn.div ?_ continuousOn_id ?_
      · exact (continuousOn_const.mul Real.continuous_sin.continuousOn)
      · intro z hz
        have hz0 : (0 : ℝ) < z := by linarith [hz.1]
        exact hz0.ne'
    · intro z hz
      have hz0 : (0 : ℝ) < z := by linarith [hz.1]
      simp only [bandF_eq hz0.ne']
  have h1 := bandF_262679_gt_one
  have h2 := bandF_26285_lt_one
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo' (by norm_num : (2.62679 : ℝ) ≤ 2.6285) hc
    (show (0 : ℝ) ∈ Set.Ioo ((fun z : ℝ => bandF 10 z - 1) 2.6285)
      ((fun z : ℝ => bandF 10 z - 1) 2.62679) from ⟨by simp only; linarith, by simp only; linarith⟩)
  refine ⟨z, hz.1, hz.2, ?_⟩
  simp only at hfz
  linarith

/-! ## The general solution between the spikes (Eq. 5.66) -/

/-- A function on `(0, a)` with zero derivative everywhere there is constant on `(0, a)`. -/
theorem const_on_Ioo_of_hasDeriv_zero {f : ℝ → ℂ} {a : ℝ}
    (hd : ∀ x ∈ Set.Ioo 0 a, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ Set.Ioo 0 a)
    (hy : y ∈ Set.Ioo 0 a) : f x = f y :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) hx hy

/-- Griffiths Eq. (5.66) ("the general solution is `A sin(kx) + B cos(kx)`"): every solution of
`ψ'' = −k² ψ` on the interval `0 < x < a` (with `k ≠ 0`, `ψ` twice differentiable there) has the
form `A sin kx + B cos kx` on that interval, for some constants `A`, `B`. -/
theorem general_solution_Ioo {k a : ℝ} (hk : k ≠ 0) {ψ : ℝ → ℂ}
    (hd1 : DifferentiableOn ℝ ψ (Set.Ioo 0 a))
    (hd2 : DifferentiableOn ℝ (deriv ψ) (Set.Ioo 0 a))
    (hode : ∀ x ∈ Set.Ioo 0 a, deriv (deriv ψ) x = -((k : ℂ) ^ 2) * ψ x)
    (x₀ : ℝ) (hx₀ : x₀ ∈ Set.Ioo 0 a) :
    ∃ A B : ℂ, ∀ x ∈ Set.Ioo 0 a, ψ x = cellSol A B k x := by
  have hψd : ∀ x ∈ Set.Ioo 0 a, HasDerivAt ψ (deriv ψ x) x := fun x hx =>
    (hd1.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hψ'd : ∀ x ∈ Set.Ioo 0 a, HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x := fun x hx =>
    (hd2.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  -- the two constants of motion: `u = ψ cos kx − (ψ'/k) sin kx`, `v = ψ sin kx + (ψ'/k) cos kx`
  set u : ℝ → ℂ := fun y => ψ y * (Real.cos (k * y) : ℂ) - (deriv ψ y / (k : ℂ)) *
    (Real.sin (k * y) : ℂ) with hu_def
  set v : ℝ → ℂ := fun y => ψ y * (Real.sin (k * y) : ℂ) + (deriv ψ y / (k : ℂ)) *
    (Real.cos (k * y) : ℂ) with hv_def
  have hu : ∀ x ∈ Set.Ioo 0 a, HasDerivAt u 0 x := by
    intro x hx
    have h1 := ((hψd x hx).mul (hasDerivAt_cosC k x)).sub
      (((hψ'd x hx).div_const (k : ℂ)).mul (hasDerivAt_sinC k x))
    refine h1.congr_deriv ?_
    rw [hode x hx]
    field_simp
    ring
  have hv : ∀ x ∈ Set.Ioo 0 a, HasDerivAt v 0 x := by
    intro x hx
    have h1 := ((hψd x hx).mul (hasDerivAt_sinC k x)).add
      (((hψ'd x hx).div_const (k : ℂ)).mul (hasDerivAt_cosC k x))
    refine h1.congr_deriv ?_
    rw [hode x hx]
    field_simp
    ring
  refine ⟨v x₀, u x₀, fun x hx => ?_⟩
  have hcs : (Real.cos (k * x) : ℂ) ^ 2 + (Real.sin (k * x) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (k * x)
  have hid : ψ x = u x * (Real.cos (k * x) : ℂ) + v x * (Real.sin (k * x) : ℂ) := by
    simp only [hu_def, hv_def]
    linear_combination (-(ψ x)) * hcs
  have hux : u x = u x₀ := const_on_Ioo_of_hasDeriv_zero hu hx hx₀
  have hvx : v x = v x₀ := const_on_Ioo_of_hasDeriv_zero hv hx hx₀
  rw [hid, hux, hvx]
  unfold cellSol
  ring

/-! ## Problem 5.28 -/

/-- Griffiths Problem 5.28 (defining relation for the `E(q)` plot, with `α = 1`, `m = ħ = a = 1`):
the energy `E` at Bloch phase `q` satisfies `cos q = f(√(2E))` (Eq. 5.71 with `k = √(2E)`,
`β = α = 1` in these units, so `mαa/ħ² = 1`). The plot itself is numerical and is not
formalised. -/
def bandRelation28 (q E : ℝ) : Prop := Real.cos q = bandF 1 (Real.sqrt (2 * E))

/-- Griffiths Problem 5.28: `E ↦ cos q = f(√(2E))` is the defining relation of the band plot
(with `m = ħ = a = α = 1`, `β = 1`). It is symmetric under `q ↦ −q`. -/
theorem bandRelation28_neg (q E : ℝ) : bandRelation28 (-q) E ↔ bandRelation28 q E := by
  unfold bandRelation28
  rw [Real.cos_neg]

/-- At `E = 0` the relation of Problem 5.28 does not hold: `f(0) = 1 + β = 2` (the filled-in value,
not Lean's junk value `1`), while `cos 0 = 1`. -/
theorem bandRelation28_zero_false : ¬ bandRelation28 0 0 := by
  intro h
  unfold bandRelation28 at h
  rw [show (2 : ℝ) * 0 = 0 by ring, Real.sqrt_zero, bandF_zero] at h
  norm_num at h

/-- Problem 5.28 (plot algorithm, step "if the right side is between −1 and 1"): some Bloch phase
`q` satisfies the relation at energy `E` iff `|f(√(2E))| ≤ 1`. -/
theorem bandRelation28_solvable_iff (E : ℝ) :
    (∃ q : ℝ, bandRelation28 q E) ↔ |bandF 1 (Real.sqrt (2 * E))| ≤ 1 := by
  constructor
  · rintro ⟨q, hq⟩
    unfold bandRelation28 at hq
    rw [← hq]
    exact Real.abs_cos_le_one q
  · intro h
    have h' := abs_le.mp h
    exact ⟨Real.arccos (bandF 1 (Real.sqrt (2 * E))), Real.cos_arccos h'.1 h'.2⟩

/-- Problem 5.28 (the two solutions recorded by the plot algorithm): when `|f(√(2E))| ≤ 1`, the
Bloch phases at energy `E` are exactly `q = ±arccos f(√(2E)) + 2nπ`, `n ∈ ℤ`; the plot records
the pair `{q, E}` and `{−q, E}`. -/
theorem bandRelation28_solutions (E q : ℝ) (h : |bandF 1 (Real.sqrt (2 * E))| ≤ 1) :
    bandRelation28 q E ↔
      ∃ n : ℤ, q = 2 * n * Real.pi + Real.arccos (bandF 1 (Real.sqrt (2 * E))) ∨
        q = 2 * n * Real.pi - Real.arccos (bandF 1 (Real.sqrt (2 * E))) := by
  have h' := abs_le.mp h
  have hcos : Real.cos (Real.arccos (bandF 1 (Real.sqrt (2 * E)))) =
      bandF 1 (Real.sqrt (2 * E)) := Real.cos_arccos h'.1 h'.2
  have key := Real.cos_eq_cos_iff (x := q) (y := Real.arccos (bandF 1 (Real.sqrt (2 * E))))
  rw [hcos] at key
  unfold bandRelation28
  rw [key]
  constructor
  · rintro ⟨k, hk | hk⟩
    · exact ⟨-k, Or.inl (by push_cast; linarith)⟩
    · exact ⟨k, Or.inr (by linarith)⟩
  · rintro ⟨n, hn | hn⟩
    · exact ⟨-n, Or.inl (by push_cast; linarith)⟩
    · exact ⟨n, Or.inr (by linarith)⟩


end Griffiths.Ch5
