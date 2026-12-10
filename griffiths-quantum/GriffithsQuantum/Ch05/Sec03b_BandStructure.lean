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

/-- Griffiths Eq. (5.71) (derived from the matching conditions Eqs. 5.68–5.69 with `B ≠ 0`):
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

/-- Griffiths Eqs. (5.72)–(5.73): `f(z) ≡ cos z + β sin(z)/z`. -/
def bandF (β z : ℝ) : ℝ := Real.cos z + β * Real.sin z / z

/-- Griffiths Eq. (5.71) in the form `cos(qa) = f(z)` with `z = ka`, `β = mαa/ħ²` (Eqs. 5.72–5.73). -/
theorem eq_5_71_as_bandF {ħ m α a k : ℝ} (ha : a ≠ 0) (hħ : ħ ≠ 0) (hk : k ≠ 0) :
    Real.cos (k * a) + m * α / (ħ ^ 2 * k) * Real.sin (k * a) =
      bandF (m * α * a / ħ ^ 2) (k * a) := by
  have hka : k * a ≠ 0 := mul_ne_zero hk ha
  unfold bandF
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
  unfold bandF
  have hc : 0 < Real.cos 1 := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_gt_three]
  have hs : (1:ℝ) - 1 ^ 3 / 6 < Real.sin 1 := Real.sin_gt_sub_cube (by norm_num)
  norm_num at hs ⊢
  linarith

/-- Griffiths Eq. (5.69) energy form: `E = ħ²k²/(2m)` written with `β = mαa/ħ²` and `α/a`:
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

/-! ## Problem 5.25 -/

/-- Numerical bracket for `π`, used for the band-bottom estimates. -/
theorem pi_bracket : (3.1415 : ℝ) < Real.pi ∧ Real.pi < 3.1416 :=
  ⟨Real.pi_gt_d4, Real.pi_lt_d4⟩

/-- Griffiths Problem 5.25 (numerical part, `β = 10`): `f(2.62) > 1`. Proved from Taylor bounds
for `sin`, `cos` at `t = π − 2.62`. -/
theorem bandF_2_62_gt_one : 1 < bandF 10 2.62 := by
  obtain ⟨hπ1, hπ2⟩ := pi_bracket
  have hcos := Real.cos_pi_sub (2.62 : ℝ)
  have hsin := Real.sin_pi_sub (2.62 : ℝ)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.pi - 2.62 := ⟨_, rfl⟩
  rw [← ht] at hcos hsin
  have ht1 : (0.5215 : ℝ) < t := by linarith
  have ht2 : t < 0.5216 := by linarith
  have hsb := Real.sin_bound (x := t) (by rw [abs_le]; constructor <;> linarith)
  have hcb := Real.cos_bound (x := t) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_of_pos (by linarith : (0:ℝ) < t)] at hsb hcb
  have hsbd := abs_le.mp hsb
  have hcbd := abs_le.mp hcb
  have h2 : (0.5215 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht1.le 2
  have h3 : t ^ 3 ≤ (0.5216 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) ht2.le 3
  have h3' : (0.5215 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht1.le 3
  have h4 : t ^ 4 ≤ (0.5216 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) ht2.le 4
  have h5 : t ^ 5 ≤ (0.5216 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) ht2.le 5
  unfold bandF
  rw [← hsin]
  norm_num at h2 h3 h3' h4 h5 hsbd hcbd ⊢
  linarith [hsbd.1, hsbd.2, hcbd.1, hcbd.2]

/-- Griffiths Problem 5.25 (numerical part, `β = 10`): `f(2.635) < 1`. -/
theorem bandF_2_635_lt_one : bandF 10 2.635 < 1 := by
  obtain ⟨hπ1, hπ2⟩ := pi_bracket
  have hcos := Real.cos_pi_sub (2.635 : ℝ)
  have hsin := Real.sin_pi_sub (2.635 : ℝ)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.pi - 2.635 := ⟨_, rfl⟩
  rw [← ht] at hcos hsin
  have ht1 : (0.5065 : ℝ) < t := by linarith
  have ht2 : t < 0.5066 := by linarith
  have hsb := Real.sin_bound (x := t) (by rw [abs_le]; constructor <;> linarith)
  have hcb := Real.cos_bound (x := t) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_of_pos (by linarith : (0:ℝ) < t)] at hsb hcb
  have hsbd := abs_le.mp hsb
  have hcbd := abs_le.mp hcb
  have h2 : t ^ 2 ≤ (0.5066 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) ht2.le 2
  have h3 : (0.5065 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht1.le 3
  have h4 : t ^ 4 ≤ (0.5066 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) ht2.le 4
  have h5 : t ^ 5 ≤ (0.5066 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) ht2.le 5
  unfold bandF
  rw [← hsin]
  norm_num at h2 h3 h4 h5 hsbd hcbd ⊢
  linarith [hsbd.1, hsbd.2, hcbd.1, hcbd.2]

/-- Griffiths Problem 5.25 (band bottom, `β = 10`): the first allowed band begins at `ka = z₀`
where `f(z₀) = 1` (`q = 0` in Eq. 5.71); `z₀ ∈ (2.62, 2.635)`. The band-bottom energy is then
`E = (α/a) z₀² / (2β)` (see `energy_from_beta`), i.e. `0.343 < E/(1 eV) < 0.348` for
`α/a = 1 eV`. Only the bracket is proved; the three-significant-figure value 0.345 eV needs
tighter numerics. -/
theorem problem_5_25_root : ∃ z₀ : ℝ, 2.62 < z₀ ∧ z₀ < 2.635 ∧ bandF 10 z₀ = 1 := by
  have hc : ContinuousOn (fun z : ℝ => bandF 10 z - 1) (Set.Icc 2.62 2.635) := by
    unfold bandF
    refine ContinuousOn.sub ?_ continuousOn_const
    refine ContinuousOn.add (Real.continuous_cos.continuousOn) ?_
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · exact (continuousOn_const.mul Real.continuous_sin.continuousOn)
    · intro z hz
      have hz0 : (0 : ℝ) < z := by linarith [hz.1]
      exact hz0.ne'
  have h1 := bandF_2_62_gt_one
  have h2 := bandF_2_635_lt_one
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo' (by norm_num : (2.62 : ℝ) ≤ 2.635) hc
    (show (0 : ℝ) ∈ Set.Ioo ((fun z : ℝ => bandF 10 z - 1) 2.635)
      ((fun z : ℝ => bandF 10 z - 1) 2.62) from ⟨by simp only; linarith, by simp only; linarith⟩)
  refine ⟨z, hz.1, hz.2, ?_⟩
  simp only at hfz
  linarith

/-! ## Problem 5.22 and Problem 5.23 -/

/-- Griffiths Eq. (5.57) (free electron gas degeneracy pressure, `N` electrons in volume `V`):
`P = (ħ²/5m)(3π²)^{2/3} (N/V)^{5/3}`. -/
def degeneracyPressure (ħ m N V : ℝ) : ℝ :=
  ħ ^ 2 / (5 * m) * (3 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * (N / V) ^ ((5 : ℝ) / 3)

/-- Griffiths Problem 5.23: the bulk modulus `B = −V dP/dV` of the free electron gas equals
`(5/3) P`. -/
theorem problem_5_23_bulk_modulus {ħ m N V : ℝ} (hm : m ≠ 0) (hN : 0 < N) (hV : 0 < V) :
    -V * deriv (fun v => degeneracyPressure ħ m N v) V =
      (5 / 3) * degeneracyPressure ħ m N V := by
  have hx0 : N / V ≠ 0 := (div_pos hN hV).ne'
  have hfd : HasDerivAt (fun v : ℝ => N / v) (-N / V ^ 2) V := by
    have := (hasDerivAt_const V N).div (hasDerivAt_id' V) hV.ne'
    convert this using 1
    field_simp
    ring
  have hpd := hfd.rpow_const (p := (5 : ℝ) / 3) (Or.inl hx0)
  have hK : HasDerivAt (fun v : ℝ => degeneracyPressure ħ m N v)
      (ħ ^ 2 / (5 * m) * (3 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) *
        ((-N / V ^ 2) * ((5 : ℝ) / 3) * (N / V) ^ ((5 : ℝ) / 3 - 1))) V :=
    hpd.const_mul _
  rw [hK.deriv]
  have hsplit : (N / V) ^ ((5 : ℝ) / 3) = (N / V) ^ ((5 : ℝ) / 3 - 1) * (N / V) := by
    rw [← Real.rpow_add_one hx0]
    ring_nf
  unfold degeneracyPressure
  rw [hsplit]
  field_simp

/-! ## Counting the Bloch states in one band (text after Eq. 5.63; Problem 5.26) -/

/-- The zone condition `−π/a < qₙ ≤ π/a` for `qₙ = 2πn/(Na)` is equivalent to the integer
condition `−N < 2n ≤ N`. -/
theorem zone_iff {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) (n : ℤ) :
    (-(Real.pi / a) < 2 * Real.pi * n / (N * a) ∧ 2 * Real.pi * n / (N * a) ≤ Real.pi / a) ↔
      (-(N : ℤ) < 2 * n ∧ 2 * n ≤ (N : ℤ)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < Real.pi / a := div_pos Real.pi_pos ha
  have e : 2 * Real.pi * n / (N * a) = (Real.pi / a) * (2 * n) / N := by
    field_simp
  rw [e]
  have hlo : -(Real.pi / a) < (Real.pi / a) * (2 * n) / N ↔ (-(N : ℝ) < 2 * n) := by
    rw [lt_div_iff₀ hNR]
    constructor
    · intro h
      by_contra hx
      push_neg at hx
      nlinarith
    · intro h
      nlinarith
  have hhi : (Real.pi / a) * (2 * n) / N ≤ Real.pi / a ↔ (2 * (n : ℝ) ≤ N) := by
    rw [div_le_iff₀ hNR]
    constructor
    · intro h
      by_contra hx
      push_neg at hx
      nlinarith
    · intro h
      nlinarith
  rw [hlo, hhi]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- There are exactly `N` integers `n` with `−N < 2n ≤ N`: the `N` Bloch states of one band
(text after Eq. 5.63: "there are N states in each band"). -/
theorem card_zone_states (N : ℕ) :
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun n : ℤ => -(N : ℤ) < 2 * n ∧ 2 * n ≤ (N : ℤ))).card = N := by
  have hfilt : (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun n : ℤ => -(N : ℤ) < 2 * n ∧ 2 * n ≤ (N : ℤ)) =
      Finset.Ioc ((-(N : ℤ)) / 2) ((N : ℤ) / 2) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hfilt, Int.card_Ioc]
  omega

/-- The `N` Bloch wave numbers `qₙ = 2πn/(Na)` lying in the first zone `(−π/a, π/a]` (Eq. 5.63
and the text following it): exactly `N` of them, i.e. `N` states per band. -/
theorem card_bloch_zone_states {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) :
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ =>
      -(Real.pi / a) < 2 * Real.pi * n / (N * a) ∧ 2 * Real.pi * n / (N * a) ≤ Real.pi / a)).card
      = N := by
  rw [Finset.filter_congr (fun n _ => zone_iff hN ha n)]
  exact card_zone_states N

/-- Griffiths text: with `Nd` electrons (spin ½, two per spatial state) and `N` states per band,
`d = 1` half-fills the first band, `d = 2` fills it, and `d = 3` half-fills the second band. -/
theorem band_filling (N : ℕ) :
    N * 1 = (2 * N) / 2 ∧ N * 2 = 2 * N ∧ N * 3 = 2 * N + N := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## Problem 5.27: degeneracy of the band energies -/

/-- For real `θ`: the Bloch phases `e^{iθ}` and `e^{−iθ}` coincide iff `sin θ = 0`. So the
states `±q` are distinct (degenerate partners) unless `sin(qa) = 0`. -/
theorem bloch_phase_eq_neg_iff (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (-(Complex.I * (θ : ℂ))) ↔
      Real.sin θ = 0 := by
  rw [Complex.exp_eq_exp_iff_exists_int, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h3 : (((n : ℝ) * Real.pi - θ : ℝ) : ℂ) * (2 * Complex.I) = 0 := by
      push_cast
      linear_combination -hn
    have h4 := (mul_eq_zero.mp h3).resolve_right (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have h5 : ((n : ℝ) * Real.pi - θ : ℝ) = 0 := by exact_mod_cast h4
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : (θ : ℂ) = (n : ℂ) * (Real.pi : ℂ) := by exact_mod_cast hn.symm
    rw [this]
    push_cast
    ring

/-- Griffiths Problem 5.27: `sin θ = 0` iff `cos² θ = 1`, i.e. iff `cos(qa) = ±1` (a band edge
of `f`, where `f(z) = ±1`). These are the exceptional, non-degenerate energies. -/
theorem sin_eq_zero_iff_cos_sq (θ : ℝ) : Real.sin θ = 0 ↔ Real.cos θ ^ 2 = 1 := by
  constructor
  · intro h
    have := Real.sin_sq_add_cos_sq θ
    rw [h] at this
    linarith
  · intro h
    have h2 : Real.sin θ ^ 2 = 0 := by linarith [Real.sin_sq_add_cos_sq θ]
    simpa using h2

/-- Integer core of Problem 5.27: `m N = 2n` with `0 ≤ n < N` forces `n = 0` or `2n = N`. -/
theorem int_exceptional {N n m : ℤ} (hN : 0 < N) (hn0 : 0 ≤ n) (hn1 : n < N)
    (hm : m * N = 2 * n) : n = 0 ∨ 2 * n = N := by
  have hm0 : 0 ≤ m := by
    by_contra h
    push_neg at h
    nlinarith
  have hm2 : m < 2 := by
    by_contra h
    push_neg at h
    nlinarith
  interval_cases m <;> omega

/-- `sin(2πn/N) = 0` iff `N ∣ 2n` (written `∃ m, m N = 2n`). -/
theorem sin_bloch_zone_iff {N : ℕ} (hN : 0 < N) (n : ℤ) :
    Real.sin (2 * Real.pi * n / N) = 0 ↔ ∃ m : ℤ, m * N = 2 * n := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    rw [eq_div_iff hNR] at hm
    have h2 : ((m : ℝ) * N - 2 * n) * Real.pi = 0 := by linear_combination hm
    have h3 : (m : ℝ) * N - 2 * n = 0 := (mul_eq_zero.mp h2).resolve_right Real.pi_ne_zero
    exact ⟨m, by exact_mod_cast (by linarith : (m : ℝ) * N = 2 * n)⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [eq_div_iff hNR]
    have : (m : ℝ) * N = 2 * n := by exact_mod_cast hm
    linear_combination Real.pi * this

/-- Griffiths Problem 5.27: among the `N` states of a band (`0 ≤ n < N`) the only ones with
`sin(q_n a) = 0` (non-degenerate) are `n = 0` (`q = 0`) and, for even `N`, `n = N/2`
(`q = π/a`). All others pair with `N − n` (see `bloch_pair_cos`). -/
theorem exceptional_bloch_states {N : ℕ} (hN : 0 < N) (a : ℝ) (ha : a ≠ 0) (n : ℤ)
    (hn0 : 0 ≤ n) (hn1 : n < N) :
    Real.sin (2 * Real.pi * n / (N * a) * a) = 0 ↔ (n = 0 ∨ 2 * n = N) := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : 2 * Real.pi * n / (N * a) * a = 2 * Real.pi * n / N := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ ha]
  rw [e, sin_bloch_zone_iff hN n]
  constructor
  · rintro ⟨m, hm⟩
    exact int_exceptional (by exact_mod_cast hN) hn0 (by exact_mod_cast hn1) hm
  · rintro (h | h)
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by rw [h]; ring⟩

/-- Griffiths Problem 5.27: the states `n` and `N − n` have the same `cos(qa)` (hence the same
energy by Eq. 5.71), since `q_{N−n} = 2π/a − q_n`. -/
theorem bloch_pair_cos {N : ℝ} (hN : N ≠ 0) (n : ℝ) :
    Real.cos (2 * Real.pi * (N - n) / N) = Real.cos (2 * Real.pi * n / N) := by
  have e : 2 * Real.pi * (N - n) / N = 2 * Real.pi - 2 * Real.pi * n / N := by
    field_simp
  rw [e, Real.cos_two_pi_sub]

/-! ## Problem 5.22 (helium-3 Fermi temperature) -/

/-- Griffiths Problem 5.21(c): Fermi temperature `T_F = E_F/k_B`, with
`E_F = (ħ²/2m)(3π²n)^{2/3}` for number density `n` of particles of mass `m`. -/
def fermiTemp (ħ kB m n : ℝ) : ℝ := ħ ^ 2 / (2 * m) * (3 * Real.pi ^ 2 * n) ^ ((2 : ℝ) / 3) / kB

/-- Griffiths Problem 5.22: for helium-3 (`m ≈ 5.0 × 10⁻²⁷ kg`) at density `82 kg/m³`, the Fermi
temperature is `T_F ≈ 4.98 K`; proved here as `4.9 K < T_F < 5.1 K` (the numerical bracket
of the closed form). -/
theorem problem_5_22_fermi_temp_He3 :
    4.9 < fermiTemp 1.055e-34 1.381e-23 5.0e-27 (82 / 5.0e-27) ∧
      fermiTemp 1.055e-34 1.381e-23 5.0e-27 (82 / 5.0e-27) < 5.1 := by
  obtain ⟨hπ1, hπ2⟩ := pi_bracket
  have hpi2a : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi2b : Real.pi ^ 2 < (9.8697 : ℝ) := by nlinarith
  have hX0 : (0 : ℝ) < 3 * Real.pi ^ 2 * (82 / 5.0e-27) := by positivity
  have hY3 : ((3 * Real.pi ^ 2 * (82 / 5.0e-27)) ^ ((2 : ℝ) / 3)) ^ 3 =
      (3 * Real.pi ^ 2 * (82 / 5.0e-27)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    norm_num
  have hY0 : (0 : ℝ) ≤ (3 * Real.pi ^ 2 * (82 / 5.0e-27)) ^ ((2 : ℝ) / 3) :=
    Real.rpow_nonneg hX0.le _
  set Y := (3 * Real.pi ^ 2 * (82 / 5.0e-27)) ^ ((2 : ℝ) / 3) with hYdef
  have hX2lo : (2.35 : ℝ) * 10 ^ 59 < (3 * Real.pi ^ 2 * (82 / 5.0e-27)) ^ 2 := by
    nlinarith
  have hX2hi : (3 * Real.pi ^ 2 * (82 / 5.0e-27)) ^ 2 < (2.4 : ℝ) * 10 ^ 59 := by
    nlinarith
  have hYlo : (6.08e19 : ℝ) ≤ Y := by
    by_contra h
    push_neg at h
    have h3 : Y ^ 3 < (6.08e19 : ℝ) ^ 3 := pow_lt_pow_left₀ h hY0 (by norm_num)
    norm_num at h3
    linarith
  have hYhi : Y ≤ (6.25e19 : ℝ) := by
    by_contra h
    push_neg at h
    have h3 : (6.25e19 : ℝ) ^ 3 < Y ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    norm_num at h3
    linarith
  have hK : fermiTemp 1.055e-34 1.381e-23 5.0e-27 (82 / 5.0e-27) =
      (1.055e-34 : ℝ) ^ 2 / (2 * 5.0e-27) / 1.381e-23 * Y := by
    unfold fermiTemp
    ring
  rw [hK]
  constructor <;> nlinarith

/-- Griffiths Problem 5.25 (energy form): with `α/a = 1 eV` and `β = 10`, the band-bottom
energy `E = (α/a) z₀²/(2β) = z₀²/20` (eV) for the root `z₀` of `f(z₀) = 1`
satisfies `0.343 < E < 0.348` eV. -/
theorem problem_5_25_energy :
    ∃ z₀ : ℝ, 2.62 < z₀ ∧ z₀ < 2.635 ∧ bandF 10 z₀ = 1 ∧
      0.343 < z₀ ^ 2 / 20 ∧ z₀ ^ 2 / 20 < 0.348 := by
  obtain ⟨z₀, h1, h2, h3⟩ := problem_5_25_root
  exact ⟨z₀, h1, h2, h3, by nlinarith, by nlinarith⟩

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

end Griffiths.Ch5
