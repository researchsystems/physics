import Mathlib

/-!
# Griffiths & Schroeter §4.4.2 "Electron in a Magnetic Field" (book pp. 172–176)

Formalises the mathematical content of §4.4.2:

* the magnetic dipole relations `μ = γ S` (Eq. (4.156)), `H = −μ·B` (Eq. (4.157)) and
  `H = −γ B·S` (Eq. (4.158));
* Example 4.3 (Larmor precession): the Hamiltonian (Eq. (4.160)), its eigenstates (Eq. (4.161)),
  the time-dependent Schrödinger equation (Eq. (4.162)) and its solution with `a = cos(α/2)`,
  `b = sin(α/2)` (Eq. (4.163)), the expectation values (Eqs. (4.164)–(4.166)) and the Larmor
  frequency (Eq. (4.167));
* Example 4.4 (Stern–Gerlach): the force `F = ∇(μ·B)` (Eq. (4.168)) for the field of Eq. (4.169),
  the resulting force `F_z = γ α S_z` (Eq. (4.170)), and the averaging of `S_x`;
* Problem 4.34 (spin-1 matrices) and Problem 4.35 (probabilities for Example 4.3).

Conventions. Spin-½ objects are `Fin 2 → ℂ` (spinors) and `Matrix (Fin 2) (Fin 2) ℂ`
(spin matrices), with the reduced Planck constant `ħ : ℝ` an explicit real parameter. Names carry
an `em` prefix so that this file does not clash with the spin-½ file `Sec04a_SpinHalf`.
The time-dependent Schrödinger equation is stated componentwise with `HasDerivAt`.
-/

noncomputable section

open Complex Matrix
open scoped ComplexConjugate

namespace Griffiths.Ch4

/-! ## Spinors, spin matrices, inner product and expectation values -/

/-- A two-component spinor (column vector in `ℂ²`). -/
abbrev EMVec := Fin 2 → ℂ

/-- A `2 × 2` complex matrix acting on spinors. -/
abbrev EMMat := Matrix (Fin 2) (Fin 2) ℂ

/-- Griffiths Eq. (4.145): `S_z = (ħ/2) σ_z` for spin ½. -/
def emSz (ħ : ℝ) : EMMat := !![(ħ : ℂ) / 2, 0; 0, -((ħ : ℂ) / 2)]

/-- Griffiths Eq. (4.147): `S_x = (ħ/2) σ_x` for spin ½. -/
def emSx (ħ : ℝ) : EMMat := !![0, (ħ : ℂ) / 2; (ħ : ℂ) / 2, 0]

/-- Griffiths Eq. (4.147): `S_y = (ħ/2) σ_y` for spin ½. -/
def emSy (ħ : ℝ) : EMMat := !![0, -(I * (ħ : ℂ)) / 2; (I * (ħ : ℂ)) / 2, 0]

/-- The spin vector `S = (S_x, S_y, S_z)` for spin ½. -/
def emS (ħ : ℝ) : Fin 3 → EMMat := ![emSx ħ, emSy ħ, emSz ħ]

/-- Griffiths Eq. (4.140): spin up `χ₊ = (1, 0)ᵀ`. -/
def emUp : EMVec := ![1, 0]

/-- Griffiths Eq. (4.141): spin down `χ₋ = (0, 1)ᵀ`. -/
def emDown : EMVec := ![0, 1]

/-- The inner product `⟨u|v⟩ = u† v` of two column vectors (conjugate-linear in the first slot,
as Griffiths' `⟨·|·⟩`). -/
def emInner {n : Type*} [Fintype n] (u v : n → ℂ) : ℂ := ∑ i, conj (u i) * v i

/-- The expectation value `⟨χ|A χ⟩` of a matrix observable `A` in a state `χ`
(Griffiths Eq. 3.21 for finite-dimensional spin spaces). -/
def emExpect {n : Type*} [Fintype n] (A : Matrix n n ℂ) (χ : n → ℂ) : ℂ := emInner χ (A *ᵥ χ)

/-! ## §4.4.2: the magnetic dipole -/

/-- Griffiths Eq. (4.156): the magnetic dipole moment `μ = γ S`, componentwise, with
gyromagnetic ratio `γ`. -/
def emMu {n : Type*} [Fintype n] (γ : ℝ) (S : Fin 3 → Matrix n n ℂ) : Fin 3 → Matrix n n ℂ :=
  fun k => (γ : ℂ) • S k

/-- The scalar product `μ · B = Σ_k B_k μ_k` appearing in Griffiths Eqs. (4.157), (4.168). -/
def emMuDotB {n : Type*} [Fintype n] (γ : ℝ) (B : Fin 3 → ℝ) (S : Fin 3 → Matrix n n ℂ) :
    Matrix n n ℂ :=
  ∑ k, (B k : ℂ) • emMu γ S k

/-- Griffiths Eq. (4.157): the energy `H = −μ · B` of a magnetic dipole in a field `B`. -/
def emEnergy {n : Type*} [Fintype n] (γ : ℝ) (B : Fin 3 → ℝ) (S : Fin 3 → Matrix n n ℂ) :
    Matrix n n ℂ :=
  -emMuDotB γ B S

/-- Griffiths Eq. (4.158): the Hamiltonian matrix `H = −γ B · S` of a spinning charged particle at
rest in a magnetic field. -/
def emHamiltonian {n : Type*} [Fintype n] (γ : ℝ) (B : Fin 3 → ℝ) (S : Fin 3 → Matrix n n ℂ) :
    Matrix n n ℂ :=
  -(γ : ℂ) • ∑ k, (B k : ℂ) • S k

/-- Griffiths Eqs. (4.157) and (4.158) agree: `−μ·B = −γ B·S`. -/
theorem emEnergy_eq_hamiltonian {n : Type*} [Fintype n] (γ : ℝ) (B : Fin 3 → ℝ)
    (S : Fin 3 → Matrix n n ℂ) : emEnergy γ B S = emHamiltonian γ B S := by
  unfold emEnergy emMuDotB emMu emHamiltonian
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by module

/-! ## Example 4.3: Larmor precession -/

/-- Griffiths Eq. (4.159): the uniform field `B = B₀ k̂`. -/
def emBField (B0 : ℝ) : Fin 3 → ℝ := ![0, 0, B0]

/-- Griffiths Eq. (4.160): `H = −γ B₀ S_z = −(γ B₀ ħ/2) diag(1, −1)`. -/
theorem larmor_hamiltonian (γ B0 ħ : ℝ) :
    emHamiltonian γ (emBField B0) (emS ħ) =
      !![-((γ * B0 * ħ / 2 : ℝ) : ℂ), 0; 0, ((γ * B0 * ħ / 2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emHamiltonian, emBField, emS, emSx, emSy, emSz, Fin.sum_univ_three] <;> ring

/-- The energy `E₊ = −(γ B₀ ħ)/2` of the state `χ₊` (Griffiths Eq. 4.161). -/
def emEPlus (γ B0 ħ : ℝ) : ℝ := -(γ * B0 * ħ) / 2

/-- The energy `E₋ = +(γ B₀ ħ)/2` of the state `χ₋` (Griffiths Eq. 4.161). -/
def emEMinus (γ B0 ħ : ℝ) : ℝ := (γ * B0 * ħ) / 2

/-- Griffiths Eq. (4.161): `χ₊` is an eigenstate of `H` with energy `E₊`. -/
theorem larmor_eigen_up (γ B0 ħ : ℝ) :
    emHamiltonian γ (emBField B0) (emS ħ) *ᵥ emUp = (emEPlus γ B0 ħ : ℂ) • emUp := by
  rw [larmor_hamiltonian]
  ext i
  fin_cases i <;> simp [emUp, emEPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Griffiths Eq. (4.161): `χ₋` is an eigenstate of `H` with energy `E₋`. -/
theorem larmor_eigen_down (γ B0 ħ : ℝ) :
    emHamiltonian γ (emBField B0) (emS ħ) *ᵥ emDown = (emEMinus γ B0 ħ : ℂ) • emDown := by
  rw [larmor_hamiltonian]
  ext i
  fin_cases i <;> simp [emDown, emEMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-! ## Time evolution (Eqs. (4.162)–(4.163)) -/

/-- Griffiths Eq. (4.162), componentwise: `χ(t)` solves `i ħ ∂χ/∂t = H χ`. Every component is
differentiable in `t` with some derivative `d`, and `i ħ d = (H χ(t))_i`. -/
def EMSolvesTDSE (ħ : ℝ) (H : EMMat) (χ : ℝ → EMVec) : Prop :=
  ∀ (t : ℝ) (i : Fin 2), ∃ d : ℂ, HasDerivAt (fun s => χ s i) d t ∧
    (I * (ħ : ℂ)) * d = (H *ᵥ χ t) i

/-- Griffiths Eq. (4.163): the solution `χ(t) = (cos(α/2) e^{iγB₀t/2}, sin(α/2) e^{−iγB₀t/2})ᵀ`
with initial spinor `(cos(α/2), sin(α/2))ᵀ` (Example 4.3). -/
def emChi (α γ B0 : ℝ) (t : ℝ) : EMVec :=
  ![(Real.cos (α / 2) : ℂ) * Complex.exp (I * ((γ * B0 / 2 * t : ℝ) : ℂ)),
    (Real.sin (α / 2) : ℂ) * Complex.exp (-I * ((γ * B0 / 2 * t : ℝ) : ℂ))]

/-- Griffiths Eq. (4.162), first line: the general solution `a χ₊ e^{−iE₊t/ħ} + b χ₋ e^{−iE₋t/ħ}`
written with the stationary states of Eq. (4.161). -/
def emGeneral (a b : ℂ) (γ B0 ħ t : ℝ) : EMVec :=
  fun i => a * emUp i * Complex.exp (-I * ((emEPlus γ B0 ħ : ℝ) : ℂ) * (t : ℂ) / (ħ : ℂ))
    + b * emDown i * Complex.exp (-I * ((emEMinus γ B0 ħ : ℝ) : ℂ) * (t : ℂ) / (ħ : ℂ))

/-- The Griffiths Eq. (4.163) solution is the general solution of Eq. (4.162) with
`a = cos(α/2)`, `b = sin(α/2)` (for `ħ ≠ 0`). -/
theorem emGeneral_eq_chi {ħ : ℝ} (hħ : ħ ≠ 0) (α γ B0 t : ℝ) :
    emGeneral (Real.cos (α / 2) : ℂ) (Real.sin (α / 2) : ℂ) γ B0 ħ t = emChi α γ B0 t := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have h1 : -I * ((emEPlus γ B0 ħ : ℝ) : ℂ) * (t : ℂ) / (ħ : ℂ)
      = I * ((γ * B0 / 2 * t : ℝ) : ℂ) := by
    unfold emEPlus; push_cast; field_simp
  have h2 : -I * ((emEMinus γ B0 ħ : ℝ) : ℂ) * (t : ℂ) / (ħ : ℂ)
      = -I * ((γ * B0 / 2 * t : ℝ) : ℂ) := by
    unfold emEMinus; push_cast; field_simp
  have e1 := congrArg Complex.exp h1
  have e2 := congrArg Complex.exp h2
  unfold emGeneral emChi
  rw [e1, e2]
  funext i
  fin_cases i <;> simp [emUp, emDown]


/-- The derivative of `s ↦ exp(c · k s)` for a real `k`. -/
lemma hasDerivAt_exp_mul (c : ℂ) (k t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * ((k * s : ℝ) : ℂ)))
      (c * k * Complex.exp (c * ((k * t : ℝ) : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((k * s : ℝ) : ℂ)) (k : ℂ) t := by
    have := ((hasDerivAt_id' t).const_mul k).ofReal_comp
    simpa using this
  have h2 := (h1.const_mul c).cexp
  convert h2 using 1
  ring

/-- Griffiths Eq. (4.162): the solution (4.163) satisfies the time-dependent Schrödinger equation
`i ħ ∂χ/∂t = H χ` with the Hamiltonian `H = −γ B₀ S_z` of Eq. (4.160). -/
theorem emChi_solves_tdse (α γ B0 ħ : ℝ) :
    EMSolvesTDSE ħ (emHamiltonian γ (emBField B0) (emS ħ)) (emChi α γ B0) := by
  intro t i
  rw [larmor_hamiltonian]
  fin_cases i
  · have hd := (hasDerivAt_exp_mul I (γ * B0 / 2) t).const_mul (Real.cos (α / 2) : ℂ)
    refine ⟨_, hd, ?_⟩
    simp [emChi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring_nf
    simp only [I_sq]
    ring
  · have hd := (hasDerivAt_exp_mul (-I) (γ * B0 / 2) t).const_mul (Real.sin (α / 2) : ℂ)
    refine ⟨_, hd, ?_⟩
    simp [emChi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring_nf
    simp only [I_sq]
    ring

/-! ## Expectation values (Eqs. (4.164)–(4.167)) -/

lemma exp_I_mul_ofReal (x : ℝ) :
    Complex.exp (I * (x : ℂ)) = (Real.cos x : ℂ) + I * (Real.sin x : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

lemma exp_negI_mul_ofReal (x : ℝ) :
    Complex.exp (-I * (x : ℂ)) = (Real.cos x : ℂ) - I * (Real.sin x : ℂ) := by
  rw [show (-I) * (x : ℂ) = I * ((-x : ℝ) : ℂ) by push_cast; ring, exp_I_mul_ofReal,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Explicit form of Eq. (4.163) in terms of `cos θ`, `sin θ` with `θ = γ B₀ t / 2`. -/
lemma emChi_explicit (α γ B0 t : ℝ) :
    emChi α γ B0 t =
      ![(Real.cos (α / 2) : ℂ) * ((Real.cos (γ * B0 / 2 * t) : ℂ) + I * (Real.sin (γ * B0 / 2 * t) : ℂ)),
        (Real.sin (α / 2) : ℂ) * ((Real.cos (γ * B0 / 2 * t) : ℂ) - I * (Real.sin (γ * B0 / 2 * t) : ℂ))] := by
  unfold emChi
  simp only [exp_I_mul_ofReal, exp_negI_mul_ofReal]

/-- Griffiths Eq. (4.163) is normalised: `|a|² + |b|² = 1` with `a = cos(α/2)`, `b = sin(α/2)`. -/
theorem emChi_normalized (α γ B0 t : ℝ) : emInner (emChi α γ B0 t) (emChi α γ B0 t) = 1 := by
  rw [emChi_explicit]
  have hs : (Real.sin (γ * B0 / 2 * t) : ℂ) ^ 2 + (Real.cos (γ * B0 / 2 * t) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq _
  have hc : (Real.sin (α / 2) : ℂ) ^ 2 + (Real.cos (α / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq _
  simp only [emInner, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, map_mul, map_add, map_sub, Complex.conj_ofReal, Complex.conj_I]
  linear_combination ((Real.cos (γ * B0 / 2 * t) : ℂ) ^ 2
    - I ^ 2 * (Real.sin (γ * B0 / 2 * t) : ℂ) ^ 2) * hc + hs
    - (Real.sin (γ * B0 / 2 * t) : ℂ) ^ 2 * I_sq

/-- Griffiths Eq. (4.164): `⟨S_x⟩ = (ħ/2) sin α cos(γ B₀ t)`. -/
theorem emExpect_Sx (ħ α γ B0 t : ℝ) :
    emExpect (emSx ħ) (emChi α γ B0 t) = ((ħ / 2 * Real.sin α * Real.cos (γ * B0 * t) : ℝ) : ℂ) := by
  have hθ : γ * B0 * t = 2 * (γ * B0 / 2 * t) := by ring
  have hα : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  rw [emChi_explicit, hθ, hα, Real.cos_two_mul]
  set A := Real.cos (α / 2)
  set B := Real.sin (α / 2)
  set c := Real.cos (γ * B0 / 2 * t)
  set s := Real.sin (γ * B0 / 2 * t)
  have hsC : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by
    have h : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    exact_mod_cast h
  simp [emExpect, emInner, emSx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  push_cast
  linear_combination (-((ħ : ℂ) / 2 * 2 * (A : ℂ) * (B : ℂ))) * hsC
    + ((ħ : ℂ) / 2 * 2 * (A : ℂ) * (B : ℂ) * (s : ℂ) ^ 2) * I_sq


/-! ## Eqs. (4.165)–(4.167): the other components, the tilt and the Larmor precession -/

/-- Griffiths Eq. (4.165): `⟨S_y⟩ = −(ħ/2) sin α sin(γ B₀ t)` for the state `χ(t)` of Eq. (4.163). -/
theorem emExpect_Sy (ħ α γ B0 t : ℝ) :
    emExpect (emSy ħ) (emChi α γ B0 t) =
      ((-(ħ / 2) * Real.sin α * Real.sin (γ * B0 * t) : ℝ) : ℂ) := by
  have hθ : γ * B0 * t = 2 * (γ * B0 / 2 * t) := by ring
  have hα : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  rw [emChi_explicit, hθ, hα, Real.sin_two_mul]
  set A := Real.cos (α / 2)
  set B := Real.sin (α / 2)
  set c := Real.cos (γ * B0 / 2 * t)
  set s := Real.sin (γ * B0 / 2 * t)
  simp [emExpect, emInner, emSy, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  push_cast
  linear_combination ((ħ : ℂ) / 2 * 4 * (A : ℂ) * (B : ℂ) * (c : ℂ) * (s : ℂ)) * I_sq

/-- Griffiths Eq. (4.166): `⟨S_z⟩ = (ħ/2) cos α` for the state `χ(t)` of Eq. (4.163). -/
theorem emExpect_Sz (ħ α γ B0 t : ℝ) :
    emExpect (emSz ħ) (emChi α γ B0 t) = ((ħ / 2 * Real.cos α : ℝ) : ℂ) := by
  have hcos : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    have h := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  rw [emChi_explicit, hcos]
  set A := Real.cos (α / 2)
  set B := Real.sin (α / 2)
  set c := Real.cos (γ * B0 / 2 * t)
  set s := Real.sin (γ * B0 / 2 * t)
  have hsC : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by
    have h : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    exact_mod_cast h
  simp [emExpect, emInner, emSz, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  push_cast
  linear_combination ((ħ : ℂ) / 2 * ((A : ℂ) ^ 2 - (B : ℂ) ^ 2)) * hsC
    - ((ħ : ℂ) / 2 * ((A : ℂ) ^ 2 - (B : ℂ) ^ 2) * (s : ℂ) ^ 2) * I_sq


/-- The Larmor frequency `ω = γ B₀` (Griffiths Eq. 4.167). -/
def emLarmorFreq (γ B0 : ℝ) : ℝ := γ * B0

/-- Griffiths §4.4.2 (text after Eq. 4.166): the expectation vector `⟨S⟩ = (⟨S_x⟩, ⟨S_y⟩, ⟨S_z⟩)`
of `χ(t)` has constant length `ħ/2` (Eqs. 4.164–4.166). -/
theorem emSpin_length (ħ α γ B0 t : ℝ) :
    (ħ / 2 * Real.sin α * Real.cos (γ * B0 * t)) ^ 2
      + (-(ħ / 2) * Real.sin α * Real.sin (γ * B0 * t)) ^ 2
      + (ħ / 2 * Real.cos α) ^ 2 = (ħ / 2) ^ 2 := by
  linear_combination (ħ / 2) ^ 2 * Real.sin α ^ 2 * Real.sin_sq_add_cos_sq (γ * B0 * t)
    + (ħ / 2) ^ 2 * Real.sin_sq_add_cos_sq α

/-- Griffiths §4.4.2 (text after Eq. 4.166): `⟨S⟩` makes a constant angle `α` with the z axis,
`cos θ = ⟨S_z⟩ / |⟨S⟩| = cos α`, for every `t` (`ħ > 0`). -/
theorem emSpin_tilt (ħ α γ B0 t : ℝ) (hħ : 0 < ħ) :
    (ħ / 2 * Real.cos α) /
        Real.sqrt ((ħ / 2 * Real.sin α * Real.cos (γ * B0 * t)) ^ 2
          + (-(ħ / 2) * Real.sin α * Real.sin (γ * B0 * t)) ^ 2
          + (ħ / 2 * Real.cos α) ^ 2) = Real.cos α := by
  rw [emSpin_length, Real.sqrt_sq (by positivity)]
  field_simp

/-- Griffiths §4.4.2 (Larmor precession, Eq. 4.167 and the text after Eq. 4.166): the components of
`⟨S⟩` obey `d⟨S⟩/dt = γ ⟨S⟩ × B` with `B = B₀ k̂`, i.e. `d⟨S_x⟩/dt = ω ⟨S_y⟩`,
`d⟨S_y⟩/dt = −ω ⟨S_x⟩`, `d⟨S_z⟩/dt = 0`, with `ω = γ B₀`. This is the classical torque law
`dS/dt = μ × B = γ S × B` (Griffiths Eq. 4.157 and the text), and it is consistent with Ehrenfest. -/
theorem emSpin_precession (ħ α γ B0 t : ℝ) :
    HasDerivAt (fun s => ħ / 2 * Real.sin α * Real.cos (γ * B0 * s))
      (γ * B0 * (-(ħ / 2) * Real.sin α * Real.sin (γ * B0 * t))) t ∧
    HasDerivAt (fun s => -(ħ / 2) * Real.sin α * Real.sin (γ * B0 * s))
      (-(γ * B0) * (ħ / 2 * Real.sin α * Real.cos (γ * B0 * t))) t ∧
    HasDerivAt (fun _ : ℝ => ħ / 2 * Real.cos α) 0 t := by
  have hc : HasDerivAt (fun s : ℝ => Real.cos (γ * B0 * s))
      (-Real.sin (γ * B0 * t) * (γ * B0)) t := by
    convert ((hasDerivAt_id' t).const_mul (γ * B0)).cos using 1
    ring
  have hs : HasDerivAt (fun s : ℝ => Real.sin (γ * B0 * s))
      (Real.cos (γ * B0 * t) * (γ * B0)) t := by
    convert ((hasDerivAt_id' t).const_mul (γ * B0)).sin using 1
    ring
  refine ⟨?_, ?_, hasDerivAt_const t _⟩
  · convert hc.const_mul (ħ / 2 * Real.sin α) using 1
    ring
  · convert hs.const_mul (-(ħ / 2) * Real.sin α) using 1
    ring

/-- Griffiths §4.4.2 (Example 4.3, Larmor precession): the time average of `⟨S_x⟩` over one Larmor
period `2π/ω` vanishes, so the transverse part of `⟨S⟩` averages out. -/
theorem emSpin_average_Sx (ħ α γ B0 : ℝ) (hω : γ * B0 ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / (γ * B0)), ħ / 2 * Real.sin α * Real.cos (γ * B0 * t) = 0 := by
  have hb : γ * B0 * (2 * Real.pi / (γ * B0)) = 2 * Real.pi := by
    rw [mul_div_assoc']
    first
      | exact mul_div_cancel_left₀ _ hω
      | field_simp
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.cos hω, hb, integral_cos]
  simp

/-! ## Example 4.4: the Stern–Gerlach force -/

/-- Griffiths Eq. (4.169): the inhomogeneous field `B = −α x î + (B₀ + α z) k̂` (components
`Fin 3`; the y-component is zero and does not depend on position). -/
def emSGField (α B0 : ℝ) (x _y z : ℝ) : Fin 3 → ℝ := ![-(α * x), 0, B0 + α * z]

/-- Griffiths Eq. (4.169) (divergence): the partial derivatives of the components of `B` are
`∂B_x/∂x = −α`, `∂B_y/∂y = 0`, `∂B_z/∂z = α`, so `∇·B = 0`; the sum of these vanishes. -/
theorem emSG_divergence (α B0 x y z : ℝ) :
    HasDerivAt (fun u => emSGField α B0 u y z 0) (-α) x ∧
    HasDerivAt (fun u => emSGField α B0 x u z 1) 0 y ∧
    HasDerivAt (fun u => emSGField α B0 x y u 2) α z := by
  refine ⟨?_, ?_, ?_⟩
  · have h := ((hasDerivAt_id' x).const_mul α).neg
    convert h using 1
    · funext u; simp [emSGField]
    · ring
  · exact hasDerivAt_const y _
  · have h := (((hasDerivAt_id' z).const_mul α).const_add B0)
    convert h using 1
    · funext u; simp [emSGField]
    · ring

/-- Griffiths Eq. (4.169) (note): the pure field `B₀ k̂` alone would have divergence `α ≠ 0`
(its z-component `B₀ + α z` has `∂_z = α`), which is why the `x`-component cannot be dropped. -/
theorem emSG_pure_z_divergence (α B0 z : ℝ) : HasDerivAt (fun u : ℝ => B0 + α * u) α z := by
  have h := ((hasDerivAt_id' z).const_mul α).const_add B0
  convert h using 1
  ring

/-- The matrix `μ · B` for the field of Eq. (4.169), with `μ = γ S` (Eqs. 4.156–4.157). -/
def emSGMuB (γ α B0 ħ x y z : ℝ) : EMMat := emMuDotB γ (emSGField α B0 x y z) (emS ħ)

/-- Entrywise form of `μ · B` for the field of Eq. (4.169). -/
lemma emSGMuB_apply (γ α B0 ħ x y z : ℝ) (i j : Fin 2) :
    emSGMuB γ α B0 ħ x y z i j =
      ((-(α * x) * γ : ℝ) : ℂ) * emSx ħ i j + ((B0 + α * z) * γ : ℝ) * emSz ħ i j := by
  simp [emSGMuB, emMuDotB, emMu, emSGField, emS, Fin.sum_univ_three, Matrix.sum_apply]
  push_cast
  ring

/-- Griffiths Eq. (4.168) with Eq. (4.170): the x-component of the force `F = ∇(μ·B)` is
`F_x = ∂_x(μ·B) = −γ α S_x` (entrywise, on the spin matrices). -/
theorem emSG_force_x (γ α B0 ħ y z : ℝ) (i j : Fin 2) (x : ℝ) :
    HasDerivAt (fun u => emSGMuB γ α B0 ħ u y z i j) (((-(γ * α) : ℝ) : ℂ) * emSx ħ i j) x := by
  simp only [emSGMuB_apply]
  have h1 : HasDerivAt (fun u : ℝ => ((-(α * u) * γ : ℝ) : ℂ)) ((-(γ * α) : ℝ) : ℂ) x := by
    have h := ((((hasDerivAt_id' x).const_mul α).neg).mul_const γ).ofReal_comp
    convert h using 1 <;> (try funext u) <;> (try push_cast) <;> ring
  exact (h1.mul_const (emSx ħ i j)).add_const
    ((((B0 + α * z) * γ : ℝ) : ℂ) * emSz ħ i j)

/-- Griffiths Eq. (4.168) with Eq. (4.170): the y-component `F_y = ∂_y(μ·B) = 0`. -/
theorem emSG_force_y (γ α B0 ħ x z : ℝ) (i j : Fin 2) (y : ℝ) :
    HasDerivAt (fun u => emSGMuB γ α B0 ħ x u z i j) 0 y := by
  simp only [emSGMuB_apply]
  exact hasDerivAt_const y _

/-- Griffiths Eq. (4.170): the z-component of the force, `F_z = ∂_z(μ·B) = γ α S_z`
(entrywise). -/
theorem emSG_force_z (γ α B0 ħ x y : ℝ) (i j : Fin 2) (z : ℝ) :
    HasDerivAt (fun u => emSGMuB γ α B0 ħ x y u i j) (((α * γ : ℝ) : ℂ) * emSz ħ i j) z := by
  simp only [emSGMuB_apply]
  have h1 : HasDerivAt (fun u : ℝ => (((B0 + α * u) * γ : ℝ) : ℂ)) ((α * γ : ℝ) : ℂ) z := by
    have h := ((((hasDerivAt_id' z).const_mul α).const_add B0).mul_const γ).ofReal_comp
    convert h using 1 <;> (try funext u) <;> (try push_cast) <;> ring
  exact (h1.mul_const (emSz ħ i j)).const_add
    (((-(α * x) * γ : ℝ) : ℂ) * emSx ħ i j)

/-- Griffiths Eq. (4.170) (text): the net force is along z, `F_z = γ α S_z`; the electron
gyromagnetic ratio of footnote 43, `γ = −e/m`, is twice the classical value `q/2m` with `q = −e`. -/
theorem electron_gamma_twice_classical (e m : ℝ) : -e / m = 2 * ((-e) / (2 * m)) := by
  ring


/-! ## Problem 4.34: spin-1 matrices -/

namespace Problem4_34

/-- `√2` as a complex number (the ladder-operator factor for spin 1). -/
def r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

lemma r2_sq : r2 ^ 2 = 2 := by
  unfold r2
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Griffiths Problem 4.34: `S_z` for spin 1 in the basis `|1,1⟩, |1,0⟩, |1,−1⟩` (indices 0, 1, 2),
with eigenvalues `ħ, 0, −ħ` (three eigenstates, `2s+1 = 3`). -/
def Sz1 (ħ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![(ħ : ℂ), 0, 0; 0, 0, 0; 0, 0, -(ħ : ℂ)]

/-- Griffiths Problem 4.34: the raising operator `S₊ |1,m⟩ = ħ √(2 − m(m+1)) |1,m+1⟩`
(Griffiths Eq. 4.132 with `s = 1`): `S₊|1,1⟩ = 0`, `S₊|1,0⟩ = √2 ħ |1,1⟩`, `S₊|1,−1⟩ = √2 ħ |1,0⟩`. -/
def Sp1 (ħ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![0, (ħ : ℂ) * r2, 0; 0, 0, (ħ : ℂ) * r2; 0, 0, 0]

/-- Griffiths Problem 4.34: the lowering operator `S₋ |1,m⟩ = ħ √(2 − m(m−1)) |1,m−1⟩`:
`S₋|1,1⟩ = √2 ħ |1,0⟩`, `S₋|1,0⟩ = √2 ħ |1,−1⟩`, `S₋|1,−1⟩ = 0`. -/
def Sm1 (ħ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; (ħ : ℂ) * r2, 0, 0; 0, (ħ : ℂ) * r2, 0]

/-- Griffiths Problem 4.34: `S_x = (S₊ + S₋)/2`. -/
def Sx1 (ħ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := (1 / 2 : ℂ) • (Sp1 ħ + Sm1 ħ)

/-- Griffiths Problem 4.34: `S_y = (S₊ − S₋)/(2i)`, written with `1/(2i) = −i/2`. -/
def Sy1 (ħ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := (-I / 2 : ℂ) • (Sp1 ħ - Sm1 ħ)

/-- The `S_x` matrix of spin 1 is `(ħ/√2)` times the familiar `[[0,1,0],[1,0,1],[0,1,0]]`. -/
lemma Sx1_explicit (ħ : ℝ) :
    Sx1 ħ = (((ħ : ℂ) * r2 / 2)) • !![0, 1, 0; 1, 0, 1; 0, 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Sx1, Sp1, Sm1] <;> ring

/-- The `S_y` matrix of spin 1 is `(ħ/√2)` times `[[0,−i,0],[i,0,−i],[0,i,0]]`. -/
lemma Sy1_explicit (ħ : ℝ) :
    Sy1 ħ = (((ħ : ℂ) * r2 / 2)) • !![0, -I, 0; I, 0, -I; 0, I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Sy1, Sp1, Sm1] <;> ring

/-- Consistency of the ladder definitions: `S₊ = S_x + i S_y` (and `S₋ = S_x − i S_y`). -/
lemma Sp1_eq (ħ : ℝ) : Sp1 ħ = Sx1 ħ + I • Sy1 ħ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Sx1, Sy1, Sp1, Sm1] <;> ring_nf <;>
    (try simp only [r2_sq, I_sq]) <;> (try ring_nf)

lemma Sm1_eq (ħ : ℝ) : Sm1 ħ = Sx1 ħ - I • Sy1 ħ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Sx1, Sy1, Sp1, Sm1] <;> ring_nf <;>
    (try simp only [r2_sq, I_sq]) <;> (try ring_nf)

/-- Griffiths Problem 4.34: `[S_x, S_y] = i ħ S_z` for spin 1. -/
theorem comm_xy (ħ : ℝ) : Sx1 ħ * Sy1 ħ - Sy1 ħ * Sx1 ħ = (I * ħ) • Sz1 ħ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Sx1, Sy1, Sz1, Sp1, Sm1, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;>
    (try simp only [r2_sq, I_sq]) <;> (try ring_nf)

/-- Griffiths Problem 4.34: `[S_y, S_z] = i ħ S_x` for spin 1. -/
theorem comm_yz (ħ : ℝ) : Sy1 ħ * Sz1 ħ - Sz1 ħ * Sy1 ħ = (I * ħ) • Sx1 ħ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Sx1, Sy1, Sz1, Sp1, Sm1, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;>
    (try simp only [r2_sq, I_sq]) <;> (try ring_nf)

/-- Griffiths Problem 4.34: `[S_z, S_x] = i ħ S_y` for spin 1. -/
theorem comm_zx (ħ : ℝ) : Sz1 ħ * Sx1 ħ - Sx1 ħ * Sz1 ħ = (I * ħ) • Sy1 ħ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Sx1, Sy1, Sz1, Sp1, Sm1, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;>
    (try simp only [r2_sq, I_sq]) <;> (try ring_nf)

/-- Griffiths Problem 4.34: `S² = S_x² + S_y² + S_z² = s(s+1) ħ² = 2ħ²` for spin 1. -/
theorem total_spin_sq (ħ : ℝ) :
    Sx1 ħ * Sx1 ħ + Sy1 ħ * Sy1 ħ + Sz1 ħ * Sz1 ħ = (2 * (ħ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Sx1, Sy1, Sz1, Sp1, Sm1, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;>
    (try simp only [r2_sq, I_sq]) <;> (try ring_nf)

/-- Basis vectors `|1,1⟩, |1,0⟩, |1,−1⟩` of spin 1. -/
def e1 : Fin 3 → ℂ := ![1, 0, 0]
def e0 : Fin 3 → ℂ := ![0, 1, 0]
def em1 : Fin 3 → ℂ := ![0, 0, 1]

/-- Griffiths Problem 4.34: `S₊|1,1⟩ = 0`. -/
lemma Sp1_on_up (ħ : ℝ) : Sp1 ħ *ᵥ e1 = 0 := by
  ext i; fin_cases i <;> simp [Sp1, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Griffiths Problem 4.34: `S₊|1,0⟩ = √2 ħ |1,1⟩`. -/
lemma Sp1_on_zero (ħ : ℝ) : Sp1 ħ *ᵥ e0 = ((ħ : ℂ) * r2) • e1 := by
  ext i; fin_cases i <;> simp [Sp1, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Griffiths Problem 4.34: `S₊|1,−1⟩ = √2 ħ |1,0⟩`. -/
lemma Sp1_on_down (ħ : ℝ) : Sp1 ħ *ᵥ em1 = ((ħ : ℂ) * r2) • e0 := by
  ext i; fin_cases i <;> simp [Sp1, em1, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Griffiths Problem 4.34: `S₋|1,1⟩ = √2 ħ |1,0⟩`. -/
lemma Sm1_on_up (ħ : ℝ) : Sm1 ħ *ᵥ e1 = ((ħ : ℂ) * r2) • e0 := by
  ext i; fin_cases i <;> simp [Sm1, e1, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Griffiths Problem 4.34: `S₋|1,0⟩ = √2 ħ |1,−1⟩`. -/
lemma Sm1_on_zero (ħ : ℝ) : Sm1 ħ *ᵥ e0 = ((ħ : ℂ) * r2) • em1 := by
  ext i; fin_cases i <;> simp [Sm1, e0, em1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Griffiths Problem 4.34: `S₋|1,−1⟩ = 0`. -/
lemma Sm1_on_down (ħ : ℝ) : Sm1 ħ *ᵥ em1 = 0 := by
  ext i; fin_cases i <;> simp [Sm1, em1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Griffiths Problem 4.34: `S_z` acts diagonally with eigenvalues `ħ, 0, −ħ` on `|1,1⟩, |1,0⟩, |1,−1⟩`. -/
lemma Sz1_eigen (ħ : ℝ) :
    Sz1 ħ *ᵥ e1 = (ħ : ℂ) • e1 ∧ Sz1 ħ *ᵥ e0 = (0 : ℂ) • e0 ∧ Sz1 ħ *ᵥ em1 = (-(ħ : ℂ)) • em1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [Sz1, e1, e0, em1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end Problem4_34

/-! ## Problem 4.35: measurement probabilities in the state of Example 4.3 -/

namespace Problem4_35

/-- The normalised `S_x` eigenvector for `+ħ/2`: `(1/√2)(1, 1)ᵀ`. -/
def xPlus : EMVec := ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]

/-- The normalised `S_x` eigenvector for `−ħ/2`: `(1/√2)(1, −1)ᵀ`. -/
def xMinus : EMVec := ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]

/-- The normalised `S_y` eigenvector for `+ħ/2`: `(1/√2)(1, i)ᵀ`. -/
def yPlus : EMVec := ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]

/-- The normalised `S_y` eigenvector for `−ħ/2`: `(1/√2)(1, −i)ᵀ`. -/
def yMinus : EMVec := ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), -I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]

/-- The probability of obtaining the eigenvalue associated with the normalised eigenvector `e`
when measuring in the state `χ`: `|⟨e|χ⟩|²`. -/
def prob (e χ : EMVec) : ℝ := Complex.normSq (emInner e χ)

lemma inv_sqrt_two_sq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `xPlus` is the `+ħ/2` eigenvector of `S_x` (Griffiths Eq. 4.147 with `ħ/2`). -/
lemma Sx_xPlus (ħ : ℝ) : emSx ħ *ᵥ xPlus = ((ħ / 2 : ℝ) : ℂ) • xPlus := by
  ext i; fin_cases i <;> simp [emSx, xPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- `xMinus` is the `−ħ/2` eigenvector of `S_x`. -/
lemma Sx_xMinus (ħ : ℝ) : emSx ħ *ᵥ xMinus = ((-(ħ / 2) : ℝ) : ℂ) • xMinus := by
  ext i; fin_cases i <;> simp [emSx, xMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- `yPlus` is the `+ħ/2` eigenvector of `S_y`. -/
lemma Sy_yPlus (ħ : ℝ) : emSy ħ *ᵥ yPlus = ((ħ / 2 : ℝ) : ℂ) • yPlus := by
  ext i; fin_cases i <;> simp [emSy, yPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring_nf <;> (try simp only [I_sq]) <;> (try ring_nf)

/-- `yMinus` is the `−ħ/2` eigenvector of `S_y`. -/
lemma Sy_yMinus (ħ : ℝ) : emSy ħ *ᵥ yMinus = ((-(ħ / 2) : ℝ) : ℂ) • yMinus := by
  ext i; fin_cases i <;> simp [emSy, yMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring_nf <;> (try simp only [I_sq]) <;> (try ring_nf)

/-- The `S_x` probability for `+ħ/2` at time `t` (Problem 4.35(a)):
`P = (1 + sin α cos(γ B₀ t)) / 2`. -/
theorem prob_Sx_plus (α γ B0 t : ℝ) :
    prob xPlus (emChi α γ B0 t) = (1 + Real.sin α * Real.cos (γ * B0 * t)) / 2 := by
  have hk := inv_sqrt_two_sq
  have hα : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hcos : Real.cos (γ * B0 * t)
      = Real.cos (γ * B0 / 2 * t) ^ 2 - Real.sin (γ * B0 / 2 * t) ^ 2 := by
    rw [show γ * B0 * t = 2 * (γ * B0 / 2 * t) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (γ * B0 / 2 * t)]
  have hAB := Real.sin_sq_add_cos_sq (α / 2)
  have hcs := Real.sin_sq_add_cos_sq (γ * B0 / 2 * t)
  have hinner : emInner xPlus (emChi α γ B0 t) =
      ((((Real.sqrt 2)⁻¹ : ℝ) * (Real.cos (α / 2) + Real.sin (α / 2))
          * Real.cos (γ * B0 / 2 * t) : ℝ) : ℂ)
        + ((((Real.sqrt 2)⁻¹ : ℝ) * (Real.cos (α / 2) - Real.sin (α / 2))
          * Real.sin (γ * B0 / 2 * t) : ℝ) : ℂ) * I := by
    rw [emChi_explicit]
    simp [emInner, xPlus, Fin.sum_univ_two]
    push_cast
    ring
  unfold prob
  rw [hinner, Complex.normSq_add_mul_I, hα, hcos]
  set A := Real.cos (α / 2)
  set B := Real.sin (α / 2)
  set c := Real.cos (γ * B0 / 2 * t)
  set s := Real.sin (γ * B0 / 2 * t)
  set k := (Real.sqrt 2)⁻¹
  linear_combination ((A + B) ^ 2 * c ^ 2 + (A - B) ^ 2 * s ^ 2) * hk
    + ((c ^ 2 + s ^ 2) / 2) * hAB + (1 / 2) * hcs

/-- The `S_y` probability for `+ħ/2` at time `t` (Problem 4.35(b)):
`P = (1 − sin α sin(γ B₀ t)) / 2`. -/
theorem prob_Sy_plus (α γ B0 t : ℝ) :
    prob yPlus (emChi α γ B0 t) = (1 - Real.sin α * Real.sin (γ * B0 * t)) / 2 := by
  have hk := inv_sqrt_two_sq
  have hα : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hsin : Real.sin (γ * B0 * t) = 2 * Real.sin (γ * B0 / 2 * t) * Real.cos (γ * B0 / 2 * t) := by
    rw [show γ * B0 * t = 2 * (γ * B0 / 2 * t) by ring, Real.sin_two_mul]
  have hAB := Real.sin_sq_add_cos_sq (α / 2)
  have hcs := Real.sin_sq_add_cos_sq (γ * B0 / 2 * t)
  have hinner : emInner yPlus (emChi α γ B0 t) =
      ((((Real.sqrt 2)⁻¹ : ℝ) * (Real.cos (α / 2) * Real.cos (γ * B0 / 2 * t)
          - Real.sin (α / 2) * Real.sin (γ * B0 / 2 * t)) : ℝ) : ℂ)
        + ((((Real.sqrt 2)⁻¹ : ℝ) * (Real.cos (α / 2) * Real.sin (γ * B0 / 2 * t)
          - Real.sin (α / 2) * Real.cos (γ * B0 / 2 * t)) : ℝ) : ℂ) * I := by
    rw [emChi_explicit]
    simp only [emInner, yPlus, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, map_mul, map_add, map_sub, map_neg, Complex.conj_ofReal, Complex.conj_I]
    set k := (Real.sqrt 2)⁻¹
    set A := Real.cos (α / 2)
    set B := Real.sin (α / 2)
    set c := Real.cos (γ * B0 / 2 * t)
    set s := Real.sin (γ * B0 / 2 * t)
    push_cast
    linear_combination ((k : ℂ) * (B : ℂ) * (s : ℂ)) * I_sq
  unfold prob
  rw [hinner, Complex.normSq_add_mul_I, hα, hsin]
  set A := Real.cos (α / 2)
  set B := Real.sin (α / 2)
  set c := Real.cos (γ * B0 / 2 * t)
  set s := Real.sin (γ * B0 / 2 * t)
  set k := (Real.sqrt 2)⁻¹
  linear_combination ((A * c - B * s) ^ 2 + (A * s - B * c) ^ 2) * hk
    + ((c ^ 2 + s ^ 2) / 2) * hAB + (1 / 2) * hcs

/-- The `S_z` probability for `+ħ/2` at time `t` (Problem 4.35(c)):
`P = cos²(α/2) = (1 + cos α)/2`, independent of `t`. -/
theorem prob_Sz_plus (α γ B0 t : ℝ) :
    prob emUp (emChi α γ B0 t) = (1 + Real.cos α) / 2 := by
  have hcos : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    have h := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hAB := Real.sin_sq_add_cos_sq (α / 2)
  have hcs := Real.sin_sq_add_cos_sq (γ * B0 / 2 * t)
  have hinner : emInner emUp (emChi α γ B0 t) =
      ((Real.cos (α / 2) * Real.cos (γ * B0 / 2 * t) : ℝ) : ℂ)
        + ((Real.cos (α / 2) * Real.sin (γ * B0 / 2 * t) : ℝ) : ℂ) * I := by
    rw [emChi_explicit]
    simp [emInner, emUp, Fin.sum_univ_two]
    push_cast
    ring
  unfold prob
  rw [hinner, Complex.normSq_add_mul_I, hcos]
  set A := Real.cos (α / 2)
  set B := Real.sin (α / 2)
  set c := Real.cos (γ * B0 / 2 * t)
  set s := Real.sin (γ * B0 / 2 * t)
  linear_combination A ^ 2 * hcs + (1 / 2) * hAB

end Problem4_35
end Griffiths.Ch4
