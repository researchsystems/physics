import Mathlib
import GriffithsQuantum.Core.Basic
import GriffithsQuantum.Core.Hilbert
import GriffithsQuantum.Core.Postulates

/-!
# Griffiths & Schroeter §6.5: Rotational symmetry

Formalises Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.), §6.5
"Rotational Symmetry" (book pp. 248–251, PDF pp. 256–259) together with Problems 6.14–6.17
(book pp. 249 and 252, PDF pp. 257 and 260).

Conventions.
* Rotations about `z` act on wave functions by `ψ'(φ) = ψ(φ − φ₀)` (Eq. 6.28); the
  azimuthal dependence is the only one that matters, so such wave functions are `ℝ → ℂ`.
  `L̂_z = −iħ ∂/∂φ` (Griffiths Eq. 4.129 in this variable).
* Operator identities (Eqs. 6.29, 6.30, 6.32, 6.35–6.38, Problems 6.14–6.17) are stated in
  two ways: for finite-dimensional matrices (`Matrix (Fin n) (Fin n) ℂ`, where the exponential
  `exp(−iφ L̂/ħ)` is `NormedSpace.exp`), or for an abstract associative `ℂ`-algebra when only
  commutator algebra is needed.

Contents (book equation numbers in the docstrings):
* Eq. (6.28)–(6.29): `rotZFn`, composition law, eigenfunction form of
  `R̂_z(φ) = exp(−iφL̂_z/ħ)` (`rotZFn_eigen`), infinitesimal form (`rotZFn_hasDerivAt_zero`).
* Problem 6.14: the 2×2 diagonalisation, the limit `(1 − iφ/N ...)^N`, and the limit
  `lim M^N = rotation matrix` (`problem6_14a`, `problem6_14b`, `problem6_14c`).
* Problem 6.15: `R̂† f̂ R̂ = f̂` for a scalar operator (`problem6_15`).
-/

noncomputable section

open Complex Matrix Filter Topology
open scoped ComplexConjugate

namespace Griffiths.Ch6

/-! ## Rotations about the `z` axis: wave functions (Eqs. 6.28–6.29) -/

/-- Griffiths Eq. (6.28): the rotation `R̂_z(φ₀)` acting on a wave function (as a function of the
azimuthal angle `φ`, with `r, θ` suppressed) gives `ψ'(φ) = ψ(φ − φ₀)`. -/
def rotZFn (φ₀ : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := fun φ => ψ (φ - φ₀)

/-- The azimuthal form of the `z` component of angular momentum, `L̂_z = −iħ ∂/∂φ`
(Griffiths Eq. 4.129, with `r, θ` suppressed). -/
def Lzφ (ħ : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := fun φ => -(I * (ħ : ℂ)) * deriv ψ φ

/-- Rotations compose additively: `R̂_z(a) R̂_z(b) = R̂_z(a + b)`. -/
theorem rotZFn_comp (a b : ℝ) (ψ : ℝ → ℂ) :
    rotZFn a (rotZFn b ψ) = rotZFn (a + b) ψ := by
  funext φ
  simp only [rotZFn]
  ring_nf

/-- Griffiths Eq. (6.29), on eigenstates of `L̂_z`: for `ψ_m(φ) = e^{imφ}` one has
`L̂_z ψ_m = mħ ψ_m` and `R̂_z(φ₀) ψ_m = exp(−(iφ₀/ħ) L̂_z) ψ_m = e^{−imφ₀} ψ_m`, i.e. the
exponential of `−(iφ₀/ħ) L̂_z` acts on the eigenstate as the scalar `exp(−(iφ₀/ħ)·mħ)`. -/
theorem rotZFn_eigen (ħ : ℝ) (hħ : ħ ≠ 0) (m : ℤ) (φ₀ : ℝ) :
    Lzφ ħ (fun φ => exp (I * (m : ℂ) * (φ : ℂ))) =
        (fun φ : ℝ => ((m : ℂ) * (ħ : ℂ)) * exp (I * (m : ℂ) * (φ : ℂ))) ∧
      rotZFn φ₀ (fun φ => exp (I * (m : ℂ) * (φ : ℂ))) =
        (fun φ : ℝ => exp (-(I * (φ₀ : ℂ) / (ħ : ℂ)) * ((m : ℂ) * (ħ : ℂ))) *
          exp (I * (m : ℂ) * (φ : ℂ))) := by
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  constructor
  · funext φ
    have h1 : HasDerivAt (fun x : ℝ => I * (m : ℂ) * (x : ℂ)) (I * (m : ℂ)) φ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (I * (m : ℂ))
    have hd := h1.cexp
    simp only [Lzφ]
    rw [hd.deriv]
    linear_combination (-((m : ℂ) * (ħ : ℂ) * exp (I * (m : ℂ) * (φ : ℂ)))) * Complex.I_sq
  · funext φ
    simp only [rotZFn]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring

/-- Griffiths Eq. (6.29) at first order (infinitesimal rotation `R̂_z(δ) ≈ 1 − (iδ/ħ) L̂_z`):
the `δ`-derivative of `(R̂_z(δ)ψ)(φ)` at `δ = 0` equals `−(i/ħ) (L̂_z ψ)(φ)`, which is the
statement that `L̂_z` is the generator of rotations. Here `ψ` is differentiable at `φ`. -/
theorem rotZFn_hasDerivAt_zero (ħ : ℝ) (hħ : ħ ≠ 0) (ψ : ℝ → ℂ) (φ : ℝ)
    (hψ : DifferentiableAt ℝ ψ φ) :
    HasDerivAt (fun δ => rotZFn δ ψ φ) (-(I / (ħ : ℂ)) * Lzφ ħ ψ φ) 0 := by
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have h1 : HasDerivAt ψ (deriv ψ φ) (φ - 0) := by
    rw [sub_zero]
    exact hψ.hasDerivAt
  have h2 := HasDerivAt.comp_const_sub φ 0 h1
  have heq : -(I / (ħ : ℂ)) * Lzφ ħ ψ φ = -deriv ψ φ := by
    simp only [Lzφ]
    rw [show -(I / (ħ : ℂ)) * (-(I * (ħ : ℂ)) * deriv ψ φ)
        = (I * I) * deriv ψ φ * ((ħ : ℂ) / (ħ : ℂ)) by ring, div_self hħC, Complex.I_mul_I]
    ring
  rw [heq]
  simpa [rotZFn] using h2

/-! ## Problem 6.14: from the infinitesimal to the finite rotation -/

/-- The matrix `M = [[1, −a],[a, 1]]` of Griffiths Problem 6.14(a), with `a = φ/N`. -/
def pbMat (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, -(a : ℂ); (a : ℂ), 1]

/-- The unitary matrix `U = S⁻¹ = (c)·[[1, 1],[−i, i]]` (Problem 6.14(a)) whose columns are the
normalised eigenvectors of `M`; `c = 1/√2` (any real `c` with `c² = 1/2` works). -/
def pbU (c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(c : ℂ), (c : ℂ); -(I * (c : ℂ)), I * (c : ℂ)]

/-- The cast of `c² = 1/2` to `ℂ`. -/
private lemma pb_sq {c : ℝ} (hc : c ^ 2 = 1 / 2) : (c : ℂ) ^ 2 = 1 / 2 := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) hc
  push_cast at h
  exact h

/-- Griffiths Problem 6.14(a): `U` is unitary, `S = U⁻¹ = U†`, and `M' = S M S⁻¹ = U† M U` is
diagonal with entries `1 + ia` and `1 − ia`, `a = φ/N`. -/
theorem problem6_14a (c a : ℝ) (hc : c ^ 2 = 1 / 2) :
    (pbU c)ᴴ * pbU c = 1 ∧ pbU c * (pbU c)ᴴ = 1 ∧
      (pbU c)ᴴ * pbMat a * pbU c = diagonal ![1 + I * (a : ℂ), 1 - I * (a : ℂ)] := by
  have hc2 := pb_sq hc
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pbU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
      (try ring_nf) <;> (try simp only [Complex.I_sq, hc2]) <;> (try ring_nf)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pbU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
      (try ring_nf) <;> (try simp only [Complex.I_sq, hc2]) <;> (try ring_nf)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pbU, pbMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply] <;>
      (try ring_nf) <;> (try simp only [Complex.I_sq, hc2]) <;> (try ring_nf)

/-- Griffiths Problem 6.14(a) in the form used below: `M = U M' U†`, i.e. the matrix `M` is
recovered from the diagonal `M'`. -/
theorem pbMat_eq_conj (c a : ℝ) (hc : c ^ 2 = 1 / 2) :
    pbMat a = pbU c * diagonal ![1 + I * (a : ℂ), 1 - I * (a : ℂ)] * (pbU c)ᴴ := by
  obtain ⟨h1, h2, h3⟩ := problem6_14a c a hc
  calc pbMat a = (pbU c * (pbU c)ᴴ) * pbMat a * (pbU c * (pbU c)ᴴ) := by
        rw [h2, Matrix.one_mul, Matrix.mul_one]
    _ = pbU c * ((pbU c)ᴴ * pbMat a * pbU c) * (pbU c)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = pbU c * diagonal ![1 + I * (a : ℂ), 1 - I * (a : ℂ)] * (pbU c)ᴴ := by rw [h3]

/-- Griffiths Problem 6.14(b): `(M')^N` with `M' = diag(1 + iφ/N, 1 − iφ/N)` tends to
`diag(e^{iφ}, e^{−iφ})` (the entries `e^{±iφ}` as in the book, in the order of `M'`). -/
theorem problem6_14b (φ : ℝ) :
    Tendsto (fun N : ℕ => (diagonal ![1 + I * (φ : ℂ) / N, 1 - I * (φ : ℂ) / N]) ^ N)
      atTop (𝓝 (diagonal ![exp (I * (φ : ℂ)), exp (-(I * (φ : ℂ)))])) := by
  have h1 : Tendsto (fun N : ℕ => (1 + (I * (φ : ℂ)) / N) ^ N) atTop
      (𝓝 (exp (I * (φ : ℂ)))) := Complex.tendsto_one_add_div_pow_exp _
  have h2 : Tendsto (fun N : ℕ => (1 + (-(I * (φ : ℂ))) / N) ^ N) atTop
      (𝓝 (exp (-(I * (φ : ℂ))))) := Complex.tendsto_one_add_div_pow_exp _
  have h2' : Tendsto (fun N : ℕ => (1 - I * (φ : ℂ) / N) ^ N) atTop
      (𝓝 (exp (-(I * (φ : ℂ))))) :=
    h2.congr (fun N => by congr 1; ring)
  have hv : Tendsto (fun N : ℕ => ![(1 + I * (φ : ℂ) / N) ^ N, (1 - I * (φ : ℂ) / N) ^ N]) atTop
      (𝓝 ![exp (I * (φ : ℂ)), exp (-(I * (φ : ℂ)))]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa using h1
    · simpa using h2'
  have hfun : (fun N : ℕ => (diagonal ![1 + I * (φ : ℂ) / N, 1 - I * (φ : ℂ) / N]) ^ N) =
      fun N : ℕ => diagonal ![(1 + I * (φ : ℂ) / N) ^ N, (1 - I * (φ : ℂ) / N) ^ N] := by
    funext N
    rw [Matrix.diagonal_pow]
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [hfun]
  exact ((Continuous.matrix_diagonal continuous_id).tendsto _).comp hv

/-- Matrix power of a conjugate: `(U D U†)^N = U D^N U†` for unitary `U`. -/
private lemma conj_pow_unitary {U : Matrix (Fin 2) (Fin 2) ℂ} (hUU : Uᴴ * U = 1)
    (hUU' : U * Uᴴ = 1) (D : Matrix (Fin 2) (Fin 2) ℂ) (N : ℕ) :
    (U * D * Uᴴ) ^ N = U * D ^ N * Uᴴ := by
  induction N with
  | zero => simp [hUU']
  | succ k ih =>
    rw [pow_succ, ih]
    calc U * D ^ k * Uᴴ * (U * D * Uᴴ) = U * D ^ k * (Uᴴ * U) * D * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * D ^ (k + 1) * Uᴴ := by
          rw [hUU, pow_succ]
          simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- Euler's formula for `exp(i x)` with `x` real, in the form used for Problem 6.14(c). -/
private lemma exp_I_mul_real (x : ℝ) :
    exp (I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Griffiths Problem 6.14(c): `lim_{N→∞} M^N = S⁻¹ [lim_{N→∞} (M')^N] S`, and this limit is the
`(x, y)` block of the rotation matrix of Eq. (6.31):
`lim M^N = [[cos φ, −sin φ],[sin φ, cos φ]]`. -/
theorem problem6_14c (c : ℝ) (hc : c ^ 2 = 1 / 2) (φ : ℝ) :
    Tendsto (fun N : ℕ => (pbMat (φ / N)) ^ N) atTop
      (𝓝 !![(Real.cos φ : ℂ), -(Real.sin φ : ℂ); (Real.sin φ : ℂ), (Real.cos φ : ℂ)]) := by
  obtain ⟨hUU, hUU', -⟩ := problem6_14a c 0 hc
  have hc2 := pb_sq hc
  have hpow : (fun N : ℕ => (pbMat (φ / N)) ^ N) =
      fun N : ℕ => pbU c * (diagonal ![1 + I * (φ : ℂ) / N, 1 - I * (φ : ℂ) / N]) ^ N *
        (pbU c)ᴴ := by
    funext N
    have hcast : ((φ / N : ℝ) : ℂ) = (φ : ℂ) / N := by push_cast; ring
    have hM := pbMat_eq_conj c (φ / N) hc
    rw [hM, conj_pow_unitary hUU hUU', hcast]
    simp only [mul_div_assoc]
  have hcont : Continuous (fun X : Matrix (Fin 2) (Fin 2) ℂ => pbU c * X * (pbU c)ᴴ) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hlim := (hcont.tendsto _).comp (problem6_14b φ)
  rw [hpow]
  have hEq : pbU c * diagonal ![exp (I * (φ : ℂ)), exp (-(I * (φ : ℂ)))] * (pbU c)ᴴ =
      !![(Real.cos φ : ℂ), -(Real.sin φ : ℂ); (Real.sin φ : ℂ), (Real.cos φ : ℂ)] := by
    have e1 := exp_I_mul_real φ
    have e2 : exp (-(I * (φ : ℂ))) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I := by
      rw [show -(I * (φ : ℂ)) = I * ((-φ : ℝ) : ℂ) by push_cast; ring, exp_I_mul_real,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pbU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, e1, e2, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.vecMul_diagonal] <;>
      (try ring_nf) <;> (try simp only [Complex.I_sq, hc2]) <;> (try ring_nf)
  rw [hEq] at hlim
  exact hlim

/-- Griffiths Problem 6.15: a scalar operator `f̂` (one that commutes with `L̂`, Eq. 6.34) is
unchanged by a rotation `R̂ = exp(−(iφ/ħ) L̂)` with `L̂` Hermitian, i.e. `R̂† f̂ R̂ = f̂`.
Stated and proved for finite-dimensional matrices (the operators acting on a finite-dimensional
representation of the angular momentum algebra); the argument is the same for any operators
with `L̂† = L̂`. -/
theorem problem6_15 {n : Type*} [Fintype n] [DecidableEq n] (L f : Matrix n n ℂ)
    (hL : Lᴴ = L) (hLf : Commute L f) (φ ħ : ℝ) (hħ : ħ ≠ 0) :
    (NormedSpace.exp (-(I * (φ : ℂ) / (ħ : ℂ)) • L))ᴴ * f *
        NormedSpace.exp (-(I * (φ : ℂ) / (ħ : ℂ)) • L) = f := by
  set c : ℂ := -(I * (φ : ℂ) / (ħ : ℂ)) with hc
  have hstar : star c = -c := by
    simp only [hc, Complex.star_def, map_neg, map_div₀, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  have hX : (c • L)ᴴ = (-c) • L := by
    rw [Matrix.conjTranspose_smul, hL, hstar]
  have hcomm : Commute (c • L)ᴴ (c • L) := by
    rw [hX]
    exact ((Commute.refl L).smul_left _).smul_right _
  have hsum : (c • L)ᴴ + c • L = 0 := by
    rw [hX, ← add_smul]
    simp
  have key : (NormedSpace.exp (c • L))ᴴ * NormedSpace.exp (c • L) = 1 := by
    rw [← Matrix.exp_conjTranspose, ← Matrix.exp_add_of_commute _ _ hcomm, hsum,
      NormedSpace.exp_zero]
  have hfR : Commute f (c • L) := (hLf.symm).smul_right c
  have hcR : f * NormedSpace.exp (c • L) = NormedSpace.exp (c • L) * f :=
    (hfR.exp_right).eq
  calc (NormedSpace.exp (c • L))ᴴ * f * NormedSpace.exp (c • L)
      = (NormedSpace.exp (c • L))ᴴ * (f * NormedSpace.exp (c • L)) := by
        simp only [Matrix.mul_assoc]
    _ = (NormedSpace.exp (c • L))ᴴ * (NormedSpace.exp (c • L) * f) := by rw [hcR]
    _ = ((NormedSpace.exp (c • L))ᴴ * NormedSpace.exp (c • L)) * f := by
        simp only [Matrix.mul_assoc]
    _ = f := by rw [key, Matrix.one_mul]

end Griffiths.Ch6
