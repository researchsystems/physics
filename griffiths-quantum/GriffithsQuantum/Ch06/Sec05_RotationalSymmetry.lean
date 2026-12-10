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
* Operator identities are stated either for finite-dimensional matrices (`Matrix ι ι ℂ`, where
  `exp(−iφ L̂/ħ)` is `NormedSpace.exp`), or for an abstract associative `ℂ`-algebra `A` when only
  commutator algebra is needed. The canonical operators `r̂`, `p̂`, `L̂ = r̂ × p̂` live in such an
  algebra with `[r̂_i, p̂_j] = iħ δ_ij` (`Lop`, `lop_comm_r`, `lop_comm_p`, `lop_comm_LL`).

Contents (book equation numbers in the docstrings):
* Eqs. (6.28)–(6.29): `rotZFn`, composition law, eigenfunction form of `R̂_z(φ) = exp(−iφL̂_z/ħ)`
  (`rotZFn_eigen`), infinitesimal form (`rotZFn_hasDerivAt_zero`).
* Eqs. (6.30)–(6.31): infinitesimal transformation of `x̂, ŷ, ẑ` (`eq630_infinitesimal`, matrix
  `rotZMat`), finite rotation matrix and its first-order content (`eq631_first_order`).
* Eq. (6.32): `rotN`, `rotN_z`, `rotN_unitary`.
* Eq. (6.33) and Table 6.1 rotation rows: `IsVectorOp`, `vectorOp_r`, `vectorOp_p`, `vectorOp_L`,
  the commutators `[L̂_i, r̂_j]`, `[L̂_i, p̂_j]`, `[L̂_i, L̂_j]`; scalars `IsScalarOp` (Eq. 6.34)
  for `r̂·r̂`, `p̂·p̂`, `L̂·L̂`.
* Eqs. (6.35)–(6.38): `eq635_rotN`, `eq636_of_infinitesimal`, `central_poly_comm_L`,
  `eq638_H_L2`, `eq638_Lz_L2`, Ehrenfest conservation `eq637_conserved`.
* Problem 6.14: the 2×2 diagonalisation and the limit `lim M^N` (`problem6_14a`, `problem6_14b`,
  `problem6_14c`). Problem 6.15: `problem6_15`. Problem 6.16: `problem6_16`, `rotYMat`.
  Problem 6.17: `rotD`, `problem6_17`.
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

/-! ## Infinitesimal rotations of operators (Eqs. 6.30–6.31) -/

section Conjugation

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Algebra used in the book's derivation: `R̂† X̂ R̂` for `R̂ = 1 − t L̂`, `R̂† = 1 + t L̂`,
written out exactly: `(1 + tL) X (1 − tL) = X + t [L, X] − t² L X L`. -/
theorem conj_expansion (L X : A) (t : ℂ) :
    (1 + t • L) * X * (1 - t • L) = X + t • ⁅L, X⁆ - (t * t) • (L * X * L) := by
  simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, smul_add]
  module

/-- Vector-operator version of `conj_expansion`: if `[L, V_i] = ∑_j K_ij V_j`, then
`(1 + tL) V_i (1 − tL) = V_i + ∑_j (t K_ij) V_j − t² L V_i L` exactly. -/
theorem conj_expansion_vec (L : A) (V : Fin 3 → A) (K : Fin 3 → Fin 3 → ℂ)
    (hK : ∀ i, ⁅L, V i⁆ = ∑ j, K i j • V j) (t : ℂ) (i : Fin 3) :
    (1 + t • L) * V i * (1 - t • L) = V i + ∑ j, (t * K i j) • V j - (t * t) • (L * V i * L) := by
  rw [conj_expansion, hK, Finset.smul_sum]
  simp only [smul_smul]

end Conjugation

/-- The matrix of Griffiths Eq. (6.30): `x' = x − δ y`, `y' = δ x + y`, `z' = z`, i.e.
`(x̂', ŷ', ẑ') = M (x̂, ŷ, ẑ)` with `M = [[1, −δ, 0],[δ, 1, 0],[0, 0, 1]]`. -/
def rotZMat (δ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![1, -(δ : ℂ), 0; (δ : ℂ), 1, 0; 0, 0, 1]

/-- The generator matrix of `[L̂_z, V̂_j] = ∑_k K_jk V̂_k` for a vector operator (Griffiths Eq.
(6.33) with `i = z`): `[L̂_z, x̂] = iħ ŷ`, `[L̂_z, ŷ] = −iħ x̂`, `[L̂_z, ẑ] = 0`. -/
def zGen (ħ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, I * (ħ : ℂ), 0; -(I * (ħ : ℂ)), 0, 0; 0, 0, 0]

/-- The complex number `t = iδ/ħ` and its square: `t² = −(δ/ħ)²`. -/
private lemma tsq_eq (ħ δ : ℝ) : (I * (δ : ℂ) / (ħ : ℂ)) * (I * (δ : ℂ) / (ħ : ℂ))
    = -(((δ : ℂ) / (ħ : ℂ)) ^ 2) := by
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Griffiths Eq. (6.30) (the book's first-order result, here exact up to the explicit remainder
`(δ/ħ)² L̂ V̂_i L̂`): for an infinitesimal rotation `R̂_z(δ) ≈ 1 − (iδ/ħ) L̂_z`, the
transformed components `R̂† V̂_i R̂` are `∑_j M_ij V̂_j` with `M = rotZMat δ`, up to the
second-order term. Applied to `V̂ = (x̂, ŷ, ẑ)` with `[L̂_z, x̂] = iħ ŷ` etc. (Eq. 6.33). -/
theorem eq630_infinitesimal {A : Type*} [Ring A] [Algebra ℂ A] (ħ δ : ℝ) (hħ : ħ ≠ 0)
    (Lz : A) (V : Fin 3 → A) (hK : ∀ i, ⁅Lz, V i⁆ = ∑ j, zGen ħ i j • V j) (i : Fin 3) :
    (1 + (I * (δ : ℂ) / (ħ : ℂ)) • Lz) * V i * (1 - (I * (δ : ℂ) / (ħ : ℂ)) • Lz)
      = ∑ j, rotZMat δ i j • V j + ((((δ : ℂ) / (ħ : ℂ)) ^ 2)) • (Lz * V i * Lz) := by
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  rw [conj_expansion_vec Lz V (zGen ħ) hK _ i, tsq_eq ħ δ]
  have hI : (I * (δ : ℂ) / (ħ : ℂ)) * (I * (ħ : ℂ)) = -(δ : ℂ) := by
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hI' : (I * (δ : ℂ) / (ħ : ℂ)) * (-(I * (ħ : ℂ))) = (δ : ℂ) := by
    linear_combination (-1 : ℂ) * hI
  have hz : (I * (δ : ℂ) / (ħ : ℂ)) * 0 = 0 := by ring
  fin_cases i <;>
    simp [Fin.sum_univ_three, rotZMat, zGen, hI, hI', hz, smul_smul, sub_eq_add_neg] <;>
    module

/-! ## Eq. (6.31): the finite rotation matrix and its first-order content -/

/-- The `(x, y)` block of the finite rotation matrix of Griffiths Eq. (6.31):
`[[cos φ, −sin φ, 0],[sin φ, cos φ, 0],[0,0,1]]` (real entries). -/
def rotZReal (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, 1]

/-- Griffiths Eq. (6.31) to first order, "dropping terms of order δ²": for `|δ| ≤ 1`,
`cos δ = 1 + O(δ²)` and `sin δ = δ + O(δ³)`; hence the finite rotation matrix (6.31) agrees
with the infinitesimal matrix (6.30) (`rotZMat δ`) entrywise up to `O(δ²)`. -/
theorem eq631_first_order (δ : ℝ) (hδ : |δ| ≤ 1) :
    |Real.cos δ - 1| ≤ δ ^ 2 ∧ |Real.sin δ - δ| ≤ |δ| ^ 3 := by
  have hc := Real.cos_bound hδ
  have hs := Real.sin_bound hδ
  have ha : 0 ≤ |δ| := abs_nonneg δ
  have hsq : δ ^ 2 = |δ| ^ 2 := (sq_abs δ).symm
  have hsq1 : |δ| ^ 2 ≤ 1 := pow_le_one₀ ha hδ
  have hquart : |δ| ^ 4 ≤ |δ| ^ 2 := by
    have e : |δ| ^ 4 = |δ| ^ 2 * |δ| ^ 2 := by ring
    rw [e]; nlinarith [sq_nonneg |δ|]
  have hfifth : |δ| ^ 5 ≤ |δ| ^ 3 := by
    have e : |δ| ^ 5 = |δ| ^ 3 * |δ| ^ 2 := by ring
    rw [e]; nlinarith [pow_nonneg ha 3]
  constructor
  · have h1 : |Real.cos δ - 1| ≤ |Real.cos δ - (1 - δ ^ 2 / 2)| + δ ^ 2 / 2 := by
      have := abs_sub_le (Real.cos δ) (1 - δ ^ 2 / 2) 1
      have e : |1 - δ ^ 2 / 2 - 1| = δ ^ 2 / 2 := by
        rw [show (1 - δ ^ 2 / 2 - 1) = -(δ ^ 2 / 2) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      linarith
    have h2 : |δ| ^ 4 * (5 / 96) ≤ δ ^ 2 / 2 := by
      rw [hsq]; nlinarith
    nlinarith
  · have h1 : |Real.sin δ - δ| ≤ |Real.sin δ - (δ - δ ^ 3 / 6)| + |δ ^ 3 / 6| := by
      have := abs_sub_le (Real.sin δ) (δ - δ ^ 3 / 6) δ
      rw [show δ - δ ^ 3 / 6 - δ = -(δ ^ 3 / 6) by ring, abs_neg] at this
      linarith
    have h3 : |δ ^ 3 / 6| = |δ| ^ 3 / 6 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have h4 : |δ| ^ 5 / 100 ≤ |δ| ^ 3 / 100 := by nlinarith
    have h5 : 0 ≤ |δ| ^ 3 := by positivity
    rw [h3] at h1
    nlinarith

/-! ## Eq. (6.32): rotations about an arbitrary axis -/

/-- Griffiths Eq. (6.32): the rotation operator about the unit vector `n̂` (components `nv`),
`R̂_n(φ) = exp[−(iφ/ħ) n̂·L̂]`, on a finite-dimensional representation with `L̂ = (L̂_x, L̂_y, L̂_z)`
given as matrices (index `0, 1, 2`). -/
def rotN {ι : Type*} [Fintype ι] [DecidableEq ι] (nv : Fin 3 → ℝ) (ħ φ : ℝ)
    (L : Fin 3 → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  NormedSpace.exp (-(I * (φ : ℂ) / (ħ : ℂ)) • ∑ k, (nv k : ℂ) • L k)

/-- Griffiths Eq. (6.32) for `n̂ = ẑ`: `R̂_ẑ(φ) = exp[−(iφ/ħ) L̂_z]`, the form of Eq. (6.29). -/
theorem rotN_z {ι : Type*} [Fintype ι] [DecidableEq ι] (ħ φ : ℝ) (L : Fin 3 → Matrix ι ι ℂ) :
    rotN ![0, 0, 1] ħ φ L = NormedSpace.exp (-(I * (φ : ℂ) / (ħ : ℂ)) • L 2) := by
  simp [rotN, Fin.sum_univ_three]

/-- Matrix exponential of an anti-Hermitian multiple of a Hermitian matrix is unitary
(the argument of Problem 6.15 in general form). -/
theorem exp_unitary_of_herm {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (hX : Xᴴ = X) (c : ℂ) (hc : star c = -c) :
    (NormedSpace.exp (c • X))ᴴ * NormedSpace.exp (c • X) = 1 := by
  have hX' : (c • X)ᴴ = (-c) • X := by
    rw [Matrix.conjTranspose_smul, hX, hc]
  have hcomm : Commute (c • X)ᴴ (c • X) := by
    rw [hX']
    exact ((Commute.refl X).smul_left _).smul_right _
  have hsum : (c • X)ᴴ + c • X = 0 := by
    rw [hX', ← add_smul]
    simp
  rw [← Matrix.exp_conjTranspose, ← Matrix.exp_add_of_commute _ _ hcomm, hsum,
    NormedSpace.exp_zero]

/-- Griffiths Eq. (6.32): for a real unit vector `n̂` and Hermitian `L̂_k`, the operator
`R̂_n(φ)` is unitary, `R̂† R̂ = 1` (rotations preserve the norm). -/
theorem rotN_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (nv : Fin 3 → ℝ) (ħ φ : ℝ)
    (hħ : ħ ≠ 0) (L : Fin 3 → Matrix ι ι ℂ) (hL : ∀ k, (L k)ᴴ = L k) :
    (rotN nv ħ φ L)ᴴ * rotN nv ħ φ L = 1 := by
  have hX : (∑ k, (nv k : ℂ) • L k)ᴴ = ∑ k, (nv k : ℂ) • L k := by
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hL, Complex.star_def,
      Complex.conj_ofReal]
  have hc : star (-(I * (φ : ℂ) / (ħ : ℂ))) = -(-(I * (φ : ℂ) / (ħ : ℂ))) := by
    simp only [Complex.star_def, map_neg, map_div₀, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  exact exp_unitary_of_herm _ hX _ hc

/-! ## Eqs. (6.33)–(6.34): vector and scalar operators -/

/-- The Levi-Civita symbol `ε_ijk` (Griffiths Problem 4.29), indices `0, 1, 2 ↔ x, y, z`. -/
def levi (i j k : Fin 3) : ℂ :=
  if i = j ∨ j = k ∨ i = k then 0
  else if j.val = (i.val + 1) % 3 then 1 else -1

/-- Griffiths Eq. (6.33): `V̂` is a vector operator for the angular momentum `L̂` if
`[L̂_i, V̂_j] = iħ ∑_k ε_ijk V̂_k`. -/
def IsVectorOp {A : Type*} [Ring A] [Algebra ℂ A] (ħ : ℝ) (L V : Fin 3 → A) : Prop :=
  ∀ i j, ⁅L i, V j⁆ = (I * (ħ : ℂ)) • ∑ k, levi i j k • V k

/-- Griffiths Eq. (6.34): a scalar operator `f̂` commutes with every component of `L̂`,
`[L̂_i, f̂] = 0`. -/
def IsScalarOp {A : Type*} [Ring A] (L : Fin 3 → A) (f : A) : Prop :=
  ∀ i, ⁅L i, f⁆ = 0

/-! ## Problem 6.16: infinitesimal rotation of a vector operator about the `y` axis -/

/-- The matrix `D` of Griffiths Problem 6.16 for a rotation by `δ` about the `y` axis:
`V̂' = D V̂` with `D = [[1, 0, δ],[0, 1, 0],[−δ, 0, 1]]` (up to the second-order remainder). -/
def rotYMat (δ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, (δ : ℂ); 0, 1, 0; -(δ : ℂ), 0, 1]

/-- Griffiths Problem 6.16: starting from Eq. (6.33) for `L̂_y = L̂ 1`, the infinitesimal rotation
`R̂_y(δ) ≈ 1 − (iδ/ħ) L̂_y` transforms a vector operator as `R̂† V̂_i R̂ = ∑_j D_ij V̂_j`
(with `D = rotYMat δ`), up to the explicit second-order term `(δ/ħ)² L̂_y V̂_i L̂_y`. -/
theorem problem6_16 {A : Type*} [Ring A] [Algebra ℂ A] (ħ δ : ℝ) (hħ : ħ ≠ 0)
    (L V : Fin 3 → A) (hV : IsVectorOp ħ L V) (i : Fin 3) :
    (1 + (I * (δ : ℂ) / (ħ : ℂ)) • L 1) * V i * (1 - (I * (δ : ℂ) / (ħ : ℂ)) • L 1)
      = ∑ j, rotYMat δ i j • V j + ((((δ : ℂ) / (ħ : ℂ)) ^ 2)) • (L 1 * V i * L 1) := by
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hK : ∀ i, ⁅L 1, V i⁆ = ∑ j, ((I * (ħ : ℂ)) * levi 1 i j) • V j := by
    intro i
    rw [hV 1 i, Finset.smul_sum]
    simp only [smul_smul]
  rw [conj_expansion_vec (L 1) V _ hK _ i, tsq_eq ħ δ]
  have hI : (I * (δ : ℂ) / (ħ : ℂ)) * (I * (ħ : ℂ)) = -(δ : ℂ) := by
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  fin_cases i <;>
    simp [Fin.sum_univ_three, rotYMat, levi, hI, smul_smul, mul_add, mul_comm, mul_left_comm,
      mul_assoc] <;>
    module

/-! ## Problem 6.17: rotation of angular-momentum eigenstates about `n̂` -/

/-- Ladder coefficient `√(ℓ(ℓ+1) − m(m+1))`: `L̂_+ ψ_{ℓm} = ħ √(ℓ(ℓ+1)−m(m+1)) ψ_{ℓ,m+1}`. -/
def ladderUp (ℓ : ℕ) (m : ℤ) : ℝ := Real.sqrt ((ℓ : ℝ) * (ℓ + 1) - (m : ℝ) * (m + 1))

/-- Ladder coefficient `√(ℓ(ℓ+1) − m(m−1))`: `L̂_− ψ_{ℓm} = ħ √(ℓ(ℓ+1)−m(m−1)) ψ_{ℓ,m−1}`. -/
def ladderDown (ℓ : ℕ) (m : ℤ) : ℝ := Real.sqrt ((ℓ : ℝ) * (ℓ + 1) - (m : ℝ) * (m - 1))

/-- The matrix `D_{m'm}` of Griffiths Problem 6.17 for an infinitesimal rotation
`R̂_n(δ) = 1 − (iδ/ħ) n̂·L̂` about `n̂ = (n_x, n_y, n_z)` acting on `ψ_{nℓm}`:
`D_{mm} = 1 − iδ n_z m`, `D_{m−1,m} = −(iδ/2)(n_x + i n_y)√(ℓ(ℓ+1)−m(m−1))`,
`D_{m+1,m} = −(iδ/2)(n_x − i n_y)√(ℓ(ℓ+1)−m(m+1))`, and `D_{m'm} = 0` otherwise. -/
def rotD (ℓ : ℕ) (nx ny nz δ : ℝ) (m' m : ℤ) : ℂ :=
  if m' = m then 1 - I * (δ : ℂ) * (nz : ℂ) * (m : ℂ)
  else if m' = m - 1 then -(I * (δ : ℂ) / 2) * ((nx : ℂ) + I * (ny : ℂ)) * (ladderDown ℓ m : ℂ)
  else if m' = m + 1 then -(I * (δ : ℂ) / 2) * ((nx : ℂ) - I * (ny : ℂ)) * (ladderUp ℓ m : ℂ)
  else 0

/-- Griffiths Problem 6.17: for an infinitesimal rotation about `n̂`, `R̂_n(δ) ψ_{nℓm} =
∑_{m'} D_{m'm} ψ_{nℓm'}` with the matrix `D` of `rotD`. The angular momentum operators act on
the (abstract) states `ψ_m = ψ_{nℓm}`, `m ∈ {−ℓ, …, ℓ}`, through the standard ladder relations
(`L̂_z ψ_m = mħ ψ_m`, `L̂_± ψ_m = ħ √(…) ψ_{m±1}`, with `L̂_± = L̂_x ± i L̂_y`). -/
theorem problem6_17 {V : Type*} [AddCommGroup V] [Module ℂ V] (ℓ : ℕ) (ħ : ℝ) (hħ : ħ ≠ 0)
    (Lx Ly Lz : V →ₗ[ℂ] V) (ψ : ℤ → V)
    (hz : ∀ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, Lz (ψ m) = ((m : ℂ) * (ħ : ℂ)) • ψ m)
    (hup : ∀ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
      (Lx + I • Ly) (ψ m) = ((ħ : ℂ) * (ladderUp ℓ m : ℂ)) • ψ (m + 1))
    (hdown : ∀ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
      (Lx - I • Ly) (ψ m) = ((ħ : ℂ) * (ladderDown ℓ m : ℂ)) • ψ (m - 1))
    (nx ny nz δ : ℝ) (m : ℤ) (hm : m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ) :
    (1 - (I * (δ : ℂ) / (ħ : ℂ)) • ((nx : ℂ) • Lx + (ny : ℂ) • Ly + (nz : ℂ) • Lz)) (ψ m)
      = ∑ m' ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, rotD ℓ nx ny nz δ m' m • ψ m' := by
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hmI : -(ℓ : ℤ) ≤ m ∧ m ≤ ℓ := Finset.mem_Icc.mp hm
  have hne1 : m + 1 ≠ m := by omega
  have hne2 : m - 1 ≠ m := by omega
  have hne3 : m + 1 ≠ m - 1 := by omega
  have hD0 : rotD ℓ nx ny nz δ m m = 1 - I * (δ : ℂ) * (nz : ℂ) * (m : ℂ) := by
    simp [rotD]
  have hD1 : rotD ℓ nx ny nz δ (m + 1) m
      = -(I * (δ : ℂ) / 2) * ((nx : ℂ) - I * (ny : ℂ)) * (ladderUp ℓ m : ℂ) := by
    rw [rotD, if_neg hne1, if_neg hne3, if_pos rfl]
  have hD2 : rotD ℓ nx ny nz δ (m - 1) m
      = -(I * (δ : ℂ) / 2) * ((nx : ℂ) + I * (ny : ℂ)) * (ladderDown ℓ m : ℂ) := by
    rw [rotD, if_neg hne2, if_pos rfl]
  -- the boundary coefficients vanish outside the multiplet
  have hUp0 : ¬ (m + 1 ∈ Finset.Icc (-(ℓ : ℤ)) ℓ) → ladderUp ℓ m = 0 := by
    intro h
    rw [Finset.mem_Icc] at h
    have hm' : m = (ℓ : ℤ) := by omega
    simp [ladderUp, hm']
  have hDown0 : ¬ (m - 1 ∈ Finset.Icc (-(ℓ : ℤ)) ℓ) → ladderDown ℓ m = 0 := by
    intro h
    rw [Finset.mem_Icc] at h
    have hm' : m = -(ℓ : ℤ) := by omega
    simp only [ladderDown, hm']
    push_cast
    rw [show (ℓ : ℝ) * (ℓ + 1) - (-(ℓ : ℝ)) * (-(ℓ : ℝ) - 1) = 0 by ring, Real.sqrt_zero]
  -- the sum collapses onto the three terms m' = m, m ± 1
  have hsum : ∑ m' ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, rotD ℓ nx ny nz δ m' m • ψ m'
      = rotD ℓ nx ny nz δ m m • ψ m + rotD ℓ nx ny nz δ (m + 1) m • ψ (m + 1)
        + rotD ℓ nx ny nz δ (m - 1) m • ψ (m - 1) := by
    have hpt : ∀ m' : ℤ, rotD ℓ nx ny nz δ m' m • ψ m' =
        (if m' = m then rotD ℓ nx ny nz δ m m • ψ m else 0)
        + ((if m' = m + 1 then rotD ℓ nx ny nz δ (m + 1) m • ψ (m + 1) else 0)
          + (if m' = m - 1 then rotD ℓ nx ny nz δ (m - 1) m • ψ (m - 1) else 0)) := by
      intro m'
      by_cases h0 : m' = m
      · simp [h0, Ne.symm hne1, Ne.symm hne2]
      · by_cases h1 : m' = m + 1
        · simp [h1, hne1, hne3, h0]
        · by_cases h2 : m' = m - 1
          · simp [h2, hne2, Ne.symm hne3, h0]
          · simp [rotD, h0, h1, h2]
    rw [Finset.sum_congr rfl (fun m' _ => hpt m'), Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq']
    have hY : (if m + 1 ∈ Finset.Icc (-(ℓ : ℤ)) ℓ then rotD ℓ nx ny nz δ (m + 1) m • ψ (m + 1)
        else 0) = rotD ℓ nx ny nz δ (m + 1) m • ψ (m + 1) := by
      split_ifs with h
      · rfl
      · rw [hD1, hUp0 h]
        simp
    have hZ : (if m - 1 ∈ Finset.Icc (-(ℓ : ℤ)) ℓ then rotD ℓ nx ny nz δ (m - 1) m • ψ (m - 1)
        else 0) = rotD ℓ nx ny nz δ (m - 1) m • ψ (m - 1) := by
      split_ifs with h
      · rfl
      · rw [hD2, hDown0 h]
        simp
    rw [hY, hZ, if_pos hm, add_assoc]
  -- action of the infinitesimal rotation on ψ_m
  have e1 : ((nx : ℂ) - I * (ny : ℂ)) / 2 + ((nx : ℂ) + I * (ny : ℂ)) / 2 = (nx : ℂ) := by ring
  have e2 : (((nx : ℂ) - I * (ny : ℂ)) / 2 - ((nx : ℂ) + I * (ny : ℂ)) / 2) * I = (ny : ℂ) := by
    linear_combination (-(ny : ℂ)) * Complex.I_sq
  have hlin : ∀ v : V, ((nx : ℂ) • Lx + (ny : ℂ) • Ly) v
      = (((nx : ℂ) - I * (ny : ℂ)) / 2) • (Lx + I • Ly) v
        + (((nx : ℂ) + I * (ny : ℂ)) / 2) • (Lx - I • Ly) v := by
    intro v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
    rw [show (((nx : ℂ) - I * (ny : ℂ)) / 2) • (Lx v + I • Ly v)
        + (((nx : ℂ) + I * (ny : ℂ)) / 2) • (Lx v - I • Ly v)
        = (((nx : ℂ) - I * (ny : ℂ)) / 2 + ((nx : ℂ) + I * (ny : ℂ)) / 2) • Lx v
          + ((((nx : ℂ) - I * (ny : ℂ)) / 2 - ((nx : ℂ) + I * (ny : ℂ)) / 2) * I) • Ly v by
      module, e1, e2]
  have hL : ((nx : ℂ) • Lx + (ny : ℂ) • Ly + (nz : ℂ) • Lz) (ψ m)
      = (((nx : ℂ) - I * (ny : ℂ)) / 2) • ((ħ : ℂ) * (ladderUp ℓ m : ℂ)) • ψ (m + 1)
        + (((nx : ℂ) + I * (ny : ℂ)) / 2) • ((ħ : ℂ) * (ladderDown ℓ m : ℂ)) • ψ (m - 1)
        + ((nz : ℂ) * ((m : ℂ) * (ħ : ℂ))) • ψ m := by
    rw [LinearMap.add_apply, hlin, LinearMap.smul_apply, hup m hm, hdown m hm, hz m hm]
    simp only [smul_smul]
  -- scalar bookkeeping: the factor `−iδ/ħ` cancels the `ħ` of each ladder term
  have s0 : (I * (δ : ℂ) / (ħ : ℂ)) * ((nz : ℂ) * ((m : ℂ) * (ħ : ℂ)))
      = I * (δ : ℂ) * (nz : ℂ) * (m : ℂ) := by
    field_simp
  have s1 : (I * (δ : ℂ) / (ħ : ℂ)) * ((((nx : ℂ) - I * (ny : ℂ)) / 2)
      * ((ħ : ℂ) * (ladderUp ℓ m : ℂ)))
      = (I * (δ : ℂ) / 2) * ((nx : ℂ) - I * (ny : ℂ)) * (ladderUp ℓ m : ℂ) := by
    field_simp
  have s2 : (I * (δ : ℂ) / (ħ : ℂ)) * ((((nx : ℂ) + I * (ny : ℂ)) / 2)
      * ((ħ : ℂ) * (ladderDown ℓ m : ℂ)))
      = (I * (δ : ℂ) / 2) * ((nx : ℂ) + I * (ny : ℂ)) * (ladderDown ℓ m : ℂ) := by
    field_simp
  rw [hsum, hD0, hD1, hD2, LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, hL]
  simp only [smul_add, smul_sub, smul_smul, neg_smul, sub_smul, one_smul]
  rw [s0, s1, s2]
  module

/-! ## Canonical operators: `r̂`, `p̂` and `L̂ = r̂ × p̂` (Eqs. 4.99, 4.122, 6.33–6.38)

We work in an abstract associative `ℂ`-algebra `A` (e.g. operators on a Hilbert space) in which
the canonical commutation relations hold, `[r̂_i, r̂_j] = 0`, `[p̂_i, p̂_j] = 0`,
`[r̂_i, p̂_j] = iħ δ_ij` (Griffiths Eq. 3.xx / 4.xx). The angular momentum is `L̂_i = ∑ ε_ijk r̂_j p̂_k`. -/

section Canonical

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Leibniz rule for the commutator in an associative ring: `[a b, c] = a [b, c] + [a, c] b`. -/
lemma lie_mul_left' (a b c : A) : ⁅a * b, c⁆ = a * ⁅b, c⁆ + ⁅a, c⁆ * b := by
  simp only [Ring.lie_def]; noncomm_ring

/-- Leibniz rule for the commutator in an associative ring: `[a, b c] = [a, b] c + b [a, c]`. -/
lemma lie_mul_right' (a b c : A) : ⁅a, b * c⁆ = ⁅a, b⁆ * c + b * ⁅a, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

/-- Additivity of the commutator in its first slot. -/
lemma add_lie' (a b c : A) : ⁅a + b, c⁆ = ⁅a, c⁆ + ⁅b, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

/-- Additivity of the commutator in its second slot. -/
lemma lie_add' (a b c : A) : ⁅a, b + c⁆ = ⁅a, b⁆ + ⁅a, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

/-- The commutator is `ℂ`-linear in its second slot. -/
lemma lie_smul' (c : ℂ) (a b : A) : ⁅a, c • b⁆ = c • ⁅a, b⁆ := by
  simp only [Ring.lie_def, smul_sub, mul_smul_comm, smul_mul_assoc]

/-- The commutator is `ℂ`-linear in its first slot. -/
lemma smul_lie' (c : ℂ) (a b : A) : ⁅c • a, b⁆ = c • ⁅a, b⁆ := by
  simp only [Ring.lie_def, smul_sub, mul_smul_comm, smul_mul_assoc]

/-- The angular momentum `L̂_i = ∑_{j,k} ε_ijk r̂_j p̂_k` (Griffiths Eq. 4.xx, `L = r × p`). -/
def Lop (r p : Fin 3 → A) (i : Fin 3) : A := ∑ j, ∑ k, levi i j k • (r j * p k)

/-- Commutator of `r̂_j p̂_k` with `r̂_l` from the canonical relations. -/
private lemma comm_rp_r (ħ : ℝ) (r p : Fin 3 → A) (hrr : ∀ i j, ⁅r i, r j⁆ = 0)
    (hrp : ∀ i j, ⁅r i, p j⁆ = if i = j then (I * (ħ : ℂ)) • (1 : A) else 0) (j k l : Fin 3) :
    ⁅r j * p k, r l⁆ = -(if l = k then (I * (ħ : ℂ)) • r j else 0) := by
  have hpr : ⁅p k, r l⁆ = -(if l = k then (I * (ħ : ℂ)) • (1 : A) else 0) := by
    have h := hrp l k
    rw [Ring.lie_def] at h ⊢
    rw [← h, neg_sub]
  rw [lie_mul_left', hrr, hpr]
  split_ifs <;> simp [mul_smul_comm]

/-- Commutator of `r̂_j p̂_k` with `p̂_l` from the canonical relations. -/
private lemma comm_rp_p (ħ : ℝ) (r p : Fin 3 → A) (hpp : ∀ i j, ⁅p i, p j⁆ = 0)
    (hrp : ∀ i j, ⁅r i, p j⁆ = if i = j then (I * (ħ : ℂ)) • (1 : A) else 0) (j k l : Fin 3) :
    ⁅r j * p k, p l⁆ = if j = l then (I * (ħ : ℂ)) • p k else 0 := by
  rw [lie_mul_left', hpp, hrp]
  split_ifs <;> simp [mul_smul_comm]

/-- Griffiths Eqs. (4.99), (6.33): `[L̂_i, r̂_l] = iħ ∑_k ε_ilk r̂_k`, i.e. `r̂` is a vector
operator for `L̂`. -/
theorem lop_comm_r (ħ : ℝ) (r p : Fin 3 → A) (hrr : ∀ i j, ⁅r i, r j⁆ = 0)
    (hrp : ∀ i j, ⁅r i, p j⁆ = if i = j then (I * (ħ : ℂ)) • (1 : A) else 0) (i l : Fin 3) :
    ⁅Lop r p i, r l⁆ = (I * (ħ : ℂ)) • ∑ k, levi i l k • r k := by
  fin_cases i <;> fin_cases l <;>
    simp only [Lop, Fin.sum_univ_three, add_lie', lie_add', lie_smul', smul_lie', comm_rp_r ħ r p hrr hrp] <;>
    simp [levi, smul_smul, smul_neg, smul_add, smul_ite] <;>
    module

/-- Griffiths Eqs. (4.122), (6.33): `[L̂_i, p̂_l] = iħ ∑_k ε_ilk p̂_k`. -/
theorem lop_comm_p (ħ : ℝ) (r p : Fin 3 → A) (hpp : ∀ i j, ⁅p i, p j⁆ = 0)
    (hrp : ∀ i j, ⁅r i, p j⁆ = if i = j then (I * (ħ : ℂ)) • (1 : A) else 0) (i l : Fin 3) :
    ⁅Lop r p i, p l⁆ = (I * (ħ : ℂ)) • ∑ k, levi i l k • p k := by
  fin_cases i <;> fin_cases l <;>
    simp only [Lop, Fin.sum_univ_three, add_lie', lie_add', lie_smul', smul_lie', comm_rp_p ħ r p hpp hrp] <;>
    simp [levi, smul_smul, smul_neg, smul_add, smul_ite] <;>
    module

/-- Griffiths Eq. (4.122) / Section 6.5: `[L̂_i, L̂_j] = iħ ∑_k ε_ijk L̂_k`. -/
theorem lop_comm_LL (ħ : ℝ) (r p : Fin 3 → A) (hrr : ∀ i j, ⁅r i, r j⁆ = 0)
    (hpp : ∀ i j, ⁅p i, p j⁆ = 0)
    (hrp : ∀ i j, ⁅r i, p j⁆ = if i = j then (I * (ħ : ℂ)) • (1 : A) else 0) (i j : Fin 3) :
    ⁅Lop r p i, Lop r p j⁆ = (I * (ħ : ℂ)) • ∑ k, levi i j k • Lop r p k := by
  rw [show Lop r p j = ∑ a, ∑ b, levi j a b • (r a * p b) from rfl]
  simp only [Fin.sum_univ_three, lie_add', lie_smul', lie_mul_right',
    lop_comm_r ħ r p hrr hrp, lop_comm_p ħ r p hpp hrp]
  fin_cases i <;> fin_cases j <;> simp [Lop, Fin.sum_univ_three, levi, smul_smul, smul_add,
    smul_neg, smul_ite] <;> module

/-- Generic Casimir lemma: if `X̂` transforms as a vector operator for `L̂`, then `L̂_i` commutes
with `∑_k X̂_k X̂_k`. Applied to `X̂ = r̂`, `p̂`, `L̂` (Table 6.1: `r̂·r̂`, `p̂·p̂`, `L̂·L̂` are
scalars). -/
theorem casimir_comm_zero (ħ : ℝ) (L X : Fin 3 → A)
    (hX : ∀ i k, ⁅L i, X k⁆ = (I * (ħ : ℂ)) • ∑ m, levi i k m • X m) (i : Fin 3) :
    ⁅L i, ∑ k, X k * X k⁆ = 0 := by
  simp only [Fin.sum_univ_three, lie_add', lie_mul_right', hX]
  fin_cases i <;> simp [levi, smul_add, smul_smul, smul_neg, smul_ite, Fin.sum_univ_three] <;>
    module

/-- Table 6.1 / Eq. (6.34): `r̂·r̂` is a scalar operator, `[L̂_i, r̂·r̂] = 0`. -/
theorem rdotr_scalar (ħ : ℝ) (r p : Fin 3 → A) (hrr : ∀ i j, ⁅r i, r j⁆ = 0)
    (hrp : ∀ i j, ⁅r i, p j⁆ = if i = j then (I * (ħ : ℂ)) • (1 : A) else 0) :
    IsScalarOp (Lop r p) (∑ k, r k * r k) :=
  fun i => casimir_comm_zero ħ (Lop r p) r (fun i k => lop_comm_r ħ r p hrr hrp i k) i

/-- Table 6.1 / Eq. (6.34): `p̂·p̂` is a scalar operator, `[L̂_i, p̂·p̂] = 0`. -/
theorem pdotp_scalar (ħ : ℝ) (r p : Fin 3 → A) (hpp : ∀ i j, ⁅p i, p j⁆ = 0)
    (hrp : ∀ i j, ⁅r i, p j⁆ = if i = j then (I * (ħ : ℂ)) • (1 : A) else 0) :
    IsScalarOp (Lop r p) (∑ k, p k * p k) :=
  fun i => casimir_comm_zero ħ (Lop r p) p (fun i k => lop_comm_p ħ r p hpp hrp i k) i

/-- Table 6.1 / Eq. (6.38)-type statement: `L̂·L̂` is a scalar operator, `[L̂_i, L̂·L̂] = 0`. -/
theorem LdotL_scalar (ħ : ℝ) (r p : Fin 3 → A) (hrr : ∀ i j, ⁅r i, r j⁆ = 0)
    (hpp : ∀ i j, ⁅p i, p j⁆ = 0)
    (hrp : ∀ i j, ⁅r i, p j⁆ = if i = j then (I * (ħ : ℂ)) • (1 : A) else 0) :
    IsScalarOp (Lop r p) (∑ k, Lop r p k * Lop r p k) :=
  fun i => casimir_comm_zero ħ (Lop r p) (Lop r p)
    (fun i k => lop_comm_LL ħ r p hrr hpp hrp i k) i

/-- Griffiths Eq. (6.33)–(6.38) context: if `[H, L̂_k] = 0` for all `k`, then `H` commutes with
`L̂·L̂` (the first relation of Eq. 6.38). -/
theorem comm_H_LdotL (H : A) (L : Fin 3 → A) (hH : ∀ k, ⁅H, L k⁆ = 0) :
    ⁅H, ∑ k, L k * L k⁆ = 0 := by
  simp only [Fin.sum_univ_three, lie_add', lie_mul_right', hH, mul_zero, zero_mul, add_zero]

end Canonical

/-! ## Rotational invariance and conservation (Eqs. 6.35–6.38) -/

/-- `⁅x, y⁆ = 0` is the same as `x` and `y` commuting. -/
lemma commute_of_lie_zero {A : Type*} [Ring A] {x y : A} (h : ⁅x, y⁆ = 0) : Commute x y := by
  rw [Ring.lie_def] at h
  exact sub_eq_zero.mp h

/-- Griffiths Eq. (6.35): if `H` commutes with the generators `L̂_k`, it commutes with every
finite rotation `R̂_n(φ) = exp[−(iφ/ħ) n̂·L̂]` (Eq. 6.32). -/
theorem eq635_rotN {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    (L : Fin 3 → Matrix ι ι ℂ) (hH : ∀ k, Commute H (L k)) (nv : Fin 3 → ℝ) (ħ φ : ℝ) :
    Commute H (rotN nv ħ φ L) := by
  unfold rotN
  have hsum : Commute H (∑ k, (nv k : ℂ) • L k) :=
    Commute.sum_right _ _ _ (fun k _ => (hH k).smul_right _)
  exact (hsum.smul_right _).exp_right

/-- Griffiths Eq. (6.35) ⟹ Eq. (6.36) (infinitesimal form): if `H` commutes with the infinitesimal
rotations `R̂_n(δ) ≈ 1 − (iδ/ħ) n̂·L̂` for some `δ ≠ 0`, then `H` commutes with the generator
`n̂·L̂`; for `n̂ = ê_k` this gives `[H, L̂_k] = 0` (Eq. 6.36). -/
theorem eq636_of_infinitesimal {A : Type*} [Ring A] [Algebra ℂ A] (ħ : ℝ) (hħ : ħ ≠ 0)
    (H X : A) (hR : ∀ δ : ℝ, δ ≠ 0 → Commute H (1 - (I * (δ : ℂ) / (ħ : ℂ)) • X)) :
    Commute H X := by
  have hc : I * (ħ : ℂ) / (ħ : ℂ) = I := by
    have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    field_simp
  have h1 := hR ħ hħ
  rw [hc] at h1
  have h2 : Commute H (I • X) := by
    have := (Commute.one_right H).sub_right h1
    simpa using this
  have h3 := h2.smul_right I⁻¹
  rwa [inv_smul_smul₀ Complex.I_ne_zero] at h3

/-- The labelling of Griffiths Eq. (6.38) (display after it): `ψ` is a simultaneous eigenstate of
`Ĥ` (energy `E`), `L̂_z` (eigenvalue `mħ`) and `L̂²` (eigenvalue `ℓ(ℓ+1)ħ²`), written `ψ_{nℓm}`.
Statement only: the completeness of `(n, ℓ, m)` for bound states (footnote 19) is not formalised. -/
def IsNLMEigenstate {V : Type*} [AddCommGroup V] [Module ℂ V] (ħ E : ℝ) (ℓ m : ℕ)
    (H Lz L2 : V →ₗ[ℂ] V) (ψ : V) : Prop :=
  H ψ = (E : ℂ) • ψ ∧ Lz ψ = ((m : ℂ) * (ħ : ℂ)) • ψ ∧
    L2 ψ = ((ℓ : ℂ) * ((ℓ : ℂ) + 1) * (ħ : ℂ) ^ 2) • ψ

/-- Griffiths Eq. (6.36): `[H, L̂·L̂] = 0` and `[H, L̂_k] = 0` imply the first relation of
Eq. (6.38), `[H, L̂²] = 0`, where `L̂² = ∑_k L̂_k L̂_k`. -/
theorem eq638_H_L2 {A : Type*} [Ring A] [Algebra ℂ A] (H : A) (L : Fin 3 → A) (hH : ∀ k, ⁅H, L k⁆ = 0) :
    ⁅H, ∑ k, L k * L k⁆ = 0 :=
  comm_H_LdotL H L hH

/-- Griffiths Eq. (6.38), third relation: `[L̂_z, L̂²] = 0` (in the canonical algebra). -/
theorem eq638_Lz_L2 {A : Type*} [Ring A] [Algebra ℂ A] (ħ : ℝ) (r p : Fin 3 → A)
    (hrr : ∀ i j, ⁅r i, r j⁆ = 0) (hpp : ∀ i j, ⁅p i, p j⁆ = 0)
    (hrp : ∀ i j, ⁅r i, p j⁆ = if i = j then (I * (ħ : ℂ)) • (1 : A) else 0) :
    ⁅Lop r p 2, ∑ k, Lop r p k * Lop r p k⁆ = 0 :=
  LdotL_scalar ħ r p hrr hpp hrp 2

/-- Griffiths Eq. (6.37) (Ehrenfest): for a Hamiltonian commuting with the (time-independent)
observable `L̂`, `d⟨L̂⟩/dt = (i/ħ)⟨[Ĥ, L̂]⟩ = 0`, so `⟨L̂⟩` is constant in time. Here `Ĥ` is a
bounded Hermitian Hamiltonian on a complex Hilbert space generating the evolution `ψ(t)`
(Core `Quantum.SolvesSchrodinger`). -/
theorem eq637_conserved {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    {ħ : ℝ} {Ham : Hs →L[ℂ] Hs} (hH : Quantum.IsHermitian (Ham : Hs →ₗ[ℂ] Hs))
    {ψ : ℝ → Hs} (hψ : Quantum.SolvesSchrodinger ħ Ham ψ) (Lc : Hs →L[ℂ] Hs)
    (hcomm : ⁅Ham, Lc⁆ = 0) :
    (∀ s, HasDerivAt (fun u => Quantum.expect (Lc : Hs →ₗ[ℂ] Hs) (ψ u)) 0 s) ∧
      ∀ s t : ℝ, Quantum.expect (Lc : Hs →ₗ[ℂ] Hs) (ψ s)
        = Quantum.expect (Lc : Hs →ₗ[ℂ] Hs) (ψ t) := by
  have hd : ∀ s, HasDerivAt (fun u => Quantum.expect (Lc : Hs →ₗ[ℂ] Hs) (ψ u)) 0 s := by
    intro s
    have h := Quantum.ehrenfest hH hψ Lc s
    rw [hcomm] at h
    simpa [Quantum.expect] using h
  refine ⟨hd, ?_⟩
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)

/-- Griffiths Eqs. (6.35)–(6.38) for a central potential: a Hamiltonian
`Ĥ = p̂·p̂/2m + ∑_j c_j (r̂·r̂)^j` (a potential that is a polynomial in `r²`; a general `V(r)`
needs functional calculus and is not formalised here) commutes with each `L̂_i`. -/
theorem central_poly_comm_L {A : Type*} [Ring A] [Algebra ℂ A] (ħ mass : ℝ)
    (r p : Fin 3 → A) (hrr : ∀ i j, ⁅r i, r j⁆ = 0) (hpp : ∀ i j, ⁅p i, p j⁆ = 0)
    (hrp : ∀ i j, ⁅r i, p j⁆ = if i = j then (I * (ħ : ℂ)) • (1 : A) else 0)
    (n : ℕ) (c : ℕ → ℂ) (i : Fin 3) :
    Commute ((1 / (2 * (mass : ℂ))) • ∑ k, p k * p k
        + ∑ j ∈ Finset.range n, c j • (∑ k, r k * r k) ^ j) (Lop r p i) := by
  have hR : Commute (Lop r p i) (∑ k, r k * r k) :=
    commute_of_lie_zero (rdotr_scalar ħ r p hrr hrp i)
  have hP : Commute (Lop r p i) (∑ k, p k * p k) :=
    commute_of_lie_zero (pdotp_scalar ħ r p hpp hrp i)
  have hsum : Commute (Lop r p i) (∑ j ∈ Finset.range n, c j • (∑ k, r k * r k) ^ j) :=
    Commute.sum_right _ _ _ (fun j _ => ((hR.pow_right j).smul_right _))
  exact (((hP.smul_right _).add_right hsum)).symm

/-- Griffiths Eq. (6.33): the position, momentum and angular momentum operators are vector
operators, `r̂`, `p̂` and `L̂ = r̂ × p̂` (Table 6.1, the three commutators quoted after it). -/
theorem vectorOp_r {A : Type*} [Ring A] [Algebra ℂ A] (ħ : ℝ) (r p : Fin 3 → A)
    (hrr : ∀ i j, ⁅r i, r j⁆ = 0) (hrp : ∀ i j, ⁅r i, p j⁆ = if i = j then (I * (ħ : ℂ)) • (1 : A) else 0) :
    IsVectorOp ħ (Lop r p) r :=
  fun i j => lop_comm_r ħ r p hrr hrp i j

theorem vectorOp_p {A : Type*} [Ring A] [Algebra ℂ A] (ħ : ℝ) (r p : Fin 3 → A)
    (hpp : ∀ i j, ⁅p i, p j⁆ = 0) (hrp : ∀ i j, ⁅r i, p j⁆ = if i = j then (I * (ħ : ℂ)) • (1 : A) else 0) :
    IsVectorOp ħ (Lop r p) p :=
  fun i j => lop_comm_p ħ r p hpp hrp i j

theorem vectorOp_L {A : Type*} [Ring A] [Algebra ℂ A] (ħ : ℝ) (r p : Fin 3 → A)
    (hrr : ∀ i j, ⁅r i, r j⁆ = 0) (hpp : ∀ i j, ⁅p i, p j⁆ = 0)
    (hrp : ∀ i j, ⁅r i, p j⁆ = if i = j then (I * (ħ : ℂ)) • (1 : A) else 0) :
    IsVectorOp ħ (Lop r p) (Lop r p) :=
  fun i j => lop_comm_LL ħ r p hrr hpp hrp i j

end Griffiths.Ch6
