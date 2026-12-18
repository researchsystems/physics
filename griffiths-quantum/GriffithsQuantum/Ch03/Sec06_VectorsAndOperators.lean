import Mathlib
import GriffithsQuantum.Core.Hilbert

/-!
# Griffiths & Schroeter §3.6 "Vectors and Operators"

Formalisation of Section 3.6 of *Introduction to Quantum Mechanics* (3rd ed.), together with
Problems 3.23–3.30 (the problems printed in that section; the "Further Problems" of Chapter 3
are outside this unit).

* §3.6.1 *Bases in Hilbert space*: the expansion of a state in an orthonormal basis (Eq. (3.82)),
  matrix elements of an operator (Eqs. (3.83)–(3.86)), the completeness relations (Eqs. (3.93),
  (3.94)), the projection operator (Eq. (3.91)), the position-space and momentum-space wave
  functions as components of `|S(t)⟩` (Eqs. (3.77)–(3.80)), the two-level system of Example 3.8.
* §3.6.2 *Dirac notation*: bras and kets as linear functionals; the matrix form of
  `⟨β|α⟩` (Eqs. (3.89)–(3.90)); operator actions, sums, products (Eqs. (3.97)–(3.99)); the
  exponential, geometric and logarithmic series of operators (Eqs. (3.100)–(3.102)); the product
  rule for operator-valued functions (Eq. (3.105)); the continuum completeness relations
  (Eqs. (3.95), (3.96), (3.106), (3.107)).
* §3.6.3 *Changing bases in Dirac notation*: the position and momentum operators in position and
  momentum space (Eqs. (3.109), (3.110)), Examples 3.9 and 3.10.

Conventions. The inner product `⟪f, g⟫_ℂ` of Mathlib is conjugate-linear in the first slot, as is
Griffiths' `⟨f|g⟩`. Kets are elements of a complex inner product space `H`; operators are
`H →ₗ[ℂ] H`. Finite orthonormal bases are `OrthonormalBasis ι ℂ H` with `ι` finite (the
infinite-dimensional continuum relations are stated as explicit propositions, see below).
Physical constants `ħ`, `m` are real numbers with `ħ ≠ 0`. Wave functions are `ℝ → ℂ`.

Not formalised as theorems (see the individual docstrings): the Dirac-delta normalisation
Eq. (3.95) (a distributional identity, informal remark only, see `diracOrthonormality_remark`),
the continuum resolution of the identity Eq. (3.106) (recorded as the weak matrix-element form
`WeakParseval`, statement only), and the Fourier-inversion form of Eq. (3.80) (statement only).
-/

noncomputable section

open Complex MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Griffiths.Ch3

/-! ### §3.6.1 — Kets, bras and the projector `|u⟩⟨v|` -/

section Kets

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator `|u⟩⟨v|` (Griffiths §3.6.2, used in Eq. (3.91)): it sends a vector `w` to
`⟨v|w⟩ |u⟩`. -/
def ketBra (u v : H) : H →ₗ[ℂ] H :=
  LinearMap.smulRight (innerSL ℂ v : H →L[ℂ] ℂ).toLinearMap u

@[simp] theorem ketBra_apply (u v w : H) : ketBra u v w = ⟪v, w⟫_ℂ • u := rfl

/-- Griffiths Eq. (3.91): the projection operator `P̂ ≡ |α⟩⟨α|` onto the one-dimensional subspace
spanned by a normalised `|α⟩`; it acts as `P̂|β⟩ = ⟨α|β⟩ |α⟩`. -/
def projector (α : H) : H →ₗ[ℂ] H := ketBra α α

/-- Griffiths Eq. (3.94), the expansion of a vector in an orthonormal basis:
`|α⟩ = ∑ₙ ⟨eₙ|α⟩ |eₙ⟩` (Eq. (3.82) with `aₙ = ⟨eₙ|α⟩`). -/
theorem expansion_in_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) (α : H) :
    ∑ n, ⟪b n, α⟫_ℂ • b n = α :=
  b.sum_repr' α

/-- Griffiths Eq. (3.94) for an infinite (Hilbert) orthonormal basis: the expansion
`|α⟩ = ∑ₙ ⟨eₙ|α⟩ |eₙ⟩` converges (unconditionally) in norm. -/
theorem expansion_in_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H) (α : H) :
    HasSum (fun n => ⟪b n, α⟫_ℂ • b n) α := by
  simpa [HilbertBasis.repr_apply_apply] using b.hasSum_repr α

/-- Griffiths Eq. (3.84)–(3.85) consequence, the discrete resolution of the identity inside an
inner product (Parseval form of Eq. (3.93) for an infinite basis):
`⟨β|α⟩ = ∑ₙ ⟨β|eₙ⟩⟨eₙ|α⟩`, as a convergent series. -/
theorem inner_resolution_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H) (β α : H) :
    HasSum (fun n => ⟪β, b n⟫_ℂ * ⟪b n, α⟫_ℂ) ⟪β, α⟫_ℂ := by
  have h := (innerSL ℂ β).hasSum (expansion_in_hilbertBasis b α)
  have e : (fun n => (innerSL ℂ β) (⟪b n, α⟫_ℂ • b n)) =
      fun n => ⟪β, b n⟫_ℂ * ⟪b n, α⟫_ℂ := by
    funext n
    rw [innerSL_apply_apply, inner_smul_right, mul_comm]
  rw [e, innerSL_apply_apply] at h
  exact h

/-- Griffiths Eq. (3.93), completeness of a finite orthonormal basis: `∑ₙ |eₙ⟩⟨eₙ| = 1̂`. -/
theorem sum_ketBra_eq_one {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) :
    ∑ n, ketBra (b n) (b n) = LinearMap.id := by
  ext w
  simp only [LinearMap.sum_apply, ketBra_apply, LinearMap.id_apply]
  exact b.sum_repr' w

/-- Griffiths Eq. (3.83): the matrix elements `Qₘₙ = ⟨eₘ|Q̂|eₙ⟩` of an operator in a basis `e`. -/
def matrixElem {ι : Type*} (e : ι → H) (Q : H →ₗ[ℂ] H) (m n : ι) : ℂ :=
  ⟪e m, Q (e n)⟫_ℂ

/-- Griffiths Eqs. (3.84)–(3.86): if `|β⟩ = Q̂|α⟩`, then the components satisfy
`bₘ = ∑ₙ Qₘₙ aₙ`, with `aₙ = ⟨eₙ|α⟩` and `bₘ = ⟨eₘ|β⟩`. -/
theorem components_transform {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (Q : H →ₗ[ℂ] H) (α : H) (m : ι) :
    ⟪b m, Q α⟫_ℂ = ∑ n, matrixElem (⇑b) Q m n * ⟪b n, α⟫_ℂ := by
  conv_lhs => rw [← b.sum_repr' α]
  simp [map_sum, map_smul, matrixElem, mul_comm]

/-- Griffiths Eqs. (3.89)–(3.90): in a column-vector representation, `⟨β|α⟩` is the matrix product
`b₁* a₁ + ⋯ + bₙ* aₙ` (the bra `⟨β|` is the row `(b₁* … bₙ*)`). -/
theorem inner_eq_bra_ket {N : ℕ} (β α : EuclideanSpace ℂ (Fin N)) :
    ⟪β, α⟫_ℂ = ∑ i, (starRingEnd ℂ) (β i) * α i := by
  simp [PiLp.inner_apply, mul_comm]

/-- Griffiths Eq. (3.98): the sum of operators acts as `(Q̂ + R̂)|α⟩ = Q̂|α⟩ + R̂|α⟩`.
(The action `Q̂|α⟩ = |β⟩` of Eq. (3.97) is the meaning of `Q α` itself.) -/
theorem operator_add_apply (Q R : H →ₗ[ℂ] H) (α : H) :
    (Q + R) α = Q α + R α := rfl

/-- Griffiths Eq. (3.99): `(Q̂ R̂)|α⟩ = Q̂ (R̂|α⟩)`. -/
theorem operator_mul_apply (Q R : H →ₗ[ℂ] H) (α : H) :
    (Q * R) α = Q (R α) := rfl

end Kets

/-! ### §3.6.2 — Series of operators (Eqs. (3.100)–(3.102)) and the product rule (Eq. (3.105)) -/

section Series

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- Griffiths Eq. (3.100): `e^Q̂ = 1 + Q̂ + Q̂²/2! + Q̂³/3! + ⋯`, as the power series. -/
theorem exp_operator_series (Q : A) :
    NormedSpace.exp Q = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • Q ^ n := by
  have h := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := A)) Q
  simpa using h

omit [NormedAlgebra ℂ A] in
/-- Griffiths Eq. (3.101): `1/(1 - Q̂) = 1 + Q̂ + Q̂² + ⋯` whenever `‖Q̂‖ < 1`
(`Ring.inverse` is the multiplicative inverse in the Banach algebra `A`). -/
theorem inverse_one_sub_operator_series (Q : A) (h : ‖Q‖ < 1) :
    Ring.inverse (1 - Q) = ∑' n : ℕ, Q ^ n :=
  (geom_series_eq_inverse Q h).symm

/-- Griffiths Eq. (3.102): the power series `ln(1 + Q̂) = Q̂ - Q̂²/2 + Q̂³/3 - ⋯`. -/
def opLogSeries (Q : A) : A :=
  ∑' n : ℕ, (((-1 : ℂ) ^ n) / ((n : ℂ) + 1)) • Q ^ (n + 1)

/-- Griffiths Eq. (3.102) for a scalar (complex) argument: for `‖z‖ < 1` the operator series of
`opLogSeries` evaluated in `A = ℂ` equals the principal logarithm `log(1 + z)`. This is the
statement that the series in Eq. (3.102) really is `ln(1 + Q̂)`. -/
theorem opLogSeries_complex {z : ℂ} (hz : ‖z‖ < 1) : opLogSeries z = Complex.log (1 + z) := by
  have h := Complex.hasSum_taylorSeries_log hz
  -- reindex: the complex Taylor series starts at `n = 0` with a vanishing term
  have h' : HasSum (fun n : ℕ => ((-1 : ℂ) ^ n / ((n : ℂ) + 1)) * z ^ (n + 1))
      (Complex.log (1 + z)) := by
    have := (hasSum_nat_add_iff' 1).mpr h
    convert this using 1
    · funext n
      simp only [Nat.cast_add, Nat.cast_one]
      rw [pow_succ, pow_succ]
      field_simp
      ring
    · simp
  unfold opLogSeries
  rw [← h'.tsum_eq]
  exact tsum_congr fun n => by simp [smul_eq_mul]

/-- Griffiths Eq. (3.102) for a real scalar argument: for real `|x| < 1` the scalar series
`∑ (-1)^n x^(n+1)/(n+1)` converges to the real logarithm `ln(1 + x)`. -/
theorem logSeries_real_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) * x ^ (n + 1)) (Real.log (1 + x)) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by simpa [abs_neg] using hx)
  have h2 := h.neg
  convert h2 using 1
  · funext n
    have : (-x) ^ (n + 1) = (-1) ^ (n + 1) * x ^ (n + 1) := by rw [← mul_pow]; ring
    rw [this]
    ring
  · rw [show (1 : ℝ) + x = 1 - (-x) by ring]
    ring

/-- Griffiths Eq. (3.105): the product rule for an operator-valued function of a real parameter
(`d/dλ [Â(λ) B̂(λ)] = Â′(λ) B̂(λ) + Â(λ) B̂′(λ)`); the order of the factors must be respected. -/
theorem operator_product_rule {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] (f g : ℝ → 𝔹)
    (t : ℝ) (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv (fun s => f s * g s) t = deriv f t * g t + f t * deriv g t := by
  exact (hf.hasDerivAt.mul hg.hasDerivAt).deriv

end Series

/-! ### Example 3.8: a two-level system -/

section TwoLevel

/-- The two-level Hamiltonian `H = [[h, g], [g, h]]` of Griffiths Example 3.8 (matrix in the basis
`|1⟩ = (1, 0)ᵀ`, `|2⟩ = (0, 1)ᵀ`). -/
def twoLevelH (g h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(h : ℂ), (g : ℂ); (g : ℂ), (h : ℂ)]

/-- Griffiths Example 3.8: the state that starts in `|1⟩` at `t = 0`,
`|S(t)⟩ = e^{-iht/ħ} (cos(gt/ħ), -i sin(gt/ħ))ᵀ`. -/
def twoLevelState (ħ g h : ℝ) (t : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (-I * h * t / ħ) * (Real.cos (g * t / ħ) : ℂ),
    Complex.exp (-I * h * t / ħ) * (-I * (Real.sin (g * t / ħ) : ℂ))]

/-- The normalised stationary state `|s₊⟩ = (1/√2) (1, 1)ᵀ` of Example 3.8. -/
def sPlus : Fin 2 → ℂ := ![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)]

/-- The normalised stationary state `|s₋⟩ = (1/√2) (1, -1)ᵀ` of Example 3.8. -/
def sMinus : Fin 2 → ℂ := ![1 / (Real.sqrt 2 : ℂ), -(1 / (Real.sqrt 2 : ℂ))]

/-- Griffiths Example 3.8: `|s₊⟩` is an eigenvector of `H` with eigenvalue `h + g`. -/
theorem twoLevelH_sPlus (g h : ℝ) :
    (twoLevelH g h).mulVec sPlus = ((h + g : ℝ) : ℂ) • sPlus := by
  ext i
  fin_cases i <;> simp [sPlus, twoLevelH, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Griffiths Example 3.8: `|s₋⟩` is an eigenvector of `H` with eigenvalue `h - g`. -/
theorem twoLevelH_sMinus (g h : ℝ) :
    (twoLevelH g h).mulVec sMinus = ((h - g : ℝ) : ℂ) • sMinus := by
  ext i
  fin_cases i <;> simp [sMinus, twoLevelH, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Griffiths Example 3.8, the initial condition: `|S(0)⟩ = |1⟩ = (|s₊⟩ + |s₋⟩)/√2`. -/
theorem twoLevelState_zero (ħ g h : ℝ) :
    twoLevelState ħ g h 0 = ![1, 0] := by
  ext i
  fin_cases i <;> simp [twoLevelState]

/-- Griffiths Example 3.8, the expansion in stationary states:
`|S(t)⟩ = (1/√2)[e^{-i(h+g)t/ħ} |s₊⟩ + e^{-i(h-g)t/ħ} |s₋⟩]`. -/
theorem twoLevelState_expansion (ħ g h : ℝ) (hħ : ħ ≠ 0) (t : ℝ) :
    twoLevelState ħ g h t =
      (1 / (Real.sqrt 2 : ℂ)) •
        (Complex.exp (-I * ((h + g : ℝ) : ℂ) * t / ħ) • sPlus +
          Complex.exp (-I * ((h - g : ℝ) : ℂ) * t / ħ) • sMinus) := by
  have hexp : ∀ a : ℝ, Complex.exp (a * I) = (Real.cos a : ℂ) + (Real.sin a : ℂ) * I := by
    intro a
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hA : Complex.exp (-I * ((h + g : ℝ) : ℂ) * t / ħ) =
      Complex.exp (-I * h * t / ħ) * ((Real.cos (g * t / ħ) : ℂ) - (Real.sin (g * t / ħ) : ℂ) * I) := by
    have e : -I * ((h + g : ℝ) : ℂ) * t / ħ = -I * h * t / ħ + ((-(g * t / ħ) : ℝ) : ℂ) * I := by
      push_cast; field_simp; try ring
    rw [e, Complex.exp_add, hexp, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hB : Complex.exp (-I * ((h - g : ℝ) : ℂ) * t / ħ) =
      Complex.exp (-I * h * t / ħ) * ((Real.cos (g * t / ħ) : ℂ) + (Real.sin (g * t / ħ) : ℂ) * I) := by
    have e : -I * ((h - g : ℝ) : ℂ) * t / ħ = -I * h * t / ħ + ((g * t / ħ : ℝ) : ℂ) * I := by
      push_cast; field_simp; try ring
    rw [e, Complex.exp_add, hexp]
    try (push_cast; ring)
  have hinv : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, ← sq, hs2]
  rw [hA, hB]
  ext i
  fin_cases i
  · simp only [twoLevelState, sPlus, sMinus, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Fin.zero_eta]
    linear_combination (-2 * Complex.exp (-I * h * t / ħ) * (Real.cos (g * t / ħ) : ℂ)) * hinv
  · simp only [twoLevelState, sPlus, sMinus, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
    linear_combination (2 * I * (Real.sin (g * t / ħ) : ℂ) * Complex.exp (-I * h * t / ħ)) * hinv

/-- Griffiths Eq. (3.87) (the time-dependent Schrödinger equation `iħ d|S⟩/dt = Ĥ|S⟩`) for the
two-level system: `iħ dS_i/dt = (H S)_i` for each component `i`. -/
theorem twoLevelState_schrodinger (ħ g h : ℝ) (hħ : ħ ≠ 0) (t : ℝ) (i : Fin 2) :
    I * ħ * deriv (fun s => twoLevelState ħ g h s i) t =
      (twoLevelH g h).mulVec (twoLevelState ħ g h t) i := by
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  -- the exponential factor e^{-iht/ħ}, as a function of a real variable
  have hE : HasDerivAt (fun s : ℝ => Complex.exp (-I * h * s / ħ))
      (Complex.exp (-I * h * t / ħ) * (-I * h / ħ)) t := by
    have h1 : HasDerivAt (fun w : ℂ => Complex.exp ((-I * h / ħ) * w))
        (Complex.exp ((-I * h / ħ) * (t : ℂ)) * (-I * h / ħ)) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_mul (-I * h / ħ)).cexp
    have h2 := h1.comp_ofReal
    convert h2 using 2
    · ring_nf
    · ring_nf
  -- cos(gs/ħ) and sin(gs/ħ) as functions of a real variable
  have hC : HasDerivAt (fun s : ℝ => (Real.cos (g * s / ħ) : ℂ))
      ((-Real.sin (g * t / ħ) * (g / ħ) : ℝ) : ℂ) t := by
    have h1 : HasDerivAt (fun s : ℝ => Real.cos (g * s / ħ))
        (-Real.sin (g * t / ħ) * (g / ħ)) t := by
      have := (((hasDerivAt_id t).const_mul g).div_const ħ).cos
      simpa [mul_comm, mul_one, mul_div_assoc] using this
    exact h1.ofReal_comp
  have hS : HasDerivAt (fun s : ℝ => (Real.sin (g * s / ħ) : ℂ))
      ((Real.cos (g * t / ħ) * (g / ħ) : ℝ) : ℂ) t := by
    have h1 : HasDerivAt (fun s : ℝ => Real.sin (g * s / ħ))
        (Real.cos (g * t / ħ) * (g / ħ)) t := by
      have := (((hasDerivAt_id t).const_mul g).div_const ħ).sin
      simpa [mul_comm, mul_one, mul_div_assoc] using this
    exact h1.ofReal_comp
  fin_cases i
  · show I * ħ * deriv (fun s => twoLevelState ħ g h s 0) t =
      (twoLevelH g h).mulVec (twoLevelState ħ g h t) 0
    have hd : HasDerivAt (fun s : ℝ => twoLevelState ħ g h s 0)
        (Complex.exp (-I * h * t / ħ) * (-I * h / ħ) * (Real.cos (g * t / ħ) : ℂ) +
          Complex.exp (-I * h * t / ħ) * ((-Real.sin (g * t / ħ) * (g / ħ) : ℝ) : ℂ)) t := by
      have := hE.mul hC
      convert this using 1
      funext s
      simp [twoLevelState]
    rw [hd.deriv]
    simp [twoLevelH, Matrix.mulVec, dotProduct, twoLevelState, Fin.sum_univ_two]
    field_simp
    ring_nf
    simp [Complex.I_sq]
    try ring
  · show I * ħ * deriv (fun s => twoLevelState ħ g h s 1) t =
      (twoLevelH g h).mulVec (twoLevelState ħ g h t) 1
    have hd : HasDerivAt (fun s : ℝ => twoLevelState ħ g h s 1)
        (Complex.exp (-I * h * t / ħ) * (-I * h / ħ) * (-I * (Real.sin (g * t / ħ) : ℂ)) +
          Complex.exp (-I * h * t / ħ) * (-I * ((Real.cos (g * t / ħ) * (g / ħ) : ℝ) : ℂ))) t := by
      have := hE.mul (hS.const_mul (-I))
      convert this using 1
      funext s
      simp [twoLevelState]
    rw [hd.deriv]
    simp [twoLevelH, Matrix.mulVec, dotProduct, twoLevelState, Fin.sum_univ_two]
    field_simp
    ring_nf
    simp [Complex.I_sq]
    try ring

end TwoLevel

/-! ### §3.6.3 — Changing bases in Dirac notation (Eqs. (3.77)–(3.80), (3.95)–(3.110), Examples 3.9, 3.10) -/

section Representations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Griffiths Eqs. (3.77)–(3.79) (definition): the components of a state `|S⟩` in a basis of kets
labelled by a real variable, `Ψ(x) = ⟨x|S⟩` (position), `Φ(p) = ⟨p|S⟩` (momentum). -/
def componentFn (ket : ℝ → H) (S : H) : ℝ → ℂ := fun x => ⟪ket x, S⟫_ℂ

/-- Griffiths Eq. (3.32), with the normalisation of Eq. (3.54): the momentum eigenfunction
`f_p(x) = ⟨x|p⟩ = (1/√(2πħ)) e^{ipx/ħ}`. -/
def fMom (ħ p x : ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ) * Complex.exp (I * ((p * x / ħ : ℝ) : ℂ))

/-- The kernel `⟨p|x⟩ = ⟨x|p⟩* = (1/√(2πħ)) e^{-ipx/ħ}` appearing in Eq. (3.54) and Example 3.9. -/
def braKernel (ħ p x : ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ) * Complex.exp (-I * ((p * x / ħ : ℝ) : ℂ))

/-- Griffiths Eq. (3.54): the momentum-space wave function `Φ(p) = ∫ ⟨p|x⟩ Ψ(x) dx` (the time
argument is suppressed). -/
def phiOf (ħ : ℝ) (Ψ : ℝ → ℂ) (p : ℝ) : ℂ := ∫ x, braKernel ħ p x * Ψ x

/-- `⟨p|x⟩ = ⟨x|p⟩*`, i.e. `braKernel ħ p x = conj (fMom ħ p x)` (Griffiths Example 3.9). -/
theorem braKernel_eq_conj (ħ p x : ℝ) : braKernel ħ p x = conj (fMom ħ p x) := by
  simp [braKernel, fMom, ← Complex.exp_conj]

/-- Griffiths Example 3.9, last step (Eq. (3.108)): once the momentum wave function has been written
as `Φ(p) = ∫ ⟨p|x⟩ Ψ(x) dx` (Eq. (3.54), with `Ψ(x) = ⟨x|S⟩`), the kernel is `⟨p|x⟩ = ⟨x|p⟩*`,
so `Φ(p) = ∫ ⟨x|p⟩* Ψ(x) dx`. This is only the kernel identity; the resolution-of-the-identity
step itself is `inner_resolution_hilbertBasis` (discrete) and is not reproduced for the continuum
basis (statement only, see `WeakParseval`). -/
theorem example39_momentum_from_position (ħ : ℝ) (Ψ : ℝ → ℂ) (p : ℝ) :
    phiOf ħ Ψ p = ∫ x, conj (fMom ħ p x) * Ψ x := by
  simp only [phiOf, braKernel_eq_conj]

/-- Griffiths Example 3.10, Dirac-notation step: for a Hermitian operator `Q̂` (here `x̂`) and a
position eigenket with `Q̂|x⟩ = x|x⟩` (`x` real), `⟨x|Q̂|S⟩ = x ⟨x|S⟩`. This is the abstract
content of the first equality of Example 3.10, `⟨p|x̂|S⟩ = ∫ x ⟨p|x⟩⟨x|S⟩ dx`, at a single
eigenket; the integral over `x` is not reproduced (statement of the eigenvalue step only). -/
theorem eigenket_matrix_element {Q : H →ₗ[ℂ] H} (hQ : Quantum.IsHermitian Q) {ket : H} {x : ℝ}
    (hket : Q ket = (x : ℂ) • ket) (S : H) :
    ⟪ket, Q S⟫_ℂ = (x : ℂ) * ⟪ket, S⟫_ℂ := by
  rw [hQ, hket, inner_smul_left, Complex.conj_ofReal]

/-- The modulus of the momentum kernel is the constant `1/√(2πħ)`. -/
theorem norm_braKernel {ħ : ℝ} (hħ : 0 < ħ) (p x : ℝ) :
    ‖braKernel ħ p x‖ = 1 / Real.sqrt (2 * Real.pi * ħ) := by
  have hpos : 0 < 1 / Real.sqrt (2 * Real.pi * ħ) := by
    apply div_pos one_pos; apply Real.sqrt_pos.mpr; positivity
  simp [braKernel, Complex.norm_exp]

/-- The momentum kernel is continuous in `x`. -/
theorem continuous_braKernel (ħ p : ℝ) : Continuous fun x => braKernel ħ p x := by
  unfold braKernel; fun_prop

/-- The kernel derivative: `∂/∂p ⟨p|x⟩ = ⟨p|x⟩ (-i x/ħ)`. -/
theorem hasDerivAt_braKernel (ħ p x : ℝ) :
    HasDerivAt (fun q => braKernel ħ q x) (braKernel ħ p x * (-I * ((x / ħ : ℝ) : ℂ))) p := by
  have h1 : HasDerivAt (fun q : ℝ => q * x / ħ) (x / ħ) p := by
    simpa using ((hasDerivAt_id p).mul_const x).div_const ħ
  have h2 := (((h1.ofReal_comp).const_mul (-I)).cexp).const_mul
    ((1 / Real.sqrt (2 * Real.pi * ħ) : ℝ) : ℂ)
  exact h2.congr_deriv (by unfold braKernel; ring)

/-- `x ↦ ⟨p|x⟩Ψ(x)` is integrable when `Ψ` is. -/
theorem integrable_braKernel_mul {ħ : ℝ} (hħ : 0 < ħ) {Ψ : ℝ → ℂ} (hΨ : Integrable Ψ) (p : ℝ) :
    Integrable (fun x => braKernel ħ p x * Ψ x) := by
  refine Integrable.mono' (hΨ.norm.const_mul (1 / Real.sqrt (2 * Real.pi * ħ)))
    ((continuous_braKernel ħ p).aestronglyMeasurable.mul hΨ.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_mul, norm_braKernel hħ]

/-- Griffiths Example 3.10 (Eq. (3.110)): the position operator in the momentum basis. For a
normalisable `Ψ` with `x Ψ(x)` integrable, `⟨p|x̂|S⟩ = ∫ ⟨p|x⟩ x Ψ(x) dx = iħ ∂Φ/∂p`, where
`Φ(p) = ∫ ⟨p|x⟩ Ψ(x) dx` (Eq. (3.54)). The derivative is taken under the integral sign, justified
by dominated convergence with bound `|x| |Ψ(x)| / (ħ √(2πħ))`. -/
theorem example310_position_operator_momentum {ħ : ℝ} (hħ : 0 < ħ) {Ψ : ℝ → ℂ}
    (hΨ : Integrable Ψ) (hxΨ : Integrable (fun x : ℝ => (x : ℂ) * Ψ x)) (p : ℝ) :
    ∫ x, braKernel ħ p x * ((x : ℂ) * Ψ x) = I * ħ * deriv (phiOf ħ Ψ) p := by
  have hħC : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hderiv : HasDerivAt (phiOf ħ Ψ)
      (∫ x, braKernel ħ p x * (-I * ((x / ħ : ℝ) : ℂ)) * Ψ x) p := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun q (x : ℝ) => braKernel ħ q x * Ψ x)
      (F' := fun q (x : ℝ) => braKernel ħ q x * (-I * ((x / ħ : ℝ) : ℂ)) * Ψ x)
      (x₀ := p) (s := Set.univ)
      (bound := fun (x : ℝ) => (1 / Real.sqrt (2 * Real.pi * ħ)) / ħ * ‖(x : ℂ) * Ψ x‖)
      Filter.univ_mem ?_ (integrable_braKernel_mul hħ hΨ p) ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall fun q => (integrable_braKernel_mul hħ hΨ q).aestronglyMeasurable
    · exact (((continuous_braKernel ħ p).mul
        (by fun_prop : Continuous fun x : ℝ => -I * ((x / ħ : ℝ) : ℂ))).aestronglyMeasurable).mul
        hΨ.aestronglyMeasurable
    · refine ae_of_all _ fun (x : ℝ) q _ => ?_
      have hn : ‖-I * ((x / ħ : ℝ) : ℂ)‖ = |x| / ħ := by
        simp [abs_of_pos hħ]
      simp only [norm_mul, norm_braKernel hħ, hn, Complex.norm_real, Real.norm_eq_abs]
      apply le_of_eq
      ring
    · exact hxΨ.norm.const_mul _
    · refine ae_of_all _ fun (x : ℝ) q _ => ?_
      exact (hasDerivAt_braKernel ħ q x).mul_const (Ψ x)
  rw [hderiv.deriv, ← integral_const_mul]
  congr 1
  funext x
  have hx : (ħ : ℂ) * ((x / ħ : ℝ) : ℂ) = (x : ℂ) := by
    push_cast; field_simp
  have hI : I * I = -1 := Complex.I_mul_I
  linear_combination (braKernel ħ p x * Ψ x * (x : ℂ)) * hI
    + (braKernel ħ p x * Ψ x * (I * I)) * hx

/-- Griffiths Eq. (3.80) (Fourier-inversion form of the change of basis; statement only).
The inversion `Ψ(x) = ∫ Φ(p) ⟨x|p⟩ dp` with `⟨x|p⟩ = f_p(x)` of Eq. (3.32), for normalisable and
continuous `Ψ` whose momentum transform `Φ` is integrable. Proving it needs Fourier inversion for
`L¹`-functions with the normalisation of Eq. (3.54), which is not wired up here. -/
def fourierInversion_statement : Prop :=
  ∀ (ħ : ℝ), 0 < ħ → ∀ Ψ : ℝ → ℂ, Integrable Ψ → Continuous Ψ →
    Integrable (phiOf ħ Ψ) → ∀ x : ℝ, ∫ p, fMom ħ p x * phiOf ħ Ψ p = Ψ x

/-- Griffiths Eq. (3.106) for a continuum basis, in weak (matrix-element) form, statement only.
Let `comp : H →ₗ[ℂ] (ℝ → ℂ)` assign to a state its components `z ↦ ⟨z|S⟩` in the continuum basis
(position: `z = x`; momentum: `z = p`, up to the normalisation of Eq. (3.54)). The resolution of
the identity `∫ |z⟩⟨z| dz = 1̂` is equivalent to the Parseval identity
`⟨T|S⟩ = ∫ ⟨T|z⟩⟨z|S⟩ dz = ∫ conj(comp T z) * comp S z dz` for all `S, T`, where the integrand is
required to be integrable (a non-integrable Bochner integral would silently be `0`).
This is a satisfiable predicate on a given component map; it is not proved for any concrete `comp`
(the position case needs the identification of `L²` with its component functions, the momentum
case needs Plancherel for the transform of Eq. (3.54), neither is wired up here). -/
def WeakParseval (comp : H →ₗ[ℂ] (ℝ → ℂ)) : Prop :=
  ∀ S T : H, Integrable (fun z => conj (comp T z) * comp S z) ∧
    ⟪T, S⟫_ℂ = ∫ z, conj (comp T z) * comp S z

-- Griffiths Eq. (3.95), informal remark (not a Lean proposition). The Dirac-delta normalisation
-- `⟨z|z'⟩ = δ(z − z')` is a distributional identity. A `Prop` formalising it as
-- `∫ ⟨z|z'⟩ f(z') dz' = f(z)` for all test functions `f` about a family `ket : ℝ → H` was false for
-- every `H` and `ket` (a non-zero integral forces the kernel to be locally integrable, and then it
-- vanishes a.e. away from `z`), so it was removed. Its content is equivalent to the Fourier-inversion
-- form of Eq. (3.80) (`fourierInversion_statement`) and is not formalised.

end Representations

end Griffiths.Ch3
