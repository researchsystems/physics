import Mathlib
import GriffithsQuantum.Core.Basic
import GriffithsQuantum.Core.Hilbert
import GriffithsQuantum.Core.Postulates

/-!
# Griffiths & Schroeter §6.2: The translation operator

Formalises Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.), §6.2
"The Translation Operator" (book pp. 235–242, PDF pp. 243–250) together with
Problems 6.2–6.7.

Conventions. Wave functions are `ℝ → ℂ`. The translation operator is
`T̂(a) ψ(x) = ψ(x − a)` (Eq. 6.1), implemented as `shiftFn a`. Operators acting on
wave functions are plain functions `(ℝ → ℂ) → (ℝ → ℂ)`; the transformed operator
`Q̂' = T̂† Q̂ T̂` (Eq. 6.6) is `transformOp`, with `T̂† = T̂(−a)` (Eq. 6.4).

Contents (book equation numbers in the docstrings):
* Eq. (6.1), (6.4): translation, inverse and adjoint (`shiftFn_*`, `l2inner_shiftFn`).
* Eq. (6.2)–(6.3): Taylor expansion of polynomial wave functions and its exponential
  form `T̂(a) = exp(−i a p̂/ħ)` (`polyFn_taylor_operator`, `polyFn_exp_hasSum`); the general
  (everywhere-convergent power series) case is recorded as `taylorShift_statement`.
* Example 6.1 / Eq. (6.7): `x̂' = x̂ + a` (`transformOp_xOp`).
* Eq. (6.5)–(6.6): transformed operators and their defining property (`transformed_eq_adjoint`).
* Problem 6.3: `p̂' = p̂` (`transformOp_pOp`).
* Eq. (6.8), Problem 6.4: transformation of `Q̂(x̂, p̂) = ∑ a_mn x̂^m p̂^n`
  (`transformOp_seriesOp`).
* Eq. (6.9)–(6.10): translational symmetry of the Hamiltonian (`commute_iff_invariant`,
  `hamiltonian_invariant_iff`).
* Eq. (6.11)–(6.12), Problem 6.5: Bloch's theorem (`bloch_iff`, `eigenvalue_phase`,
  `translation_eigenvalue_norm`).
* Eq. (6.13): infinitesimal translations and momentum conservation
  (`shiftFn_first_order`, `commute_of_commute_one_sub`, `expect_const_of_commute`).
* Problem 6.6(a), Eq. (6.14): the Bloch-form Schrödinger equation (`bloch_TISE_iff`).
  Uses `ψ = e^{+iqx} u` (see the known erratum for Page 241, Problem 6.6, line 4).
* Problem 6.7: two-particle translation (`hamTwo_translation_invariant`, statement only for
  the exponential form).
* Problem 6.2: unitarity of `exp(iQ̂)` for Hermitian (self-adjoint) bounded `Q̂` (`unitary_exp_iQ`).

Not formalised: Problems 6.6(b) and 6.6(c) (numerical diagonalisation and a plot), the
footnotes that are references, and the figures (pictorial content).
-/

noncomputable section

open Complex MeasureTheory Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

namespace Griffiths.Ch6

/-! ## §6.2 Translation of wave functions (Eq. 6.1) -/

/-- Griffiths Eq. (6.1): the translation operator acts on a wave function by
`T̂(a) ψ(x) = ψ(x − a)`. -/
def shiftFn (a : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := fun x => ψ (x - a)

/-- Griffiths Eq. (6.1), pointwise. -/
theorem shiftFn_apply (a : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : shiftFn a ψ x = ψ (x - a) := rfl

/-! ## Unitarity of `T̂(a)` (Eq. 6.4) -/

/-- Griffiths Eq. (6.4), inverse part: `T̂(−a) T̂(a) = 1`. -/
theorem shiftFn_neg_comp (a : ℝ) (ψ : ℝ → ℂ) : shiftFn (-a) (shiftFn a ψ) = ψ := by
  funext x
  simp [shiftFn]

/-- Griffiths Eq. (6.4), inverse part: `T̂(a) T̂(−a) = 1`. -/
theorem shiftFn_comp_neg (a : ℝ) (ψ : ℝ → ℂ) : shiftFn a (shiftFn (-a) ψ) = ψ := by
  funext x
  simp [shiftFn]

/-- Griffiths Eq. (6.4), adjoint part: `⟨φ|T̂(a)ψ⟩ = ⟨T̂(−a)φ|ψ⟩`, i.e. `T̂(a)† = T̂(−a)`. -/
theorem l2inner_shiftFn (a : ℝ) (φ ψ : ℝ → ℂ) :
    Quantum.l2inner φ (shiftFn a ψ) = Quantum.l2inner (shiftFn (-a) φ) ψ := by
  have h := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ => (starRingEnd ℂ) (φ (y + a)) * ψ y) a
  simp only [sub_add_cancel] at h
  unfold Quantum.l2inner shiftFn
  simp only [sub_neg_eq_add]
  exact h

/-- Griffiths Eq. (6.4): `T̂(a)` is unitary with `T̂(a)⁻¹ = T̂(−a) = T̂(a)†`. -/
theorem shiftFn_unitary (a : ℝ) :
    (∀ ψ, shiftFn (-a) (shiftFn a ψ) = ψ) ∧ (∀ ψ, shiftFn a (shiftFn (-a) ψ) = ψ) ∧
      (∀ φ ψ : ℝ → ℂ, Quantum.l2inner φ (shiftFn a ψ) = Quantum.l2inner (shiftFn (-a) φ) ψ) :=
  ⟨shiftFn_neg_comp a, shiftFn_comp_neg a, l2inner_shiftFn a⟩

/-! ## Transformed operators (Eq. 6.6, Example 6.1, Problem 6.3) -/

/-- The transformed operator `Q̂' = T̂† Q̂ T̂` (Griffiths Eq. 6.6), with `T̂† = T̂(−a)`
(Eq. 6.4), acting on a wave function. -/
def transformOp (a : ℝ) (Q : (ℝ → ℂ) → (ℝ → ℂ)) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  shiftFn (-a) (Q (shiftFn a ψ))

/-- Griffiths Example 6.1 and Eq. (6.7): the transformed position operator is
`x̂' = x̂ + a`. -/
theorem transformOp_xOp (a : ℝ) (f : ℝ → ℂ) :
    transformOp a Quantum.xOp f = Quantum.xOp f + (a : ℂ) • f := by
  funext x
  simp [transformOp, shiftFn, Quantum.xOp]
  ring

/-- Griffiths Problem 6.3 (auxiliary): `p̂` commutes with the translation on shifted functions,
`p̂ T̂(a) ψ = T̂(a) p̂ ψ`. -/
theorem pOp_shiftFn (ħ a : ℝ) (ψ : ℝ → ℂ) :
    Quantum.pOp ħ (shiftFn a ψ) = shiftFn a (Quantum.pOp ħ ψ) := by
  funext y
  show -I * (ħ : ℂ) * deriv (fun z => ψ (z - a)) y = -I * (ħ : ℂ) * deriv ψ (y - a)
  rw [deriv_comp_sub_const]

/-- Griffiths Problem 6.3: the momentum operator is unchanged by a translation,
`p̂' = T̂† p̂ T̂ = p̂`. -/
theorem transformOp_pOp (ħ a : ℝ) (ψ : ℝ → ℂ) :
    transformOp a (Quantum.pOp ħ) ψ = Quantum.pOp ħ ψ := by
  unfold transformOp
  rw [pOp_shiftFn, shiftFn_neg_comp]

/-! ## Translational symmetry of the Hamiltonian (Eqs. 6.9–6.10) -/

/-- The second derivative transforms covariantly under translation. -/
theorem deriv_deriv_shiftFn (a : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    deriv (deriv (shiftFn a ψ)) (x + a) = deriv (deriv ψ) x := by
  have h1 : deriv (shiftFn a ψ) = shiftFn a (deriv ψ) := by
    funext y
    show deriv (fun z => ψ (z - a)) y = deriv ψ (y - a)
    rw [deriv_comp_sub_const]
  rw [h1]
  show deriv (fun y => deriv ψ (y - a)) (x + a) = deriv (deriv ψ) x
  rw [deriv_comp_sub_const, add_sub_cancel_right]

/-- The transformed Hamiltonian is `Ĥ' = p̂²/2m + V(x + a)` (Griffiths §6.2.2, text after Eq. 6.8). -/
theorem transformOp_hamiltonian (ħ m a : ℝ) (V : ℝ → ℝ) (ψ : ℝ → ℂ) :
    transformOp a (Quantum.hamiltonian ħ m V) ψ =
      Quantum.hamiltonian ħ m (fun x => V (x + a)) ψ := by
  funext x
  unfold transformOp
  rw [shiftFn_apply (-a), sub_neg_eq_add]
  simp only [Quantum.hamiltonian]
  rw [deriv_deriv_shiftFn, shiftFn_apply, add_sub_cancel_right]

/-- Griffiths Eq. (6.9)–(6.10): the Hamiltonian is unchanged by the translation (`Ĥ' = Ĥ`)
if and only if `V(x + a) = V(x)` for all `x`. -/
theorem hamiltonian_invariant_iff (ħ m a : ℝ) (V : ℝ → ℝ) :
    (∀ ψ : ℝ → ℂ, transformOp a (Quantum.hamiltonian ħ m V) ψ = Quantum.hamiltonian ħ m V ψ) ↔
      ∀ x, V (x + a) = V x := by
  constructor
  · intro h x
    have hx := congrFun (h (fun _ => 1)) x
    rw [transformOp_hamiltonian] at hx
    simpa [Quantum.hamiltonian] using hx
  · intro h ψ
    rw [transformOp_hamiltonian]
    simp only [h]

/-- Griffiths Eq. (6.9), algebraic content: for a unitary `T̂` (`T̂† = T̂⁻¹`), the
Hamiltonian is unchanged, `T̂† Ĥ T̂ = Ĥ`, if and only if it commutes with `T̂`. -/
theorem commute_iff_invariant {R : Type*} [Ring R] [Star R] (H T : R)
    (hT1 : star T * T = 1) (hT2 : T * star T = 1) :
    star T * H * T = H ↔ H * T = T * H := by
  constructor
  · intro h
    calc H * T = (T * star T) * (H * T) := by rw [hT2, one_mul]
      _ = T * (star T * H * T) := by simp only [mul_assoc]
      _ = T * H := by rw [h]
  · intro h
    calc star T * H * T = star T * (H * T) := by simp only [mul_assoc]
      _ = star T * (T * H) := by rw [h]
      _ = (star T * T) * H := by simp only [mul_assoc]
      _ = H := by rw [hT1, one_mul]

/-! ## Bloch's theorem (Eqs. 6.11–6.12, Problem 6.5) -/

/-- Griffiths Problem 6.5 and Eqs. (6.11)–(6.12): `ψ(x − a) = e^{−iqa} ψ(x)` holds if and only
if `ψ(x) = e^{iqx} u(x)` with `u` periodic of period `a`. (Bloch's theorem.) -/
theorem bloch_iff (q a : ℝ) (ψ : ℝ → ℂ) :
    (∀ x, ψ (x - a) = Complex.exp (-I * (q : ℂ) * (a : ℂ)) * ψ x) ↔
      ∃ u : ℝ → ℂ, (∀ x, u (x + a) = u x) ∧
        ∀ x, ψ x = Complex.exp (I * (q : ℂ) * (x : ℂ)) * u x := by
  constructor
  · intro h
    refine ⟨fun x => Complex.exp (-I * (q : ℂ) * (x : ℂ)) * ψ x, ?_, ?_⟩
    · intro x
      have hx := h (x + a)
      rw [add_sub_cancel_right] at hx
      simp only
      rw [hx]
      have he : Complex.exp (-I * (q : ℂ) * ((x + a : ℝ) : ℂ))
          = Complex.exp (-I * (q : ℂ) * (x : ℂ)) * Complex.exp (-I * (q : ℂ) * (a : ℂ)) := by
        rw [← Complex.exp_add]; push_cast; ring_nf
      rw [he]; ring
    · intro x
      simp only
      rw [← mul_assoc, ← Complex.exp_add]
      simp
  · rintro ⟨u, hu, hψ⟩ x
    have hper : u (x - a) = u x := by
      have := hu (x - a)
      rw [sub_add_cancel] at this
      exact this.symm
    rw [hψ (x - a), hψ x, hper]
    have he : Complex.exp (I * (q : ℂ) * ((x - a : ℝ) : ℂ))
        = Complex.exp (-I * (q : ℂ) * (a : ℂ)) * Complex.exp (I * (q : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [he]; ring

/-- Griffiths Eqs. (6.11)–(6.12), crystal momentum convention: a unit-modulus number is
`e^{−iqa}` for some real `q` (for `a ≠ 0`); this is `λ = e^{iφ}` with `φ = −qa`. -/
theorem eigenvalue_phase (a : ℝ) (ha : a ≠ 0) (c : ℂ) (hc : ‖c‖ = 1) :
    ∃ q : ℝ, c = Complex.exp (-I * (q : ℂ) * (a : ℂ)) := by
  refine ⟨-(Complex.arg c) / a, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I c
  rw [hc] at h
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have h2 : Complex.exp (-I * ((-(Complex.arg c) / a : ℝ) : ℂ) * (a : ℂ))
      = Complex.exp ((Complex.arg c : ℂ) * I) := by
    congr 1
    push_cast
    field_simp
  rw [h2]
  simp only [Complex.ofReal_one, one_mul] at h
  exact h.symm

/-- Griffiths §6.2.2 (text before Eq. 6.11): a unitary translation has unit-modulus
eigenvalues. If `T̂(a) ψ = c ψ` with `∫|ψ|² ≠ 0`, then `|c| = 1`. -/
theorem translation_eigenvalue_norm (a : ℝ) (ψ : ℝ → ℂ) (c : ℂ)
    (hne : ∫ x, ‖ψ x‖ ^ 2 ≠ 0) (heig : ∀ x, shiftFn a ψ x = c * ψ x) : ‖c‖ = 1 := by
  have h1 : ∫ x, ‖ψ (x - a)‖ ^ 2 = ∫ x, ‖ψ x‖ ^ 2 :=
    integral_sub_right_eq_self (μ := volume) (fun x => ‖ψ x‖ ^ 2) a
  have hpt : ∀ x, ‖ψ (x - a)‖ ^ 2 = ‖c‖ ^ 2 * ‖ψ x‖ ^ 2 := by
    intro x
    have h := heig x
    simp only [shiftFn] at h
    rw [h, norm_mul, mul_pow]
  have h2 : ∫ x, ‖ψ (x - a)‖ ^ 2 = ‖c‖ ^ 2 * ∫ x, ‖ψ x‖ ^ 2 := by
    simp_rw [hpt]
    rw [integral_const_mul]
  have h5 : ‖c‖ ^ 2 * ∫ x, ‖ψ x‖ ^ 2 = 1 * ∫ x, ‖ψ x‖ ^ 2 := by
    rw [one_mul, ← h2, h1]
  have h6 := mul_right_cancel₀ hne h5
  exact (pow_left_inj₀ (norm_nonneg c) zero_le_one two_ne_zero).mp (by rw [h6, one_pow])

/-! ## Infinitesimal translations and momentum conservation (Eq. 6.13) -/

/-- Griffiths §6.2.2, Eq. after "T̂(δ) = e^{−iδp̂/ħ} ≈ 1 − iδ p̂/ħ": for differentiable `ψ`,
`T̂(δ)ψ(x) = ψ(x) − δ ψ'(x) + o(δ)`, i.e. `T̂(δ) ≈ 1 − δ d/dx = 1 − (iδ/ħ) p̂` on `ψ`. -/
theorem shiftFn_first_order (ψ : ℝ → ℂ) (x : ℝ) (hψ : DifferentiableAt ℝ ψ x) :
    (fun δ : ℝ => shiftFn δ ψ x - (ψ x - (δ : ℂ) * deriv ψ x)) =o[𝓝 0] (fun δ : ℝ => δ) := by
  have h1 := hasDerivAt_iff_isLittleO.mp hψ.hasDerivAt
  have hT : Tendsto (fun δ : ℝ => x - δ) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun δ : ℝ => x - δ) := by fun_prop
    simpa using hc.tendsto 0
  have h2 := h1.comp_tendsto hT
  have hG : ((fun x' => x' - x) ∘ fun δ => x - δ) =O[𝓝 0] (fun δ : ℝ => δ) := by
    apply IsBigO.of_bound 1
    filter_upwards with δ
    simp
  have key := h2.trans_isBigO hG
  refine key.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards with δ
  simp [shiftFn, Complex.real_smul]
  ring

/-- Griffiths Eq. (6.13), algebraic step: if `Ĥ` commutes with `1 − c P̂` for `c ≠ 0`, then
`Ĥ` commutes with `P̂`. (Used with `T̂(δ) = 1 − (iδ/ħ) p̂`.) -/
theorem commute_of_commute_one_sub {R : Type*} [Ring R] [Algebra ℂ R] (H P : R) {c : ℂ}
    (hc : c ≠ 0) (h : H * (1 - c • P) = (1 - c • P) * H) : H * P = P * H := by
  simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc] at h
  have h2 : c • (H * P) = c • (P * H) := sub_right_inj.mp h
  calc H * P = c⁻¹ • (c • (H * P)) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • (c • (P * H)) := by rw [h2]
    _ = P * H := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Griffiths Eq. (6.13): if `[Ĥ, Q̂] = 0` then `d⟨Q̂⟩/dt = 0` (momentum conservation when
`Q̂ = p̂` and the Hamiltonian commutes with it). Consequence of the generalized Ehrenfest
theorem (Eq. 3.73). -/
theorem expect_const_of_commute {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {ħ : ℝ} {Ham : K →L[ℂ] K} (hH : Quantum.IsHermitian (Ham : K →ₗ[ℂ] K))
    {ψ : ℝ → K} (hψ : Quantum.SolvesSchrodinger ħ Ham ψ) (Q : K →L[ℂ] K)
    (hcomm : ⁅Ham, Q⁆ = 0) (t : ℝ) :
    HasDerivAt (fun s => Quantum.expect (Q : K →ₗ[ℂ] K) (ψ s)) 0 t := by
  have h := Quantum.ehrenfest hH hψ Q t
  have h0 : Quantum.expect ((⁅Ham, Q⁆ : K →L[ℂ] K) : K →ₗ[ℂ] K) (ψ t) = 0 := by
    rw [hcomm]
    simp [Quantum.expect]
  rw [h0, mul_zero] at h
  exact h

/-! ## Problem 6.6(a): the Bloch-form Schrödinger equation (Eq. 6.14) -/

/-- Griffiths Problem 6.6(a): for `ψ(x) = e^{iqx} u(x)`, the Hamiltonian acts as
`Ĥψ = e^{iqx} [ −(ħ²/2m) u'' − (iħ²q/m) u' + V u + (ħ²q²/2m) u ]`. (Uses the corrected
sign convention `e^{+iqx}`, see the known erratum for Page 241.) -/
theorem bloch_hamiltonian_eq (ħ m q : ℝ) (V : ℝ → ℝ) (u : ℝ → ℂ)
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u)) (x : ℝ) :
    Quantum.hamiltonian ħ m V (fun y : ℝ => Complex.exp (I * (q : ℂ) * (y : ℂ)) * u y) x =
      Complex.exp (I * (q : ℂ) * (x : ℂ)) *
        (-((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv (deriv u) x
          - I * (ħ : ℂ) ^ 2 * (q : ℂ) / (m : ℂ) * deriv u x + (V x : ℂ) * u x
          + ((ħ : ℂ) ^ 2 * (q : ℂ) ^ 2 / (2 * (m : ℂ))) * u x) := by
  have hE : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (I * (q : ℂ) * (y : ℂ)))
      (I * (q : ℂ) * Complex.exp (I * (q : ℂ) * (y : ℂ))) y := by
    intro y
    have h := (((hasDerivAt_id' y).ofReal_comp).const_mul (I * (q : ℂ))).cexp
    convert h using 1
    simp only [Complex.ofReal_one, mul_one]
    ring
  have hd1 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (I * (q : ℂ) * (y : ℂ)) * u y)
      (I * (q : ℂ) * Complex.exp (I * (q : ℂ) * (y : ℂ)) * u y
        + Complex.exp (I * (q : ℂ) * (y : ℂ)) * deriv u y) y :=
    fun y => (hE y).mul (hu y).hasDerivAt
  have hpsi : deriv (fun y : ℝ => Complex.exp (I * (q : ℂ) * (y : ℂ)) * u y) =
      fun y : ℝ => I * (q : ℂ) * Complex.exp (I * (q : ℂ) * (y : ℂ)) * u y
        + Complex.exp (I * (q : ℂ) * (y : ℂ)) * deriv u y :=
    funext fun y => (hd1 y).deriv
  have hdd : deriv (deriv (fun y : ℝ => Complex.exp (I * (q : ℂ) * (y : ℂ)) * u y)) x =
      (I * (q : ℂ) * (I * (q : ℂ) * Complex.exp (I * (q : ℂ) * (x : ℂ))) * u x
        + I * (q : ℂ) * Complex.exp (I * (q : ℂ) * (x : ℂ)) * deriv u x)
      + (I * (q : ℂ) * Complex.exp (I * (q : ℂ) * (x : ℂ)) * deriv u x
        + Complex.exp (I * (q : ℂ) * (x : ℂ)) * deriv (deriv u) x) := by
    rw [hpsi]
    exact (((hE x).const_mul (I * (q : ℂ))).mul (hu x).hasDerivAt |>.add
      ((hE x).mul (hu' x).hasDerivAt)).deriv
  unfold Quantum.hamiltonian
  rw [hdd]
  dsimp only
  linear_combination (-(ħ : ℂ) ^ 2 / (2 * (m : ℂ)) * (q : ℂ) ^ 2
    * Complex.exp (I * (q : ℂ) * (x : ℂ)) * u x) * Complex.I_sq

/-- Griffiths Problem 6.6(a), Eq. (6.14): with `ψ = e^{iqx} u`, `Ĥψ = E ψ` at `x` if and only if
`−(ħ²/2m) u'' − (iħ²q/m) u' + V u = (E − ħ²q²/2m) u` at `x`. -/
theorem bloch_TISE_iff (ħ m q E : ℝ) (V : ℝ → ℝ) (u : ℝ → ℂ)
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u)) (x : ℝ) :
    Quantum.hamiltonian ħ m V (fun y : ℝ => Complex.exp (I * (q : ℂ) * (y : ℂ)) * u y) x
        = (E : ℂ) * (Complex.exp (I * (q : ℂ) * (x : ℂ)) * u x) ↔
      -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv (deriv u) x
          - I * (ħ : ℂ) ^ 2 * (q : ℂ) / (m : ℂ) * deriv u x + (V x : ℂ) * u x
        = ((E : ℂ) - (ħ : ℂ) ^ 2 * (q : ℂ) ^ 2 / (2 * (m : ℂ))) * u x := by
  rw [bloch_hamiltonian_eq ħ m q V u hu hu' x]
  have he := Complex.exp_ne_zero (I * (q : ℂ) * (x : ℂ))
  constructor
  · intro h
    apply mul_left_cancel₀ he
    linear_combination h
  · intro h
    linear_combination (Complex.exp (I * (q : ℂ) * (x : ℂ))) * h

/-! ## Operator form of the Taylor expansion (Eqs. 6.2–6.3)

We work with polynomial wave functions `ψ(x) = p(x)`, `p ∈ ℂ[X]`, for which the Taylor series is
a finite sum. -/

/-- The wave function `x ↦ p(x)` of a complex polynomial `p`. -/
def polyFn (p : Polynomial ℂ) : ℝ → ℂ := fun x => p.eval (x : ℂ)

theorem polyFn_hasDerivAt (p : Polynomial ℂ) (x : ℝ) :
    HasDerivAt (polyFn p) (p.derivative.eval (x : ℂ)) x :=
  HasDerivAt.comp_ofReal (p.hasDerivAt (x : ℂ))

theorem deriv_polyFn (p : Polynomial ℂ) : deriv (polyFn p) = polyFn p.derivative :=
  funext fun x => (polyFn_hasDerivAt p x).deriv

theorem iteratedDeriv_polyFn (n : ℕ) : ∀ p : Polynomial ℂ,
    iteratedDeriv n (polyFn p) = polyFn (Polynomial.derivative^[n] p) := by
  induction n with
  | zero => intro p; simp
  | succ n ih =>
    intro p
    rw [iteratedDeriv_succ', deriv_polyFn, ih, Function.iterate_succ_apply]

/-- Taylor coefficients of a polynomial at a real point `x`:
`(1/n!) p^{(n)}(x)`. -/
theorem polyFn_taylor_coeff (p : Polynomial ℂ) (x : ℝ) (n : ℕ) :
    (Polynomial.taylor (x : ℂ) p).coeff n
      = (Polynomial.derivative^[n] p).eval (x : ℂ) / (n.factorial : ℂ) := by
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [Polynomial.taylor_coeff, ← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply,
    Polynomial.eval_smul, nsmul_eq_mul]
  field_simp

/-- Griffiths Eq. (6.2), first form: for a polynomial wave function,
`ψ(x − a) = ∑ₙ ((−a)ⁿ/n!) ψ⁽ⁿ⁾(x)`. The sum is over `n < N` for any `N` exceeding the degree. -/
theorem polyFn_shift_taylor (p : Polynomial ℂ) (a x : ℝ) (N : ℕ) (hN : p.natDegree < N) :
    polyFn p (x - a) = ∑ n ∈ Finset.range N,
      (-(a : ℂ)) ^ n / (n.factorial : ℂ) * iteratedDeriv n (polyFn p) x := by
  have hN' : (Polynomial.taylor (x : ℂ) p).natDegree < N := by
    rw [Polynomial.natDegree_taylor]; exact hN
  have h1 : polyFn p (x - a) = (Polynomial.taylor (x : ℂ) p).eval (-(a : ℂ)) := by
    rw [Polynomial.taylor_eval]
    simp only [polyFn]
    congr 1
    push_cast
    ring
  rw [h1, Polynomial.eval_eq_sum_range' hN']
  apply Finset.sum_congr rfl
  intro n _
  rw [polyFn_taylor_coeff, iteratedDeriv_polyFn]
  simp only [polyFn]
  ring

/-- `(d/dx)ⁿ` in operator form: `p̂ⁿ ψ = (−iħ)ⁿ ψ⁽ⁿ⁾`. -/
theorem pOp_iterate (ħ : ℝ) (n : ℕ) (ψ : ℝ → ℂ) :
    (Quantum.pOp ħ)^[n] ψ = fun x => (-I * (ħ : ℂ)) ^ n * iteratedDeriv n ψ x := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    simp only [Quantum.pOp, deriv_const_mul_field', iteratedDeriv_succ]
    ring

/-- Griffiths Eq. (6.2), operator form: `T̂(a)ψ = ∑ₙ (1/n!) (−ia p̂/ħ)ⁿ ψ` for polynomial `ψ`. -/
theorem polyFn_taylor_operator (ħ : ℝ) (hħ : ħ ≠ 0) (p : Polynomial ℂ) (a x : ℝ) (N : ℕ)
    (hN : p.natDegree < N) :
    polyFn p (x - a) = ∑ n ∈ Finset.range N,
      (1 / (n.factorial : ℂ)) *
        ((-I * (a : ℂ) / (ħ : ℂ)) ^ n * ((Quantum.pOp ħ)^[n] (polyFn p)) x) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hc : (-I * (a : ℂ) / (ħ : ℂ)) * (-I * (ħ : ℂ)) = -(a : ℂ) := by
    calc (-I * (a : ℂ) / (ħ : ℂ)) * (-I * (ħ : ℂ)) = I ^ 2 * (a : ℂ) * ((ħ : ℂ) / (ħ : ℂ)) := by
          ring
      _ = -(a : ℂ) := by rw [Complex.I_sq, div_self hħ']; ring
  rw [polyFn_shift_taylor p a x N hN]
  apply Finset.sum_congr rfl
  intro n _
  have hpow : (-I * (a : ℂ) / (ħ : ℂ)) ^ n * (-I * (ħ : ℂ)) ^ n = (-(a : ℂ)) ^ n := by
    rw [← mul_pow, hc]
  rw [pOp_iterate]
  dsimp only
  rw [← hpow]
  ring

/-- Griffiths Eq. (6.3), for polynomial wave functions: `exp(−ia p̂/ħ) ψ = ∑ₙ (1/n!) (−ia p̂/ħ)ⁿ ψ`
converges (the series terminates) to `ψ(x − a) = (T̂(a)ψ)(x)`. -/
theorem polyFn_exp_hasSum (ħ : ℝ) (hħ : ħ ≠ 0) (p : Polynomial ℂ) (a x : ℝ) :
    HasSum (fun n : ℕ => (1 / (n.factorial : ℂ)) *
        ((-I * (a : ℂ) / (ħ : ℂ)) ^ n * ((Quantum.pOp ħ)^[n] (polyFn p)) x))
      (polyFn p (x - a)) := by
  rw [polyFn_taylor_operator ħ hħ p a x (p.natDegree + 1) (Nat.lt_succ_self _)]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  have hn' : p.natDegree < n := by
    simp only [Finset.mem_range, not_lt] at hn
    omega
  rw [pOp_iterate]
  simp [iteratedDeriv_polyFn, Polynomial.iterate_derivative_eq_zero hn', polyFn]

/-- Griffiths Eq. (6.2)–(6.3), general case (statement only). The book assumes that the wave
function has a Taylor series (footnote 3; Problem 6.31). For `ψ(x) = ∑ cₙ xⁿ` converging for all
real `x`, the claim is that the Taylor series of `ψ` at `x` converges to `ψ(x − a)` for all `a`,
`x`. Termwise differentiation of everywhere-convergent power series is not formalised here. -/
def taylorShift_statement : Prop :=
  ∀ (c : ℕ → ℂ), (∀ x : ℝ, Summable (fun n : ℕ => c n * (x : ℂ) ^ n)) →
    ∀ (a x : ℝ),
      HasSum (fun n : ℕ => (-(a : ℂ)) ^ n / (n.factorial : ℂ) *
          iteratedDeriv n (fun y : ℝ => ∑' k : ℕ, c k * (y : ℂ) ^ k) x)
        (∑' k : ℕ, c k * ((x - a : ℝ) : ℂ) ^ k)

/-! ## Transformation of `Q̂(x̂, p̂) = ∑ a_mn x̂^m p̂^n` (Eq. 6.8, Problem 6.4) -/

/-- The operator `Q̂(x̂+a, p̂)` of Griffiths Eq. (6.8): `∑ a_mn (x̂ + a)^m p̂^n`, pointwise. -/
def seriesOpShifted (ħ a : ℝ) (c : ℕ → ℕ → ℂ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun x => ∑' m, ∑' n, c m n * (((x : ℂ) + (a : ℂ)) ^ m * ((Quantum.pOp ħ)^[n] ψ) x)

/-- The operator `Q̂(x̂, p̂) = ∑ a_mn x̂^m p̂^n` (Griffiths Problem 6.4), acting pointwise:
`(Q̂ψ)(x) = ∑ a_mn x^m (p̂ⁿψ)(x)`. -/
def seriesOp (ħ : ℝ) (c : ℕ → ℕ → ℂ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun x => ∑' m, ∑' n, c m n * ((x : ℂ) ^ m * ((Quantum.pOp ħ)^[n] ψ) x)

/-- Auxiliary: `p̂ⁿ` commutes with the translation, `p̂ⁿ T̂(a) = T̂(a) p̂ⁿ`. -/
theorem pOp_iterate_shiftFn (ħ a : ℝ) (n : ℕ) (ψ : ℝ → ℂ) :
    (Quantum.pOp ħ)^[n] (shiftFn a ψ) = shiftFn a ((Quantum.pOp ħ)^[n] ψ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pOp_shiftFn]

/-- Griffiths Problem 6.4 and Eq. (6.8): `T̂†(a) Q̂(x̂,p̂) T̂(a) = Q̂(x̂ + a, p̂)`. The series is
read pointwise; the identity is a relabelling of the value at `x + a`, so it holds whatever
the summation convention. -/
theorem transformOp_seriesOp (ħ a : ℝ) (c : ℕ → ℕ → ℂ) (ψ : ℝ → ℂ) :
    transformOp a (seriesOp ħ c) ψ = seriesOpShifted ħ a c ψ := by
  funext x
  unfold transformOp seriesOp seriesOpShifted
  rw [shiftFn_apply (-a), sub_neg_eq_add]
  simp only [pOp_iterate_shiftFn, shiftFn_apply, add_sub_cancel_right]
  push_cast
  rfl

/-! ## Problem 6.2 -/

/-- Griffiths Problem 6.2: for a Hermitian (self-adjoint) bounded operator `Q̂` on a complex
Hilbert space, `Û = exp(iQ̂)` is unitary. Proof: `iQ̂` is skew-adjoint, and the exponential of a
skew-adjoint element of a Banach `*`-algebra is unitary (Mathlib). The book's hint
(`Û† = exp(−iQ̂)` and `Û†Û = 1`) is what this lemma packages. -/
theorem unitary_exp_iQ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) :
    NormedSpace.exp (I • Q) ∈ unitary (H →L[ℂ] H) := by
  let : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, hQ.star_eq]
  simp

/-! ## Problem 6.7: two-particle translation -/

/-- Two-particle Hamiltonian of Griffiths Problem 6.7, acting on `Ψ(x₁, x₂)`. -/
def hamTwo (ħ m₁ m₂ : ℝ) (V : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (x₁ x₂ : ℝ) : ℂ :=
  -((ħ : ℂ) ^ 2 / (2 * (m₁ : ℂ))) * deriv (fun y => deriv (fun z => Ψ z x₂) y) x₁
    - ((ħ : ℂ) ^ 2 / (2 * (m₂ : ℂ))) * deriv (fun y => deriv (fun z => Ψ x₁ z) y) x₂
    + (V |x₁ - x₂| : ℂ) * Ψ x₁ x₂

/-- Joint translation of a two-particle wave function, `T̂(a) Ψ(x₁,x₂) = Ψ(x₁ − a, x₂ − a)`. -/
def shift2 (a : ℝ) (Ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ := fun x₁ x₂ => Ψ (x₁ - a) (x₂ - a)

/-- Griffiths Problem 6.7 (key step for part (b)): the two-particle Hamiltonian is invariant
under the joint translation, `Ĥ T̂(a) = T̂(a) Ĥ` on twice-differentiable wave functions. -/
theorem hamTwo_translation_invariant (ħ m₁ m₂ : ℝ) (V : ℝ → ℝ) (a : ℝ) (Ψ : ℝ → ℝ → ℂ)
    (x₁ x₂ : ℝ) :
    hamTwo ħ m₁ m₂ V (shift2 a Ψ) x₁ x₂ = hamTwo ħ m₁ m₂ V Ψ (x₁ - a) (x₂ - a) := by
  have e1 : ∀ y, deriv (fun z => Ψ (z - a) (x₂ - a)) y
      = deriv (fun z => Ψ z (x₂ - a)) (y - a) := fun y =>
    deriv_comp_sub_const (fun w => Ψ w (x₂ - a)) a y
  have e2 : ∀ y, deriv (fun z => Ψ (x₁ - a) (z - a)) y
      = deriv (fun z => Ψ (x₁ - a) z) (y - a) := fun y =>
    deriv_comp_sub_const (fun w => Ψ (x₁ - a) w) a y
  unfold hamTwo shift2
  simp only [sub_sub_sub_cancel_right]
  rw [show (fun y => deriv (fun z => Ψ (z - a) (x₂ - a)) y)
      = fun y => deriv (fun z => Ψ z (x₂ - a)) (y - a) from funext e1]
  rw [show (fun y => deriv (fun z => Ψ (x₁ - a) (z - a)) y)
      = fun y => deriv (fun z => Ψ (x₁ - a) z) (y - a) from funext e2]
  rw [deriv_comp_sub_const (f := fun y => deriv (fun z => Ψ z (x₂ - a)) y),
    deriv_comp_sub_const (f := fun y => deriv (fun z => Ψ (x₁ - a) z) y)]

/-! ## Limit in footnote 9 -/

/-- Griffiths §6.2.2, footnote 9 (scalar case): `(1 + c/N)^N → e^c` as `N → ∞`; this is the
numerical content of `lim_{N→∞} (1 − i a p̂/(Nħ))^N = exp(−i a p̂/ħ)`. -/
theorem tendsto_one_add_div_pow_exp_scalar (c : ℂ) :
    Tendsto (fun N : ℕ => (1 + c / (N : ℂ)) ^ N) atTop (𝓝 (Complex.exp c)) :=
  Complex.tendsto_one_add_div_pow_exp c

/-! ## Transformed operators on a Hilbert space (Eqs. 6.5–6.6) -/

/-- Griffiths Eq. (6.5): `⟨ψ|T̂† Q̂ T̂|ψ⟩ = ⟨T̂ψ|Q̂|T̂ψ⟩`, using `T̂ |f⟩ = |Tf⟩ ⇒ ⟨Tf| = ⟨f|T̂†`. -/
theorem eq65_adjoint_expect {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (T Q : K →L[ℂ] K) (ψ : K) :
    ⟪ψ, (ContinuousLinearMap.adjoint T ∘L Q ∘L T) ψ⟫_ℂ = ⟪T ψ, Q (T ψ)⟫_ℂ := by
  simp [ContinuousLinearMap.adjoint_inner_right]

/-- Griffiths Eq. (6.6): if the transformed operator `Q̂'` has the same expectation values as
`T̂† Q̂ T̂` in every state `ψ` (the defining property of the transformed operator), then
`Q̂' = T̂† Q̂ T̂`. Proof by polarization. -/
theorem transformed_eq_adjoint {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (T Q Q' : K →L[ℂ] K)
    (h : ∀ ψ : K, ⟪ψ, Q' ψ⟫_ℂ = ⟪ψ, (ContinuousLinearMap.adjoint T ∘L Q ∘L T) ψ⟫_ℂ) :
    Q' = ContinuousLinearMap.adjoint T ∘L Q ∘L T := by
  have hL : (Q' : K →ₗ[ℂ] K)
      = ((ContinuousLinearMap.adjoint T ∘L Q ∘L T : K →L[ℂ] K) : K →ₗ[ℂ] K) := by
    apply (ext_inner_map _ _).mp
    intro x
    have h1 := congrArg (starRingEnd ℂ) (h x)
    simpa [inner_conj_symm] using h1
  exact ContinuousLinearMap.coe_injective hL

/-! ## Problem 6.7 (statements) and footnote 9 (operator limit) -/

/-- Auxiliary: the operator `∂₁ + ∂₂` on two-particle wave functions `Ψ(x₁, x₂)`. -/
def sumDeriv (Ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x₁ x₂ => deriv (fun y => Ψ y x₂) x₁ + deriv (fun y => Ψ x₁ y) x₂

/-- Griffiths Problem 6.7(a) (statement only). For two-particle wave functions that are
polynomials in `(x₁, x₂)`, the joint translation `Ψ(x₁ − a, x₂ − a)` equals the terminating
series `exp(−i a P̂/ħ) Ψ` with `P̂ = p̂₁ + p̂₂ = −iħ(∂₁ + ∂₂)`. A proof needs the two-variable
analogue of Eq. (6.2) (not formalised). -/
def twoParticle_translation_statement : Prop :=
  ∀ (P : MvPolynomial (Fin 2) ℂ) (ħ a x₁ x₂ : ℝ), ħ ≠ 0 →
    HasSum (fun n : ℕ => (1 / (n.factorial : ℂ)) *
        ((-I * (a : ℂ) / (ħ : ℂ)) ^ n *
          ((-I * (ħ : ℂ)) ^ n * (sumDeriv^[n] (fun y z => MvPolynomial.eval ![(y : ℂ), (z : ℂ)] P))
            x₁ x₂)))
      (MvPolynomial.eval ![((x₁ - a : ℝ) : ℂ), ((x₂ - a : ℝ) : ℂ)] P)

/-- Griffiths Problem 6.7(b) (statement only). The total momentum `P̂ = −iħ(∂₁ + ∂₂)` commutes
with the two-particle Hamiltonian on smooth wave functions, so `⟨P̂⟩` is conserved (Eq. 3.73).
Regularity hypotheses (needed for the statement to be meaningful, since Lean's `deriv` returns
junk at non-differentiable points): `Ψ` is `C³`, and `x ↦ V(|x|)` is differentiable (so that
`V(|x₁ − x₂|)` is a differentiable function of `x₁ − x₂`, the only place `V` enters).
Key input (proved above as `hamTwo_translation_invariant`) is the joint-shift invariance; the
proof of the commutator additionally needs the symmetry of mixed partial derivatives, not
formalised here. -/
def twoParticle_momentum_commutes_statement : Prop :=
  ∀ (ħ m₁ m₂ : ℝ) (V : ℝ → ℝ), Differentiable ℝ (fun u : ℝ => V |u|) →
    ∀ Ψ : ℝ → ℝ → ℂ, ContDiff ℝ 3 (fun p : ℝ × ℝ => Ψ p.1 p.2) →
      ∀ x₁ x₂ : ℝ,
        sumDeriv (hamTwo ħ m₁ m₂ V Ψ) x₁ x₂ = hamTwo ħ m₁ m₂ V (sumDeriv Ψ) x₁ x₂

/-- One step of `1 − i a p̂/(N ħ)` acting on a wave function (Griffiths §6.2.2, footnote 9). -/
def oneMinusStep (ħ a : ℝ) (N : ℕ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun x => ψ x + (-I * (a : ℂ) / ((N : ℂ) * (ħ : ℂ))) * Quantum.pOp ħ ψ x

/-- Griffiths §6.2.2, footnote 9 (statement only): `lim_{N→∞} (1 − i a p̂/(Nħ))^N ψ = exp(−i a p̂/ħ) ψ`,
checked pointwise for polynomial wave functions, where the right-hand side is `ψ(x − a)` by
Eq. (6.3). The scalar case is `tendsto_one_add_div_pow_exp_scalar` above. -/
def translation_limit_statement : Prop :=
  ∀ (ħ : ℝ), ħ ≠ 0 → ∀ (p : Polynomial ℂ) (a x : ℝ),
    Tendsto (fun N : ℕ => (oneMinusStep ħ a N)^[N] (polyFn p) x) atTop
      (𝓝 (polyFn p (x - a)))

end Griffiths.Ch6
