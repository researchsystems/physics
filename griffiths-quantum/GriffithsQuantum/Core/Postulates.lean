import GriffithsQuantum.Core.Hilbert

/-!
# The postulates of quantum mechanics (as used in Griffiths)

1. **States.** The state of a system is a normalized vector `Ψ` of an inner
   product space `H` (Griffiths §1.2, §3.1, §3.6).
2. **Observables.** Observables are represented by Hermitian operators
   (Griffiths §3.2).
3. **Generalized statistical interpretation.** Measuring an observable with
   discrete spectrum yields an eigenvalue `q_n`, with probability `|c_n|²`
   where `c_n = ⟨f_n|Ψ⟩` (Griffiths §3.4, Eq. 3.43).
4. **Collapse.** Immediately after the measurement the state is the
   corresponding eigenvector (Griffiths §3.4).
5. **Dynamics.** The state evolves by the Schrödinger equation
   `iħ dΨ/dt = Ĥ Ψ` (Griffiths Eqs. 1.1, 3.?).

Postulate 6 (symmetrization for identical particles, Griffiths §5.1) is
formalised in Chapter 5.

`H` is an inner product space that need not be complete (e.g. a space of
Schwartz functions, on which `x̂` and `p̂` are genuinely everywhere defined).
-/

noncomputable section

open Complex
open scoped InnerProductSpace ComplexConjugate

namespace Quantum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Postulate 1.** A (pure) state: a normalized vector. -/
structure State (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- the state vector `|Ψ⟩` -/
  vec : H
  /-- normalization `⟨Ψ|Ψ⟩ = 1` -/
  norm_eq_one : ‖vec‖ = 1

/-- **Postulate 2.** An observable: a Hermitian operator. -/
structure Observable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- the operator `Q̂` -/
  op : H →ₗ[ℂ] H
  /-- `Q̂` is Hermitian -/
  hermitian : IsHermitian op

/-- An observable with a *discrete* spectrum, given by a complete orthonormal set of
eigenvectors `f_n` with (real) eigenvalues `q_n` (Griffiths §3.3.1, Eq. 3.?). -/
structure DiscreteObservable (ι H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    extends Observable H where
  /-- the complete orthonormal eigenbasis `f_n` -/
  basis : HilbertBasis ι ℂ H
  /-- the eigenvalues `q_n` -/
  eigenvalue : ι → ℝ
  /-- `Q̂ f_n = q_n f_n` -/
  eigen : ∀ n, op (basis n) = (eigenvalue n : ℂ) • basis n

namespace DiscreteObservable

variable {ι : Type*} (Q : DiscreteObservable ι H)

/-- The coefficient `c_n = ⟨f_n|Ψ⟩` (Griffiths Eq. 3.46). -/
def coeff (ψ : H) (n : ι) : ℂ := ⟪Q.basis n, ψ⟫_ℂ

/-- **Postulate 3.** Probability of obtaining the eigenvalue `q_n`:
`|c_n|²` (Griffiths Eq. 3.43). -/
def prob (ψ : H) (n : ι) : ℝ := ‖Q.coeff ψ n‖ ^ 2

theorem prob_nonneg (ψ : H) (n : ι) : 0 ≤ Q.prob ψ n := by
  unfold prob
  positivity

/-- Auxiliary: `⟨Ψ|f_n⟩ ⟨f_n|Ψ⟩ = |⟨f_n|Ψ⟩|²` (a product of a conjugate pair). -/
private theorem term_eq_norm_sq_aux {ι : Type*} (b : HilbertBasis ι ℂ H) (ψ : H) (i : ι) :
    ⟪ψ, b i⟫_ℂ * ⟪b i, ψ⟫_ℂ = ((‖⟪b i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_conj_symm ψ (b i), mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Auxiliary: Parseval's identity for a unit vector in a Hilbert basis,
`Σ |⟨f_i|Ψ⟩|² = ‖Ψ‖² = 1`. -/
private theorem hasSum_norm_sq_inner_aux {ι : Type*} (b : HilbertBasis ι ℂ H) (ψ : H)
    (hψ : ‖ψ‖ = 1) : HasSum (fun i => ‖⟪b i, ψ⟫_ℂ‖ ^ 2) 1 := by
  have h := b.hasSum_inner_mul_inner ψ ψ
  have h1 : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  rw [h1] at h
  have h2 : (fun i => ⟪ψ, b i⟫_ℂ * ⟪b i, ψ⟫_ℂ) = fun i => ((‖⟪b i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    funext i; exact term_eq_norm_sq_aux b ψ i
  rw [h2, ← Complex.ofReal_one] at h
  exact Complex.hasSum_ofReal.mp h

/-- The probabilities sum to one (Griffiths Eq. 3.49). -/
theorem hasSum_prob (ψ : State H) : HasSum (fun n => Q.prob ψ.vec n) 1 :=
  hasSum_norm_sq_inner_aux Q.basis ψ.vec ψ.norm_eq_one

/-- The expansion `Ψ = Σ c_n f_n` (Griffiths Eq. 3.45). -/
theorem hasSum_coeff_smul (ψ : H) : HasSum (fun n => Q.coeff ψ n • Q.basis n) ψ := by
  have h := Q.basis.hasSum_repr ψ
  have hc : ∀ n, Q.basis.repr ψ n = Q.coeff ψ n := fun n => Q.basis.repr_apply_apply ψ n
  simpa [hc] using h

/-- `⟨Q⟩ = Σ q_n |c_n|²` (Griffiths Eq. 3.51), for a finite spectrum. -/
theorem expect_eq_sum [Fintype ι] (ψ : H) :
    expect Q.op ψ = ∑ n, (Q.eigenvalue n : ℂ) * (Q.prob ψ n : ℂ) := by
  have h := Q.basis.hasSum_inner_mul_inner ψ (Q.op ψ)
  have hterm : ∀ i, ⟪ψ, Q.basis i⟫_ℂ * ⟪Q.basis i, Q.op ψ⟫_ℂ
      = (Q.eigenvalue i : ℂ) * (Q.prob ψ i : ℂ) := by
    intro i
    have h1 : ⟪Q.basis i, Q.op ψ⟫_ℂ = (Q.eigenvalue i : ℂ) * ⟪Q.basis i, ψ⟫_ℂ := by
      rw [Q.hermitian (Q.basis i) ψ, Q.eigen i, inner_smul_left, Complex.conj_ofReal]
    have h2 : ⟪ψ, Q.basis i⟫_ℂ * ⟪Q.basis i, ψ⟫_ℂ
        = ((‖⟪Q.basis i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
      term_eq_norm_sq_aux Q.basis ψ i
    rw [h1]
    unfold prob coeff
    linear_combination (Q.eigenvalue i : ℂ) * h2
  have h3 : (fun i => ⟪ψ, Q.basis i⟫_ℂ * ⟪Q.basis i, Q.op ψ⟫_ℂ)
      = fun i => (Q.eigenvalue i : ℂ) * (Q.prob ψ i : ℂ) := funext hterm
  rw [h3] at h
  exact h.unique (hasSum_fintype _)

/-- **Postulate 4 (collapse).** After a measurement yielding `q_n`, the state
is the eigenvector `f_n` (Griffiths §3.4). -/
def collapse (n : ι) : State H := ⟨Q.basis n, Q.basis.orthonormal.1 n⟩

/-- A second measurement immediately after collapse onto `f_n` gives `q_n`
with certainty (Griffiths §3.4). -/
theorem prob_collapse [DecidableEq ι] (n k : ι) :
    Q.prob (Q.collapse n).vec k = if k = n then 1 else 0 := by
  have h : ⟪Q.basis k, Q.basis n⟫_ℂ = if k = n then 1 else 0 :=
    orthonormal_iff_ite.mp Q.basis.orthonormal k n
  unfold prob coeff collapse
  show ‖⟪Q.basis k, Q.basis n⟫_ℂ‖ ^ 2 = _
  rw [h]
  split_ifs <;> simp

end DiscreteObservable

/-! ## Dynamics -/

/-- **Postulate 5.** `Ψ(t)` solves the Schrödinger equation
`iħ dΨ/dt = Ĥ Ψ`, i.e. `dΨ/dt = −(i/ħ) Ĥ Ψ`, for a (bounded) Hamiltonian. -/
def SolvesSchrodinger (ħ : ℝ) (Ham : H →L[ℂ] H) (ψ : ℝ → H) : Prop :=
  ∀ t, HasDerivAt ψ (-(I / ħ) • Ham (ψ t)) t

/-- Conservation of probability: a Hermitian Hamiltonian preserves the norm
(Griffiths §1.4, Eq. 1.27, in the abstract setting). -/
theorem norm_conserved {ħ : ℝ} {Ham : H →L[ℂ] H} (hH : IsHermitian (Ham : H →ₗ[ℂ] H))
    {ψ : ℝ → H} (hψ : SolvesSchrodinger ħ Ham ψ) (t : ℝ) : ‖ψ t‖ = ‖ψ 0‖ := by
  -- `⟨Ψ|Ψ⟩` is constant: its derivative is `2 Re(-(i/ħ)⟨Ψ|ĤΨ⟩) = 0`, since `⟨Ψ|ĤΨ⟩` is real.
  have hderiv : ∀ s, HasDerivAt (fun u => ⟪ψ u, ψ u⟫_ℂ) 0 s := by
    intro s
    have h := HasDerivAt.inner ℂ (hψ s) (hψ s)
    convert h using 1
    have hH' : ⟪Ham (ψ s), ψ s⟫_ℂ = ⟪ψ s, Ham (ψ s)⟫_ℂ := (hH (ψ s) (ψ s)).symm
    have hc : (-(I / (ħ : ℂ))) + conj (-(I / (ħ : ℂ))) = 0 := by
      rw [Complex.ext_iff]; simp <;> ring
    simp only [inner_smul_left, inner_smul_right]
    rw [hH']
    linear_combination (-(⟪ψ s, Ham (ψ s)⟫_ℂ)) * hc
  have hconst : ∀ u, ⟪ψ u, ψ u⟫_ℂ = ⟪ψ 0, ψ 0⟫_ℂ := fun u =>
    is_const_of_deriv_eq_zero (f := fun v => ⟪ψ v, ψ v⟫_ℂ)
      (fun v => (hderiv v).differentiableAt) (fun v => (hderiv v).deriv) u 0
  have h := hconst t
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖ψ t‖ ^ 2 = ‖ψ 0‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- **Generalized Ehrenfest theorem** (Griffiths Eq. 3.73) for a
time-independent observable:
`d⟨Q⟩/dt = (i/ħ) ⟨[Ĥ, Q̂]⟩`. -/
theorem ehrenfest {ħ : ℝ} {Ham : H →L[ℂ] H} (hH : IsHermitian (Ham : H →ₗ[ℂ] H))
    {ψ : ℝ → H} (hψ : SolvesSchrodinger ħ Ham ψ) (Q : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun s => expect (Q : H →ₗ[ℂ] H) (ψ s))
      ((I / ħ) * expect ((⁅Ham, Q⁆ : H →L[ℂ] H) : H →ₗ[ℂ] H) (ψ t)) t := by
  have hQψ : ∀ s, HasDerivAt (fun u => Q (ψ u)) (Q (-(I / ħ) • Ham (ψ s))) s := by
    intro s
    have h := ((Q.restrictScalars ℝ).hasFDerivAt (x := ψ s)).comp_hasDerivAt s (hψ s)
    exact h
  have hd := HasDerivAt.inner ℂ (hψ t) (hQψ t)
  have hfun : (fun s => expect (Q : H →ₗ[ℂ] H) (ψ s)) = fun u => ⟪ψ u, Q (ψ u)⟫_ℂ := rfl
  have hcomm : expect ((⁅Ham, Q⁆ : H →L[ℂ] H) : H →ₗ[ℂ] H) (ψ t)
      = ⟪ψ t, Ham (Q (ψ t))⟫_ℂ - ⟪ψ t, Q (Ham (ψ t))⟫_ℂ := by
    simp only [expect, Ring.lie_def, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.coe_coe]
    rw [inner_sub_right]
  have hH' : ⟪Ham (ψ t), Q (ψ t)⟫_ℂ = ⟪ψ t, Ham (Q (ψ t))⟫_ℂ := (hH (ψ t) (Q (ψ t))).symm
  have hc : (starRingEnd ℂ) (I / (ħ : ℂ)) = -(I / (ħ : ℂ)) := by
    rw [map_div₀, Complex.conj_I, Complex.conj_ofReal, neg_div]
  rw [hfun, hcomm]
  convert hd using 1
  simp only [map_neg, map_smul, inner_neg_left, inner_neg_right, inner_smul_left,
    inner_smul_right, map_div₀, Complex.conj_I, Complex.conj_ofReal, hH', smul_eq_mul]
  ring

/-- A stationary state: if `Ĥ ψ₀ = E ψ₀` then `Ψ(t) = e^{−iEt/ħ} ψ₀` solves the
Schrödinger equation (Griffiths §2.1 in the abstract setting). -/
theorem stationary_solves {ħ E : ℝ} {Ham : H →L[ℂ] H} {ψ₀ : H}
    (h : Ham ψ₀ = (E : ℂ) • ψ₀) :
    SolvesSchrodinger ħ Ham (fun t => exp (-I * E * t / ħ) • ψ₀) := by
  intro t
  have hfun : (fun s : ℝ => exp (-I * E * s / ħ)) = fun s : ℝ => exp ((-I * E / ħ) * (s : ℂ)) := by
    funext s
    congr 1
    ring
  have hlin : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t :=
    HasDerivAt.ofReal_comp (hasDerivAt_id t)
  have hexp : HasDerivAt (fun s : ℝ => exp ((-I * E / ħ) * (s : ℂ)))
      (exp ((-I * E / ħ) * (t : ℂ)) * ((-I * E / ħ) * 1)) t :=
    (hlin.const_mul (-I * E / ħ : ℂ)).cexp
  have key : -(I / ħ) • Ham (exp (-I * E * t / ħ) • ψ₀)
      = (exp ((-I * E / ħ) * (t : ℂ)) * ((-I * E / ħ) * 1)) • ψ₀ := by
    rw [map_smul, h]
    simp only [smul_smul]
    congr 1
    ring_nf
  show HasDerivAt (fun s : ℝ => exp (-I * E * s / ħ) • ψ₀)
    (-(I / ħ) • Ham (exp (-I * E * t / ħ) • ψ₀)) t
  have hexp' : HasDerivAt (fun s : ℝ => exp (-I * E * s / ħ))
      (exp ((-I * E / ħ) * (t : ℂ)) * ((-I * E / ħ) * 1)) t := by
    rw [hfun]; exact hexp
  rw [key]
  exact hexp'.smul_const ψ₀

/-- **Energy–time uncertainty principle** (Griffiths Eq. 3.76):
`σ_H σ_Q ≥ (ħ/2) |d⟨Q⟩/dt|`. -/
theorem energy_time_uncertainty {ħ : ℝ} (hħ : 0 < ħ) {Ham Q : H →L[ℂ] H}
    (hH : IsHermitian (Ham : H →ₗ[ℂ] H)) (hQ : IsHermitian (Q : H →ₗ[ℂ] H))
    {ψ : ℝ → H} (hψ : SolvesSchrodinger ħ Ham ψ) (hnorm : ‖ψ 0‖ = 1) (t : ℝ) :
    ħ / 2 * ‖deriv (fun s => expect (Q : H →ₗ[ℂ] H) (ψ s)) t‖ ≤
      stdDev (Ham : H →ₗ[ℂ] H) (ψ t) * stdDev (Q : H →ₗ[ℂ] H) (ψ t) := by
  have hnt : ‖ψ t‖ = 1 := by rw [norm_conserved hH hψ t, hnorm]
  have hderiv : deriv (fun s => expect (Q : H →ₗ[ℂ] H) (ψ s)) t
      = (I / ħ) * expect ((⁅Ham, Q⁆ : H →L[ℂ] H) : H →ₗ[ℂ] H) (ψ t) :=
    (ehrenfest hH hψ Q t).deriv
  have hRob : ((expect ⁅(Ham : H →ₗ[ℂ] H), (Q : H →ₗ[ℂ] H)⁆ (ψ t) / (2 * I)).re) ^ 2
      ≤ variance (Ham : H →ₗ[ℂ] H) (ψ t) * variance (Q : H →ₗ[ℂ] H) (ψ t) :=
    uncertainty_principle hH hQ hnt
  have hcomm : ((⁅Ham, Q⁆ : H →L[ℂ] H) : H →ₗ[ℂ] H)
      = ⁅(Ham : H →ₗ[ℂ] H), (Q : H →ₗ[ℂ] H)⁆ := rfl
  rw [hderiv, hcomm]
  have h2I : (2 * I : ℂ) ≠ 0 := by simp
  have hzim : (expect ⁅(Ham : H →ₗ[ℂ] H), (Q : H →ₗ[ℂ] H)⁆ (ψ t) / (2 * I)).im = 0 :=
    expect_commutator_div_two_I_im hH hQ (ψ t)
  obtain ⟨r, hw⟩ : ∃ r : ℝ, expect ⁅(Ham : H →ₗ[ℂ] H), (Q : H →ₗ[ℂ] H)⁆ (ψ t) / (2 * I)
      = (r : ℂ) :=
    ⟨(expect ⁅(Ham : H →ₗ[ℂ] H), (Q : H →ₗ[ℂ] H)⁆ (ψ t) / (2 * I)).re,
      Complex.ext (by simp) (by simp [hzim])⟩
  have hz : expect ⁅(Ham : H →ₗ[ℂ] H), (Q : H →ₗ[ℂ] H)⁆ (ψ t) = 2 * I * (r : ℂ) := by
    rw [← hw]
    field_simp
  rw [hw, Complex.ofReal_re] at hRob
  rw [hz]
  have hnorm_eq : ‖(I / (ħ : ℂ)) * (2 * I * (r : ℂ))‖ = 2 * |r| / ħ := by
    simp [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hħ]
    ring
  rw [hnorm_eq]
  have hstep : ħ / 2 * (2 * |r| / ħ) = |r| := by
    field_simp
  rw [hstep]
  have hkey : |r| ≤ Real.sqrt (variance (Ham : H →ₗ[ℂ] H) (ψ t) * variance (Q : H →ₗ[ℂ] H) (ψ t)) :=
    Real.abs_le_sqrt hRob
  rw [Real.sqrt_mul (by unfold variance; positivity)] at hkey
  unfold stdDev
  exact hkey

end Quantum
