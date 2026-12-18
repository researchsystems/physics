import Mathlib
import GriffithsQuantum.Core.Basic
import GriffithsQuantum.Core.Hilbert

/-!
# Section 3.3 — Eigenfunctions of a Hermitian operator
(Griffiths & Schroeter, *Introduction to Quantum Mechanics*, 3rd ed.)

This file formalises the text of §3.3 (PDF pp. 105–110, book pp. 97–102):

* Example 3.1 (Eqs. 3.25–3.29): `Q̂ = i d/dφ` on `2π`-periodic functions is hermitian;
  its eigenfunctions are `A e^{−iqφ}`, periodicity forces `q ∈ ℤ`, the spectrum is `ℤ`
  and it is nondegenerate.
* §3.3.1 (discrete spectra): Theorem 1 (real eigenvalues), Theorem 2 (orthogonality of
  eigenfunctions with distinct eigenvalues), the remark that degenerate eigenfunctions
  can be orthonormalised (Gram–Schmidt), and the completeness axiom (statement only).
* §3.3.2 (continuous spectra): Example 3.2 (momentum eigenfunctions, Eqs. 3.30–3.36; the
  completeness Eqs. 3.34–3.35 are proved from Fourier inversion, the Dirac orthonormality
  Eqs. 3.31–3.33 are proved in Gaussian-regularised form), the non-normalisability of Example 3.2
  (also for complex `p`, footnote 14), and Example 3.3 (position eigenfunctions, Eqs. 3.37–3.42,
  with the Dirac delta modelled by `Measure.dirac`; Eqs. 3.38–3.40 proved in Gaussian-regularised form).
* Problems 3.7(a),(b), 3.8(a),(b), 3.9(a) (infinite well witness, levels `n ≥ 1`), 3.9(b) (statement,
  repulsive delta barrier), 3.9(c) (attractive delta well: bound state proved, continuum statement),
  and 3.10.

Problem 3.6 (the operator `d²/dφ²`) is in the preceding section's unit and is not part
of this formalisation's scope, except that Problem 3.8(b) refers to that operator; it is
defined locally below.

Conventions. Functions of the azimuthal angle `φ` are `ℝ → ℂ`, and the inner product on
`[0, 2π]` is `ipPer f g = ∫₀^{2π} f* g dφ`. Dirac delta functions are not elements of
Mathlib: a position eigenfunction `δ(x − y)` is the Dirac measure `Measure.dirac y`, acting on test
functions by integration, and the Gaussian-regularised limits are stated explicitly where the book
uses an improper integral. Where a claim is not formalised in full, it is given as a `_statement : Prop`
definition and recorded as such in the coverage report.
-/

noncomputable section

open Complex MeasureTheory Set Filter Topology intervalIntegral
open scoped InnerProductSpace ComplexConjugate Real

namespace Griffiths.Ch3

open Quantum

/-! ## §3.3.1 — Abstract theorems for hermitian operators -/

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Griffiths §3.3.1, **Theorem 1**: the eigenvalues of a hermitian operator are real.
(Proved in Core as `Quantum.eigenvalue_real`.) -/
theorem theorem1 {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) {f : H} {q : ℂ} (hf : f ≠ 0)
    (h : Q f = q • f) : q.im = 0 :=
  eigenvalue_real hQ hf h

/-- Griffiths §3.3.1, **Theorem 2**: eigenfunctions belonging to distinct eigenvalues of a
hermitian operator are orthogonal. The eigenvalue `q` of the nonzero eigenfunction `f` is real
(Theorem 1, which uses `f ≠ 0`), as in Griffiths' proof. (Proved in Core as
`Quantum.eigenvectors_orthogonal`.) -/
theorem theorem2 {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) {f g : H} {q q' : ℂ} (hf0 : f ≠ 0)
    (hf : Q f = q • f) (hg : Q g = q' • g) (hne : q ≠ q') :
    ⟪f, g⟫_ℂ = 0 :=
  eigenvectors_orthogonal hQ hf hg (theorem1 hQ hf0 hf) hne

/-- Griffiths Problem 3.7(a): any linear combination of two eigenfunctions `f`, `g` of `Q̂`
with the same eigenvalue `q` is itself an eigenfunction with eigenvalue `q`. -/
theorem problem3_7a {Q : H →ₗ[ℂ] H} {f g : H} {q : ℂ} (hf : Q f = q • f)
    (hg : Q g = q • g) (a b : ℂ) : Q (a • f + b • g) = q • (a • f + b • g) := by
  rw [map_add, map_smul, map_smul, hf, hg, smul_add, smul_comm a q, smul_comm b q]

/-- Griffiths §3.3.1, the **Axiom** (completeness of the eigenfunctions of an observable):
for every operator `Q` in the class `Obs` of observables, the eigenvectors of `Q̂` span a
dense subspace of the (complete) Hilbert space `H`. This is an axiom of the theory, so it
is recorded as a proposition rather than proved. (Griffiths notes it is provable in some
special cases, e.g. the infinite well, by Dirichlet's theorem; footnote 13.) -/
def completenessAxiom_statement [CompleteSpace H] (Obs : Set (H →ₗ[ℂ] H)) : Prop :=
  ∀ Q ∈ Obs,
    (Submodule.span ℂ {f : H | ∃ q : ℂ, Q f = q • f}).topologicalClosure = ⊤

/-- Griffiths §3.3.1, p. 98 remark: if several eigenfunctions of a hermitian operator share
the eigenvalue `q` (a degenerate subspace), the Gram–Schmidt procedure produces orthonormal
eigenfunctions with the same span. For a linearly independent finite family `f i` of
eigenvectors of `Q` with eigenvalue `q` we obtain such an orthonormal family `e i`. -/
theorem degenerate_eigenbasis {Q : H →ₗ[ℂ] H} {q : ℂ} {n : ℕ}
    (f : Fin n → H) (hf : ∀ i, Q (f i) = q • f i) (hli : LinearIndependent ℂ f) :
    ∃ e : Fin n → H, Orthonormal ℂ e ∧ (∀ i, Q (e i) = q • e i) ∧
      Submodule.span ℂ (Set.range e) = Submodule.span ℂ (Set.range f) := by
  have hspan : Submodule.span ℂ (Set.range (InnerProductSpace.gramSchmidtNormed ℂ f))
      = Submodule.span ℂ (Set.range f) :=
    (InnerProductSpace.span_gramSchmidtNormed_range f).trans (InnerProductSpace.span_gramSchmidt ℂ f)
  have hle : Submodule.span ℂ (Set.range f) ≤ Module.End.eigenspace Q q := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (hf j)
  have hmemE : ∀ i, InnerProductSpace.gramSchmidtNormed ℂ f i ∈ Module.End.eigenspace Q q := by
    intro i
    apply hle
    rw [← hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  exact ⟨InnerProductSpace.gramSchmidtNormed ℂ f,
    InnerProductSpace.gramSchmidtNormed_orthonormal hli,
    fun i => Module.End.mem_eigenspace_iff.mp (hmemE i), hspan⟩


end Abstract

/-! ## Periodic functions: Example 3.1 and Problems 3.8 -/

section Periodic

/-- Inner product on the interval `0 ≤ φ ≤ 2π` (Griffiths Eq. 3.6 with the integral
restricted to one period): `⟨f|g⟩ = ∫₀^{2π} f* g dφ`. -/
def ipPer (f g : ℝ → ℂ) : ℂ := ∫ φ in (0:ℝ)..(2 * π), conj (f φ) * g φ

/-- The operator `Q̂ = i d/dφ` of Griffiths Example 3.1, Eq. (3.25), acting on `f`. -/
def Qphi (f : ℝ → ℂ) (φ : ℝ) : ℂ := I * deriv f φ

/-- The second-derivative operator `d²/dφ²` of Griffiths Problem 3.6. -/
def Q2phi (f : ℝ → ℂ) (φ : ℝ) : ℂ := deriv (deriv f) φ

/-- Integration by parts on one period for periodic `C¹` functions:
`∫₀^{2π} f* g' dφ = −∫₀^{2π} (f')* g dφ` (the boundary term vanishes by periodicity;
this is the step used in Griffiths Example 3.1). -/
theorem ibp_periodic {f g : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfp : Function.Periodic f (2 * π)) (hgp : Function.Periodic g (2 * π)) :
    ∫ φ in (0:ℝ)..(2 * π), conj (f φ) * deriv g φ
      = -∫ φ in (0:ℝ)..(2 * π), conj (deriv f φ) * g φ := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hu : ∀ x ∈ uIcc (0:ℝ) (2 * π),
      HasDerivAt (fun y => conj (f y)) (conj (deriv f x)) x := fun x _ =>
    (hfd x).hasDerivAt.star
  have hv : ∀ x ∈ uIcc (0:ℝ) (2 * π), HasDerivAt g (deriv g x) x := fun x _ =>
    (hgd x).hasDerivAt
  have hf'c : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hg'c : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hu'i : IntervalIntegrable (fun x => conj (deriv f x)) volume (0:ℝ) (2 * π) :=
    (Complex.continuous_conj.comp hf'c).intervalIntegrable _ _
  have hv'i : IntervalIntegrable (deriv g) volume (0:ℝ) (2 * π) :=
    hg'c.intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'i hv'i]
  have h1 : f (2 * π) = f 0 := by simpa using hfp 0
  have h2 : g (2 * π) = g 0 := by simpa using hgp 0
  simp [h1, h2]

/-- Griffiths Example 3.1 (Eq. 3.25 and the integration-by-parts display): `Q̂ = i d/dφ` is
hermitian on `2π`-periodic `C¹` functions, `⟨f|Q̂g⟩ = ⟨Q̂f|g⟩`. -/
theorem example31_hermitian {f g : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfp : Function.Periodic f (2 * π)) (hgp : Function.Periodic g (2 * π)) :
    ipPer f (Qphi g) = ipPer (Qphi f) g := by
  unfold ipPer Qphi
  have key := ibp_periodic hf hg hfp hgp
  have e1 : ∫ φ in (0:ℝ)..(2 * π), conj (f φ) * (I * deriv g φ)
      = I * ∫ φ in (0:ℝ)..(2 * π), conj (f φ) * deriv g φ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext φ
    ring
  have e2 : ∫ φ in (0:ℝ)..(2 * π), conj (I * deriv f φ) * g φ
      = -I * ∫ φ in (0:ℝ)..(2 * π), conj (deriv f φ) * g φ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext φ
    simp only [map_mul, Complex.conj_I]
    ring
  rw [e1, e2, key]
  ring

/-- Auxiliary identity: `I * I = -1` in the form used to solve `i f' = q f`. -/
private lemma I_sq' : I ^ 2 = -1 := Complex.I_sq

/-- Solution of a first-order linear ODE `f' = c f` on `ℝ` (used for Griffiths Eqs.
3.27–3.28 and 3.30): `f(x) = f(0) e^{c x}`. -/
theorem ode_exp_general {f : ℝ → ℂ} {c : ℂ} (hf : Differentiable ℝ f)
    (h : ∀ x, deriv f x = c * f x) : ∀ x, f x = f 0 * exp (c * x) := by
  have hlin : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := fun x => by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hcd : ∀ x, HasDerivAt (fun y : ℝ => f y * exp (-c * y)) 0 x := by
    intro x
    have hexp : HasDerivAt (fun y : ℝ => exp (-c * (y : ℂ))) (exp (-c * x) * (-c)) x := by
      convert ((hlin x).const_mul (-c)).cexp using 1
      ring
    have hprod := (hf x).hasDerivAt.mul hexp
    convert hprod using 1
    rw [h x]
    ring
  have hconst : ∀ x, f x * exp (-c * x) = f 0 * exp (-c * 0) := by
    intro x
    exact is_const_of_deriv_eq_zero (fun y => (hcd y).differentiableAt)
      (fun y => (hcd y).deriv) x 0
  intro x
  have hx : exp (-c * x) ≠ 0 := exp_ne_zero _
  calc f x = (f x * exp (-c * x)) * exp (c * x) := by
        rw [mul_assoc, ← exp_add]
        have : -c * (x : ℂ) + c * x = 0 := by ring
        rw [this, exp_zero, mul_one]
    _ = f 0 * exp (c * x) := by
        rw [hconst x]
        simp

/-- Griffiths Eqs. (3.27)–(3.28): the general solution of the eigenvalue equation
`i d f/dφ = q f` is `f(φ) = A e^{−iqφ}`, with `A = f(0)`. -/
theorem eigen_general {f : ℝ → ℂ} {q : ℂ} (hf : Differentiable ℝ f)
    (h : ∀ φ, Qphi f φ = q * f φ) : ∀ φ, f φ = f 0 * exp (-I * q * φ) := by
  apply ode_exp_general hf
  intro x
  have h' := h x
  unfold Qphi at h'
  linear_combination (-I) * h' + deriv f x * I_sq'

/-- Griffiths Eq. (3.29): `e^{−iq·2π} = 1` if and only if `q` is an integer. -/
theorem eq3_29_iff (q : ℂ) : exp (-I * q * (2 * π)) = 1 ↔ ∃ n : ℤ, q = n := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have h2 : (2 * π * I : ℂ) * (q + n) = 0 := by linear_combination (-1 : ℂ) * hn
    have hne : (2 * π * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
    have := (mul_eq_zero.mp h2).resolve_left hne
    exact ⟨-n, by push_cast; linear_combination this⟩
  · rintro ⟨n, rfl⟩
    rw [show -I * (n : ℂ) * (2 * π) = ((-n : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
    exact exp_int_mul_two_pi_mul_I _

/-- Griffiths Example 3.1 (Eqs. 3.26–3.29): every eigenfunction of `Q̂ = i d/dφ` on
periodic `C¹` functions with eigenvalue `q` has `q ∈ ℤ`. -/
theorem example31_eigen_integer {f : ℝ → ℂ} {q : ℂ} (hf : ContDiff ℝ 1 f)
    (hfp : Function.Periodic f (2 * π)) (hne : f ≠ 0) (heig : ∀ φ, Qphi f φ = q * f φ) :
    ∃ n : ℤ, q = n := by
  have hgen := eigen_general (hf.differentiable (by norm_num)) heig
  have hf0 : f 0 ≠ 0 := by
    intro h0
    apply hne
    funext φ
    simp [hgen φ, h0]
  have hper : f (2 * π) = f 0 := by simpa using hfp 0
  have h4 : f 0 * exp (-I * q * ((2 * π : ℝ) : ℂ)) = f 0 * 1 := by
    rw [mul_one, ← hgen (2 * π)]
    exact hper
  have h5 : exp (-I * q * (2 * (π : ℂ))) = 1 := by
    have h6 := mul_left_cancel₀ hf0 h4
    push_cast at h6
    exact h6
  exact (eq3_29_iff q).mp h5

/-- Griffiths Example 3.1 (Eqs. 3.27–3.29): the spectrum of `Q̂ = i d/dφ` on periodic `C¹`
functions is the set of all integers, `{ q | ∃ eigenfunction with eigenvalue q } = ℤ`. -/
theorem example31_spectrum :
    {q : ℂ | ∃ f : ℝ → ℂ, ContDiff ℝ 1 f ∧ Function.Periodic f (2 * π) ∧ f ≠ 0 ∧
      ∀ φ, Qphi f φ = q * f φ} = {q : ℂ | ∃ n : ℤ, q = n} := by
  ext q
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, hfp, hne, heig⟩
    exact example31_eigen_integer hf hfp hne heig
  · rintro ⟨n, rfl⟩
    refine ⟨fun φ => exp (-I * (n : ℂ) * (φ : ℂ)), ?_, ?_, ?_, ?_⟩
    · have hofr : ContDiff ℝ 1 (fun φ : ℝ => (φ : ℂ)) := Complex.ofRealCLM.contDiff
      exact (contDiff_const.mul hofr).cexp
    · intro x
      show exp (-I * (n : ℂ) * ((x + 2 * π : ℝ) : ℂ)) = exp (-I * (n : ℂ) * (x : ℂ))
      rw [show -I * (n : ℂ) * ((x + 2 * π : ℝ) : ℂ)
          = -I * (n : ℂ) * (x : ℂ) + ((-n : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
        exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    · intro h
      have := congrFun h 0
      simp at this
    · intro φ
      have hl : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 φ := by
        simpa using (hasDerivAt_id φ).ofReal_comp
      have hd := ((hl.const_mul (-I * (n : ℂ))).cexp)
      have hderiv : deriv (fun φ : ℝ => exp (-I * (n : ℂ) * (φ : ℂ))) φ
          = exp (-I * (n : ℂ) * (φ : ℂ)) * (-I * (n : ℂ)) := by
        rw [show (fun φ : ℝ => exp (-I * (n : ℂ) * (φ : ℂ)))
            = fun y : ℝ => exp (-I * (n : ℂ) * (y : ℂ)) from rfl]
        convert hd.deriv using 2
        ring
      unfold Qphi
      rw [hderiv]
      linear_combination (-(n : ℂ) * exp (-I * (n : ℂ) * (φ : ℂ))) * I_sq'

/-- Griffiths Example 3.1: the eigenvalues of `Q̂ = i d/dφ` are nondegenerate. Every
eigenfunction with eigenvalue `q` is a constant multiple of `e^{−iqφ}`, so the
eigenspace is one-dimensional. -/
theorem example31_nondegenerate {f : ℝ → ℂ} {q : ℂ} (hf : Differentiable ℝ f)
    (h : ∀ φ, Qphi f φ = q * f φ) : ∃ A : ℂ, ∀ φ, f φ = A * exp (-I * q * φ) :=
  ⟨f 0, eigen_general hf h⟩

/-- Griffiths Problem 3.8(a), first part: the eigenvalues of the hermitian operator of
Example 3.1 are real (they are integers). -/
theorem problem3_8a_real {f : ℝ → ℂ} {q : ℂ} (hf : ContDiff ℝ 1 f)
    (hfp : Function.Periodic f (2 * π)) (hne : f ≠ 0) (heig : ∀ φ, Qphi f φ = q * f φ) :
    q.im = 0 := by
  obtain ⟨n, rfl⟩ := example31_eigen_integer hf hfp hne heig
  simp

/-- Integral of `e^{ikφ}` over one period vanishes for a nonzero integer `k`. -/
theorem integral_exp_int_mul_period (k : ℤ) (hk : k ≠ 0) :
    ∫ φ in (0:ℝ)..(2 * π), exp (I * (k : ℂ) * (φ : ℂ)) = 0 := by
  have hIk : (I : ℂ) * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hk)
  have hF : ∀ x ∈ uIcc (0:ℝ) (2 * π),
      HasDerivAt (fun φ : ℝ => exp (I * (k : ℂ) * (φ : ℂ)) / (I * (k : ℂ)))
        (exp (I * (k : ℂ) * (x : ℂ))) x := by
    intro x _
    have hl : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have := ((hl.const_mul (I * (k : ℂ))).cexp).div_const (I * (k : ℂ))
    convert this using 1
    rw [mul_one, mul_div_assoc, div_self hIk, mul_one]
  have hint : IntervalIntegrable (fun φ : ℝ => exp (I * (k : ℂ) * (φ : ℂ))) volume 0 (2 * π) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have e1 : exp (I * (k : ℂ) * ((2 * π : ℝ) : ℂ)) = 1 := by
    rw [show I * (k : ℂ) * ((2 * π : ℝ) : ℂ) = (k : ℤ) * (2 * π * I) by push_cast; ring]
    exact exp_int_mul_two_pi_mul_I k
  show exp (I * (k : ℂ) * ((2 * π : ℝ) : ℂ)) / (I * (k : ℂ))
      - exp (I * (k : ℂ) * ((0 : ℝ) : ℂ)) / (I * (k : ℂ)) = 0
  rw [e1]
  simp

/-- Griffiths Problem 3.8(a), second part: eigenfunctions of `Q̂ = i d/dφ` belonging to
distinct eigenvalues are orthogonal on `[0, 2π]`. -/
theorem problem3_8a_orthogonal {f g : ℝ → ℂ} {q q' : ℂ} (hf : ContDiff ℝ 1 f)
    (hfp : Function.Periodic f (2 * π)) (hfne : f ≠ 0) (hfe : ∀ φ, Qphi f φ = q * f φ)
    (hg : ContDiff ℝ 1 g) (hgp : Function.Periodic g (2 * π)) (hgne : g ≠ 0)
    (hge : ∀ φ, Qphi g φ = q' * g φ) (hne : q ≠ q') : ipPer f g = 0 := by
  obtain ⟨n, rfl⟩ := example31_eigen_integer hf hfp hfne hfe
  obtain ⟨m, rfl⟩ := example31_eigen_integer hg hgp hgne hge
  have hfgen := eigen_general (hf.differentiable (by norm_num)) hfe
  have hggen := eigen_general (hg.differentiable (by norm_num)) hge
  have hk : n - m ≠ 0 := by
    intro h
    apply hne
    have : n = m := by omega
    rw [this]
  have hc : ∀ (k : ℤ) (φ : ℝ), conj (exp (-I * (k : ℂ) * (φ : ℂ))) = exp (I * (k : ℂ) * (φ : ℂ)) := by
    intro k φ
    have hz : conj (-I * (k : ℂ) * (φ : ℂ)) = I * (k : ℂ) * (φ : ℂ) := by
      simp only [map_mul, map_neg, Complex.conj_I, map_intCast, Complex.conj_ofReal]
      ring
    rw [← Complex.exp_conj, hz]
  have hpt : ∀ φ : ℝ, conj (f φ) * g φ
      = conj (f 0) * g 0 * exp (I * (((n - m : ℤ)) : ℂ) * (φ : ℂ)) := by
    intro φ
    rw [hfgen φ, hggen φ, map_mul, hc]
    have e : exp (I * (n : ℂ) * (φ : ℂ)) * exp (-I * (m : ℂ) * (φ : ℂ))
        = exp (I * (((n - m : ℤ)) : ℂ) * (φ : ℂ)) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    linear_combination (conj (f 0) * g 0) * e
  have hI : ∫ φ in (0:ℝ)..(2 * π), conj (f φ) * g φ
      = ∫ φ in (0:ℝ)..(2 * π), conj (f 0) * g 0 * exp (I * (((n - m : ℤ)) : ℂ) * (φ : ℂ)) :=
    intervalIntegral.integral_congr (fun φ _ => hpt φ)
  unfold ipPer
  rw [hI, intervalIntegral.integral_const_mul, integral_exp_int_mul_period _ hk, mul_zero]

end Periodic

/-! ## Problem 3.7(b): exponentials as eigenfunctions of `d²/dx²` -/

section ExpPair

/-- `f(x) = eˣ` as a complex function (Griffiths Problem 3.7(b)). -/
def expPlus (x : ℝ) : ℂ := (Real.exp x : ℂ)

/-- `g(x) = e^{−x}` as a complex function (Griffiths Problem 3.7(b)). -/
def expMinus (x : ℝ) : ℂ := (Real.exp (-x) : ℂ)

lemma hasDerivAt_expPlus (x : ℝ) : HasDerivAt expPlus (expPlus x) x :=
  (Real.hasDerivAt_exp x).ofReal_comp

lemma hasDerivAt_expMinus (x : ℝ) : HasDerivAt expMinus (-expMinus x) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have h2 := h1.ofReal_comp
  convert h2 using 1
  · rfl
  · simp [expMinus]

lemma deriv_expPlus : deriv expPlus = expPlus := funext fun x => (hasDerivAt_expPlus x).deriv

lemma deriv_expMinus : deriv expMinus = fun x => -expMinus x :=
  funext fun x => (hasDerivAt_expMinus x).deriv

/-- Griffiths Problem 3.7(b): `f(x) = eˣ` and `g(x) = e^{−x}` are eigenfunctions of
`d²/dx²` with the same eigenvalue `1`. -/
theorem problem3_7b_eigen :
    (∀ x, deriv (deriv expPlus) x = 1 * expPlus x) ∧
      (∀ x, deriv (deriv expMinus) x = 1 * expMinus x) := by
  constructor
  · intro x
    rw [deriv_expPlus, deriv_expPlus, one_mul]
  · intro x
    have hn : HasDerivAt (fun y => -expMinus y) (-(-expMinus x)) x := (hasDerivAt_expMinus x).neg
    rw [deriv_expMinus, hn.deriv, one_mul, neg_neg]

/-- Sum and difference of the two exponentials (Griffiths Problem 3.7(b)):
`comboPlus = f + g = 2 cosh x`, `comboMinus = f − g = 2 sinh x`. -/
def comboPlus (x : ℝ) : ℂ := expPlus x + expMinus x

/-- `f − g` (see `comboPlus`). -/
def comboMinus (x : ℝ) : ℂ := expPlus x - expMinus x

lemma deriv_comboPlus : deriv comboPlus = comboMinus := by
  funext x
  have h : HasDerivAt (fun y => expPlus y + expMinus y) (expPlus x + -expMinus x) x :=
    (hasDerivAt_expPlus x).add (hasDerivAt_expMinus x)
  have hc : comboPlus = fun y => expPlus y + expMinus y := rfl
  rw [hc, h.deriv]
  simp [comboMinus, sub_eq_add_neg]

lemma deriv_comboMinus : deriv comboMinus = comboPlus := by
  funext x
  have h : HasDerivAt (fun y => expPlus y - expMinus y) (expPlus x - -expMinus x) x :=
    (hasDerivAt_expPlus x).sub (hasDerivAt_expMinus x)
  have hc : comboMinus = fun y => expPlus y - expMinus y := rfl
  rw [hc, h.deriv]
  simp [comboPlus, sub_eq_add_neg]

/-- Problem 3.7(b): the two combinations are eigenfunctions of `d²/dx²` with eigenvalue `1`. -/
theorem problem3_7b_combos_eigen :
    (∀ x, deriv (deriv comboPlus) x = 1 * comboPlus x) ∧
      (∀ x, deriv (deriv comboMinus) x = 1 * comboMinus x) := by
  constructor
  · intro x
    rw [deriv_comboPlus, deriv_comboMinus, one_mul]
  · intro x
    rw [deriv_comboMinus, deriv_comboPlus, one_mul]

/-- The integrand `(f + g)* (f − g)` of the orthogonality integral in Problem 3.7(b). -/
def orthoIntegrand (x : ℝ) : ℂ := conj (comboPlus x) * comboMinus x

lemma orthoIntegrand_neg (x : ℝ) : orthoIntegrand (-x) = -orthoIntegrand x := by
  unfold orthoIntegrand comboPlus comboMinus expPlus expMinus
  simp only [neg_neg, map_add, Complex.conj_ofReal]
  ring

/-- Griffiths Problem 3.7(b): the two combinations `f + g` and `f − g` are orthogonal on
`(−1, 1)`, `∫₋₁¹ (f + g)* (f − g) dx = 0`. (The integrand is odd, so the integral vanishes.) -/
theorem problem3_7b_orthogonal :
    ∫ x in (-1:ℝ)..1, conj (comboPlus x) * comboMinus x = 0 := by
  have h1 : ∫ x in (-1:ℝ)..1, orthoIntegrand (-x) = -∫ x in (-1:ℝ)..1, orthoIntegrand x := by
    simp only [orthoIntegrand_neg, intervalIntegral.integral_neg]
  have h2 : ∫ x in (-1:ℝ)..1, orthoIntegrand (-x) = ∫ x in (-1:ℝ)..1, orthoIntegrand x := by
    rw [intervalIntegral.integral_comp_neg]
    norm_num
  have h3 : (2:ℂ) * ∫ x in (-1:ℝ)..1, orthoIntegrand x = 0 := by
    linear_combination h1 - h2
  exact (mul_eq_zero.mp h3).resolve_left two_ne_zero

/-- Griffiths Problem 3.7(b): the two combinations are genuinely nonzero, so `f + g` and `f − g`
are a pair of nonzero, orthogonal eigenfunctions (not the trivial zero function). Evaluating
`f + g` at `0` gives `2`, and `f − g` at `1` gives `e − e⁻¹ ≠ 0`. -/
theorem problem3_7b_nonzero : comboPlus ≠ 0 ∧ comboMinus ≠ 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp [comboPlus, expPlus, expMinus] at h0
  · intro h
    have h1 := congrFun h 1
    simp only [comboMinus, expPlus, expMinus, Pi.zero_apply] at h1
    have he : Real.exp 1 = Real.exp (-1) := by
      have := sub_eq_zero.mp h1
      exact_mod_cast this
    have := Real.exp_injective he
    norm_num at this

end ExpPair

/-! ## Periodic functions: Problem 3.8(b) and auxiliary lemmas -/

section Periodic2

/-- Derivative of a `2π`-periodic function is `2π`-periodic. -/
lemma periodic_deriv_of {g : ℝ → ℂ} {c : ℝ} (hg : Function.Periodic g c) :
    Function.Periodic (deriv g) c := by
  intro x
  rw [← deriv_comp_add_const, show (fun y => g (y + c)) = g from funext hg]

/-- Integration by parts twice on one period for periodic `C²` functions:
`∫₀^{2π} f* g'' dφ = ∫₀^{2π} (f'')* g dφ` (used in Problem 3.8(b)). -/
theorem ibp_periodic2 {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfp : Function.Periodic f (2 * π)) (hgp : Function.Periodic g (2 * π)) :
    ∫ φ in (0:ℝ)..(2 * π), conj (f φ) * deriv (deriv g) φ
      = ∫ φ in (0:ℝ)..(2 * π), conj (deriv (deriv f) φ) * g φ := by
  have hf1' : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1' : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (n := 1) (by exact hf)
  have hg1 : ContDiff ℝ 1 (deriv g) := ContDiff.deriv' (n := 1) (by exact hg)
  have h1 := ibp_periodic hf1' hg1 hfp (periodic_deriv_of hgp)
  have h2 := ibp_periodic hf1 hg1' (periodic_deriv_of hfp) hgp
  rw [h1, h2, neg_neg]

/-- Griffiths Problem 3.8(b) (hermiticity of Problem 3.6's operator `d²/dφ²`): on
`2π`-periodic `C²` functions, `⟨f|Q̂g⟩ = ⟨Q̂f|g⟩` for `Q̂ = d²/dφ²`. -/
theorem problem3_8b_hermitian {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfp : Function.Periodic f (2 * π)) (hgp : Function.Periodic g (2 * π)) :
    ipPer f (Q2phi g) = ipPer (Q2phi f) g := by
  unfold ipPer Q2phi
  exact ibp_periodic2 hf hg hfp hgp

/-- Scalar multiplication pulls out of the periodic inner product (right slot). -/
lemma ipPer_smul_right (f g : ℝ → ℂ) (c : ℂ) :
    ipPer f (fun φ => c * g φ) = c * ipPer f g := by
  unfold ipPer
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  ext φ
  ring

/-- Scalar multiplication pulls out of the periodic inner product, conjugated (left slot). -/
lemma ipPer_smul_left (f g : ℝ → ℂ) (c : ℂ) :
    ipPer (fun φ => c * f φ) g = conj c * ipPer f g := by
  unfold ipPer
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  ext φ
  simp only [map_mul]
  ring

/-- The periodic inner product of a nonzero continuous periodic function with itself is
nonzero (it is the integral of the nonnegative function `‖f‖²`, which is positive on an
open subinterval of `(0, 2π)`). -/
lemma ipPer_self_ne_zero {f : ℝ → ℂ} (hc : Continuous f) (hp : Function.Periodic f (2 * π))
    (hne : f ≠ 0) : ipPer f f ≠ 0 := by
  obtain ⟨x0, hx0⟩ := Function.ne_iff.mp hne
  have hx0' : f x0 ≠ 0 := hx0
  obtain ⟨x1, hx1, hfx⟩ := hp.exists_mem_Ico₀ (by positivity) x0
  have hx1ne : f x1 ≠ 0 := by
    rw [← hfx]
    exact hx0'
  have hnorm : Continuous fun y => ‖f y‖ ^ 2 := by fun_prop
  have hU : IsOpen {y : ℝ | 0 < ‖f y‖ ^ 2} := isOpen_lt continuous_const hnorm
  have hx1U : x1 ∈ {y : ℝ | 0 < ‖f y‖ ^ 2} := pow_pos (norm_pos_iff.mpr hx1ne) 2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x1 hx1U
  obtain ⟨hx1a, hx1b⟩ := hx1
  set b := min (x1 + ε / 2) (2 * π) with hbdef
  have hb : x1 < b := lt_min (by linarith) (by linarith [Real.pi_pos])
  have hsub : Ioo x1 b ⊆ Function.support (fun y => ‖f y‖ ^ 2) ∩ Ioc 0 (2 * π) := by
    intro y hy
    have hyb : y < b := hy.2
    have hyball : y ∈ Metric.ball x1 ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · linarith [hy.1]
      · linarith [hy.2, min_le_left (x1 + ε / 2) (2 * π)]
    refine ⟨Function.mem_support.mpr ?_, ?_, ?_⟩
    · exact (hball hyball : 0 < ‖f y‖ ^ 2).ne'
    · linarith [hy.1]
    · linarith [hyb, min_le_right (x1 + ε / 2) (2 * π)]
  have hnn : 0 ≤ᵐ[volume] (fun y => ‖f y‖ ^ 2) :=
    Filter.Eventually.of_forall (fun y => by positivity)
  have hint : IntervalIntegrable (fun y => ‖f y‖ ^ 2) volume 0 (2 * π) :=
    hnorm.intervalIntegrable _ _
  have hpos : 0 < ∫ y in (0:ℝ)..(2 * π), ‖f y‖ ^ 2 := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae hnn hint]
    refine ⟨by positivity, ?_⟩
    calc (0:ENNReal) < volume (Ioo x1 b) := by
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hb)
      _ ≤ volume (Function.support (fun y => ‖f y‖ ^ 2) ∩ Ioc 0 (2 * π)) :=
          measure_mono hsub
  have hE : ipPer f f = ((∫ y in (0:ℝ)..(2 * π), ‖f y‖ ^ 2 : ℝ) : ℂ) := by
    unfold ipPer
    rw [← intervalIntegral.integral_ofReal]
    congr 1
    ext y
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hE]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Griffiths Problem 3.8(b): the eigenvalues of `d²/dφ²` on periodic `C²` functions are
real. -/
theorem problem3_8b_real {f : ℝ → ℂ} {q : ℂ} (hf : ContDiff ℝ 2 f)
    (hfp : Function.Periodic f (2 * π)) (hne : f ≠ 0) (heig : ∀ φ, Q2phi f φ = q * f φ) :
    q.im = 0 := by
  have hP := ipPer_self_ne_zero hf.continuous hfp hne
  have hH := problem3_8b_hermitian hf hf hfp hfp
  have hQ : Q2phi f = fun φ => q * f φ := funext heig
  have L : ipPer f (Q2phi f) = q * ipPer f f := by
    rw [hQ, ipPer_smul_right]
  have R : ipPer (Q2phi f) f = conj q * ipPer f f := by
    rw [hQ, ipPer_smul_left]
  have hqc : conj q = q := by
    apply mul_right_cancel₀ hP
    rw [← R, ← L]
    exact hH.symm
  exact conj_eq_iff_im.mp hqc

/-- Griffiths Problem 3.8(b): eigenfunctions of `d²/dφ²` on periodic `C²` functions that
belong to distinct eigenvalues are orthogonal on `[0, 2π]`. -/
theorem problem3_8b_orthogonal {f g : ℝ → ℂ} {q q' : ℂ} (hf : ContDiff ℝ 2 f)
    (hfp : Function.Periodic f (2 * π)) (hfne : f ≠ 0) (hfe : ∀ φ, Q2phi f φ = q * f φ)
    (hg : ContDiff ℝ 2 g) (hgp : Function.Periodic g (2 * π)) (_hgne : g ≠ 0)
    (hge : ∀ φ, Q2phi g φ = q' * g φ) (hne : q ≠ q') : ipPer f g = 0 := by
  have hqr := problem3_8b_real hf hfp hfne hfe
  have hqc : conj q = q := conj_eq_iff_im.mpr hqr
  have hH := problem3_8b_hermitian hf hg hfp hgp
  have hfun : Q2phi f = fun φ => q * f φ := funext hfe
  have hgfun : Q2phi g = fun φ => q' * g φ := funext hge
  have L1 : ipPer f (Q2phi g) = q' * ipPer f g := by
    rw [hgfun, ipPer_smul_right]
  have R1 : ipPer (Q2phi f) g = q * ipPer f g := by
    rw [hfun, ipPer_smul_left, hqc]
  have key : (q' - q) * ipPer f g = 0 := by
    linear_combination -L1 + hH + R1
  exact (mul_eq_zero.mp key).resolve_left (sub_ne_zero.mpr (Ne.symm hne))

end Periodic2

/-! ## §3.3.2 — Continuous spectra: Example 3.2 (momentum) -/

section Momentum

/-- Momentum eigenfunction `f_p(x) = A e^{ipx/ħ}` (Griffiths Example 3.2, Eq. 3.30–3.32). -/
def momentumEigen (ħ p : ℝ) (A : ℂ) (x : ℝ) : ℂ := A * exp (I * (p : ℂ) / (ħ : ℂ) * (x : ℂ))

/-- Griffiths Example 3.2, Eq. (3.30): the general solution of `−iħ d f_p/dx = p f_p` is
`f_p(x) = A e^{ipx/ħ}`, with `A = f_p(0)`. -/
theorem momentum_eigen_general {ħ p : ℝ} (hħ : ħ ≠ 0) {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (h : ∀ x, -I * (ħ : ℂ) * deriv f x = (p : ℂ) * f x) :
    ∀ x, f x = f 0 * exp (I * (p : ℂ) / (ħ : ℂ) * (x : ℂ)) := by
  apply ode_exp_general hf
  intro x
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hx := h x
  field_simp
  linear_combination I * hx + ((ħ : ℂ) * deriv f x) * I_sq'

/-- Griffiths Example 3.2, Eq. (3.30): `f_p` solves the momentum eigenvalue equation. -/
theorem momentumEigen_is_eigen (ħ p : ℝ) (hħ : ħ ≠ 0) (A : ℂ) :
    ∀ x, -I * (ħ : ℂ) * deriv (momentumEigen ħ p A) x = (p : ℂ) * momentumEigen ħ p A x := by
  intro x
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hl : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hE := ((hl.const_mul (I * (p : ℂ) / (ħ : ℂ))).cexp).const_mul A
  have hd : deriv (momentumEigen ħ p A) x
      = A * (exp (I * (p : ℂ) / (ħ : ℂ) * (x : ℂ)) * (I * (p : ℂ) / (ħ : ℂ) * 1)) := by
    unfold momentumEigen
    exact hE.deriv
  rw [hd]
  unfold momentumEigen
  field_simp
  linear_combination (-(A * (p : ℂ))) * I_sq'

/-- Griffiths Eq. (3.32): with `A = 1/√(2πħ)`, the factor `2πħ |A|²` equals `1`. -/
theorem eq3_32_normalization {ħ : ℝ} (hħ : 0 < ħ) :
    (1 / Real.sqrt (2 * π * ħ)) ^ 2 * (2 * π * ħ) = 1 := by
  have hpos : 0 < 2 * π * ħ := by positivity
  rw [div_pow, Real.sq_sqrt hpos.le]
  field_simp

/-- The Gaussian-regularised overlap `∫ e^{−εx²} e^{i(p−p₀)x/ħ} dx` of two momentum eigenfunctions
(the integral in Griffiths Eq. 3.31 with the cutoff `e^{−εx²}`, `ε > 0`). -/
def momentumGaussOverlap (ħ ε p p₀ : ℝ) : ℂ :=
  ∫ x : ℝ, exp (-(ε : ℂ) * (x : ℂ) ^ 2) * exp (I * ((p - p₀ : ℝ) : ℂ) * (x : ℂ) / (ħ : ℂ))

/-- Griffiths Eq. (3.31) (proved as `momentumDiracOrthonormality_proved`, via the closed form of the
Gaussian overlap and the Gaussian approximate identity). For `ħ > 0` and `f_p(x) = A e^{ipx/ħ}` with `A ∈ ℂ`, the overlap
`∫ f_{p₀}* f_p dx = |A|² ∫ e^{i(p−p₀)x/ħ} dx = |A|² 2πħ δ(p − p₀)` is understood through the
Gaussian regularisation `e^{−εx²}`, `ε → 0⁺`: for every continuous, compactly supported test
function `φ` and every `p₀ ∈ ℝ`,
`∫ φ(p) (|A|² ∫ e^{−εx²} e^{i(p−p₀)x/ħ} dx) dp → 2πħ |A|² φ(p₀)`.
The hypothesis `0 < ħ` is needed: for `ħ = 0` the regularised integral diverges like `ε^{−1/2}`. -/
def momentumDiracOrthonormality_statement (ħ : ℝ) (_hħ : 0 < ħ) (A : ℂ) : Prop :=
  ∀ φ : ℝ → ℂ, Continuous φ → HasCompactSupport φ → ∀ p₀ : ℝ,
    Tendsto (fun ε : ℝ => ∫ p : ℝ, φ p * (((‖A‖ ^ 2 : ℝ) : ℂ) * momentumGaussOverlap ħ ε p p₀))
      (𝓝[>] 0) (𝓝 (((2 * π * ħ * ‖A‖ ^ 2 : ℝ) : ℂ) * φ p₀))

/-- Griffiths Eq. (3.33) (proved as `momentumDirac33_proved`): the special case `A = 1/√(2πħ)` of
Eq. (3.31) (Eq. 3.32),
for which `2πħ |A|² = 1`. The regularised pairing tends to `φ(p₀)`, i.e. `⟨f_{p₀}|f_p⟩ = δ(p − p₀)`
in the Gaussian sense. -/
def momentumDirac33_statement (ħ : ℝ) (_hħ : 0 < ħ) : Prop :=
  ∀ φ : ℝ → ℂ, Continuous φ → HasCompactSupport φ → ∀ p₀ : ℝ,
    Tendsto (fun ε : ℝ => ∫ p : ℝ,
        φ p * (((1 / (2 * π * ħ) : ℝ) : ℂ) * momentumGaussOverlap ħ ε p p₀))
      (𝓝[>] 0) (𝓝 (φ p₀))

/-- The width-dependent prefactor `c(ε) = 1/(2ħ√(πε))`. -/
def momGaussC (ħ ε : ℝ) : ℝ := 1 / (2 * ħ * Real.sqrt (π * ε))

lemma momRealIdent {ħ ε : ℝ} (hħ : 0 < ħ) (hε : 0 < ε) (d : ℝ) :
    Real.sqrt (π / ε) * Real.exp (-(d ^ 2) / (4 * ε * ħ ^ 2))
      = 2 * π * ħ * (momGaussC ħ ε * Real.exp (-π * (momGaussC ħ ε * d) ^ 2)) := by
  set s : ℝ := Real.sqrt (π * ε) with hsdef
  have hpe : 0 < π * ε := by positivity
  have hs : s ^ 2 = π * ε := Real.sq_sqrt hpe.le
  have hspos : 0 < s := Real.sqrt_pos.mpr hpe
  have hC : momGaussC ħ ε = 1 / (2 * ħ * s) := rfl
  have hroot : Real.sqrt (π / ε) = π / s := by
    have h2 : π / ε = (π / s) ^ 2 := by
      rw [div_pow, hs]
      field_simp
    rw [h2, Real.sqrt_sq (by positivity)]
  have harg : -(d ^ 2) / (4 * ε * ħ ^ 2) = -π * (momGaussC ħ ε * d) ^ 2 := by
    rw [hC]
    field_simp
    linear_combination (-4 * d ^ 2) * hs
  rw [hroot, harg, hC]
  field_simp

lemma momOverlapClosed {ħ ε : ℝ} (hħ : 0 < ħ) (hε : 0 < ε) (p p₀ : ℝ) :
    momentumGaussOverlap ħ ε p p₀
      = ((Real.sqrt (π / ε) * Real.exp (-((p - p₀) ^ 2) / (4 * ε * ħ ^ 2)) : ℝ) : ℂ) := by
  set k : ℝ := p - p₀ with hk
  set c : ℝ := -(k / (2 * ε * ħ)) with hc
  have hb : 0 < (ε : ℂ).re := by simpa using hε
  have hpt : ∀ x : ℝ, Complex.exp (-(ε : ℂ) * (x : ℂ) ^ 2) * Complex.exp (I * (k : ℂ) * (x : ℂ) / (ħ : ℂ))
      = Complex.exp (-(ε : ℂ) * ((x : ℂ) + (c : ℂ) * I) ^ 2) *
          Complex.exp (((-(k ^ 2) / (4 * ε * ħ ^ 2) : ℝ) : ℂ)) := by
    intro x
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have hħ0 : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
    rw [hc]
    push_cast
    field_simp
    linear_combination (4 * (k : ℂ) ^ 2) * Complex.I_sq
  have h1 : momentumGaussOverlap ħ ε p p₀
      = ∫ x : ℝ, Complex.exp (-(ε : ℂ) * ((x : ℂ) + (c : ℂ) * I) ^ 2) *
          Complex.exp (((-(k ^ 2) / (4 * ε * ħ ^ 2) : ℝ) : ℂ)) := by
    unfold momentumGaussOverlap
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  have hG := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb c
  rw [h1, MeasureTheory.integral_mul_const, hG]
  have hsq : ((π : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (π / ε) : ℝ) : ℂ) := by
    have hcast : (π : ℂ) / (ε : ℂ) = ((π / ε : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hε.le), Real.sqrt_eq_rpow]
  rw [hsq]
  push_cast
  ring

lemma momRegularised {ħ ε p₀ : ℝ} (s : ℝ) (hħ : 0 < ħ) (hε : 0 < ε) (χ : ℝ → ℂ) :
    ∫ p : ℝ, χ p * (((s : ℝ) : ℂ) * momentumGaussOverlap ħ ε p p₀)
      = ((2 * π * ħ * s : ℝ) : ℂ) *
          ∫ u : ℝ, (((momGaussC ħ ε * Real.exp (-π * (momGaussC ħ ε * u) ^ 2) : ℝ) : ℂ) * χ (u + p₀)) := by
  have hpt : ∀ p : ℝ, χ p * (((s : ℝ) : ℂ) * momentumGaussOverlap ħ ε p p₀)
      = ((2 * π * ħ * s : ℝ) : ℂ) *
          ((((momGaussC ħ ε * Real.exp (-π * (momGaussC ħ ε * (p - p₀)) ^ 2) : ℝ) : ℂ)) * χ ((p - p₀) + p₀)) := by
    intro p
    rw [momOverlapClosed hħ hε, momRealIdent hħ hε, sub_add_cancel]
    push_cast
    ring
  have hsub := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun u : ℝ => ((2 * π * ħ * s : ℝ) : ℂ) *
      ((((momGaussC ħ ε * Real.exp (-π * (momGaussC ħ ε * u) ^ 2) : ℝ) : ℂ)) * χ (u + p₀))) p₀
  simp only [hpt]
  rw [hsub, MeasureTheory.integral_const_mul]

lemma momTendstoC {ħ : ℝ} (hħ : 0 < ħ) :
    Tendsto (fun ε : ℝ => momGaussC ħ ε) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun ε : ℝ => 2 * ħ * Real.sqrt (π * ε)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous (fun ε : ℝ => 2 * ħ * Real.sqrt (π * ε)) := by fun_prop
      have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simpa using h0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := Set.mem_Ioi.mp hε
      show 0 < 2 * ħ * Real.sqrt (π * ε)
      have := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hε')
      positivity
  have h2 := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp h1
  refine h2.congr (fun ε => ?_)
  simp only [Function.comp, momGaussC, one_div]

lemma momTendstoApprox {ħ p₀ : ℝ} (hħ : 0 < ħ) (χ : ℝ → ℂ) (hχc : Continuous χ)
    (hχs : HasCompactSupport χ) :
    Tendsto (fun ε : ℝ => ∫ u : ℝ, (((momGaussC ħ ε * Real.exp (-π * (momGaussC ħ ε * u) ^ 2) : ℝ) : ℂ)
        * χ (u + p₀))) (𝓝[>] 0) (𝓝 (χ p₀)) := by
  have hφint : ∫ x : ℝ, Real.exp (-π * x ^ 2) = 1 := by
    rw [integral_gaussian, div_self Real.pi_pos.ne', Real.sqrt_one]
  have hcob : Tendsto (fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * Real.exp (-π * x ^ 2))
      (Bornology.cobounded ℝ) (𝓝 0) := by
    rw [Metric.cobounded_eq_cocompact]
    have := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := π) Real.pi_pos 1
    refine this.congr (fun x => ?_)
    simp [Real.norm_eq_abs]
  have hχint : Integrable χ := hχc.integrable_of_hasCompactSupport hχs
  have hg : Integrable (fun u : ℝ => χ (p₀ + u)) := hχint.comp_add_left p₀
  have hgc : ContinuousAt (fun u : ℝ => χ (p₀ + u)) 0 :=
    (hχc.comp (continuous_const.add continuous_id)).continuousAt
  have key := tendsto_integral_comp_smul_smul_of_integrable (μ := volume) (F := ℝ) (E := ℂ)
    (φ := fun x : ℝ => Real.exp (-π * x ^ 2)) (fun x => (Real.exp_pos _).le) hφint hcob hg hgc
  have hk := key.comp (momTendstoC hħ)
  rw [add_zero] at hk
  refine hk.congr (fun ε => ?_)
  simp only [Function.comp, Complex.real_smul, Module.finrank_self, pow_one, smul_eq_mul]
  congr 1
  funext x
  rw [add_comm p₀ x]

/-- Gaussian approximate identity for the momentum overlap (Eqs. 3.31 and 3.33 in the book). -/
theorem momentumApprox {ħ : ℝ} (hħ : 0 < ħ) (s : ℝ) (φ : ℝ → ℂ) (hφc : Continuous φ)
    (hφs : HasCompactSupport φ) (p₀ : ℝ) :
    Tendsto (fun ε : ℝ => ∫ p : ℝ, φ p * (((s : ℝ) : ℂ) * momentumGaussOverlap ħ ε p p₀))
      (𝓝[>] 0) (𝓝 (((2 * π * ħ * s : ℝ) : ℂ) * φ p₀)) := by
  have h := (momTendstoApprox (p₀ := p₀) hħ φ hφc hφs).const_mul ((2 * π * ħ * s : ℝ) : ℂ)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [momRegularised s hħ (Set.mem_Ioi.mp hε) φ]


/-- Griffiths Eq. (3.31) (proved): the Gaussian-regularised Dirac orthonormality of the momentum
eigenfunctions `f_p = A e^{ipx/ħ}`, i.e. `∫ φ(p) (|A|² ∫ e^{−εx²} e^{i(p−p₀)x/ħ} dx) dp → 2πħ|A|² φ(p₀)`
for continuous compactly supported test functions `φ`. -/
theorem momentumDiracOrthonormality_proved {ħ : ℝ} (hħ : 0 < ħ) (A : ℂ) :
    momentumDiracOrthonormality_statement ħ hħ A :=
  fun φ hφc hφs p₀ => momentumApprox hħ (‖A‖ ^ 2) φ hφc hφs p₀

/-- Griffiths Eq. (3.33) (proved): the case `A = 1/√(2πħ)`, `2πħ|A|² = 1`. -/
theorem momentumDirac33_proved {ħ : ℝ} (hħ : 0 < ħ) : momentumDirac33_statement ħ hħ := by
  intro φ hφc hφs p₀
  have h := momentumApprox hħ (1 / (2 * π * ħ)) φ hφc hφs p₀
  have hk : (2 * π * ħ * (1 / (2 * π * ħ)) : ℝ) = 1 := by
    field_simp
  rw [hk] at h
  simpa using h

open scoped FourierTransform in
/-- Griffiths Eqs. (3.34)–(3.35): completeness of the momentum eigenfunctions
`f_p(x) = e^{ipx/ħ}/√(2πħ)` (Eq. 3.32) with real eigenvalues. For a Schwartz function `f`, the
coefficient `c(p) = ⟨f_p|f⟩ = (1/√2πħ) ∫ e^{−ipy/ħ} f(y) dy` (Eq. 3.35) reconstructs `f`:
`f(x) = ∫ c(p) f_p(x) dp` (Eq. 3.34). Proved from Fourier inversion for Schwartz functions
(Mathlib `Continuous.fourierInv_fourier_eq`) and the change of variables `w = p/(2πħ)`.
This is a special case of the book's Eq. (3.34), which is stated for any square-integrable `f`;
the square-integrable (Plancherel) version is not formalised here. -/
theorem momentumCompleteness (ħ : ℝ) (hħ : 0 < ħ) (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    f x = ∫ p : ℝ, (1 / Real.sqrt (2 * π * ħ) : ℂ) *
        (∫ y : ℝ, (1 / Real.sqrt (2 * π * ħ) : ℂ) * exp (-I * (p : ℂ) * (y : ℂ) / (ħ : ℂ)) * f y)
        * exp (I * (p : ℂ) * (x : ℂ) / (ħ : ℂ)) := by
  have hc : (0 : ℝ) < 2 * π * ħ := by positivity
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hint : Integrable (f : ℝ → ℂ) := f.integrable
  have hfour_int : Integrable (𝓕 (f : ℝ → ℂ)) :=
    (SchwartzMap.fourierTransformCLM ℂ f).integrable
  have hinv := congrFun (Continuous.fourierInv_fourier_eq f.continuous hint hfour_int) x
  rw [Real.fourierInv_eq'] at hinv
  -- the Fourier transform at `w = p/(2πħ)` is the momentum overlap integral
  have hF : ∀ p : ℝ, 𝓕 (f : ℝ → ℂ) ((2 * π * ħ)⁻¹ * p)
      = ∫ y : ℝ, exp (-I * (p : ℂ) * (y : ℂ) / (ħ : ℂ)) * f y := by
    intro p
    have hexp : ∀ y : ℝ, Complex.exp (↑(-2 * π * y * ((2 * π * ħ)⁻¹ * p)) * I)
        = exp (-I * (p : ℂ) * (y : ℂ) / (ħ : ℂ)) := by
      intro y
      congr 1
      push_cast
      field_simp
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul, hexp]
  have hG := MeasureTheory.Measure.integral_comp_mul_left
    (fun w : ℝ => exp (↑(2 * π * ⟪w, x⟫_ℝ) * I) • 𝓕 (f : ℝ → ℂ) w) (2 * π * ħ)⁻¹
  have key : ∫ w : ℝ, exp (↑(2 * π * ⟪w, x⟫_ℝ) * I) • 𝓕 (f : ℝ → ℂ) w
      = ((2 * π * ħ : ℝ) : ℂ)⁻¹ * ∫ p : ℝ, exp (↑(2 * π * ⟪(2 * π * ħ)⁻¹ * p, x⟫_ℝ) * I) •
          𝓕 (f : ℝ → ℂ) ((2 * π * ħ)⁻¹ * p) := by
    have hcc : ((2 * π * ħ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    rw [hG, inv_inv, abs_of_pos hc, Complex.real_smul, ← mul_assoc, inv_mul_cancel₀ hcc, one_mul]
  have hsq : (1 / (Real.sqrt (2 * π * ħ) : ℂ)) * (1 / (Real.sqrt (2 * π * ħ) : ℂ))
      = ((2 * π * ħ : ℝ) : ℂ)⁻¹ := by
    rw [div_mul_div_comm, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc.le, one_div]
  rw [← hinv, key, ← MeasureTheory.integral_const_mul]
  congr 1
  funext p
  rw [smul_eq_mul, hF p]
  have hE : exp (↑(2 * π * ⟪(2 * π * ħ)⁻¹ * p, x⟫_ℝ) * I) = exp (I * (p : ℂ) * (x : ℂ) / (ħ : ℂ)) := by
    congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    field_simp
  have hJ : ∫ y : ℝ, (1 / (Real.sqrt (2 * π * ħ) : ℂ)) * exp (-I * (p : ℂ) * (y : ℂ) / (ħ : ℂ)) * f y
      = (1 / (Real.sqrt (2 * π * ħ) : ℂ)) * ∫ y : ℝ, exp (-I * (p : ℂ) * (y : ℂ) / (ħ : ℂ)) * f y := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext y
    ring
  rw [hE, hJ]
  linear_combination (-(∫ y : ℝ, exp (-I * (p : ℂ) * (y : ℂ) / (ħ : ℂ)) * f y)
    * exp (I * (p : ℂ) * (x : ℂ) / (ħ : ℂ))) * hsq

/-- Griffiths Eq. (3.36): the momentum eigenfunction `e^{ipx/ħ}` (for `p > 0`) has
wavelength `λ = 2πħ/p`. It is periodic with period `λ`, and `λ` is the smallest positive period. -/
theorem momentum_wavelength {ħ p : ℝ} (hħ : 0 < ħ) (hp : 0 < p) :
    (∀ x : ℝ, momentumEigen ħ p 1 (x + 2 * π * ħ / p) = momentumEigen ħ p 1 x) ∧
      ∀ μ : ℝ, 0 < μ → (∀ x : ℝ, momentumEigen ħ p 1 (x + μ) = momentumEigen ħ p 1 x) →
        2 * π * ħ / p ≤ μ := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  constructor
  · intro x
    unfold momentumEigen
    rw [one_mul, one_mul]
    have hk : I * (p : ℂ) / (ħ : ℂ) * ((2 * π * ħ / p : ℝ) : ℂ) = 2 * π * I := by
      rw [show ((2 * π * ħ / p : ℝ) : ℂ) = 2 * π * (ħ : ℂ) / (p : ℂ) by push_cast; ring]
      field_simp
    have : I * (p : ℂ) / (ħ : ℂ) * ((x + 2 * π * ħ / p : ℝ) : ℂ)
        = I * (p : ℂ) / (ħ : ℂ) * (x : ℂ) + 2 * π * I := by
      rw [Complex.ofReal_add, mul_add, hk]
    rw [this, exp_add, exp_two_pi_mul_I, mul_one]
  · intro μ hμ hper
    have h0 := hper 0
    simp only [momentumEigen, one_mul, zero_add, Complex.ofReal_zero, mul_zero, exp_zero] at h0
    have hexp : exp (I * (p : ℂ) / (ħ : ℂ) * (μ : ℂ)) = 1 := by
      simpa using h0
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
    have hr : (p * μ / ħ : ℂ) = 2 * π * n := by
      have hIne : (I : ℂ) ≠ 0 := I_ne_zero
      have h2 : I * ((p * μ / ħ : ℂ) - 2 * π * n) = 0 := by
        linear_combination hn
      have := (mul_eq_zero.mp h2).resolve_left hIne
      linear_combination this
    have hr' : p * μ / ħ = 2 * π * n := by
      exact_mod_cast hr
    have hpos : 0 < p * μ / ħ := by positivity
    have hnpos : (0 : ℝ) < n := by
      have : (0:ℝ) < 2 * π * n := by rw [← hr']; exact hpos
      nlinarith [Real.pi_pos]
    have hn1 : (1 : ℤ) ≤ n := by
      have : (0 : ℤ) < n := by exact_mod_cast hnpos
      omega
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [div_le_iff₀ hp, mul_comm]
    have hμp : p * μ = 2 * π * n * ħ := by
      field_simp at hr'
      linarith
    rw [mul_comm μ p, hμp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1') (le_of_lt (by positivity : (0:ℝ) < 2 * π * ħ))]

end Momentum

/-- Griffiths Eq. (3.35), first step (`c(p) = ⟨f_p|f⟩`): for a real momentum `p` and
`A ∈ ℂ`, the overlap of `f_p = A e^{ipx/ħ}` with a function `f` is the Fourier-type integral
`⟨f_p|f⟩ = A* ∫ e^{−ipx/ħ} f(x) dx`. (Pure algebra: `(e^{ipx/ħ})* = e^{−ipx/ħ}` for real
`p, x, ħ`.) -/
theorem eq3_35_coefficient {ħ p : ℝ} (A : ℂ) (f : ℝ → ℂ) :
    ∫ x : ℝ, conj (momentumEigen ħ p A x) * f x
      = conj A * ∫ x : ℝ, exp (-I * (p : ℂ) / (ħ : ℂ) * (x : ℂ)) * f x := by
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext x
  unfold momentumEigen
  have hz : conj (I * (p : ℂ) / (ħ : ℂ) * (x : ℂ)) = -I * (p : ℂ) / (ħ : ℂ) * (x : ℂ) := by
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  rw [map_mul, ← Complex.exp_conj, hz, mul_assoc]

/-! ## §3.3.2 — Example 3.2: the momentum eigenfunctions are not normalizable -/

section NotNormalizable

/-- Griffiths Example 3.2: for real eigenvalue `p` the momentum eigenfunction `A e^{ipx/ħ}`
has constant modulus `|A|`, so it is not square integrable on `(−∞, ∞)` (for `A ≠ 0`). -/
theorem momentum_not_square_integrable {ħ p : ℝ} (_hħ : ħ ≠ 0) {A : ℂ} (hA : A ≠ 0) :
    ¬ Integrable (fun x : ℝ => ‖momentumEigen ħ p A x‖ ^ 2) := by
  have hconst : (fun x : ℝ => ‖momentumEigen ħ p A x‖ ^ 2) = fun _ => ‖A‖ ^ 2 := by
    funext x
    unfold momentumEigen
    rw [norm_mul]
    have he : ‖exp (I * (p : ℂ) / (ħ : ℂ) * (x : ℂ))‖ = 1 := by
      rw [show I * (p : ℂ) / (ħ : ℂ) * (x : ℂ) = ((p / ħ * x : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [he, mul_one]
  rw [hconst]
  intro h
  rcases integrable_const_iff.mp h with h0 | hfin
  · exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hA)) h0
  · have := hfin
    have h1 := measure_lt_top (volume : Measure ℝ) Set.univ
    rw [Real.volume_univ] at h1
    exact lt_irrefl _ h1

/-- The real part of the exponent `i p x/ħ` for complex `p`: `Re(i p x/ħ) = −(Im p) x/ħ`. -/
lemma re_momentum_exponent (ħ : ℝ) (p : ℂ) (x : ℝ) :
    (I * p / (ħ : ℂ) * (x : ℂ)).re = -(p.im / ħ * x) := by
  rw [show I * p / (ħ : ℂ) * (x : ℂ) = ((x / ħ : ℝ) : ℂ) * (I * p) by push_cast; ring,
    Complex.re_ofReal_mul]
  simp
  ring

/-- `|A e^{ipx/ħ}|² = |A|² e^{−2 (Im p/ħ) x}` for complex `p`. -/
lemma norm_sq_momentum (ħ : ℝ) (p A : ℂ) (x : ℝ) :
    ‖A * exp (I * p / (ħ : ℂ) * (x : ℂ))‖ ^ 2 = ‖A‖ ^ 2 * Real.exp (-2 * (p.im / ħ) * x) := by
  rw [norm_mul, Complex.norm_exp, re_momentum_exponent, mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- A function bounded below by a positive constant on a set of infinite measure is not integrable. -/
lemma not_integrable_of_lower_bound (K : ℝ) (hK : 0 < K) (g : ℝ → ℝ) (hg : Integrable g)
    (S : Set ℝ) (hSm : MeasurableSet S) (hS : volume S = ⊤) (hb : ∀ x ∈ S, K ≤ g x) :
    False := by
  have h2 : IntegrableOn (fun _ : ℝ => K) S := by
    refine Integrable.mono' hg.integrableOn aestronglyMeasurable_const ?_
    refine (ae_restrict_mem hSm).mono fun x hx => ?_
    rw [Real.norm_of_nonneg hK.le]
    exact hb x hx
  rcases (integrableOn_const_iff (C := K)).mp h2 with h0 | h0
  · simp [hK.ne'] at h0
  · rw [hS] at h0
    exact lt_irrefl _ h0

/-- Griffiths Example 3.2, complex-`p` version (footnote 14): for *every* complex `p` and `A ≠ 0`,
`A e^{ipx/ħ}` is not square integrable on `(−∞, ∞)`. Its modulus squared is
`|A|² e^{−2(Im p/ħ) x}`, a positive function that does not decay at one end of the line
(at `−∞` if `Im p ≥ 0`, at `+∞` if `Im p < 0`). -/
theorem momentum_not_square_integrable_complex (ħ : ℝ) (p : ℂ) (A : ℂ) (hA : A ≠ 0) :
    ¬ Integrable (fun x : ℝ => ‖A * exp (I * p / (ħ : ℂ) * (x : ℂ))‖ ^ 2) := by
  have hfun : (fun x : ℝ => ‖A * exp (I * p / (ħ : ℂ) * (x : ℂ))‖ ^ 2)
      = fun x => ‖A‖ ^ 2 * Real.exp (-2 * (p.im / ħ) * x) :=
    funext (norm_sq_momentum ħ p A)
  rw [hfun]
  intro h
  have hK : 0 < ‖A‖ ^ 2 := pow_pos (norm_pos_iff.mpr hA) 2
  rcases le_or_gt 0 (p.im / ħ) with hc | hc
  · refine not_integrable_of_lower_bound (‖A‖ ^ 2) hK _ h (Iic 0) measurableSet_Iic
      Real.volume_Iic ?_
    intro x hx
    have hx' : x ≤ 0 := hx
    have h1 : 1 ≤ Real.exp (-2 * (p.im / ħ) * x) := Real.one_le_exp (by nlinarith)
    exact le_mul_of_one_le_right hK.le h1
  · refine not_integrable_of_lower_bound (‖A‖ ^ 2) hK _ h (Ici 0) measurableSet_Ici
      Real.volume_Ici ?_
    intro x hx
    have hx' : 0 ≤ x := hx
    have h1 : 1 ≤ Real.exp (-2 * (p.im / ħ) * x) := Real.one_le_exp (by nlinarith)
    exact le_mul_of_one_le_right hK.le h1

end NotNormalizable

/-! ## §3.3.2 — Example 3.3: position eigenfunctions -/

section Position

/-- Griffiths Example 3.3, Eq. (3.37): the position eigenfunction `g_y(x) = A δ(x − y)` satisfies
`x̂ g_y = y g_y`. The Dirac delta is modelled by the Dirac measure `δ_y = Measure.dirac y`, which
acts on test functions by integration (a distribution); the eigenvalue equation holds in the sense
of distributions: for every test function `χ`, `∫ x χ(x) dδ_y(x) = y ∫ χ dδ_y`. (Both sides equal
`y χ(y)`.) -/
theorem example33_eigen (y : ℝ) (χ : ℝ → ℂ) :
    ∫ x : ℝ, (x : ℂ) * χ x ∂(Measure.dirac y) = (y : ℂ) * ∫ x : ℝ, χ x ∂(Measure.dirac y) := by
  rw [integral_dirac, integral_dirac]

/-- Griffiths Eq. (3.41): completeness of the position eigenfunctions `g_x = δ(· − x)` with
coefficients `c(y) = f(y)`: `f(x) = ∫ c(y) δ(x − y) dy`. With the Dirac measure `δ(· − x)` is
`Measure.dirac x`, and the expansion reads `f x = ∫ f(y) dδ_x(y)`. -/
theorem eq3_41 (f : ℝ → ℂ) (x : ℝ) : f x = ∫ y : ℝ, f y ∂(Measure.dirac x) := by
  rw [integral_dirac]

/-- Griffiths Eq. (3.42): the coefficient `c(y) = ⟨g_y|f⟩ = ∫ δ(x − y)* f(x) dx` equals `f(y)`.
The kernel `δ(x − y)` is real, so the complex conjugation in `⟨g_y|f⟩` is trivial; the integral is
`∫ f dδ_y = f(y)`. -/
theorem eq3_42 (f : ℝ → ℂ) (y : ℝ) : ∫ x : ℝ, f x ∂(Measure.dirac y) = f y := by
  rw [integral_dirac]

/-- Gaussian regularisation of the Dirac delta, `δ_ε(u) = (2πε)^{−1/2} e^{−u²/(2ε)}` for `ε > 0`.
It tends to `δ(u)` as `ε → 0⁺` (approximate identity). -/
def gaussDelta (ε u : ℝ) : ℝ := (Real.sqrt (2 * π * ε))⁻¹ * Real.exp (-(u ^ 2) / (2 * ε))

/-- Griffiths Eqs. (3.38)–(3.40) (proved as `positionDiracOrthonormality_proved`, via the Gaussian
convolution identity and the Gaussian approximate identity). For `g_y = A δ(x − y)` the Dirac orthonormality `⟨g_{y'}|g_y⟩ = |A|² δ(y − y')` is stated via
the Gaussian regularisation: the inner integral `∫ δ_ε(x − y') δ_ε(x − y) dx` is the Gaussian
`δ_{2ε}(y − y')` of variance `2ε`, and the claim is that for every continuous, compactly supported
test function `χ` and every `y'`,
`∫ χ(y) (|A|² ∫ δ_ε(x − y') δ_ε(x − y) dx) dy → |A|² χ(y')` as `ε → 0⁺`. -/
def positionDiracOrthonormality_statement (A : ℂ) : Prop :=
  ∀ χ : ℝ → ℂ, Continuous χ → HasCompactSupport χ → ∀ y' : ℝ,
    Tendsto (fun ε : ℝ => ∫ y : ℝ, χ y * (((‖A‖ ^ 2 : ℝ) : ℂ) *
        ∫ x : ℝ, ((gaussDelta ε (x - y') * gaussDelta ε (x - y) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (((‖A‖ ^ 2 : ℝ) : ℂ) * χ y'))

/-- Gaussian convolution: `∫ δ_ε(x−y') δ_ε(x−y) dx = δ_{2ε}(y−y')` (the inner integral of Eq. 3.38). -/
lemma posGaussConv {ε y y' : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, gaussDelta ε (x - y') * gaussDelta ε (x - y) = gaussDelta (2 * ε) (y - y') := by
  have hsum : ∀ x : ℝ, -((x - y') ^ 2) / (2 * ε) + -((x - y) ^ 2) / (2 * ε)
      = -((y - y') ^ 2) / (4 * ε) + -((x - (y + y') / 2) ^ 2) / ε := by
    intro x
    field_simp
    ring
  have hpt : ∀ x : ℝ, gaussDelta ε (x - y') * gaussDelta ε (x - y)
      = (Real.sqrt (2 * π * ε))⁻¹ ^ 2 * Real.exp (-((y - y') ^ 2) / (4 * ε)) *
          Real.exp (-((x - (y + y') / 2) ^ 2) / ε) := by
    intro x
    unfold gaussDelta
    calc (Real.sqrt (2 * π * ε))⁻¹ * Real.exp (-((x - y') ^ 2) / (2 * ε)) *
          ((Real.sqrt (2 * π * ε))⁻¹ * Real.exp (-((x - y) ^ 2) / (2 * ε)))
        = (Real.sqrt (2 * π * ε))⁻¹ ^ 2 *
            Real.exp (-((x - y') ^ 2) / (2 * ε) + -((x - y) ^ 2) / (2 * ε)) := by
          rw [Real.exp_add]
          ring
      _ = (Real.sqrt (2 * π * ε))⁻¹ ^ 2 *
            Real.exp (-((y - y') ^ 2) / (4 * ε) + -((x - (y + y') / 2) ^ 2) / ε) := by
          rw [hsum x]
      _ = _ := by
          rw [Real.exp_add]
          ring
  have hI : ∫ x : ℝ, Real.exp (-((x - (y + y') / 2) ^ 2) / ε) = Real.sqrt (π * ε) := by
    have hs := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ => Real.exp (-(u ^ 2) / ε)) ((y + y') / 2)
    rw [hs]
    have e2 : (fun x : ℝ => Real.exp (-(x ^ 2) / ε)) = fun x : ℝ => Real.exp (-(1 / ε) * x ^ 2) := by
      funext x
      congr 1
      ring
    rw [e2, integral_gaussian]
    congr 1
    field_simp
  simp only [hpt]
  rw [MeasureTheory.integral_const_mul, hI]
  unfold gaussDelta
  have hA : Real.sqrt (2 * π * (2 * ε)) = 2 * Real.sqrt (π * ε) := by
    rw [show 2 * π * (2 * ε) = 2 ^ 2 * (π * ε) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hB : Real.sqrt (2 * π * ε) ^ 2 = 2 * π * ε := Real.sq_sqrt (by positivity)
  have hC : Real.sqrt (π * ε) ^ 2 = π * ε := Real.sq_sqrt (by positivity)
  have hCpos : 0 < Real.sqrt (π * ε) := Real.sqrt_pos.mpr (by positivity)
  rw [hA, show 2 * (2 * ε) = 4 * ε by ring, inv_pow, hB]
  field_simp
  linear_combination hC

/-- The Gaussian `δ_{2ε}` written in the scaled form `c e^{−π(cu)²}`, `c = gaussC 1 ε`. -/
lemma posGaussDeltaTwo {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    gaussDelta (2 * ε) u = momGaussC 1 ε * Real.exp (-π * (momGaussC 1 ε * u) ^ 2) := by
  have hC : Real.sqrt (π * ε) ^ 2 = π * ε := Real.sq_sqrt (by positivity)
  have hC' : Real.sqrt (ε * π) ^ 2 = π * ε := by
    rw [mul_comm]
    exact hC
  have hA : Real.sqrt (2 * π * (2 * ε)) = 2 * Real.sqrt (π * ε) := by
    rw [show 2 * π * (2 * ε) = 2 ^ 2 * (π * ε) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  unfold gaussDelta momGaussC
  rw [hA]
  congr 1
  · ring
  · congr 1
    field_simp
    linear_combination (-(u ^ 2)) * hC'

/-- The position-eigenfunction pairing, Gaussian-regularised (Eqs. 3.38–3.40): the inner integral is
`δ_{2ε}(y−y')`, and the outer pairing is a shifted Gaussian approximate identity. -/
lemma posRegularised {ε : ℝ} (s : ℝ) (hε : 0 < ε) (χ : ℝ → ℂ) (y' : ℝ) :
    ∫ y : ℝ, χ y * (((s : ℝ) : ℂ) * ∫ x : ℝ, ((gaussDelta ε (x - y') * gaussDelta ε (x - y) : ℝ) : ℂ))
      = ((s : ℝ) : ℂ) * ∫ u : ℝ, (((momGaussC 1 ε * Real.exp (-π * (momGaussC 1 ε * u) ^ 2) : ℝ) : ℂ)
          * χ (u + y')) := by
  have hin : ∀ y : ℝ, ∫ x : ℝ, ((gaussDelta ε (x - y') * gaussDelta ε (x - y) : ℝ) : ℂ)
      = ((gaussDelta (2 * ε) (y - y') : ℝ) : ℂ) := by
    intro y
    rw [integral_complex_ofReal, posGaussConv hε]
  simp only [hin, posGaussDeltaTwo hε]
  have hpt : ∀ y : ℝ, χ y * (((s : ℝ) : ℂ) * (((momGaussC 1 ε * Real.exp (-π * (momGaussC 1 ε * (y - y')) ^ 2) : ℝ) : ℂ)))
      = ((s : ℝ) : ℂ) * ((((momGaussC 1 ε * Real.exp (-π * (momGaussC 1 ε * (y - y')) ^ 2) : ℝ) : ℂ))
          * χ ((y - y') + y')) := by
    intro y
    rw [sub_add_cancel]
    ring
  simp only [hpt]
  have hsub := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun u : ℝ => ((s : ℝ) : ℂ) * (((momGaussC 1 ε * Real.exp (-π * (momGaussC 1 ε * u) ^ 2) : ℝ) : ℂ)
          * χ (u + y'))) y'
  rw [hsub, MeasureTheory.integral_const_mul]

/-- Gaussian approximate identity for the position pairing. -/
theorem positionApprox (s : ℝ) (χ : ℝ → ℂ) (hχc : Continuous χ) (hχs : HasCompactSupport χ) (y' : ℝ) :
    Tendsto (fun ε : ℝ => ∫ y : ℝ, χ y * (((s : ℝ) : ℂ) *
        ∫ x : ℝ, ((gaussDelta ε (x - y') * gaussDelta ε (x - y) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (((s : ℝ) : ℂ) * χ y')) := by
  have h := (momTendstoApprox (ħ := 1) one_pos χ hχc hχs (p₀ := y')).const_mul ((s : ℝ) : ℂ)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [posRegularised s (Set.mem_Ioi.mp hε) χ y']

/-- Griffiths Eq. (3.40) and the Dirac orthonormality (3.38)–(3.39) (proved): the
Gaussian-regularised statement of `positionDiracOrthonormality_statement`. -/
theorem positionDiracOrthonormality_proved (A : ℂ) : positionDiracOrthonormality_statement A :=
  fun χ hχc hχs y' => positionApprox (‖A‖ ^ 2) χ hχc hχs y'

end Position


/-! ## Problem 3.9: Hamiltonians with discrete, continuous and mixed spectra -/

section Problem39

/-- Energy levels of the infinite square well of width `a` and particle mass `m` (Griffiths
Section 2.2): `E_n = n²π²ħ²/(2ma²)` for the level number `n = 1, 2, 3, …`. -/
def infWellEnergy (ħ m a : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ 2 * (π ^ 2 * ħ ^ 2 / (2 * m * a ^ 2))

/-- Stationary states of the infinite square well (Griffiths Eq. 2.31): `ψ_n(x) = √(2/a) sin(nπx/a)`.
The formula is used for all real `x`; it is the book's wavefunction on `[0, a]`, and the
Schrödinger equation is only claimed inside the well. -/
def infWellState (a : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt (2 / a) * Real.sin ((n : ℝ) * π * x / a) : ℝ) : ℂ)

/-- Derivative of `y ↦ C sin(κ y)` (real-valued, cast to `ℂ`). -/
lemma hasDerivAt_sinC (C κ x : ℝ) :
    HasDerivAt (fun y : ℝ => ((C * Real.sin (κ * y) : ℝ) : ℂ))
      (((C * (κ * Real.cos (κ * x)) : ℝ)) : ℂ) x := by
  have h := (((hasDerivAt_id' x).const_mul κ).sin.const_mul C).ofReal_comp
  convert h using 1
  congr 1
  ring

/-- Derivative of `y ↦ C κ cos(κ y)` (real-valued, cast to `ℂ`). -/
lemma hasDerivAt_cosC (C κ x : ℝ) :
    HasDerivAt (fun y : ℝ => ((C * (κ * Real.cos (κ * y)) : ℝ) : ℂ))
      (((C * (κ * (-Real.sin (κ * x) * κ)) : ℝ)) : ℂ) x := by
  have h := (((((hasDerivAt_id' x).const_mul κ).cos).const_mul κ).const_mul C).ofReal_comp
  convert h using 1
  congr 1
  ring

/-- Second derivative of the infinite-well stationary state: `ψ_n'' = −(nπ/a)² ψ_n`. -/
lemma infWellState_deriv_deriv (a : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (infWellState a n)) x
      = (-((n : ℝ) * π / a) ^ 2 : ℝ) * infWellState a n x := by
  have hf : infWellState a n
      = fun y : ℝ => ((Real.sqrt (2 / a) * Real.sin (((n : ℝ) * π / a) * y) : ℝ) : ℂ) := by
    funext y
    unfold infWellState
    congr 3
    ring
  have hd1 : deriv (infWellState a n)
      = fun y : ℝ => ((Real.sqrt (2 / a) * (((n : ℝ) * π / a) *
          Real.cos (((n : ℝ) * π / a) * y)) : ℝ) : ℂ) := by
    rw [hf]
    funext y
    exact (hasDerivAt_sinC _ _ y).deriv
  rw [hd1, (hasDerivAt_cosC _ _ x).deriv, hf]
  push_cast
  ring

/-- Griffiths Problem 3.9(a), witnessed by the infinite square well (Chapter 2): the levels
`E_n` (`n ≥ 1`) are strictly increasing and unbounded, the stationary states `ψ_n` vanish at the walls
`x = 0` and `x = a`, and inside the well each `ψ_n` solves `−(ħ²/2m) ψ_n'' = E_n ψ_n`. The further
claims that these are the only eigenvalues (discrete spectrum) and that the `ψ_n` are orthonormal are
not proved here. -/
theorem problem3_9a {ħ m a : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (ha : 0 < a) :
    StrictMonoOn (infWellEnergy ħ m a) (Set.Ici 1) ∧ Tendsto (infWellEnergy ħ m a) atTop atTop ∧
    (∀ n : ℕ, 1 ≤ n → infWellState a n 0 = 0 ∧ infWellState a n a = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioo 0 a,
      hamiltonian ħ m (fun _ => 0) (infWellState a n) x
        = (infWellEnergy ħ m a n : ℂ) * infWellState a n x) := by
  have hc : 0 < π ^ 2 * ħ ^ 2 / (2 * m * a ^ 2) := by positivity
  have hE : infWellEnergy ħ m a = fun n : ℕ => (n : ℝ) ^ 2 * (π ^ 2 * ħ ^ 2 / (2 * m * a ^ 2)) :=
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi j _ hij
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (Set.mem_Ici.mp hi)
    have hij' : (i : ℝ) < j := Nat.cast_lt.mpr hij
    have hsq : (i : ℝ) ^ 2 < (j : ℝ) ^ 2 := by nlinarith
    rw [hE]
    exact mul_lt_mul_of_pos_right hsq hc
  · rw [hE]
    exact ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).atTop_mul_const hc
  · intro n _
    have h0 : infWellState a n 0 = 0 := by simp [infWellState]
    have ha' : infWellState a n a = 0 := by
      have e : (n : ℝ) * π * a / a = (n : ℝ) * π := by field_simp
      simp only [infWellState, e, Real.sin_nat_mul_pi, mul_zero, ofReal_zero]
    exact ⟨h0, ha'⟩
  · intro n _ x _
    rw [hamiltonian, infWellState_deriv_deriv]
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    unfold infWellEnergy
    push_cast
    field_simp
    ring

/-- The free-particle plane wave `ψ_k(x) = e^{ikx}`. -/
def freePlaneWave (k : ℝ) (x : ℝ) : ℂ := exp (I * (k : ℂ) * (x : ℂ))

/-- Second derivative of the plane wave: `ψ_k'' = −k² ψ_k`. -/
lemma freePlaneWave_deriv_deriv (k x : ℝ) :
    deriv (deriv (freePlaneWave k)) x = -(k : ℂ) ^ 2 * freePlaneWave k x := by
  have h1 : ∀ y : ℝ, HasDerivAt (freePlaneWave k) (I * (k : ℂ) * freePlaneWave k y) y := by
    intro y
    have hly : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y := by
      simpa using (hasDerivAt_id y).ofReal_comp
    unfold freePlaneWave
    have := (hly.const_mul (I * (k : ℂ))).cexp
    convert this using 1
    ring
  have hd : deriv (freePlaneWave k) = fun y => I * (k : ℂ) * freePlaneWave k y :=
    funext fun y => (h1 y).deriv
  rw [hd, ((h1 x).const_mul (I * (k : ℂ))).deriv]
  linear_combination ((k : ℂ) ^ 2 * freePlaneWave k x) * I_sq'

/-- Illustration only, **excluded by Problem 3.9(b)** (which asks for a Hamiltonian other than the
free particle). For `ħ, m > 0` and every energy `E ≥ 0`, the plane wave `ψ(x) = e^{ikx}` with
`k = √(2mE)/ħ` is a nonzero solution of `Ĥψ = Eψ` with `V = 0`, and it is not square integrable. -/
theorem freeParticle_illustration {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m) :
    ∀ E : ℝ, 0 ≤ E → ∃ ψ : ℝ → ℂ, ψ ≠ 0 ∧
      (∀ x : ℝ, hamiltonian ħ m (fun _ => 0) ψ x = (E : ℂ) * ψ x) ∧
      ¬ Integrable (fun x : ℝ => ‖ψ x‖ ^ 2) := by
  intro E hE
  set k : ℝ := Real.sqrt (2 * m * E) / ħ with hkdef
  have hk2 : k ^ 2 = 2 * m * E / ħ ^ 2 := by
    rw [hkdef, div_pow, Real.sq_sqrt (by positivity)]
  have hEk : ħ ^ 2 * k ^ 2 / (2 * m) = E := by
    rw [hk2]
    field_simp
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨freePlaneWave k, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [freePlaneWave] at this
  · intro x
    rw [hamiltonian, freePlaneWave_deriv_deriv]
    have hEc : (E : ℂ) = (ħ : ℂ) ^ 2 * (k : ℂ) ^ 2 / (2 * (m : ℂ)) := by
      exact_mod_cast hEk.symm
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    rw [hEc]
    field_simp
  · have e : ∀ x : ℝ, I * ((ħ * k : ℝ) : ℂ) / (ħ : ℂ) * (x : ℂ) = I * (k : ℂ) * (x : ℂ) := by
      intro x
      push_cast
      field_simp
    have hfun : (fun x : ℝ => ‖freePlaneWave k x‖ ^ 2)
        = fun x : ℝ => ‖(1 : ℂ) * exp (I * ((ħ * k : ℝ) : ℂ) / (ħ : ℂ) * (x : ℂ))‖ ^ 2 := by
      funext x
      rw [one_mul, e x]
      rfl
    rw [hfun]
    exact momentum_not_square_integrable_complex ħ ((ħ * k : ℝ) : ℂ) 1 one_ne_zero

/-- Griffiths Section 2.5 (the delta-function potential `V(x) = c δ(x)`), written without
distributions. `DeltaTISE ħ m c E ψ` says: `ψ` is `C²` off the origin and solves
`−(ħ²/2m) ψ'' = E ψ` there; `ψ` is continuous at `0`; its derivative has one-sided limits
`dp` (from the right) and `dm` (from the left) at `0` with the jump condition
`dp − dm = (2mc/ħ²) ψ(0)`, which is the integral of the Schrödinger equation across the spike. -/
def DeltaTISE (ħ m c E : ℝ) (ψ : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 ψ {0}ᶜ ∧
  (∀ x : ℝ, x ≠ 0 → -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv (deriv ψ) x = (E : ℂ) * ψ x) ∧
  ContinuousAt ψ 0 ∧
  ∃ dp dm : ℂ, Tendsto (deriv ψ) (𝓝[>] 0) (𝓝 dp) ∧ Tendsto (deriv ψ) (𝓝[<] 0) (𝓝 dm) ∧
    dp - dm = (2 * (m : ℂ) * (c : ℂ) / (ħ : ℂ) ^ 2) * ψ 0

/-- Griffiths Problem 3.9(b) (statement only; the proof needs the scattering and bound-state analysis
of the delta barrier, which is not formalised). Witness: the repulsive delta barrier `V = α δ(x)`,
`α > 0` (Section 2.5). Its spectrum is purely continuous: for every `E ≥ 0` there is a nonzero
non-normalisable solution of the time-independent Schrödinger equation, and for every `E < 0` there
is no nonzero normalisable solution (no bound state). -/
def problem3_9b_statement (ħ m α : ℝ) : Prop :=
  0 < ħ → 0 < m → 0 < α →
  (∀ E : ℝ, 0 ≤ E → ∃ ψ : ℝ → ℂ, ψ ≠ 0 ∧ DeltaTISE ħ m α E ψ ∧
      ¬ Integrable (fun x : ℝ => ‖ψ x‖ ^ 2)) ∧
  (∀ E : ℝ, E < 0 → ∀ ψ : ℝ → ℂ, DeltaTISE ħ m α E ψ → ψ ≠ 0 →
      ¬ Integrable (fun x : ℝ => ‖ψ x‖ ^ 2))

/-- `ψ(x) = e^{−κ|x|}` as a complex function: the bound state of Problem 3.9(c). -/
def bsWave (κ x : ℝ) : ℂ := ((Real.exp (-κ * |x|) : ℝ) : ℂ)

/-- On `x > 0` the bound state is `e^{−κx}`, eventually near `x`. -/
lemma bsWave_pos_eventually {κ x : ℝ} (hx : 0 < x) :
    bsWave κ =ᶠ[𝓝 x] fun y : ℝ => ((Real.exp (-κ * y) : ℝ) : ℂ) := by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp [bsWave, abs_of_pos (Set.mem_Ioi.mp hy)]

/-- On `x < 0` the bound state is `e^{κx}`, eventually near `x`. -/
lemma bsWave_neg_eventually {κ x : ℝ} (hx : x < 0) :
    bsWave κ =ᶠ[𝓝 x] fun y : ℝ => ((Real.exp (κ * y) : ℝ) : ℂ) := by
  filter_upwards [Iio_mem_nhds hx] with y hy
  have hy' : y < 0 := Set.mem_Iio.mp hy
  simp [bsWave, abs_of_neg hy']

/-- `y ↦ d e^{c y}` (complex-valued, `c, d` real) has derivative `d c e^{c x}`. -/
lemma hasDerivAt_scaledExp (c d x : ℝ) :
    HasDerivAt (fun y : ℝ => ((d * Real.exp (c * y) : ℝ) : ℂ))
      (((d * (c * Real.exp (c * x)) : ℝ)) : ℂ) x := by
  have h := ((((hasDerivAt_id' x).const_mul c).exp).const_mul d).ofReal_comp
  convert h using 1
  congr 1
  ring

lemma deriv_bsWave_pos {κ x : ℝ} (hx : 0 < x) :
    deriv (bsWave κ) =ᶠ[𝓝 x] fun y : ℝ => ((-κ * Real.exp (-κ * y) : ℝ) : ℂ) := by
  have h2 : deriv (fun y : ℝ => ((Real.exp (-κ * y) : ℝ) : ℂ))
      = fun y : ℝ => ((-κ * Real.exp (-κ * y) : ℝ) : ℂ) := by
    funext y
    have h := hasDerivAt_scaledExp (-κ) 1 y
    simp only [one_mul] at h
    exact h.deriv
  have h1 := (bsWave_pos_eventually (κ := κ) hx).deriv
  rw [h2] at h1
  exact h1

lemma deriv_bsWave_neg {κ x : ℝ} (hx : x < 0) :
    deriv (bsWave κ) =ᶠ[𝓝 x] fun y : ℝ => ((κ * Real.exp (κ * y) : ℝ) : ℂ) := by
  have h2 : deriv (fun y : ℝ => ((Real.exp (κ * y) : ℝ) : ℂ))
      = fun y : ℝ => ((κ * Real.exp (κ * y) : ℝ) : ℂ) := by
    funext y
    have h := hasDerivAt_scaledExp κ 1 y
    simp only [one_mul] at h
    exact h.deriv
  have h1 := (bsWave_neg_eventually (κ := κ) hx).deriv
  rw [h2] at h1
  exact h1

lemma deriv_deriv_bsWave_pos {κ x : ℝ} (hx : 0 < x) :
    deriv (deriv (bsWave κ)) x = ((-κ * (-κ * Real.exp (-κ * x)) : ℝ) : ℂ) := by
  rw [(deriv_bsWave_pos hx).deriv_eq]
  exact (hasDerivAt_scaledExp (-κ) (-κ) x).deriv

lemma deriv_deriv_bsWave_neg {κ x : ℝ} (hx : x < 0) :
    deriv (deriv (bsWave κ)) x = ((κ * (κ * Real.exp (κ * x)) : ℝ) : ℂ) := by
  rw [(deriv_bsWave_neg hx).deriv_eq]
  exact (hasDerivAt_scaledExp κ κ x).deriv

lemma contDiff_expPiece (c : ℝ) : ContDiff ℝ 2 (fun y : ℝ => ((Real.exp (c * y) : ℝ) : ℂ)) := by
  have h1 : ContDiff ℝ 2 (fun y : ℝ => Real.exp (c * y)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  exact Complex.ofRealCLM.contDiff.comp h1

/-- `e^{−b|x|}` is integrable on `ℝ` for `b > 0`. -/
lemma integrable_exp_neg_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => Real.exp (-b * |x|)) := by
  have hA : IntegrableOn (fun x : ℝ => Real.exp (-b * x)) (Set.Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hb
  have hf : Integrable ((Set.Ioi (0:ℝ)).indicator (fun x : ℝ => Real.exp (-b * x))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hA
  have hsum := hf.add hf.comp_neg
  refine hsum.congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0:ℝ))] with x hx
  have hx0 : x ≠ 0 := hx
  rcases lt_or_gt_of_ne hx0 with h | h
  · simp [Set.indicator, not_lt.mpr h.le, abs_of_neg h, h, mul_comm]
  · simp [Set.indicator, h, abs_of_pos h, not_lt.mpr h.le]

/-- Griffiths Problem 3.9(c), discrete part (proved): the attractive delta well `V = −β δ(x)`,
`β > 0` (Section 2.5), has a bound state of energy `E = −mβ²/(2ħ²) < 0`, namely `ψ(x) = e^{−κ|x|}`
with `κ = mβ/ħ²`. It is normalisable and solves the Schrödinger equation off the origin with the
jump condition at `0`. -/
theorem problem3_9c_bound {ħ m β : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hβ : 0 < β) :
    ∃ ψ : ℝ → ℂ, ψ ≠ 0 ∧ DeltaTISE ħ m (-β) (-(m * β ^ 2 / (2 * ħ ^ 2))) ψ ∧
      Integrable (fun x : ℝ => ‖ψ x‖ ^ 2) := by
  have hκpos : 0 < m * β / ħ ^ 2 := by positivity
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨bsWave (m * β / ħ ^ 2), ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [bsWave] at h0
  · intro x hx
    have hx0 : x ≠ 0 := hx
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact ((contDiff_expPiece _).contDiffAt.congr_of_eventuallyEq
        (bsWave_neg_eventually (κ := m * β / ħ ^ 2) h)).contDiffWithinAt
    · exact ((contDiff_expPiece _).contDiffAt.congr_of_eventuallyEq
        (bsWave_pos_eventually (κ := m * β / ħ ^ 2) h)).contDiffWithinAt
  · intro x hx
    have hx0 : x ≠ 0 := hx
    rcases lt_or_gt_of_ne hx0 with h | h
    · rw [deriv_deriv_bsWave_neg h]
      unfold bsWave
      rw [abs_of_neg h]
      push_cast
      field_simp
    · rw [deriv_deriv_bsWave_pos h]
      unfold bsWave
      rw [abs_of_pos h]
      push_cast
      field_simp
  · have hc : Continuous (bsWave (m * β / ħ ^ 2)) := by
      unfold bsWave
      fun_prop
    exact hc.continuousAt
  · refine ⟨((-(m * β / ħ ^ 2) * Real.exp (-(m * β / ħ ^ 2) * 0) : ℝ) : ℂ),
      ((((m * β / ħ ^ 2)) * Real.exp ((m * β / ħ ^ 2) * 0) : ℝ) : ℂ), ?_, ?_, ?_⟩
    · have hcont : Continuous (fun y : ℝ => ((-(m * β / ħ ^ 2) * Real.exp (-(m * β / ħ ^ 2) * y) : ℝ) : ℂ)) := by
        fun_prop
      have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (deriv_bsWave_pos (Set.mem_Ioi.mp hy)).eq_of_nhds.symm
    · have hcont : Continuous (fun y : ℝ => (((m * β / ħ ^ 2) * Real.exp ((m * β / ħ ^ 2) * y) : ℝ) : ℂ)) := by
        fun_prop
      have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Iio (0:ℝ)))
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (deriv_bsWave_neg (Set.mem_Iio.mp hy)).eq_of_nhds.symm
    · simp only [bsWave, abs_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
      push_cast
      field_simp
      ring
  · have hfun : (fun x : ℝ => ‖bsWave (m * β / ħ ^ 2) x‖ ^ 2)
        = fun x : ℝ => Real.exp (-(2 * (m * β / ħ ^ 2)) * |x|) := by
      funext x
      have hn : ‖bsWave (m * β / ħ ^ 2) x‖ = Real.exp (-(m * β / ħ ^ 2) * |x|) := by
        simp only [bsWave, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [hn, sq, ← Real.exp_add]
      congr 1
      ring
    rw [hfun]
    exact integrable_exp_neg_abs (by positivity)

end Problem39

/-! ## Problem 3.10: the ground state of the infinite square well is not a momentum eigenstate -/

section Problem310

/-- The ground state of the infinite square well on `0 < x < a` (Griffiths Eq. 2.31, `n = 1`):
`ψ₁(x) = √(2/a) sin(πx/a)` inside, `0` outside. -/
def infiniteWellGround (a : ℝ) (x : ℝ) : ℂ :=
  if 0 < x ∧ x < a then ((Real.sqrt (2 / a) * Real.sin (π * x / a) : ℝ) : ℂ) else 0

/-- Derivative of the infinite-well ground state at an interior point. -/
lemma infiniteWellGround_deriv {a x : ℝ} (_ha : 0 < a) (hx : x ∈ Ioo 0 a) :
    deriv (infiniteWellGround a) x
      = ((Real.sqrt (2 / a) * (π / a) * Real.cos (π * x / a) : ℝ) : ℂ) := by
  have hev : infiniteWellGround a =ᶠ[𝓝 x]
      fun y => ((Real.sqrt (2 / a) * Real.sin (π * y / a) : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    unfold infiniteWellGround
    simp only [hy.1, hy.2, and_self, ↓reduceIte]
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun y : ℝ => π * y / a) (π / a) x := by
    have := ((hasDerivAt_id' x).const_mul π).div_const a
    convert this using 1
    ring
  have h2 := (h1.sin).const_mul (Real.sqrt (2 / a))
  rw [h2.ofReal_comp.deriv]
  push_cast
  ring

/-- Griffiths Problem 3.10: the ground state of the infinite square well is not an eigenfunction
of momentum `p̂ = −iħ d/dx` on `(0, a)`: there is no complex number `p` with
`p̂ ψ₁(x) = p ψ₁(x)` at every interior point. (Its momentum is undefined.)
The book's "if not, why not?" is answered by the non-constancy of the logarithmic derivative
`ψ₁'/ψ₁ = (π/a) cot(πx/a)` on `(0, a)`: an eigenfunction would need `ψ₁'/ψ₁ = −ip/ħ` constant.
The proof below compares the eigen-equation at the two interior points `a/4` and `a/2`. -/
theorem problem3_10 {a ħ : ℝ} (ha : 0 < a) (hħ : ħ ≠ 0) :
    ¬ ∃ p : ℂ, ∀ x ∈ Ioo 0 a, pOp ħ (infiniteWellGround a) x = p * infiniteWellGround a x := by
  rintro ⟨p, hp⟩
  have hK : Real.sqrt (2 / a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hmid := hp (a / 2) ⟨by linarith, by linarith⟩
  have hq := hp (a / 4) ⟨by linarith, by linarith⟩
  unfold pOp at hmid hq
  rw [infiniteWellGround_deriv ha ⟨by linarith, by linarith⟩] at hmid
  rw [infiniteWellGround_deriv ha ⟨by linarith, by linarith⟩] at hq
  unfold infiniteWellGround at hmid hq
  have hin2 : (0:ℝ) < a / 2 ∧ a / 2 < a := ⟨by linarith, by linarith⟩
  have hin4 : (0:ℝ) < a / 4 ∧ a / 4 < a := ⟨by linarith, by linarith⟩
  simp only [hin2, hin4, and_self, ↓reduceIte] at hmid hq
  have e1 : π * (a / 2) / a = π / 2 := by field_simp
  have e2 : π * (a / 4) / a = π / 4 := by field_simp
  rw [e1, Real.cos_pi_div_two, Real.sin_pi_div_two] at hmid
  rw [e2, Real.cos_pi_div_four, Real.sin_pi_div_four] at hq
  push_cast at hmid hq
  have hKc : ((Real.sqrt (2 / a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  have hp0 : p = 0 := by
    have h3 : p * ((Real.sqrt (2 / a) : ℝ) : ℂ) = 0 := by linear_combination -hmid
    exact (mul_eq_zero.mp h3).resolve_right hKc
  rw [hp0, zero_mul] at hq
  have hreal : (Real.sqrt (2 / a) * (π / a) * (Real.sqrt 2 / 2) : ℝ) ≠ 0 := by positivity
  have hcplx : ((Real.sqrt (2 / a) * (π / a) * (Real.sqrt 2 / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hreal
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hfin : (-I) * (ħ : ℂ) * ((Real.sqrt (2 / a) * (π / a) * (Real.sqrt 2 / 2) : ℝ) : ℂ) = 0 := by
    push_cast at hq ⊢
    linear_combination hq
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hħc) hcplx) hfin

end Problem310

end Griffiths.Ch3
