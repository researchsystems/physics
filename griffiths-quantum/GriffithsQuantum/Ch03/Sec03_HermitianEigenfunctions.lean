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
* §3.3.2 (continuous spectra): Example 3.2 (momentum eigenfunctions, Eqs. 3.30–3.36),
  Example 3.3 (position eigenfunctions, Eqs. 3.37–3.42).
* Problems 3.7(a),(b), 3.8(a),(b), 3.9 (discursive, see the coverage report), 3.10.

Problem 3.6 (the operator `d²/dφ²`) is in the preceding section's unit and is not part
of this formalisation's scope, except that Problem 3.8(b) refers to that operator; it is
defined locally below.

Conventions. Functions of the azimuthal angle `φ` are `ℝ → ℂ`, and the inner product on
`[0, 2π]` is `ipPer f g = ∫₀^{2π} f* g dφ`. Dirac delta functions are not elements of
Mathlib; they are handled through their action on test functions (sifting) or through
Gaussian-regularised limits, as explained at each declaration. Where the book's claim
is distributional and no faithful finite formulation is practical, the claim is given as
a `_statement : Prop` definition.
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
hermitian operator are orthogonal. (Proved in Core as `Quantum.eigenvectors_orthogonal`.) -/
theorem theorem2 {Q : H →ₗ[ℂ] H} (hQ : IsHermitian Q) {f g : H} {q q' : ℂ}
    (hf : Q f = q • f) (hg : Q g = q' • g) (hq : q.im = 0) (hne : q ≠ q') :
    ⟪f, g⟫_ℂ = 0 :=
  eigenvectors_orthogonal hQ hf hg hq hne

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
  simp only [Set.mem_setOf_eq]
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
  simp only [neg_neg, map_add, map_sub, Complex.conj_ofReal]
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

end Griffiths.Ch3
