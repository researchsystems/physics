import Mathlib

/-!
# Griffiths & Schroeter §3.1 "Hilbert Space"

Formalisation of Section 3.1 of *Introduction to Quantum Mechanics* (3rd ed.):

* Finite-dimensional vectors, inner products and matrices (Eqs. (3.1)–(3.3)).
* Square-integrable functions on an interval `(a, b]` (Eq. (3.4)) and Hilbert space
  `L²(a, b)` (Eq. (3.5)); the square-integrable functions form a vector space
  (Problem 3.1(a)).
* The inner product `⟨f|g⟩ = ∫ₐᵇ f* g dx` (Eq. (3.6)), the integral Schwarz inequality
  (Eq. (3.7)), hermitian symmetry (Eq. (3.8)), positivity (Eq. (3.9)) and the axioms of an
  inner product (Problem 3.1(b)).
* Normalisation, orthonormality (Eq. (3.10)), completeness (Eq. (3.11)) and Fourier's
  trick (Eq. (3.12)).
* Problem 3.2: for which `ν` the power `x^ν` lies in `L²(0,1)`, and the status of `x f(x)`
  and `(d/dx) f(x)` for `ν = 1/2`.

Conventions. Wave functions are `ℝ → ℂ`. Square-integrability is taken on `(a, b]`
(the endpoints have measure zero, so this is the same as on `[a, b]`). Measurability is
included in the definition of `InHilbert` as the standard regularity assumption. The inner
product integrals are interval integrals `∫ x in a..b`; the lemmas that need them to be
integrable assume `a ≤ b` (in the book `a < b`). Griffiths indexes orthonormal sets from
`n = 1`; accordingly sequences are `f : ℕ → ℝ → ℂ`, only indices `n ≥ 1` are constrained,
and partial sums run over `Finset.Icc 1 N`.

Not formalised here: Eqs. (3.13)–(3.17) (expectation values and hermitian operators) belong to
the next unit (§3.2) and are outside the scope of this unit.
-/

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ComplexConjugate

namespace Griffiths.Ch3

/-! ### Finite-dimensional vectors and matrices (Eqs. (3.1)–(3.3)) -/

/-- Griffiths Eq. (3.2): the inner product of two `N`-tuples,
`⟨α|β⟩ = a₁* b₁ + a₂* b₂ + ⋯ + a_N* b_N`. -/
def finInner {N : ℕ} (a b : Fin N → ℂ) : ℂ := ∑ n, conj (a n) * b n

/-- Griffiths Eq. (3.2) in matrix language: `⟨α|β⟩ = a† b` (conjugate transpose times vector). -/
theorem finInner_eq_star_dotProduct {N : ℕ} (a b : Fin N → ℂ) :
    finInner a b = dotProduct (star a) b := by
  simp [finInner, dotProduct]

/-- Griffiths Eq. (3.3): the components of `T̂|α⟩ = T a` are `(T a)ᵢ = ∑ⱼ tᵢⱼ aⱼ`, the
ordinary rules of matrix multiplication. -/
theorem matVec_apply_eq_sum {N : ℕ} (T : Matrix (Fin N) (Fin N) ℂ) (a : Fin N → ℂ) (i : Fin N) :
    Matrix.mulVec T a i = ∑ j, T i j * a j := by
  simp [Matrix.mulVec, dotProduct]

/-! ### Square-integrable functions (Eqs. (3.4)–(3.5)) -/

/-- Griffiths Eq. (3.4): `f` is square-integrable on `(a, b]`, `∫ₐᵇ |f(x)|² dx < ∞`
(with measurability as the standard regularity assumption). These functions form Hilbert
space `L²(a, b)`; Eq. (3.5) says that wave functions live there. -/
def InHilbert (a b : ℝ) (f : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ioc a b)) ∧
    Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict (Ioc a b))

/-- Griffiths Eq. (3.4) (Problem 3.1(a) hint): the sum of two square-integrable functions is
square-integrable, from `|f + g|² ≤ 2|f|² + 2|g|²`. -/
theorem inHilbert_add {a b : ℝ} {f g : ℝ → ℂ} (hf : InHilbert a b f) (hg : InHilbert a b g) :
    InHilbert a b (f + g) := by
  obtain ⟨hfm, hfi⟩ := hf
  obtain ⟨hgm, hgi⟩ := hg
  refine ⟨hfm.add hgm, ?_⟩
  refine ((hfi.const_mul 2).add (hgi.const_mul 2)).mono' ?_ ?_
  · exact ((hfm.add hgm).norm).pow 2
  · refine Eventually.of_forall (fun x => ?_)
    show ‖‖f x + g x‖ ^ 2‖ ≤ 2 * ‖f x‖ ^ 2 + 2 * ‖g x‖ ^ 2
    have h0 : 0 ≤ ‖f x + g x‖ := norm_nonneg _
    have h1 : ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    have h2 : ‖f x + g x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 := by gcongr
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

/-- Griffiths Eq. (3.4): scalar multiples of square-integrable functions are square-integrable,
since `|c f|² = |c|² |f|²`. -/
theorem inHilbert_smul {a b : ℝ} (c : ℂ) {f : ℝ → ℂ} (hf : InHilbert a b f) :
    InHilbert a b (c • f) := by
  obtain ⟨hfm, hfi⟩ := hf
  refine ⟨hfm.const_smul c, ?_⟩
  refine (hfi.const_mul (‖c‖ ^ 2)).congr (Eventually.of_forall fun x => ?_)
  simp [norm_smul, mul_pow]

/-- The zero function is square-integrable. -/
theorem inHilbert_zero (a b : ℝ) : InHilbert a b 0 :=
  ⟨aestronglyMeasurable_const, by simp⟩

/-- Griffiths Problem 3.1(a): the square-integrable functions on `(a, b]` form a vector space
(a `ℂ`-submodule of the space of all functions `ℝ → ℂ`). -/
def hilbertSubmodule (a b : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | InHilbert a b f}
  add_mem' hf hg := inHilbert_add hf hg
  zero_mem' := inHilbert_zero a b
  smul_mem' c _ hf := inHilbert_smul c hf

/-- Griffiths Problem 3.1(a): `f - g` is square-integrable when `f` and `g` are. -/
theorem inHilbert_sub {a b : ℝ} {f g : ℝ → ℂ} (hf : InHilbert a b f) (hg : InHilbert a b g) :
    InHilbert a b (f - g) :=
  (hilbertSubmodule a b).sub_mem hf hg

/-- Finite linear combinations of square-integrable functions are square-integrable. -/
theorem inHilbert_finset_sum {a b : ℝ} {f : ℕ → ℝ → ℂ} (c : ℕ → ℂ) (s : Finset ℕ)
    (hf : ∀ n ∈ s, InHilbert a b (f n)) :
    InHilbert a b (fun x => ∑ n ∈ s, c n * f n x) := by
  have h : InHilbert a b (∑ n ∈ s, c n • f n) :=
    Submodule.sum_mem (hilbertSubmodule a b) (fun n hn => (hilbertSubmodule a b).smul_mem (c n) (hf n hn))
  have e : (fun x => ∑ n ∈ s, c n * f n x) = ∑ n ∈ s, c n • f n := by
    funext x
    simp [Finset.sum_apply]
  rw [e]
  exact h

/-- Griffiths Eq. (3.5) (wave functions live in Hilbert space): a normalised wave function is an
element of `L²(a, b)`. -/
theorem normalised_mem_hilbertSubmodule {a b : ℝ} {f : ℝ → ℂ} (h : InHilbert a b f ∧ ∫ x in a..b, ‖f x‖ ^ 2 = 1) :
    f ∈ hilbertSubmodule a b :=
  h.1

/-- Griffiths Problem 3.1(a) (second part): the normalised functions do *not* form a vector space
for `a < b`. The zero function is not normalised, and the sum of a normalised function with
itself is not normalised (`ψ + ψ = 2ψ` has `∫|2ψ|² = 4`). The witness is the constant function
`ψ = 1/√(b-a)`. -/
theorem normalised_not_vector_space {a b : ℝ} (hab : a < b) :
    (0 : ℝ → ℂ) ∉ {f : ℝ → ℂ | InHilbert a b f ∧ ∫ x in a..b, ‖f x‖ ^ 2 = 1} ∧
      ∃ f g : ℝ → ℂ, (InHilbert a b f ∧ ∫ x in a..b, ‖f x‖ ^ 2 = 1) ∧
        (InHilbert a b g ∧ ∫ x in a..b, ‖g x‖ ^ 2 = 1) ∧
        ¬ (InHilbert a b (f + g) ∧ ∫ x in a..b, ‖(f + g) x‖ ^ 2 = 1) := by
  have hL : 0 < b - a := sub_pos.2 hab
  set k : ℂ := ((1 / Real.sqrt (b - a) : ℝ) : ℂ) with hk_def
  have hk : ‖k‖ ^ 2 = 1 / (b - a) := by
    simp only [hk_def, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow]
    rw [Real.sq_sqrt hL.le]
  have hconst : ∀ c : ℂ, ∫ x in a..b, ‖c‖ ^ 2 = (b - a) * ‖c‖ ^ 2 := by
    intro c
    simp
  have hfin : ∀ c : ℂ, InHilbert a b (fun _ : ℝ => c) := by
    intro c
    exact ⟨aestronglyMeasurable_const, integrable_const _⟩
  refine ⟨?_, (fun _ : ℝ => k), (fun _ : ℝ => k), ⟨hfin k, ?_⟩, ⟨hfin k, ?_⟩, ?_⟩
  · rintro ⟨_, h⟩
    have h' : ∫ x in a..b, ‖(0 : ℂ)‖ ^ 2 = 1 := h
    simp at h'
  · show ∫ x in a..b, ‖k‖ ^ 2 = 1
    rw [hconst, hk, mul_one_div_cancel hL.ne']
  · show ∫ x in a..b, ‖k‖ ^ 2 = 1
    rw [hconst, hk, mul_one_div_cancel hL.ne']
  · rintro ⟨_, h⟩
    have h' : ∫ x in a..b, ‖k + k‖ ^ 2 = 1 := h
    have h2 : ‖k + k‖ = 2 * ‖k‖ := by
      rw [← two_mul, norm_mul]
      norm_num
    rw [hconst, h2, mul_pow, hk] at h'
    have e4 : (b - a) * ((2 : ℝ) ^ 2 * (1 / (b - a))) = 4 := by
      field_simp <;> norm_num
    linarith

/-! ### The inner product (Eqs. (3.6), (3.8), (3.9); Problem 3.1(b)) -/

/-- Griffiths Eq. (3.6): the inner product of two functions on `(a, b]`,
`⟨f|g⟩ ≡ ∫ₐᵇ f(x)* g(x) dx`. -/
def ip (a b : ℝ) (f g : ℝ → ℂ) : ℂ := ∫ x in a..b, conj (f x) * g x

/-- The integrand `f* g` of Eq. (3.6) is integrable when `f` and `g` are square-integrable
(the Schwarz inequality, Eq. (3.7), guarantees that the inner product exists). Proof: the
pointwise bound `|f* g| = |f||g| ≤ (|f|² + |g|²)/2`. -/
theorem intervalIntegrable_conj_mul {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℂ}
    (hf : InHilbert a b f) (hg : InHilbert a b g) :
    IntervalIntegrable (fun x => conj (f x) * g x) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  obtain ⟨hfm, hfi⟩ := hf
  obtain ⟨hgm, hgi⟩ := hg
  have hbound : Integrable (fun x => (‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2) (volume.restrict (Ioc a b)) :=
    (hfi.add hgi).div_const 2
  refine hbound.mono' ?_ ?_
  · exact (Complex.continuous_conj.comp_aestronglyMeasurable hfm).mul hgm
  · refine Eventually.of_forall (fun x => ?_)
    show ‖conj (f x) * g x‖ ≤ (‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖f x‖ - ‖g x‖), norm_nonneg (f x), norm_nonneg (g x)]

/-- Problem 3.1(b): additivity in the second slot. -/
theorem ip_add_right {a b : ℝ} (hab : a ≤ b) {f g h : ℝ → ℂ} (hf : InHilbert a b f)
    (hg : InHilbert a b g) (hh : InHilbert a b h) :
    ip a b f (g + h) = ip a b f g + ip a b f h := by
  unfold ip
  simp only [Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add (intervalIntegrable_conj_mul hab hf hg)
    (intervalIntegrable_conj_mul hab hf hh)

/-- Problem 3.1(b): linearity in the second slot, `⟨f|c g⟩ = c⟨f|g⟩`. -/
theorem ip_smul_right (a b : ℝ) (f : ℝ → ℂ) (c : ℂ) (g : ℝ → ℂ) :
    ip a b f (c • g) = c * ip a b f g := by
  unfold ip
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  ring

/-- Problem 3.1(b): additivity in the first slot. -/
theorem ip_add_left {a b : ℝ} (hab : a ≤ b) {f g h : ℝ → ℂ} (hf : InHilbert a b f)
    (hg : InHilbert a b g) (hh : InHilbert a b h) :
    ip a b (f + g) h = ip a b f h + ip a b g h := by
  unfold ip
  simp only [Pi.add_apply, map_add, add_mul]
  exact intervalIntegral.integral_add (intervalIntegrable_conj_mul hab hf hh)
    (intervalIntegrable_conj_mul hab hg hh)

/-- Problem 3.1(b): antilinearity in the first slot, `⟨c f|g⟩ = c* ⟨f|g⟩`. -/
theorem ip_smul_left (a b : ℝ) (c : ℂ) (f g : ℝ → ℂ) :
    ip a b (c • f) g = conj c * ip a b f g := by
  unfold ip
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  ring

/-- Griffiths Eq. (3.8): `⟨g|f⟩ = ⟨f|g⟩*`. -/
theorem ip_conj_symm {a b : ℝ} (hab : a ≤ b) (f g : ℝ → ℂ) :
    ip a b g f = conj (ip a b f g) := by
  unfold ip
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← integral_conj]
  congr 1
  funext x
  simp only [map_mul, Complex.conj_conj]
  ring

/-- Griffiths Eq. (3.9): the inner product of `f` with itself is the real number
`∫ₐᵇ |f(x)|² dx`. -/
theorem ip_self_eq_ofReal {a b : ℝ} (f : ℝ → ℂ) :
    ip a b f f = ((∫ x in a..b, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  unfold ip
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro x _
  simp [Complex.conj_mul']

/-- Griffiths Eq. (3.9): `⟨f|f⟩` is real and non-negative (for `a ≤ b`). -/
theorem ip_self_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℂ) :
    0 ≤ ∫ x in a..b, ‖f x‖ ^ 2 :=
  intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)

/-- Griffiths Eq. (3.9): `⟨f|f⟩ = 0` only when `f = 0` (as an element of Hilbert space, i.e.
almost everywhere on `(a, b]`; see the footnote 6 of the book). -/
theorem ip_self_eq_zero_iff {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ} (hf : InHilbert a b f) :
    ip a b f f = 0 ↔ f =ᵐ[volume.restrict (Ioc a b)] 0 := by
  rw [ip_self_eq_ofReal, Complex.ofReal_eq_zero, intervalIntegral.integral_of_le hab]
  have hnn : (0 : ℝ → ℝ) ≤ fun x => ‖f x‖ ^ 2 := fun x => sq_nonneg _
  rw [integral_eq_zero_iff_of_nonneg hnn hf.2]
  constructor
  · intro h
    filter_upwards [h] with x hx
    simpa using hx
  · intro h
    filter_upwards [h] with x hx
    simpa using hx

/-- Griffiths Problem 3.1(b) together with Eqs. (3.8)–(3.9): `⟨f|g⟩` on square-integrable
functions on `(a, b]` (`a ≤ b`) satisfies the axioms of an inner product: linearity in the
second slot, antilinearity in the first, hermitian symmetry, and positive-definiteness
(`⟨f|f⟩ ∈ ℝ`, `⟨f|f⟩ ≥ 0`, and `⟨f|f⟩ = 0` iff `f = 0` almost everywhere). -/
theorem ip_inner_product_axioms {a b : ℝ} (hab : a ≤ b) :
    (∀ f g h : ℝ → ℂ, InHilbert a b f → InHilbert a b g → InHilbert a b h →
        ip a b f (g + h) = ip a b f g + ip a b f h) ∧
    (∀ (f : ℝ → ℂ) (c : ℂ) (g : ℝ → ℂ), ip a b f (c • g) = c * ip a b f g) ∧
    (∀ f g h : ℝ → ℂ, InHilbert a b f → InHilbert a b g → InHilbert a b h →
        ip a b (f + g) h = ip a b f h + ip a b g h) ∧
    (∀ (c : ℂ) (f g : ℝ → ℂ), ip a b (c • f) g = conj c * ip a b f g) ∧
    (∀ f g : ℝ → ℂ, ip a b g f = conj (ip a b f g)) ∧
    (∀ f : ℝ → ℂ, InHilbert a b f → ∃ r : ℝ, ip a b f f = r ∧ 0 ≤ r) ∧
    (∀ f : ℝ → ℂ, InHilbert a b f → (ip a b f f = 0 ↔ f =ᵐ[volume.restrict (Ioc a b)] 0)) :=
  ⟨fun _ _ _ hf hg hh => ip_add_right hab hf hg hh,
   fun f c g => ip_smul_right a b f c g,
   fun _ _ _ hf hg hh => ip_add_left hab hf hg hh,
   fun c f g => ip_smul_left a b c f g,
   fun f g => ip_conj_symm hab f g,
   fun f _ => ⟨_, ip_self_eq_ofReal f, ip_self_nonneg hab f⟩,
   fun f hf => ip_self_eq_zero_iff hab hf⟩

end Griffiths.Ch3
