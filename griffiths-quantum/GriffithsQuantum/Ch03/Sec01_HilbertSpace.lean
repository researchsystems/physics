import Mathlib

/-!
# Griffiths & Schroeter §3.1 "Hilbert Space"

Formalisation of Section 3.1 of *Introduction to Quantum Mechanics* (3rd ed.):

* Finite-dimensional vectors, inner products and matrices (Eqs. (3.1)–(3.3)), concrete model
  `Fin N → ℂ`, plus the abstract statement for an orthonormal basis of a finite-dimensional
  inner-product space.
* Square-integrable functions on an arbitrary measurable set `s ⊆ ℝ` (Eq. (3.4)): `s = (a, b]`
  gives `L²(a, b)`, and `s = ℝ` gives `L²(−∞, ∞)` (footnote 2: the limits may be `±∞`). The
  normalisation `∫|Ψ|² dx = 1` over the whole line gives Eq. (3.5). The square-integrable
  functions on `s` form a vector space (Problem 3.1(a)).
* The inner product `⟨f|g⟩ = ∫_s f* g dx` (Eq. (3.6)), the integral Schwarz inequality
  (Eq. (3.7)), hermitian symmetry (Eq. (3.8)), positivity (Eq. (3.9)) and the axioms of an
  inner product (Problem 3.1(b)).
* Normalised and orthogonal functions, orthonormality (Eq. (3.10)), completeness (Eq. (3.11))
  and Fourier's trick (Eq. (3.12)).
* Footnote 3 (completeness of Hilbert space), footnote 4 (a plane wave is not in `L²(−∞,∞)`).
* Problem 3.2: for which `ν` the power `x^ν` lies in `L²(0,1)`, and the status of `x f(x)`
  and `(d/dx) f(x)` for `ν = 1/2`.

Conventions. Wave functions are `ℝ → ℂ`. Every notion is parametrised by the integration
region `s : Set ℝ` (a measurable set); the interval `(a, b]` is `Set.Ioc a b` and the whole line
is `Set.univ`. Square-integrability is taken on `s` with the endpoints irrelevant (measure zero).
Measurability is included in the definition of `InHilbert` as the standard regularity assumption.
The book's `∫ₐᵇ` is available as `ip (Ioc a b)` (`ip_Ioc_eq_interval`). Griffiths indexes
orthonormal sets from `n = 1`; accordingly sequences are `f : ℕ → ℝ → ℂ`, only indices `n ≥ 1`
are constrained, and partial sums run over `Finset.Icc 1 N`.

Not formalised here: Eqs. (3.13)–(3.17) (expectation values and hermitian operators) belong to
the next unit (§3.2) and are outside the scope of this unit. The cross-reference after Eq. (3.12)
(completeness of the infinite-well and oscillator states, Eqs. (2.31), (2.68)) is a recall of
Chapter 2 and is not formalised here.
-/

noncomputable section

open MeasureTheory Set Filter Topology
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

/-- Griffiths Eq. (3.2) with `β = α`: `⟨α|α⟩ = ∑ₙ |aₙ|²`, a non-negative real number. -/
theorem finInner_self_eq_sum {N : ℕ} (a : Fin N → ℂ) :
    finInner a a = ((∑ n, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
  unfold finInner
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Complex.conj_mul', Complex.ofReal_pow]

/-- Griffiths Eq. (3.2): `⟨α|α⟩ = 0` only when `α = 0` (finite-dimensional positivity). -/
theorem finInner_self_eq_zero_iff {N : ℕ} (a : Fin N → ℂ) : finInner a a = 0 ↔ a = 0 := by
  rw [finInner_self_eq_sum, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun n _ => by positivity)]
  constructor
  · intro h
    funext n
    have := h n (Finset.mem_univ n)
    simpa using this
  · rintro rfl
    simp

/-- Footnote 5 (finite-dimensional Schwarz inequality, cf. Problem A.5):
`|⟨α|β⟩|² ≤ ⟨α|α⟩ ⟨β|β⟩` for `N`-tuples, with `⟨α|α⟩ = ∑ₙ |aₙ|²`. -/
theorem finInner_schwarz {N : ℕ} (a b : Fin N → ℂ) :
    ‖finInner a b‖ ^ 2 ≤ (∑ n, ‖a n‖ ^ 2) * (∑ n, ‖b n‖ ^ 2) := by
  set x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 a with hx
  set y : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 b with hy
  have e1 : finInner a b = inner ℂ x y := by
    simp only [finInner, hx, hy, PiLp.inner_apply, RCLike.inner_apply]
    exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)
  have hxn : ‖x‖ ^ 2 = ∑ n, ‖a n‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, hx]
  have hyn : ‖y‖ ^ 2 = ∑ n, ‖b n‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, hy]
  rw [← hxn, ← hyn, e1, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x y) 2

/-- Griffiths Eq. (3.3): the components of `T̂|α⟩ = T a` are `(T a)ᵢ = ∑ⱼ tᵢⱼ aⱼ`, the
ordinary rules of matrix multiplication. -/
theorem matVec_apply_eq_sum {N : ℕ} (T : Matrix (Fin N) (Fin N) ℂ) (a : Fin N → ℂ) (i : Fin N) :
    Matrix.mulVec T a i = ∑ j, T i j * a j := by
  simp [Matrix.mulVec, dotProduct]

/-- Griffiths Eq. (3.2) for an abstract finite-dimensional inner-product space: with respect to an
orthonormal basis `e`, the inner product of `α` and `β` is `∑ₙ aₙ* bₙ` where `aₙ, bₙ` are the
components of `α, β`. -/
theorem inner_eq_finInner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N : ℕ}
    (e : OrthonormalBasis (Fin N) ℂ E) (α β : E) :
    inner ℂ α β = finInner (e.repr α) (e.repr β) := by
  have h := e.repr.inner_map_map α β
  rw [← h, PiLp.inner_apply]
  simp only [finInner, RCLike.inner_apply]
  exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)

/-- Griffiths Eq. (3.3) for an abstract operator: in an orthonormal basis, the components of
`T̂|α⟩` are the matrix `t` acting on the components of `α`, `b = t a`. -/
theorem repr_apply_eq_mulVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N : ℕ}
    (e : OrthonormalBasis (Fin N) ℂ E) (T : E →ₗ[ℂ] E) (α : E) :
    Matrix.mulVec (LinearMap.toMatrix e.toBasis e.toBasis T) (e.toBasis.repr α) =
      e.toBasis.repr (T α) :=
  LinearMap.toMatrix_mulVec_repr e.toBasis e.toBasis T α

/-- Griffiths Eq. (3.3) (matrix entries): `tᵢⱼ = ⟨eᵢ|T̂ eⱼ⟩` for an orthonormal basis `eⱼ`. -/
theorem toMatrix_entry_eq_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {N : ℕ} (e : OrthonormalBasis (Fin N) ℂ E) (T : E →ₗ[ℂ] E) (i j : Fin N) :
    LinearMap.toMatrix e.toBasis e.toBasis T i j = inner ℂ (e i) (T (e j)) := by
  simp [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]

/-- Footnote 3: every finite-dimensional inner-product space is complete, so it is a Hilbert
space. (For `ℂᴺ` this is an instance.) -/
theorem finDim_hilbert (N : ℕ) : CompleteSpace (EuclideanSpace ℂ (Fin N)) :=
  inferInstance

/-! ### Square-integrable functions (Eqs. (3.4)–(3.5)) -/

/-- Griffiths Eq. (3.4): `f` is square-integrable on the measurable set `s ⊆ ℝ`,
`∫_s |f(x)|² dx < ∞` (with measurability as the standard regularity assumption). For `s = (a, b]`
this is `L²(a, b)`; for `s = ℝ` it is `L²(−∞, ∞)` (footnote 2: infinite limits are allowed). -/
def InHilbert (s : Set ℝ) (f : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable f (volume.restrict s) ∧
    Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict s)

/-- Griffiths Eq. (3.4) (Problem 3.1(a) hint): the sum of two square-integrable functions is
square-integrable, from `|f + g|² ≤ 2|f|² + 2|g|²`. -/
theorem inHilbert_add {s : Set ℝ} {f g : ℝ → ℂ} (hf : InHilbert s f) (hg : InHilbert s g) :
    InHilbert s (f + g) := by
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
theorem inHilbert_smul {s : Set ℝ} (c : ℂ) {f : ℝ → ℂ} (hf : InHilbert s f) :
    InHilbert s (c • f) := by
  obtain ⟨hfm, hfi⟩ := hf
  refine ⟨hfm.const_smul c, ?_⟩
  refine (hfi.const_mul (‖c‖ ^ 2)).congr (Eventually.of_forall fun x => ?_)
  simp [mul_pow]

/-- The zero function is square-integrable. -/
theorem inHilbert_zero (s : Set ℝ) : InHilbert s 0 :=
  ⟨aestronglyMeasurable_const, by simp⟩

/-- Griffiths Problem 3.1(a): the square-integrable functions on `s` form a vector space
(a `ℂ`-submodule of the space of all functions `ℝ → ℂ`). -/
def hilbertSubmodule (s : Set ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | InHilbert s f}
  add_mem' hf hg := inHilbert_add hf hg
  zero_mem' := inHilbert_zero s
  smul_mem' c _ hf := inHilbert_smul c hf

/-- Griffiths Problem 3.1(a): `f - g` is square-integrable when `f` and `g` are. -/
theorem inHilbert_sub {s : Set ℝ} {f g : ℝ → ℂ} (hf : InHilbert s f) (hg : InHilbert s g) :
    InHilbert s (f - g) :=
  (hilbertSubmodule s).sub_mem hf hg

/-- Finite linear combinations of square-integrable functions are square-integrable. -/
theorem inHilbert_finset_sum {s : Set ℝ} {f : ℕ → ℝ → ℂ} (c : ℕ → ℂ) (t : Finset ℕ)
    (hf : ∀ n ∈ t, InHilbert s (f n)) :
    InHilbert s (fun x => ∑ n ∈ t, c n * f n x) := by
  have h : InHilbert s (∑ n ∈ t, c n • f n) :=
    Submodule.sum_mem (hilbertSubmodule s) (fun n hn => (hilbertSubmodule s).smul_mem (c n) (hf n hn))
  have e : (fun x => ∑ n ∈ t, c n * f n x) = ∑ n ∈ t, c n • f n := by
    funext x
    simp [Finset.sum_apply]
  rw [e]
  exact h

/-- Griffiths Eq. (3.5) (wave functions live in Hilbert space): a measurable function on `s`
whose square modulus integrates to `1` is square-integrable. The hypothesis `InHilbert s f` is
*not* assumed: it is derived, since if `|f|²` were not integrable the Lebesgue integral would be
`0 ≠ 1`. -/
theorem normalised_mem {s : Set ℝ} {f : ℝ → ℂ} (hm : AEStronglyMeasurable f (volume.restrict s))
    (hn : ∫ x in s, ‖f x‖ ^ 2 = 1) : InHilbert s f := by
  refine ⟨hm, ?_⟩
  by_contra hi
  have h0 : ∫ x in s, ‖f x‖ ^ 2 = 0 := integral_undef hi
  rw [hn] at h0
  norm_num at h0

/-- Griffiths Eq. (3.5) on the whole line: a measurable `Ψ` with `∫_{−∞}^{∞} |Ψ(x)|² dx = 1`
lies in `L²(−∞, ∞)`. -/
theorem normalised_mem_univ {f : ℝ → ℂ} (hm : AEStronglyMeasurable f volume)
    (hn : ∫ x, ‖f x‖ ^ 2 = 1) : InHilbert univ f :=
  normalised_mem (by rwa [Measure.restrict_univ]) (by rwa [Measure.restrict_univ])

/-- Griffiths Eq. (3.5) (membership form): a normalised measurable wave function on `s` belongs to
the vector space `hilbertSubmodule s`. -/
theorem normalised_mem_hilbertSubmodule {s : Set ℝ} {f : ℝ → ℂ}
    (hm : AEStronglyMeasurable f (volume.restrict s)) (hn : ∫ x in s, ‖f x‖ ^ 2 = 1) :
    f ∈ hilbertSubmodule s :=
  normalised_mem hm hn

/-- Griffiths Problem 3.1(a) (second part): on `(a, b]` with `a < b`, the normalised functions do
*not* form a vector space. The zero function is not normalised, and the sum of a normalised
function with itself is not normalised (`ψ + ψ = 2ψ` has `∫|2ψ|² = 4`). The witness is the
constant function `ψ = 1/√(b-a)`. -/
theorem normalised_not_vector_space {a b : ℝ} (hab : a < b) :
    (0 : ℝ → ℂ) ∉ {f : ℝ → ℂ | InHilbert (Ioc a b) f ∧ ∫ x in Ioc a b, ‖f x‖ ^ 2 = 1} ∧
      ∃ f g : ℝ → ℂ, (InHilbert (Ioc a b) f ∧ ∫ x in Ioc a b, ‖f x‖ ^ 2 = 1) ∧
        (InHilbert (Ioc a b) g ∧ ∫ x in Ioc a b, ‖g x‖ ^ 2 = 1) ∧
        ¬ (InHilbert (Ioc a b) (f + g) ∧ ∫ x in Ioc a b, ‖(f + g) x‖ ^ 2 = 1) := by
  have hL : 0 < b - a := sub_pos.2 hab
  set k : ℂ := ((1 / Real.sqrt (b - a) : ℝ) : ℂ) with hk_def
  have hk : ‖k‖ ^ 2 = 1 / (b - a) := by
    simp only [hk_def, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow]
    rw [Real.sq_sqrt hL.le]
  have hconst : ∀ c : ℂ, ∫ x in Ioc a b, ‖c‖ ^ 2 = (b - a) * ‖c‖ ^ 2 := by
    intro c
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hL.le, smul_eq_mul]
  have hfin : ∀ c : ℂ, InHilbert (Ioc a b) (fun _ : ℝ => c) := by
    intro c
    exact ⟨aestronglyMeasurable_const, integrable_const _⟩
  refine ⟨?_, (fun _ : ℝ => k), (fun _ : ℝ => k), ⟨hfin k, ?_⟩, ⟨hfin k, ?_⟩, ?_⟩
  · rintro ⟨_, h⟩
    have h' : ∫ x in Ioc a b, ‖(0 : ℂ)‖ ^ 2 = 1 := h
    simp at h'
  · show ∫ x in Ioc a b, ‖k‖ ^ 2 = 1
    rw [hconst, hk, mul_one_div_cancel hL.ne']
  · show ∫ x in Ioc a b, ‖k‖ ^ 2 = 1
    rw [hconst, hk, mul_one_div_cancel hL.ne']
  · rintro ⟨_, h⟩
    have h' : ∫ x in Ioc a b, ‖k + k‖ ^ 2 = 1 := h
    have h2 : ‖k + k‖ = 2 * ‖k‖ := by
      rw [← two_mul, norm_mul]
      norm_num
    rw [hconst, h2, mul_pow, hk] at h'
    have e4 : (b - a) * ((2 : ℝ) ^ 2 * (1 / (b - a))) = 4 := by
      field_simp
      norm_num
    linarith

/-- Footnote 4: the plane wave `ψ(x) = e^{ikx}` (`k` real) has `|ψ|² = 1`, so it is not
normalisable on the whole line and does not lie in `L²(−∞, ∞)`. -/
theorem planeWave_not_mem_univ (k : ℝ) :
    ¬ InHilbert univ (fun x : ℝ => Complex.exp (((k * x : ℝ) : ℂ) * Complex.I)) := by
  rintro ⟨_, hi⟩
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict univ) :=
    hi.congr (Eventually.of_forall fun x => by
      show ‖Complex.exp (((k * x : ℝ) : ℂ) * Complex.I)‖ ^ 2 = 1
      rw [Complex.norm_exp_ofReal_mul_I]
      norm_num)
  rw [integrable_const_iff] at h1
  rcases h1 with h | h
  · exact one_ne_zero h
  · exact absurd (Measure.restrict_univ (μ := (volume : Measure ℝ)) ▸ h.measure_univ_lt_top)
      (by simp)

/-! ### The inner product (Eqs. (3.6), (3.8), (3.9); Problem 3.1(b)) -/

/-- Griffiths Eq. (3.6): the inner product of two functions on the measurable set `s`,
`⟨f|g⟩ ≡ ∫_s f(x)* g(x) dx`. For `s = (a, b]` this is the book's `∫ₐᵇ f* g dx`
(`ip_Ioc_eq_interval`); for `s = ℝ` it is the whole-line integral. -/
def ip (s : Set ℝ) (f g : ℝ → ℂ) : ℂ := ∫ x in s, conj (f x) * g x

/-- Griffiths Eq. (3.6) for `s = (a, b]`: `ip (Ioc a b) f g = ∫ₐᵇ f* g dx` (interval integral). -/
theorem ip_Ioc_eq_interval {a b : ℝ} (hab : a ≤ b) (f g : ℝ → ℂ) :
    ip (Ioc a b) f g = ∫ x in a..b, conj (f x) * g x := by
  unfold ip
  exact (intervalIntegral.integral_of_le hab).symm

/-- The integrand `f* g` of Eq. (3.6) is integrable when `f` and `g` are square-integrable
(the Schwarz inequality, Eq. (3.7), guarantees that the inner product exists). Proof: the
pointwise bound `|f* g| = |f||g| ≤ (|f|² + |g|²)/2`. -/
theorem integrable_conj_mul {s : Set ℝ} {f g : ℝ → ℂ} (hf : InHilbert s f) (hg : InHilbert s g) :
    Integrable (fun x => conj (f x) * g x) (volume.restrict s) := by
  obtain ⟨hfm, hfi⟩ := hf
  obtain ⟨hgm, hgi⟩ := hg
  have hbound : Integrable (fun x => (‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2) (volume.restrict s) :=
    (hfi.add hgi).div_const 2
  refine hbound.mono' ?_ ?_
  · exact (Complex.continuous_conj.comp_aestronglyMeasurable hfm).mul hgm
  · refine Eventually.of_forall (fun x => ?_)
    show ‖conj (f x) * g x‖ ≤ (‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖f x‖ - ‖g x‖), norm_nonneg (f x), norm_nonneg (g x)]

/-- Problem 3.1(b): additivity in the second slot. -/
theorem ip_add_right {s : Set ℝ} {f g h : ℝ → ℂ} (hf : InHilbert s f)
    (hg : InHilbert s g) (hh : InHilbert s h) :
    ip s f (g + h) = ip s f g + ip s f h := by
  unfold ip
  simp only [Pi.add_apply, mul_add]
  exact integral_add (integrable_conj_mul hf hg) (integrable_conj_mul hf hh)

/-- Problem 3.1(b): linearity in the second slot, `⟨f|c g⟩ = c⟨f|g⟩`. -/
theorem ip_smul_right (s : Set ℝ) (f : ℝ → ℂ) (c : ℂ) (g : ℝ → ℂ) :
    ip s f (c • g) = c * ip s f g := by
  unfold ip
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

/-- Problem 3.1(b): additivity in the first slot. -/
theorem ip_add_left {s : Set ℝ} {f g h : ℝ → ℂ} (hf : InHilbert s f)
    (hg : InHilbert s g) (hh : InHilbert s h) :
    ip s (f + g) h = ip s f h + ip s g h := by
  unfold ip
  simp only [Pi.add_apply, map_add, add_mul]
  exact integral_add (integrable_conj_mul hf hh) (integrable_conj_mul hg hh)

/-- Problem 3.1(b): antilinearity in the first slot, `⟨c f|g⟩ = c* ⟨f|g⟩`. -/
theorem ip_smul_left (s : Set ℝ) (c : ℂ) (f g : ℝ → ℂ) :
    ip s (c • f) g = conj c * ip s f g := by
  unfold ip
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

/-- Griffiths Eq. (3.8): `⟨g|f⟩ = ⟨f|g⟩*`. -/
theorem ip_conj_symm (s : Set ℝ) (f g : ℝ → ℂ) :
    ip s g f = conj (ip s f g) := by
  unfold ip
  rw [← integral_conj]
  congr 1
  funext x
  simp only [map_mul, Complex.conj_conj]
  ring

/-- Griffiths Eq. (3.9): the inner product of `f` with itself is the real number
`∫_s |f(x)|² dx`. -/
theorem ip_self_eq_ofReal (s : Set ℝ) (f : ℝ → ℂ) :
    ip s f f = ((∫ x in s, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  unfold ip
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Complex.conj_mul']

/-- Griffiths Eq. (3.9): the integral `∫_s |f|² dx` that equals `⟨f|f⟩` is non-negative. Realness
of `⟨f|f⟩` is `ip_self_eq_ofReal`. -/
theorem ip_self_nonneg (s : Set ℝ) (f : ℝ → ℂ) :
    0 ≤ ∫ x in s, ‖f x‖ ^ 2 :=
  integral_nonneg (fun _ => sq_nonneg _)

/-- Griffiths Eq. (3.9): `⟨f|f⟩ = 0` only when `f = 0` (as an element of Hilbert space, i.e.
almost everywhere on `s`; see footnote 6 of the book). -/
theorem ip_self_eq_zero_iff {s : Set ℝ} {f : ℝ → ℂ} (hf : InHilbert s f) :
    ip s f f = 0 ↔ f =ᵐ[volume.restrict s] 0 := by
  rw [ip_self_eq_ofReal, Complex.ofReal_eq_zero]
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
functions on `s` satisfies the axioms of an inner product: linearity in the second slot,
antilinearity in the first, hermitian symmetry, and positive-definiteness (`⟨f|f⟩ ∈ ℝ`,
`⟨f|f⟩ ≥ 0`, and `⟨f|f⟩ = 0` iff `f = 0` almost everywhere). -/
theorem ip_inner_product_axioms (s : Set ℝ) :
    (∀ f g h : ℝ → ℂ, InHilbert s f → InHilbert s g → InHilbert s h →
        ip s f (g + h) = ip s f g + ip s f h) ∧
    (∀ (f : ℝ → ℂ) (c : ℂ) (g : ℝ → ℂ), ip s f (c • g) = c * ip s f g) ∧
    (∀ f g h : ℝ → ℂ, InHilbert s f → InHilbert s g → InHilbert s h →
        ip s (f + g) h = ip s f h + ip s g h) ∧
    (∀ (c : ℂ) (f g : ℝ → ℂ), ip s (c • f) g = conj c * ip s f g) ∧
    (∀ f g : ℝ → ℂ, ip s g f = conj (ip s f g)) ∧
    (∀ f : ℝ → ℂ, InHilbert s f → ∃ r : ℝ, ip s f f = r ∧ 0 ≤ r) ∧
    (∀ f : ℝ → ℂ, InHilbert s f → (ip s f f = 0 ↔ f =ᵐ[volume.restrict s] 0)) :=
  ⟨fun _ _ _ hf hg hh => ip_add_right hf hg hh,
   fun f c g => ip_smul_right s f c g,
   fun _ _ _ hf hg hh => ip_add_left hf hg hh,
   fun c f g => ip_smul_left s c f g,
   fun f g => ip_conj_symm s f g,
   fun f _ => ⟨_, ip_self_eq_ofReal s f, ip_self_nonneg s f⟩,
   fun _ hf => ip_self_eq_zero_iff hf⟩

/-! ### Schwarz inequality (Eq. (3.7)) -/

/-- Griffiths Eq. (3.7): the integral Schwarz inequality
`|∫_s f* g dx| ≤ √(∫_s |f|² dx) · √(∫_s |g|² dx)` for square-integrable `f, g`.
Proof: Hölder's inequality with exponents `(2, 2)` applied to `|f|, |g|`. -/
theorem schwarz {s : Set ℝ} {f g : ℝ → ℂ} (hf : InHilbert s f) (hg : InHilbert s g) :
    ‖ip s f g‖ ≤ Real.sqrt (∫ x in s, ‖f x‖ ^ 2) * Real.sqrt (∫ x in s, ‖g x‖ ^ 2) := by
  have hF : MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) (volume.restrict s) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq hf.1.norm).2 hf.2
  have hG : MemLp (fun x => ‖g x‖) (ENNReal.ofReal 2) (volume.restrict s) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq hg.1.norm).2 hg.2
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict s) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (Eventually.of_forall fun x => norm_nonneg (f x))
    (Eventually.of_forall fun x => norm_nonneg (g x)) hF hG
  simp only [Real.rpow_two] at hH
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  have hnorm : ‖ip s f g‖ ≤ ∫ x in s, ‖f x‖ * ‖g x‖ := by
    unfold ip
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    have e : (fun x => ‖conj (f x) * g x‖) = fun x => ‖f x‖ * ‖g x‖ := by
      funext x
      simp
    rw [e]
  exact hnorm.trans hH

/-! ### Orthonormal and complete sets (Eqs. (3.10)–(3.12)) -/

/-- Normalised function (text after Eq. (3.9)): `f` is in Hilbert space and `⟨f|f⟩ = 1`. -/
def IsNormalized (s : Set ℝ) (f : ℝ → ℂ) : Prop :=
  InHilbert s f ∧ ip s f f = 1

/-- Orthogonal functions (text after Eq. (3.9)): `⟨f|g⟩ = 0`. -/
def IsOrthogonal (s : Set ℝ) (f g : ℝ → ℂ) : Prop :=
  ip s f g = 0

/-- Griffiths Eq. (3.10): the functions `f₁, f₂, …` (indexed from `1`, as in the book) are
orthonormal on `s`: each lies in Hilbert space and `⟨f_m|f_n⟩ = δ_{mn}`. -/
def IsOrthonormal (s : Set ℝ) (f : ℕ → ℝ → ℂ) : Prop :=
  (∀ n, 1 ≤ n → InHilbert s (f n)) ∧
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ip s (f m) (f n) = if m = n then 1 else 0

/-- Eq. (3.10) in the language of normalised and orthogonal functions: an orthonormal set is a
family of normalised functions which are pairwise orthogonal. -/
theorem isOrthonormal_iff (s : Set ℝ) (f : ℕ → ℝ → ℂ) :
    IsOrthonormal s f ↔
      (∀ n, 1 ≤ n → IsNormalized s (f n)) ∧
        ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ≠ n → IsOrthogonal s (f m) (f n) := by
  constructor
  · rintro ⟨hin, h⟩
    refine ⟨fun n hn => ⟨hin n hn, by simpa using h n n hn hn⟩, fun m n hm hn hne => ?_⟩
    unfold IsOrthogonal
    simpa [hne] using h m n hm hn
  · rintro ⟨h1, h2⟩
    refine ⟨fun n hn => (h1 n hn).1, fun m n hm hn => ?_⟩
    by_cases hmn : m = n
    · subst hmn
      simp [(h1 m hm).2]
    · simp [hmn, IsOrthogonal] at h2 ⊢
      exact h2 m n hm hn hmn

/-- Partial expansion `∑_{n=1}^{N} c_n f_n` as a function. -/
def partialSum (f : ℕ → ℝ → ℂ) (c : ℕ → ℂ) (N : ℕ) : ℝ → ℂ :=
  fun x => ∑ n ∈ Finset.Icc 1 N, c n * f n x

/-- Griffiths Eq. (3.11): the orthonormal set `{f_n}` is complete on `s` if every `g` in
Hilbert space is expanded as `g = ∑_{n=1}^∞ c_n f_n`. The equality in Hilbert space is taken as
convergence of the partial sums in the mean square, `∫_s |g − ∑_{n=1}^N c_n f_n|² dx → 0`
(functions that differ on a set of measure zero are identified, see footnote 6). -/
def IsComplete (s : Set ℝ) (f : ℕ → ℝ → ℂ) : Prop :=
  ∀ g : ℝ → ℂ, InHilbert s g → ∃ c : ℕ → ℂ,
    Tendsto (fun N : ℕ => ∫ x in s, ‖g x - partialSum f c N x‖ ^ 2) atTop (𝓝 0)

/-- The partial sums of an orthonormal-type expansion are in Hilbert space. -/
theorem inHilbert_partialSum {s : Set ℝ} {f : ℕ → ℝ → ℂ} (hf : ∀ n, 1 ≤ n → InHilbert s (f n))
    (c : ℕ → ℂ) (N : ℕ) : InHilbert s (partialSum f c N) :=
  inHilbert_finset_sum c _ (fun n hn => hf n (Finset.mem_Icc.1 hn).1)

/-- Inner product of `f` with a finite sum: `⟨f|∑ c_n f_n⟩ = ∑ c_n ⟨f|f_n⟩`. -/
theorem ip_finset_sum {s : Set ℝ} (c : ℕ → ℂ) (g : ℕ → ℝ → ℂ)
    (t : Finset ℕ) {f : ℝ → ℂ} (hf : InHilbert s f) (hs : ∀ n ∈ t, InHilbert s (g n)) :
    ip s f (fun x => ∑ n ∈ t, c n * g n x) = ∑ n ∈ t, c n * ip s f (g n) := by
  simp only [ip]
  have h : (fun x => conj (f x) * ∑ n ∈ t, c n * g n x) =
      fun x => ∑ n ∈ t, c n * (conj (f x) * g n x) := by
    funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  rw [h, integral_finsetSum]
  · refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [integral_const_mul]
  · intro n hn
    exact (integrable_conj_mul hf (hs n hn)).const_mul (c n)

/-- `⟨f|g − h⟩ = ⟨f|g⟩ − ⟨f|h⟩`. -/
theorem ip_sub_right {s : Set ℝ} {f g h : ℝ → ℂ} (hf : InHilbert s f)
    (hg : InHilbert s g) (hh : InHilbert s h) :
    ip s f (g - h) = ip s f g - ip s f h := by
  unfold ip
  simp only [Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_conj_mul hf hg) (integrable_conj_mul hf hh)

/-- Griffiths Eqs. (3.11)–(3.12) (Fourier's trick): if the orthonormal set `{f_n}` on `s` expands
`g` in the mean-square sense, `g = ∑ c_n f_n`, then `c_m = ⟨f_m|g⟩` for every `m ≥ 1`. This is the
content of "Fourier's trick" (3.12): the coefficients are the inner products with the basis
functions, proved here from the mean-square convergence of the expansion. -/
theorem fourier_trick {s : Set ℝ} {f : ℕ → ℝ → ℂ} (horth : IsOrthonormal s f)
    {g : ℝ → ℂ} (hg : InHilbert s g) {c : ℕ → ℂ}
    (hc : Tendsto (fun N : ℕ => ∫ x in s, ‖g x - partialSum f c N x‖ ^ 2) atTop (𝓝 0))
    {m : ℕ} (hm : 1 ≤ m) :
    c m = ip s (f m) g := by
  have hfm : InHilbert s (f m) := horth.1 m hm
  -- for `N ≥ m` the partial sum has inner product `c m` with `f m`
  have hS_ip : ∀ N, m ≤ N → ip s (f m) (partialSum f c N) = c m := by
    intro N hN
    have hmem : m ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨hm, hN⟩
    unfold partialSum
    rw [ip_finset_sum c f _ hfm (fun n hn => horth.1 n (Finset.mem_Icc.1 hn).1)]
    rw [Finset.sum_eq_single_of_mem m hmem (fun n hn hne => by
      rw [horth.2 m n hm (Finset.mem_Icc.1 hn).1]
      simp [Ne.symm hne])]
    rw [horth.2 m m hm hm]
    simp
  have hT : ∀ N, InHilbert s (g - partialSum f c N) :=
    fun N => inHilbert_sub hg (inHilbert_partialSum (fun n hn => horth.1 n hn) c N)
  -- Schwarz inequality bounds `⟨f_m|g − S_N⟩`, and the mean-square error tends to zero
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (∫ x in s, ‖(g - partialSum f c N) x‖ ^ 2))
      atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hc
    rw [Real.sqrt_zero] at this
    exact this
  have hbound : Tendsto (fun N : ℕ => Real.sqrt (∫ x in s, ‖f m x‖ ^ 2) *
      Real.sqrt (∫ x in s, ‖(g - partialSum f c N) x‖ ^ 2)) atTop (𝓝 0) := by
    have := hsqrt.const_mul (Real.sqrt (∫ x in s, ‖f m x‖ ^ 2))
    rw [mul_zero] at this
    exact this
  have hT0 : Tendsto (fun N : ℕ => ip s (f m) (g - partialSum f c N)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N => schwarz hfm (hT N)) hbound
  -- eventually `⟨f_m|g − S_N⟩ = ⟨f_m|g⟩ − c_m`
  have hconst : Tendsto (fun _ : ℕ => ip s (f m) g - c m) atTop (𝓝 0) := by
    refine hT0.congr' ?_
    filter_upwards [eventually_ge_atTop m] with N hN
    rw [ip_sub_right hfm hg (inHilbert_partialSum (fun n hn => horth.1 n hn) c N),
      hS_ip N hN]
  have hD := tendsto_nhds_unique tendsto_const_nhds hconst
  exact (sub_eq_zero.1 hD).symm

/-- Griffiths Eqs. (3.11)–(3.12) (Fourier's trick for a complete set): if the orthonormal set
`{f_n}` is complete on `s` (Eq. (3.11)), every `g` in Hilbert space is expanded as `g = ∑ c_n f_n`
for some coefficients `c_n`, and these coefficients are the inner products `c_n = ⟨f_n|g⟩` for all
`n ≥ 1`. This connects `IsComplete` with the explicit formula (3.12). -/
theorem fourier_trick_of_complete {s : Set ℝ} {f : ℕ → ℝ → ℂ}
    (horth : IsOrthonormal s f) (hcomp : IsComplete s f) {g : ℝ → ℂ} (hg : InHilbert s g) :
    ∃ c : ℕ → ℂ, (∀ m : ℕ, 1 ≤ m → c m = ip s (f m) g) ∧
      Tendsto (fun N : ℕ => ∫ x in s, ‖g x - partialSum f c N x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := hcomp g hg
  exact ⟨c, fun m hm => fourier_trick horth hg hc hm, hc⟩

/-- Griffiths Eq. (3.12) (uniqueness of the expansion): two coefficient sequences whose partial
sums converge to the same `g` in the mean square agree for every `m ≥ 1`; both equal `⟨f_m|g⟩`. -/
theorem fourier_coeff_unique {s : Set ℝ} {f : ℕ → ℝ → ℂ}
    (horth : IsOrthonormal s f) {g : ℝ → ℂ} (hg : InHilbert s g) {c c' : ℕ → ℂ}
    (hc : Tendsto (fun N : ℕ => ∫ x in s, ‖g x - partialSum f c N x‖ ^ 2) atTop (𝓝 0))
    (hc' : Tendsto (fun N : ℕ => ∫ x in s, ‖g x - partialSum f c' N x‖ ^ 2) atTop (𝓝 0))
    {m : ℕ} (hm : 1 ≤ m) :
    c m = c' m :=
  (fourier_trick horth hg hc hm).trans (fourier_trick horth hg hc' hm).symm

/-! ### Hilbert space as Mathlib's `L²` (footnote 3: completeness; Eq. (3.6) as an inner product) -/

/-- Eq. (3.4) in Mathlib's language: `f` is square-integrable on `s` iff `f ∈ L²(s, dx)`. -/
theorem inHilbert_iff_memLp {s : Set ℝ} {f : ℝ → ℂ} :
    InHilbert s f ↔ MemLp f 2 (volume.restrict s) := by
  constructor
  · rintro ⟨hm, hi⟩
    exact (memLp_two_iff_integrable_sq_norm hm).2 hi
  · intro h
    exact ⟨h.aestronglyMeasurable, (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h⟩

/-- The element of Mathlib's `L²(s, dx)` determined by a function in Hilbert space. -/
def hilbertToL2 {s : Set ℝ} (f : ℝ → ℂ) (hf : InHilbert s f) :
    Lp ℂ 2 (volume.restrict s) :=
  ((memLp_two_iff_integrable_sq_norm hf.1).2 hf.2).toLp f

/-- Footnote 3: the Hilbert space `L²(s)` is a complete space (Mathlib's `Lp` is complete). -/
theorem hilbert_space_complete (s : Set ℝ) :
    CompleteSpace (Lp ℂ 2 (volume.restrict s)) :=
  inferInstance

/-- The class of `f` in Mathlib's `L²` agrees with `f` almost everywhere on `s`. -/
theorem coeFn_hilbertToL2 {s : Set ℝ} {f : ℝ → ℂ} (hf : InHilbert s f) :
    hilbertToL2 f hf =ᵐ[volume.restrict s] f := by
  unfold hilbertToL2
  exact MemLp.coeFn_toLp _

/-- Griffiths Eq. (3.6) is Mathlib's `L²` inner product: `⟨f|g⟩ = ∫_s f* g dx`
(conjugate-linear in the first slot). -/
theorem toL2_inner {s : Set ℝ} {f g : ℝ → ℂ} (hf : InHilbert s f)
    (hg : InHilbert s g) :
    inner ℂ (hilbertToL2 f hf) (hilbertToL2 g hg) = ip s f g := by
  rw [MeasureTheory.L2.inner_def]
  unfold ip
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hilbertToL2 hf, coeFn_hilbertToL2 hg] with x hx1 hx2
  rw [hx1, hx2]
  simp [mul_comm]

/-- `‖f‖² = ∫_s |f|² dx` for `f` in Hilbert space, in Mathlib's `L²` norm. -/
theorem norm_sq_hilbertToL2 {s : Set ℝ} {f : ℝ → ℂ} (hf : InHilbert s f) :
    ‖hilbertToL2 f hf‖ ^ 2 = ∫ x in s, ‖f x‖ ^ 2 := by
  have h1 : inner ℂ (hilbertToL2 f hf) (hilbertToL2 f hf) = ip s f f := toL2_inner hf hf
  rw [ip_self_eq_ofReal, inner_self_eq_norm_sq_to_K] at h1
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact h1

/-- Linearity of the `L²` representative: `[f] - [g] = [f - g]`. -/
theorem hilbertToL2_sub {s : Set ℝ} {f g : ℝ → ℂ} (hf : InHilbert s f) (hg : InHilbert s g) :
    hilbertToL2 f hf - hilbertToL2 g hg = hilbertToL2 (fun x => f x - g x) (inHilbert_sub hf hg) := by
  unfold hilbertToL2
  exact (MemLp.toLp_sub _ _).symm

/-- Footnote 3 (completeness of Hilbert space): a sequence of square-integrable functions on `s`
that is Cauchy in the mean square, `∫_s |f_m − f_n|² dx → 0`, converges in the mean square to a
function `g` that is again in Hilbert space. Proof: transfer to the complete space `L²` by
`hilbertToL2`, take the limit there, and use `‖[f] − [g]‖² = ∫|f − g|²`. -/
theorem hilbert_complete {s : Set ℝ} (f : ℕ → ℝ → ℂ) (hf : ∀ n, InHilbert s (f n))
    (hC : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m, N ≤ m → ∀ n, N ≤ n →
      ∫ x in s, ‖f m x - f n x‖ ^ 2 < ε) :
    ∃ g : ℝ → ℂ, InHilbert s g ∧
      Tendsto (fun n : ℕ => ∫ x in s, ‖f n x - g x‖ ^ 2) atTop (𝓝 0) := by
  have hcauchy : CauchySeq (fun n => hilbertToL2 (f n) (hf n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hC (ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, hilbertToL2_sub]
    have h2 : ‖hilbertToL2 (fun x => f m x - f n x) (inHilbert_sub (hf m) (hf n))‖ ^ 2
        = ∫ x in s, ‖f m x - f n x‖ ^ 2 :=
      norm_sq_hilbertToL2 _
    have h3 := hN m hm n hn
    nlinarith [norm_nonneg (hilbertToL2 (fun x => f m x - f n x) (inHilbert_sub (hf m) (hf n)))]
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hGmem : InHilbert s (⇑G) := inHilbert_iff_memLp.2 (Lp.memLp G)
  have hGt : hilbertToL2 (⇑G) hGmem = G := by
    unfold hilbertToL2
    exact Lp.toLp_coeFn G _
  have key : ∀ n, hilbertToL2 (f n) (hf n) - G
      = hilbertToL2 (fun x => f n x - G x) (inHilbert_sub (hf n) hGmem) := by
    intro n
    have h := hilbertToL2_sub (hf n) hGmem
    rw [hGt] at h
    exact h
  refine ⟨⇑G, hGmem, ?_⟩
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hG).pow 2
  rw [show ((0 : ℝ)) ^ 2 = 0 by norm_num] at h1
  refine h1.congr (fun n => ?_)
  show ‖hilbertToL2 (f n) (hf n) - G‖ ^ 2 = ∫ x in s, ‖f n x - G x‖ ^ 2
  rw [key n, norm_sq_hilbertToL2]

/-! ### Problem 3.2 -/

/-- If two functions agree on the measurable set `s`, one is square-integrable on `s` iff the other
is. -/
theorem inHilbert_congr {s : Set ℝ} (hs : MeasurableSet s) {f g : ℝ → ℂ}
    (h : ∀ x ∈ s, f x = g x) (hf : InHilbert s f) : InHilbert s g := by
  obtain ⟨hm, hi⟩ := hf
  have hae : f =ᵐ[volume.restrict s] g := ae_restrict_of_forall_mem hs h
  refine ⟨hm.congr hae, ?_⟩
  refine hi.congr ?_
  filter_upwards [hae] with x hx
  simp [hx]

/-- Griffiths Problem 3.2(a): for real `ν`, `f(x) = x^ν` lies in Hilbert space `L²(0,1)` if and
only if `ν > -1/2` (since `|f|² = x^{2ν}` is integrable on `(0,1)` iff `2ν > -1`). -/
theorem problem32a (ν : ℝ) :
    InHilbert (Ioc 0 1) (fun x : ℝ => ((x ^ ν : ℝ) : ℂ)) ↔ -1 / 2 < ν := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ((x ^ ν : ℝ) : ℂ)) (volume.restrict (Ioc 0 1)) :=
    (Complex.measurable_ofReal.comp (measurable_id.pow_const ν)).aestronglyMeasurable
  have hsq : ∀ x ∈ Ioc (0 : ℝ) 1, ‖((x ^ ν : ℝ) : ℂ)‖ ^ 2 = x ^ (2 * ν) := by
    intro x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le ν),
      ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
    congr 1
    push_cast
    ring
  have hiff : IntegrableOn (fun x : ℝ => ‖((x ^ ν : ℝ) : ℂ)‖ ^ 2) (Ioc 0 1) ↔
      IntegrableOn (fun x : ℝ => x ^ (2 * ν)) (Ioc 0 1) :=
    integrableOn_congr_fun hsq measurableSet_Ioc
  have hset : IntegrableOn (fun x : ℝ => x ^ (2 * ν)) (Ioc 0 1) ↔
      IntegrableOn (fun x : ℝ => x ^ (2 * ν)) (Ioo 0 1) :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).symm
  have hrpow : IntegrableOn (fun x : ℝ => x ^ (2 * ν)) (Ioo 0 1) ↔ -1 < 2 * ν :=
    intervalIntegral.integrableOn_Ioo_rpow_iff one_pos
  have key : InHilbert (Ioc 0 1) (fun x : ℝ => ((x ^ ν : ℝ) : ℂ)) ↔
      IntegrableOn (fun x : ℝ => x ^ (2 * ν)) (Ioc 0 1) := by
    constructor
    · rintro ⟨_, h⟩
      exact hiff.1 h
    · intro h
      exact ⟨hmeas, hiff.2 h⟩
  rw [key, hset, hrpow]
  constructor <;> intro h <;> linarith

/-- Griffiths Problem 3.2(b): `f(x) = x^{1/2}` is in Hilbert space `L²(0,1)` (by 3.2(a)). -/
theorem problem32b_f_mem : InHilbert (Ioc 0 1) (fun x : ℝ => ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ)) :=
  (problem32a (1 / 2)).2 (by norm_num)

/-- Griffiths Problem 3.2(b): `x f(x) = x^{3/2}` is in Hilbert space `L²(0,1)`. -/
theorem problem32b_xf_mem :
    InHilbert (Ioc 0 1) (fun x : ℝ => (x : ℂ) * ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by
  refine inHilbert_congr measurableSet_Ioc ?_ ((problem32a (3 / 2)).2 (by norm_num))
  intro x hx
  have hx' : x ^ (3 / 2 : ℝ) = x * x ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hx.1, Real.rpow_one]
    ring
  show ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) = (x : ℂ) * ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  rw [hx', Complex.ofReal_mul]

/-- Griffiths Problem 3.2(b): the derivative `(d/dx) x^{1/2} = (1/2) x^{-1/2}` for `x > 0`
(in particular on `(0,1)`). -/
theorem problem32b_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ))
      (((1 / 2 * x ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) x := by
  have h := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hx.ne')).ofReal_comp
  convert h using 2
  norm_num

/-- Griffiths Problem 3.2(b): the derivative function `(d/dx) f` of `f(x) = x^{1/2}`, computed with
Mathlib's `deriv`, equals `(1/2) x^{-1/2}` at every `x > 0`. -/
theorem problem32b_deriv_eq (x : ℝ) (hx : 0 < x) :
    deriv (fun y : ℝ => ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ)) x =
      ((1 / 2 * x ^ (-1 / 2 : ℝ) : ℝ) : ℂ) :=
  (problem32b_deriv x hx).deriv

/-- Griffiths Problem 3.2(b): the derivative `(d/dx) x^{1/2} = (1/2) x^{-1/2}` is *not* in
Hilbert space `L²(0,1)`: `|(d/dx) f|² = (1/4) x^{-1}` is not integrable on `(0,1)`. -/
theorem problem32b_deriv_not_mem :
    ¬ InHilbert (Ioc 0 1) (fun x : ℝ => ((1 / 2 * x ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) := by
  rintro ⟨_, hi⟩
  have hsq : ∀ x ∈ Ioc (0 : ℝ) 1,
      ‖((1 / 2 * x ^ (-1 / 2 : ℝ) : ℝ) : ℂ)‖ ^ 2 = (1 / 4) * x ^ (-1 : ℝ) := by
    intro x hx
    have hnn : 0 ≤ 1 / 2 * x ^ (-1 / 2 : ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hx.1.le _)
    rw [Complex.norm_real, Real.norm_of_nonneg hnn, mul_pow]
    have hp : (x ^ (-1 / 2 : ℝ)) ^ 2 = x ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
      norm_num
    rw [hp]
    norm_num
  have h1 : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioc 0 1) := by
    have h4 : IntegrableOn (fun x : ℝ => 4 * ‖((1 / 2 * x ^ (-1 / 2 : ℝ) : ℝ) : ℂ)‖ ^ 2)
        (Ioc 0 1) := hi.const_mul 4
    refine (integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioc).1 h4
    show 4 * ‖((1 / 2 * x ^ (-1 / 2 : ℝ) : ℝ) : ℂ)‖ ^ 2 = x ^ (-1 : ℝ)
    rw [hsq x hx]
    ring
  have h2 : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 1) :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).2 h1
  have h3 := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) one_pos).1 h2
  norm_num at h3

/-- Griffiths Problem 3.2(b): the derivative `(d/dx) f`, taken with Mathlib's `deriv` on the whole
line, is not in `L²(0,1)`. It agrees with `(1/2) x^{-1/2}` on `(0,1]`, and membership depends only
on values on `(0,1]` (`inHilbert_congr`). -/
theorem problem32b_deriv_deriv_not_mem :
    ¬ InHilbert (Ioc 0 1) (fun x : ℝ => deriv (fun y : ℝ => ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ)) x) := by
  intro h
  exact problem32b_deriv_not_mem
    (inHilbert_congr measurableSet_Ioc (fun x hx => problem32b_deriv_eq x hx.1) h)

/-- Griffiths Problem 3.2(b) (summary): for `ν = 1/2`, `f ∈ L²(0,1)` and `x f(x) ∈ L²(0,1)`, but
`(d/dx) f` is not in `L²(0,1)`. -/
theorem problem32b :
    InHilbert (Ioc 0 1) (fun x : ℝ => ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ)) ∧
      InHilbert (Ioc 0 1) (fun x : ℝ => (x : ℂ) * ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ)) ∧
      ¬ InHilbert (Ioc 0 1) (fun x : ℝ => deriv (fun y : ℝ => ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ)) x) :=
  ⟨problem32b_f_mem, problem32b_xf_mem, problem32b_deriv_deriv_not_mem⟩

end Griffiths.Ch3
