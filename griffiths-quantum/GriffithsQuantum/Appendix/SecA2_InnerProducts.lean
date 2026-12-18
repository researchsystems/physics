import Mathlib

/-!
# Griffiths Appendix A.2: Inner Products

Formalisation of Griffiths & Schroeter, *Introduction to Quantum Mechanics* (3rd ed.),
Appendix A.2 "Inner Products" (book pp. 466–469), together with Problems A.4–A.7.

Contents:
* the inner-product axioms (A.19)–(A.21) (these are Mathlib's axioms for `InnerProductSpace ℂ`);
  the norm (A.22), orthonormal sets (A.23);
* components in an orthonormal basis: (A.24) `⟨α|β⟩ = Σ aᵢ* bᵢ`, (A.25), (A.26) `aᵢ = ⟨eᵢ|α⟩`;
* the Schwarz inequality (A.27) and the angle formula (A.28), with Problem A.5 (proof along the
  hint of the book);
* Problem A.4 (Gram–Schmidt: the general theorem and the explicit computation for the three
  given vectors), Problem A.6 (the angle for the given pair of vectors) and Problem A.7 (triangle
  inequality).

Conventions: the book's `⟨α|β⟩` is `inner ℂ α β` (Mathlib's inner product is conjugate-linear in
the first slot, as the book's bra–ket is). Ordinary complex 3-vectors `a_x ı̂ + a_y ĵ + a_z k̂` are
elements of `EuclideanSpace ℂ (Fin 3)` (the standard orthonormal basis `ı̂, ĵ, k̂` is the basis of
unit coordinate vectors).
-/

noncomputable section

open scoped ComplexConjugate

namespace Griffiths.ChA

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-! ## A.2 Inner products: the axioms and the norm -/

/-- Griffiths Eq. (A.19): `⟨β|α⟩ = ⟨α|β⟩*`. -/
theorem innerProd_conj_symm (α β : V) : inner ℂ β α = starRingEnd ℂ (inner ℂ α β) := by
  exact (inner_conj_symm β α).symm

/-- Griffiths Eq. (A.20), first part: `⟨α|α⟩` is real and non-negative (and equals `‖α‖²`). -/
theorem innerProd_self_eq_norm_sq (α : V) : inner ℂ α α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem innerProd_self_nonneg (α : V) : 0 ≤ (inner ℂ α α).re := by
  rw [innerProd_self_eq_norm_sq]
  simp only [Complex.ofReal_re]
  positivity

/-- Griffiths Eq. (A.20), second part: `⟨α|α⟩ = 0 ⇔ |α⟩ = |0⟩`. -/
theorem innerProd_self_eq_zero_iff (α : V) : inner ℂ α α = 0 ↔ α = 0 :=
  inner_self_eq_zero

/-- Griffiths Eq. (A.21): linearity in the second slot,
`⟨α|(b|β⟩ + c|γ⟩) = b⟨α|β⟩ + c⟨α|γ⟩`. -/
theorem innerProd_linear_right (α β γ : V) (b c : ℂ) :
    inner ℂ α (b • β + c • γ) = b * inner ℂ α β + c * inner ℂ α γ := by
  rw [inner_add_right, inner_smul_right, inner_smul_right]

/-- Griffiths Eq. (A.22): the norm `‖α‖ ≡ √⟨α|α⟩` (the square root of a real non-negative
number, so it is real). -/
theorem norm_eq_sqrt_innerProd (α : V) : ‖α‖ = √((inner ℂ α α).re) :=
  norm_eq_sqrt_re_inner (𝕜 := ℂ) α

/-- Griffiths Eq. (A.23): a collection `{|αᵢ⟩}` is an orthonormal set, `⟨αᵢ|αⱼ⟩ = δᵢⱼ`. -/
def IsGriffithsOrthonormal {ι : Type*} [DecidableEq ι] (v : ι → V) : Prop :=
  ∀ i j : ι, inner ℂ (v i) (v j) = if i = j then 1 else 0

/-- Griffiths Eq. (A.23) in Mathlib's form: the orthonormal sets of the book are exactly the
orthonormal families of Mathlib (unit vectors which are pairwise orthogonal). -/
theorem isGriffithsOrthonormal_iff_orthonormal {ι : Type*} [DecidableEq ι] (v : ι → V) :
    IsGriffithsOrthonormal v ↔ Orthonormal ℂ v := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have hi := h i i
      simp only [if_true] at hi
      have : ‖v i‖ ^ 2 = 1 := by
        have := innerProd_self_eq_norm_sq (v i)
        rw [hi] at this
        exact_mod_cast this.symm
      nlinarith [norm_nonneg (v i)]
    · have := h i j
      rw [if_neg hij] at this
      exact this
  · intro h i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, innerProd_self_eq_norm_sq, h.1 i]
      simp
    · rw [if_neg hij]
      exact h.2 hij

/-! ## A.2 Components in an orthonormal basis -/

section Components

variable {ι : Type*} [Fintype ι]

/-- Griffiths Eq. (A.26): the components of `|α⟩` in an orthonormal basis `{|eᵢ⟩}` are
`aᵢ = ⟨eᵢ|α⟩`; equivalently `|α⟩ = Σᵢ aᵢ |eᵢ⟩` with these `aᵢ`. -/
theorem components_eq_innerProd (b : OrthonormalBasis ι ℂ V) (α : V) (i : ι) :
    b.repr α i = inner ℂ (b i) α :=
  b.repr_apply_apply α i

/-- Griffiths Eq. (A.26), expansion form: `|α⟩ = Σᵢ ⟨eᵢ|α⟩ |eᵢ⟩`. -/
theorem expansion_components (b : OrthonormalBasis ι ℂ V) (α : V) :
    α = ∑ i, inner ℂ (b i) α • b i := by
  conv_lhs => rw [← b.sum_repr α]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [components_eq_innerProd]

/-- Griffiths Eq. (A.24): in an orthonormal basis, `⟨α|β⟩ = a₁* b₁ + a₂* b₂ + ⋯ + aₙ* bₙ`,
where `aᵢ` and `bᵢ` are the components of `|α⟩` and `|β⟩`. -/
theorem innerProd_eq_sum_components (b : OrthonormalBasis ι ℂ V) (α β : V) :
    inner ℂ α β = ∑ i, starRingEnd ℂ (b.repr α i) * b.repr β i := by
  rw [← LinearIsometryEquiv.inner_map_map b.repr α β, PiLp.inner_apply]
  simp only [RCLike.inner_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Griffiths Eq. (A.25): `⟨α|α⟩ = |a₁|² + |a₂|² + ⋯ + |aₙ|²`. -/
theorem norm_sq_eq_sum_components (b : OrthonormalBasis ι ℂ V) (α : V) :
    inner ℂ α α = ∑ i, ((‖b.repr α i‖ ^ 2 : ℝ) : ℂ) := by
  rw [innerProd_eq_sum_components b α α]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul']
  push_cast
  rfl

end Components

/-! ## Schwarz inequality (A.27) and the angle (A.28) -/

/-- Griffiths Eq. (A.27), Schwarz inequality: `|⟨α|β⟩|² ≤ ⟨α|α⟩⟨β|β⟩`. The book writes the
left side as `⟨α|β⟩⟨β|α⟩ = |⟨α|β⟩|²`; both sides are real, so the statement says that the
two products are real numbers `r ≤ s`. -/
theorem schwarz_inequality (α β : V) :
    ∃ r s : ℝ, inner ℂ α β * inner ℂ β α = (r : ℂ) ∧
      inner ℂ α α * inner ℂ β β = (s : ℂ) ∧ r ≤ s := by
  refine ⟨‖inner ℂ α β‖ * ‖inner ℂ β α‖, (inner ℂ α α).re * (inner ℂ β β).re, ?_, ?_,
    inner_mul_inner_self_le α β⟩
  · rw [innerProd_conj_symm α β, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_conj]
    push_cast
    ring
  · rw [innerProd_self_eq_norm_sq, innerProd_self_eq_norm_sq]
    simp only [Complex.ofReal_re]
    push_cast
    ring

/-- Griffiths Eq. (A.27), the product form used in (A.28): `⟨α|β⟩⟨β|α⟩ = |⟨α|β⟩|²`, a real
number. -/
theorem innerProd_mul_swap_eq (α β : V) :
    inner ℂ α β * inner ℂ β α = ((‖inner ℂ α β‖ ^ 2 : ℝ) : ℂ) := by
  rw [innerProd_conj_symm α β, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Problem A.5 (Schwarz inequality, Eq. (A.27)), proved along the book's hint: for `|α⟩ ≠ |0⟩`
put `|γ⟩ = |β⟩ − (⟨α|β⟩/⟨α|α⟩)|α⟩`; then `⟨γ|γ⟩ ≥ 0` gives `|⟨α|β⟩|² ≤ ⟨α|α⟩⟨β|β⟩`. -/
theorem schwarz_of_hint (α β : V) (hα : α ≠ 0) :
    ‖inner ℂ α β‖ ^ 2 ≤ (inner ℂ α α).re * (inner ℂ β β).re := by
  set z := inner ℂ α β with hz
  set a : ℝ := ‖α‖ ^ 2 with ha_def
  have ha_pos : 0 < a := by
    have : 0 < ‖α‖ := norm_pos_iff.2 hα
    positivity
  have haa : inner ℂ α α = (a : ℂ) := innerProd_self_eq_norm_sq α
  have hre : (inner ℂ α α).re = a := by rw [haa]; simp
  set γ : V := β - (z / (a : ℂ)) • α with hγ
  have hmul : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    have h := innerProd_mul_swap_eq α β
    rw [innerProd_conj_symm α β] at h
    exact h
  have hexp : inner ℂ γ γ = inner ℂ β β - ((‖z‖ ^ 2 : ℝ) : ℂ) * ((a : ℂ))⁻¹ := by
    have hconj : starRingEnd ℂ ((a : ℂ))⁻¹ = ((a : ℂ))⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal]
    have hinv : (a : ℂ) * ((a : ℂ))⁻¹ = 1 := by
      have : (a : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
      exact mul_inv_cancel₀ this
    have hβα : inner ℂ β α = starRingEnd ℂ z := innerProd_conj_symm α β
    simp only [hγ, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      map_mul, hconj, haa, hβα, div_eq_mul_inv]
    linear_combination (starRingEnd ℂ z * 0 + z * starRingEnd ℂ z * 0 + ((a : ℂ))⁻¹ * (((a : ℂ))⁻¹ * (a : ℂ) - 2)) * hmul
      + ((‖z‖ ^ 2 : ℝ) * ((a : ℂ))⁻¹ : ℂ) * hinv
  have hnonneg : 0 ≤ (inner ℂ γ γ).re := innerProd_self_nonneg γ
  rw [hexp] at hnonneg
  have hre2 : (inner ℂ β β - ((‖z‖ ^ 2 : ℝ) : ℂ) * ((a : ℂ))⁻¹).re
      = (inner ℂ β β).re - ‖z‖ ^ 2 / a := by
    rw [Complex.sub_re, ← div_eq_mul_inv, Complex.div_ofReal_re, Complex.ofReal_re]
  rw [hre2] at hnonneg
  rw [hre]
  have h1 : ‖z‖ ^ 2 / a ≤ (inner ℂ β β).re := by linarith
  rw [div_le_iff₀ ha_pos] at h1
  linarith

/-- Griffiths Eq. (A.28): the "angle" between `|α⟩` and `|β⟩`,
`cos θ = √(⟨α|β⟩⟨β|α⟩ / (⟨α|α⟩⟨β|β⟩))`. -/
def cosTheta (α β : V) : ℝ :=
  √((inner ℂ α β * inner ℂ β α).re / (inner ℂ α α * inner ℂ β β).re)

/-- Griffiths Eq. (A.28) with the angle defined as `θ = arccos (cos θ)`. -/
def angleBetween (α β : V) : ℝ := Real.arccos (cosTheta α β)

/-- Griffiths (text after A.28): for nonzero vectors, the quantity under the square root in
(A.28) lies in `[0, 1]` (by the Schwarz inequality), so `0 ≤ cos θ ≤ 1` and the angle is well
defined. -/
theorem cosTheta_mem_unit_interval (α β : V) (hα : α ≠ 0) (hβ : β ≠ 0) :
    0 ≤ cosTheta α β ∧ cosTheta α β ≤ 1 := by
  have hA : (inner ℂ α α).re = ‖α‖ ^ 2 := by rw [innerProd_self_eq_norm_sq, Complex.ofReal_re]
  have hB : (inner ℂ β β).re = ‖β‖ ^ 2 := by rw [innerProd_self_eq_norm_sq, Complex.ofReal_re]
  have hnum : (inner ℂ α β * inner ℂ β α).re = ‖inner ℂ α β‖ ^ 2 := by
    rw [innerProd_mul_swap_eq, Complex.ofReal_re]
  have hden : (inner ℂ α α * inner ℂ β β).re = ‖α‖ ^ 2 * ‖β‖ ^ 2 := by
    rw [innerProd_self_eq_norm_sq, innerProd_self_eq_norm_sq, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hpos : 0 < ‖α‖ ^ 2 * ‖β‖ ^ 2 := by
    have h1 : 0 < ‖α‖ := norm_pos_iff.2 hα
    have h2 : 0 < ‖β‖ := norm_pos_iff.2 hβ
    positivity
  have hle : ‖inner ℂ α β‖ ^ 2 ≤ ‖α‖ ^ 2 * ‖β‖ ^ 2 := by
    have h := schwarz_of_hint α β hα
    rw [hA, hB] at h
    exact h
  unfold cosTheta
  rw [hnum, hden]
  have hratio : 0 ≤ ‖inner ℂ α β‖ ^ 2 / (‖α‖ ^ 2 * ‖β‖ ^ 2) := by positivity
  have hratio1 : ‖inner ℂ α β‖ ^ 2 / (‖α‖ ^ 2 * ‖β‖ ^ 2) ≤ 1 := by
    rw [div_le_one hpos]
    exact hle
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  calc √(‖inner ℂ α β‖ ^ 2 / (‖α‖ ^ 2 * ‖β‖ ^ 2)) ≤ √1 := Real.sqrt_le_sqrt hratio1
    _ = 1 := Real.sqrt_one

/-- Griffiths Eq. (A.28), squared form: `cos² θ = |⟨α|β⟩|² / (‖α‖² ‖β‖²)`. -/
theorem cosTheta_sq (α β : V) (hα : α ≠ 0) (hβ : β ≠ 0) :
    cosTheta α β ^ 2 = ‖inner ℂ α β‖ ^ 2 / (‖α‖ ^ 2 * ‖β‖ ^ 2) := by
  have hA : (inner ℂ α α).re = ‖α‖ ^ 2 := by rw [innerProd_self_eq_norm_sq, Complex.ofReal_re]
  have hB : (inner ℂ β β).re = ‖β‖ ^ 2 := by rw [innerProd_self_eq_norm_sq, Complex.ofReal_re]
  have hnum : (inner ℂ α β * inner ℂ β α).re = ‖inner ℂ α β‖ ^ 2 := by
    rw [innerProd_mul_swap_eq, Complex.ofReal_re]
  have hden : (inner ℂ α α * inner ℂ β β).re = ‖α‖ ^ 2 * ‖β‖ ^ 2 := by
    rw [innerProd_self_eq_norm_sq, innerProd_self_eq_norm_sq, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  unfold cosTheta
  rw [hnum, hden, Real.sq_sqrt]
  have h1 : 0 < ‖α‖ := norm_pos_iff.2 hα
  have h2 : 0 < ‖β‖ := norm_pos_iff.2 hβ
  positivity

/-- Griffiths, text after (A.28): the triangle inequality `‖|α⟩ + |β⟩‖ ≤ ‖α‖ + ‖β‖`.
(Problem A.7.) -/
theorem triangle_inequality (α β : V) : ‖α + β‖ ≤ ‖α‖ + ‖β‖ :=
  norm_add_le α β

/-! ## Ordinary complex 3-vectors: Problems A.4 and A.6 -/

/-- Ordinary complex 3-vectors `aₓ ı̂ + a_y ĵ + a_z k̂` (Problems A.1, A.4, A.6), realised as
`EuclideanSpace ℂ (Fin 3)`; the components are taken with respect to the orthonormal basis
`ı̂, ĵ, k̂`. -/
abbrev C3 := EuclideanSpace ℂ (Fin 3)

/-- The vector `ax ı̂ + ay ĵ + az k̂`. -/
def vec3 (ax ay az : ℂ) : C3 := !₂[ax, ay, az]

/-- Griffiths Eq. (A.24) for the orthonormal basis `ı̂, ĵ, k̂`: `⟨α|β⟩ = a_x* b_x + a_y* b_y +
a_z* b_z`. -/
theorem innerProd_vec3 (a b c d e f : ℂ) :
    inner ℂ (vec3 a b c) (vec3 d e f) =
      starRingEnd ℂ a * d + starRingEnd ℂ b * e + starRingEnd ℂ c * f := by
  simp [vec3, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Problem A.6: the vector `|α⟩ = (1+i) ı̂ + (1) ĵ + (i) k̂`. -/
def alphaA6 : C3 := vec3 (1 + Complex.I) 1 Complex.I

/-- Problem A.6: the vector `|β⟩ = (4−i) ı̂ + (0) ĵ + (2−2i) k̂`. -/
def betaA6 : C3 := vec3 (4 - Complex.I) 0 (2 - 2 * Complex.I)

/-- Problem A.6: the angle (in the sense of Eq. (A.28)) between `|α⟩` and `|β⟩`. Here
`⟨α|β⟩ = 1 − 7i`, `⟨α|α⟩ = 4`, `⟨β|β⟩ = 25`, so `cos² θ = 50/100 = 1/2`, `cos θ = 1/√2` and
`θ = π/4` (45°). -/
theorem problemA6_angle :
    inner ℂ alphaA6 betaA6 = 1 - 7 * Complex.I ∧ inner ℂ alphaA6 alphaA6 = 4 ∧
      inner ℂ betaA6 betaA6 = 25 ∧
      cosTheta alphaA6 betaA6 = √2 / 2 ∧ angleBetween alphaA6 betaA6 = Real.pi / 4 := by
  have h1 : inner ℂ alphaA6 betaA6 = 1 - 7 * Complex.I := by
    unfold alphaA6 betaA6
    rw [innerProd_vec3]
    simp only [map_add, map_sub, map_one, Complex.conj_I, map_ofNat]
    linear_combination (3 : ℂ) * Complex.I_sq
  have h2 : inner ℂ alphaA6 alphaA6 = 4 := by
    unfold alphaA6
    rw [innerProd_vec3]
    simp only [map_add, map_one, Complex.conj_I]
    linear_combination (-2 : ℂ) * Complex.I_sq
  have h3 : inner ℂ betaA6 betaA6 = 25 := by
    unfold betaA6
    rw [innerProd_vec3]
    simp only [map_add, map_sub, map_one, map_mul, Complex.conj_I, map_ofNat]
    linear_combination (-5 : ℂ) * Complex.I_sq
  have hα : alphaA6 ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at h2
    norm_num at h2
  have hβ : betaA6 ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at h3
    norm_num at h3
  have hαn : ‖alphaA6‖ ^ 2 = 4 := by
    have := innerProd_self_eq_norm_sq alphaA6
    rw [h2] at this
    exact_mod_cast this.symm
  have hβn : ‖betaA6‖ ^ 2 = 25 := by
    have := innerProd_self_eq_norm_sq betaA6
    rw [h3] at this
    exact_mod_cast this.symm
  have hz : ‖inner ℂ alphaA6 betaA6‖ ^ 2 = 50 := by
    rw [h1, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have hsq : cosTheta alphaA6 betaA6 ^ 2 = 1 / 2 := by
    rw [cosTheta_sq alphaA6 betaA6 hα hβ, hz, hαn, hβn]
    norm_num
  have hnn : 0 ≤ cosTheta alphaA6 betaA6 := (cosTheta_mem_unit_interval alphaA6 betaA6 hα hβ).1
  have hcos : cosTheta alphaA6 betaA6 = √2 / 2 := by
    have h22 : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hnn2 : 0 ≤ √2 / 2 := by positivity
    exact (sq_eq_sq₀ hnn hnn2).1 (by rw [hsq, h22])
  refine ⟨h1, h2, h3, hcos, ?_⟩
  have h0 : 0 ≤ Real.pi / 4 := by have := Real.pi_pos; positivity
  have hpi : Real.pi / 4 ≤ Real.pi := by linarith [Real.pi_pos]
  unfold angleBetween
  rw [hcos, ← Real.cos_pi_div_four]
  exact Real.arccos_cos h0 hpi

/-! ## Problem A.4: Gram–Schmidt for the three given vectors -/

/-- Problem A.4, the first given vector `|e₁⟩ = (1+i) ı̂ + (1) ĵ + (i) k̂`. -/
def ge1 : C3 := vec3 (1 + Complex.I) 1 Complex.I

/-- Problem A.4, the second given vector `|e₂⟩ = (i) ı̂ + (3) ĵ + (1) k̂`. -/
def ge2 : C3 := vec3 Complex.I 3 1

/-- Problem A.4, the third given vector `|e₃⟩ = (0) ı̂ + (28) ĵ + (0) k̂`. -/
def ge3 : C3 := vec3 0 28 0

/-- Gram–Schmidt step (i): `|e₁'⟩ = |e₁⟩ / ‖|e₁⟩‖`; here `‖|e₁⟩‖ = 2`, so `|e₁'⟩ = (1/2)|e₁⟩`. -/
def gsf1 : C3 := ((1 : ℂ) / 2) • ge1

/-- Gram–Schmidt step (ii): the vector `|e₂⟩ − ⟨e₁'|e₂⟩|e₁'⟩ = (−1) ı̂ + (2) ĵ + (1 − i) k̂`
(which is orthogonal to `|e₁'⟩`, since `⟨e₁'|e₂⟩ = 2`), has norm `√7`; so
`|e₂'⟩ = (1/√7)(−1, 2, 1 − i)`. -/
def gsf2 : C3 := (((√7 : ℝ) : ℂ))⁻¹ • vec3 (-1) 2 (1 - Complex.I)

/-- Gram–Schmidt step (iii): the vector `|e₃⟩ − ⟨e₁'|e₃⟩|e₁'⟩ − ⟨e₂'|e₃⟩|e₂'⟩
= (1 − 7i) ı̂ + (5) ĵ + (−8 + i) k̂` has norm `√140 = 2√35`; so
`|e₃'⟩ = (1/(2√35))(1 − 7i, 5, −8 + i)`. -/
def gsf3 : C3 := ((2 * ((√35 : ℝ) : ℂ)))⁻¹ • vec3 (1 - 7 * Complex.I) 5 (-8 + Complex.I)

/-- `√7 · √7 = 7` as complex numbers. -/
theorem sqrt7_mul_self : ((√7 : ℝ) : ℂ) * ((√7 : ℝ) : ℂ) = 7 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `√35 · √35 = 35` as complex numbers. -/
theorem sqrt35_mul_self : ((√35 : ℝ) : ℂ) * ((√35 : ℝ) : ℂ) = 35 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Gram–Schmidt bookkeeping: the unnormalised inner products used in Problem A.4. -/
theorem gs_inner_values :
    inner ℂ ge1 ge1 = 4 ∧ inner ℂ ge1 ge2 = 4 ∧ inner ℂ ge1 ge3 = 28 ∧
      inner ℂ (vec3 (-1) 2 (1 - Complex.I)) (vec3 (-1) 2 (1 - Complex.I)) = 7 ∧
      inner ℂ ge1 (vec3 (-1) 2 (1 - Complex.I)) = 0 ∧
      inner ℂ ge1 (vec3 (1 - 7 * Complex.I) 5 (-8 + Complex.I)) = 0 ∧
      inner ℂ (vec3 (-1) 2 (1 - Complex.I)) (vec3 (1 - 7 * Complex.I) 5 (-8 + Complex.I)) = 0 ∧
      inner ℂ (vec3 (1 - 7 * Complex.I) 5 (-8 + Complex.I))
        (vec3 (1 - 7 * Complex.I) 5 (-8 + Complex.I)) = 140 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ge1
    rw [innerProd_vec3]
    simp only [map_add, map_one, Complex.conj_I]
    linear_combination (-2 : ℂ) * Complex.I_sq
  · unfold ge1 ge2
    rw [innerProd_vec3]
    simp only [map_add, map_one, Complex.conj_I, map_ofNat]
    linear_combination (-1 : ℂ) * Complex.I_sq
  · unfold ge1 ge3
    rw [innerProd_vec3]
    simp only [map_add, map_one, Complex.conj_I, map_ofNat, map_zero]
    ring
  · rw [innerProd_vec3]
    simp only [map_neg, map_one, map_sub, map_ofNat, Complex.conj_I]
    linear_combination (-1 : ℂ) * Complex.I_sq
  · unfold ge1
    rw [innerProd_vec3]
    simp only [map_neg, map_one, map_sub, map_ofNat, Complex.conj_I, map_add]
    linear_combination (1 : ℂ) * Complex.I_sq
  · unfold ge1
    rw [innerProd_vec3]
    simp only [map_neg, map_one, map_sub, map_ofNat, Complex.conj_I, map_add]
    linear_combination (6 : ℂ) * Complex.I_sq
  · rw [innerProd_vec3]
    simp only [map_neg, map_one, map_sub, map_ofNat, Complex.conj_I, map_add, map_mul]
    linear_combination (1 : ℂ) * Complex.I_sq
  · rw [innerProd_vec3]
    simp only [map_neg, map_one, map_sub, map_ofNat, Complex.conj_I, map_add, map_mul]
    linear_combination (-50 : ℂ) * Complex.I_sq

/-- Problem A.4, Gram–Schmidt step (ii) for the given vectors: `|e₂⟩ − ⟨e₁'|e₂⟩ |e₁'⟩`
with `⟨e₁'|e₂⟩ = 2`, which equals `(−1) ı̂ + (2) ĵ + (1 − i) k̂`. -/
theorem gs_step2_vector : ge2 - (2 : ℂ) • gsf1 = vec3 (-1) 2 (1 - Complex.I) := by
  unfold gsf1 ge1 ge2
  ext i
  fin_cases i <;> simp [vec3] <;> ring

/-- Problem A.4, the projection `⟨e₁'|e₂⟩ = 2` used in step (ii). -/
theorem gs_proj12 : inner ℂ gsf1 ge2 = 2 := by
  unfold gsf1
  rw [inner_smul_left, gs_inner_values.2.1]
  simp only [map_div₀, map_one, map_ofNat]
  norm_num

/-- Problem A.4: `⟨e₁'|e₃⟩ = 14` and `⟨e₂'|e₃⟩ = 8√7 = 56/√7` used in step (iii). -/
theorem gs_proj13 : inner ℂ gsf1 ge3 = 14 := by
  unfold gsf1
  rw [inner_smul_left, gs_inner_values.2.2.1]
  simp only [map_div₀, map_one, map_ofNat]
  norm_num

theorem gs_proj23 : inner ℂ gsf2 ge3 = 8 * ((√7 : ℝ) : ℂ) := by
  have h7ne : ((√7 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 7)).ne'
  have hv : inner ℂ (vec3 (-1) 2 (1 - Complex.I)) ge3 = 56 := by
    unfold ge3
    rw [innerProd_vec3]
    simp only [map_neg, map_one, map_sub, map_ofNat, Complex.conj_I, map_add, map_mul, map_zero]
    norm_num
  unfold gsf2
  rw [inner_smul_left, hv, map_inv₀, Complex.conj_ofReal]
  have h56 : (56 : ℂ) = 8 * (((√7 : ℝ) : ℂ) * ((√7 : ℝ) : ℂ)) := by
    rw [sqrt7_mul_self]
    norm_num
  rw [h56]
  field_simp

/-- Problem A.4, Gram–Schmidt step (iii) for the given vectors: `|e₃⟩ − ⟨e₁'|e₃⟩|e₁'⟩ −
⟨e₂'|e₃⟩|e₂'⟩ = (1 − 7i) ı̂ + (5) ĵ + (−8 + i) k̂`. -/
theorem gs_step3_vector :
    ge3 - (14 : ℂ) • gsf1 - (8 * ((√7 : ℝ) : ℂ)) • gsf2 =
      vec3 (1 - 7 * Complex.I) 5 (-8 + Complex.I) := by
  have h7ne : ((√7 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 7)).ne'
  have hsinv : ((√7 : ℝ) : ℂ) * (((√7 : ℝ) : ℂ))⁻¹ = 1 := mul_inv_cancel₀ h7ne
  unfold gsf1 gsf2 ge1 ge3
  ext i
  fin_cases i
  · simp [vec3]
    field_simp
    try ring
  · simp [vec3]
    field_simp
    try ring
  · simp [vec3]
    field_simp
    try ring

/-- Problem A.4, orthonormality of the three explicit Gram–Schmidt vectors (Eq. (A.23)):
`|e₁'⟩ = (1/2)|e₁⟩`, `|e₂'⟩ = (1/√7)(−1, 2, 1−i)`, `|e₃'⟩ = (1/(2√35))(1−7i, 5, −8+i)`. -/
theorem gs_explicit_orthonormal : IsGriffithsOrthonormal ![gsf1, gsf2, gsf3] := by
  have h7ne : ((√7 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 7)).ne'
  have h35ne : ((√35 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 35)).ne'
  have n1 : inner ℂ gsf1 gsf1 = 1 := by
    unfold gsf1
    rw [inner_smul_left, inner_smul_right, gs_inner_values.1]
    simp only [map_div₀, map_one, map_ofNat]
    norm_num
  have n2 : inner ℂ gsf2 gsf2 = 1 := by
    unfold gsf2
    rw [inner_smul_left, inner_smul_right, gs_inner_values.2.2.2.1, map_inv₀,
      Complex.conj_ofReal]
    rw [← sqrt7_mul_self]
    field_simp
  have n3 : inner ℂ gsf3 gsf3 = 1 := by
    unfold gsf3
    rw [inner_smul_left, inner_smul_right, gs_inner_values.2.2.2.2.2.2.2, map_inv₀, map_mul,
      map_ofNat, Complex.conj_ofReal]
    rw [show (140 : ℂ) = 2 * 2 * (((√35 : ℝ) : ℂ) * ((√35 : ℝ) : ℂ)) by
      rw [sqrt35_mul_self]; norm_num]
    field_simp
  have o12 : inner ℂ gsf1 gsf2 = 0 := by
    unfold gsf1 gsf2
    rw [inner_smul_left, inner_smul_right, gs_inner_values.2.2.2.2.1, mul_zero, mul_zero]
  have o13 : inner ℂ gsf1 gsf3 = 0 := by
    unfold gsf1 gsf3
    rw [inner_smul_left, inner_smul_right, gs_inner_values.2.2.2.2.2.1, mul_zero, mul_zero]
  have o23 : inner ℂ gsf2 gsf3 = 0 := by
    unfold gsf2 gsf3
    rw [inner_smul_left, inner_smul_right, gs_inner_values.2.2.2.2.2.2.1, mul_zero, mul_zero]
  have o21 : inner ℂ gsf2 gsf1 = 0 := by
    rw [innerProd_conj_symm, o12, map_zero]
  have o31 : inner ℂ gsf3 gsf1 = 0 := by
    rw [innerProd_conj_symm, o13, map_zero]
  have o32 : inner ℂ gsf3 gsf2 = 0 := by
    rw [innerProd_conj_symm, o23, map_zero]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val, n1, n2, n3, o12, o13, o21, o23,
      o31, o32, ↓reduceIte, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]

/-- Problem A.4, the general Gram–Schmidt procedure of the book: for a linearly independent
family `|e₁⟩, …, |eₙ⟩` (Mathlib's `gramSchmidtNormed`, which is exactly the book's recursion:
subtract the projections on the previously constructed vectors, then normalise), the output is
an orthonormal set (Eq. (A.23)) spanning the same subspace. -/
theorem gramSchmidt_procedure {n : ℕ} (e : Fin n → V) (he : LinearIndependent ℂ e) :
    IsGriffithsOrthonormal (InnerProductSpace.gramSchmidtNormed ℂ e) ∧
      Submodule.span ℂ (Set.range (InnerProductSpace.gramSchmidtNormed ℂ e)) =
        Submodule.span ℂ (Set.range e) :=
  ⟨(isGriffithsOrthonormal_iff_orthonormal _).2
      (InnerProductSpace.gramSchmidtNormed_orthonormal (𝕜 := ℂ) he),
    (InnerProductSpace.span_gramSchmidtNormed_range (𝕜 := ℂ) e).trans
      (InnerProductSpace.span_gramSchmidt (𝕜 := ℂ) e)⟩

end Griffiths.ChA
