import Mathlib

/-!
# Griffiths & Schroeter §4.1 (second half): the radial equation

Formalises the text of Griffiths & Schroeter, *Introduction to Quantum Mechanics*
(3rd ed.), §4.1.3 "The Radial Equation" (book pp. 138–143):

* the reduction of the radial equation to the one-dimensional form (Eqs. 4.35–4.38),
  and the normalisation conditions (Eqs. 4.31, 4.39);
* the infinite spherical well (Example 4.1, Eqs. 4.40–4.51): the ℓ = 0 solutions,
  the quantisation condition and energies, the normalised `u_N0` (Eq. 4.44);
* the spherical Bessel and Neumann functions (Eq. 4.46, Table 4.4) and their
  small-`x` behaviour;
* Problems 4.5–4.11 located on these pages.

Figures 4.2–4.5 are plots and are not formalised. Footnotes that are purely
discursive (e.g. footnotes 9, 10, 13, 14) are recorded as skipped, except where
they make a checkable claim (footnote 12: the number of radial nodes).

Conventions: `ħ > 0`, `m > 0`, and wave functions are `ℝ → ℂ` (radial) or
`ℝ → ℝ` (real radial functions such as `u_N0`).
-/

noncomputable section

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace Griffiths.Ch4

/-! ## §4.1.3 The radial equation -/

/-- Griffiths Eq. (4.36): the reduced radial function `u(r) ≡ r R(r)`. -/
def reducedRadial (R : ℝ → ℂ) (r : ℝ) : ℂ := (r : ℂ) * R r

/-- Griffiths Eq. (4.38): the effective potential `V_eff = V + (ħ²/2m) ℓ(ℓ+1)/r²`. -/
def effPotential (ħ m : ℝ) (ℓ : ℕ) (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  V r + ħ ^ 2 / (2 * m) * (ℓ * (ℓ + 1)) / r ^ 2

/-- Griffiths Eq. (4.31) (radial part): `∫₀^∞ |R|² r² dr = 1`. -/
def RadialNormalizedR (R : ℝ → ℂ) : Prop :=
  ∫ r in Ioi (0 : ℝ), ‖R r‖ ^ 2 * r ^ 2 = 1

/-- Griffiths Eq. (4.39): the normalisation condition for `u`, `∫₀^∞ |u|² dr = 1`. -/
def RadialNormalizedU (u : ℝ → ℂ) : Prop :=
  ∫ r in Ioi (0 : ℝ), ‖u r‖ ^ 2 = 1

/-- Griffiths Eq. (4.42): the wave number `k ≡ √(2mE)/ħ`. -/
def waveNumber (ħ m E : ℝ) : ℝ := Real.sqrt (2 * m * E) / ħ

lemma waveNumber_sq {ħ m E : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hE : 0 ≤ E) :
    (waveNumber ħ m E) ^ 2 = 2 * m * E / ħ ^ 2 := by
  unfold waveNumber
  rw [div_pow, Real.sq_sqrt (by positivity)]

/-- Griffiths Eq. (4.35) ⇔ (4.37), as an identity. For `R = u/r` (Eq. 4.36) and `r ≠ 0`,
the left side of the radial equation (4.35), `(d/dr)(r² dR/dr) − (2mr²/ħ²)[V − E]R − ℓ(ℓ+1)R`,
equals `−(2mr/ħ²)` times the left side minus right side of the reduced radial
equation (4.37), `−(ħ²/2m) u'' + [V + (ħ²/2m) ℓ(ℓ+1)/r²] u − E u`.
Here `u1 = u'`, `u2 = u''`. -/
theorem radial_eq_identity {ħ m E : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ℓ : ℕ) (V : ℝ → ℝ)
    (u u1 u2 : ℝ → ℂ) (hu1 : ∀ s, HasDerivAt u (u1 s) s)
    (hu2 : ∀ s, HasDerivAt u1 (u2 s) s) {r : ℝ} (hr : r ≠ 0) :
    deriv (fun s : ℝ => (s : ℂ) ^ 2 * deriv (fun t : ℝ => u t / (t : ℂ)) s) r
      - (2 * (m : ℂ) * (r : ℂ) ^ 2 / (ħ : ℂ) ^ 2) * ((V r : ℂ) - E) * (u r / (r : ℂ))
      - ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * (u r / (r : ℂ))
    = -(2 * (m : ℂ) * (r : ℂ) / (ħ : ℂ) ^ 2) *
        (-((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * u2 r
          + ((V r : ℂ) + (ħ : ℂ) ^ 2 * ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) / (2 * (m : ℂ) * (r : ℂ) ^ 2))
              * u r - (E : ℂ) * u r) := by
  have hc : ∀ s : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := fun s =>
    (hasDerivAt_id s).ofReal_comp
  have hR : ∀ s : ℝ, s ≠ 0 → HasDerivAt (fun t : ℝ => u t / (t : ℂ))
      ((u1 s * (s : ℂ) - u s * 1) / (s : ℂ) ^ 2) s := by
    intro s hs
    exact (hu1 s).div (hc s) (by exact_mod_cast hs)
  have hEv : (fun s : ℝ => (s : ℂ) ^ 2 * deriv (fun t : ℝ => u t / (t : ℂ)) s)
      =ᶠ[𝓝 r] (fun s : ℝ => (s : ℂ) * u1 s - u s) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    have hs' : s ≠ 0 := hs
    rw [(hR s hs').deriv]
    have hs'' : (s : ℂ) ≠ 0 := by exact_mod_cast hs'
    field_simp
  have hD : deriv (fun s : ℝ => (s : ℂ) ^ 2 * deriv (fun t : ℝ => u t / (t : ℂ)) s) r
      = (r : ℂ) * u2 r := by
    rw [hEv.deriv_eq]
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * u1 s - u s)
        (1 * u1 r + (r : ℂ) * u2 r - u1 r) r := ((hc r).mul (hu2 r)).sub (hu1 r)
    rw [h2.deriv]
    ring
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [hD]
  field_simp
  ring

/-- Griffiths Eq. (4.35) holds at `r ≠ 0` iff the reduced radial equation (4.37) holds
at `r`; this is the content of the change of variables `u = rR`. -/
theorem radial_eq_iff_reduced {ħ m E : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ℓ : ℕ) (V : ℝ → ℝ)
    (u u1 u2 : ℝ → ℂ) (hu1 : ∀ s, HasDerivAt u (u1 s) s)
    (hu2 : ∀ s, HasDerivAt u1 (u2 s) s) {r : ℝ} (hr : r ≠ 0) :
    (deriv (fun s : ℝ => (s : ℂ) ^ 2 * deriv (fun t : ℝ => u t / (t : ℂ)) s) r
      - (2 * (m : ℂ) * (r : ℂ) ^ 2 / (ħ : ℂ) ^ 2) * ((V r : ℂ) - E) * (u r / (r : ℂ))
      - ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * (u r / (r : ℂ)) = 0)
    ↔ (-((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * u2 r
          + ((V r : ℂ) + (ħ : ℂ) ^ 2 * ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) / (2 * (m : ℂ) * (r : ℂ) ^ 2))
              * u r - (E : ℂ) * u r = 0) := by
  have key := radial_eq_identity (E := E) hħ hm ℓ V u u1 u2 hu1 hu2 hr
  have hfac : -(2 * (m : ℂ) * (r : ℂ) / (ħ : ℂ) ^ 2) ≠ 0 := by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hm') hr') (pow_ne_zero 2 hħ'))
  rw [key]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hfac
  · intro h
    rw [h, mul_zero]

/-- Griffiths Eq. (4.39): the radial function `u = rR` obeys `∫|u|² dr = ∫|R|² r² dr`,
so the normalisation (4.31) for `R` and (4.39) for `u` are the same condition. -/
theorem normalization_reduced (R : ℝ → ℂ) :
    ∫ r in Ioi (0 : ℝ), ‖reducedRadial R r‖ ^ 2 = ∫ r in Ioi (0 : ℝ), ‖R r‖ ^ 2 * r ^ 2 := by
  refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
  simp only [reducedRadial, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  ring

/-- Griffiths Eq. (4.31) ⇔ Eq. (4.39): `RadialNormalizedR R ↔ RadialNormalizedU (reducedRadial R)`. -/
theorem radialNormalized_iff (R : ℝ → ℂ) :
    RadialNormalizedR R ↔ RadialNormalizedU (reducedRadial R) := by
  unfold RadialNormalizedR RadialNormalizedU
  rw [normalization_reduced]

/-! ## Example 4.1: the infinite spherical well (ℓ = 0 solutions) -/

/-- Griffiths Eq. (4.41) (general ℓ, inside the well, `V = 0`): the radial equation for
`u` with `E ≥ 0` reads `u'' = [ℓ(ℓ+1)/r² − k²] u`, `k = √(2mE)/ħ` (Eq. 4.42).
Derived from the reduced radial equation (4.37). -/
theorem infiniteWell_ode {ħ m E : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hE : 0 ≤ E) (ℓ : ℕ)
    (u u2 : ℝ → ℂ) {r : ℝ} (hr : r ≠ 0)
    (h : -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * u2 r
          + ((ħ : ℂ) ^ 2 * ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) / (2 * (m : ℂ) * (r : ℂ) ^ 2)) * u r
          - (E : ℂ) * u r = 0) :
    u2 r = (((ℓ : ℂ) * ((ℓ : ℂ) + 1)) / (r : ℂ) ^ 2 - (waveNumber ħ m E : ℂ) ^ 2) * u r := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hk : (waveNumber ħ m E : ℂ) ^ 2 = 2 * (m : ℂ) * (E : ℂ) / (ħ : ℂ) ^ 2 := by
    have := waveNumber_sq hħ hm hE
    exact_mod_cast this
  rw [hk]
  field_simp at h ⊢
  linear_combination (-1 : ℂ) * h

/-- If a complex function has zero derivative everywhere it is constant. -/
lemma const_of_hasDerivAt_zero {f : ℝ → ℂ} (h : ∀ s, HasDerivAt f 0 s) (x y : ℝ) :
    f x = f y :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) x y

/-- The ODE `u'' = −k² u` (Griffiths Eq. 4.41 with ℓ = 0 inside the well, `k` from Eq. 4.42)
has the solutions `u(r) = u(0) cos(kr) + (u'(0)/k) sin(kr)`; this is the text's
"`u = A sin kr + B cos kr`" for ℓ = 0, with `A = u'(0)/k` and `B = u(0)`. -/
theorem ode_sin_cos_form {k : ℝ} (hk : k ≠ 0) (u u1 : ℝ → ℂ)
    (hu1 : ∀ s, HasDerivAt u (u1 s) s) (hu2 : ∀ s, HasDerivAt u1 (-(k : ℂ) ^ 2 * u s) s)
    (r : ℝ) :
    u r = u 0 * (Real.cos (k * r) : ℂ) + (u1 0 / k) * (Real.sin (k * r) : ℂ) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hlin : ∀ s : ℝ, HasDerivAt (fun t : ℝ => k * t) k s := fun s => by
    simpa using (hasDerivAt_id s).const_mul k
  have hcos : ∀ s : ℝ, HasDerivAt (fun t : ℝ => (Real.cos (k * t) : ℂ))
      (-(k : ℂ) * (Real.sin (k * s) : ℂ)) s := fun s => by
    have h2 := ((hlin s).cos).ofReal_comp
    convert h2 using 1
    simp only [mul_comm]
    push_cast
    ring
  have hsin : ∀ s : ℝ, HasDerivAt (fun t : ℝ => (Real.sin (k * t) : ℂ))
      ((k : ℂ) * (Real.cos (k * s) : ℂ)) s := fun s => by
    have h2 := ((hlin s).sin).ofReal_comp
    convert h2 using 1
    push_cast
    ring
  -- P = u cos(kt) − (u'/k) sin(kt) and Q = u sin(kt) + (u'/k) cos(kt) have zero derivative.
  have hP : ∀ s : ℝ, HasDerivAt (fun t : ℝ => u t * (Real.cos (k * t) : ℂ)
      - (u1 t / k) * (Real.sin (k * t) : ℂ)) 0 s := fun s => by
    have h := ((hu1 s).mul (hcos s)).sub (((hu2 s).div_const (k : ℂ)).mul (hsin s))
    convert h using 1
    field_simp
    ring
  have hQ : ∀ s : ℝ, HasDerivAt (fun t : ℝ => u t * (Real.sin (k * t) : ℂ)
      + (u1 t / k) * (Real.cos (k * t) : ℂ)) 0 s := fun s => by
    have h := ((hu1 s).mul (hsin s)).add (((hu2 s).div_const (k : ℂ)).mul (hcos s))
    convert h using 1
    field_simp
    ring
  have hP0 := const_of_hasDerivAt_zero hP r 0
  have hQ0 := const_of_hasDerivAt_zero hQ r 0
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, Complex.ofReal_one, Complex.ofReal_zero,
    sub_zero, add_zero, mul_one] at hP0 hQ0
  have hpy : (Real.cos (k * r) : ℂ) ^ 2 + (Real.sin (k * r) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  -- u = P cos + Q sin
  have : u r = (u r * (Real.cos (k * r) : ℂ) - (u1 r / k) * (Real.sin (k * r) : ℂ))
      * (Real.cos (k * r) : ℂ) + (u r * (Real.sin (k * r) : ℂ)
      + (u1 r / k) * (Real.cos (k * r) : ℂ)) * (Real.sin (k * r) : ℂ) := by
    linear_combination (-(u r)) * hpy
  rw [this, hP0, hQ0]
  ring

/-! ### Example 4.1: quantisation of the infinite spherical well -/

/-- Griffiths Eqs. (4.43), (4.44) (Example 4.1, ℓ = 0): inside the well the solution is
`u = A sin(kr)`, the `B cos(kr)` term being excluded by the regularity condition `u(0) = 0`
(`R = u/r` must stay finite at the origin; see `ode_sin_cos_form`). Imposing `u(a) = 0` with
`A ≠ 0` forces `sin(ka) = 0`, so `ka = Nπ` with `N ≥ 1` and `E = N²π²ħ²/(2ma²)`.
The hypothesis `0 < E` is the energy range treated in Example 4.1. -/
theorem infWell_quantization {ħ m a E : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (ha : 0 < a)
    (hE : 0 < E) (A : ℂ) (hA : A ≠ 0)
    (hua : A * (Real.sin (waveNumber ħ m E * a) : ℂ) = 0) :
    ∃ N : ℕ, 1 ≤ N ∧ waveNumber ħ m E * a = N * π ∧
      E = (N : ℝ) ^ 2 * π ^ 2 * ħ ^ 2 / (2 * m * a ^ 2) := by
  have hsin : Real.sin (waveNumber ħ m E * a) = 0 := by
    have h0 : (Real.sin (waveNumber ħ m E * a) : ℂ) = 0 := (mul_eq_zero.mp hua).resolve_left hA
    exact_mod_cast h0
  have hk_pos : 0 < waveNumber ħ m E := by
    unfold waveNumber
    apply div_pos _ hħ
    apply Real.sqrt_pos.mpr
    positivity
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have hx : 0 < waveNumber ħ m E * a := mul_pos hk_pos ha
  have hn_pos : 0 < n := by
    have h1 : (0 : ℝ) < (n : ℝ) * π := by rw [hn]; exact hx
    have h2 : (0 : ℝ) < n := by
      by_contra hcon
      push_neg at hcon
      nlinarith [Real.pi_pos]
    exact_mod_cast h2
  have hNn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn_pos.le
  have hNr : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hNn
  have h2 : waveNumber ħ m E * a = (n.toNat : ℝ) * π := by rw [hNr, ← hn]
  refine ⟨n.toNat, by omega, h2, ?_⟩
  have hk : waveNumber ħ m E = (n.toNat : ℝ) * π / a := by
    rw [eq_div_iff ha.ne']; exact h2
  have h1 := waveNumber_sq hħ hm hE.le
  rw [hk, div_pow] at h1
  field_simp at h1
  field_simp
  linear_combination (-1 : ℝ) * h1

/-- Griffiths Eq. (4.44): the normalised infinite-well radial function
`u_N0(r) = √(2/a) sin(Nπr/a)` for `r ≤ a` (zero for `r > a`). -/
def uN0 (a : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  if r ≤ a then Real.sqrt (2 / a) * Real.sin (N * π * r / a) else 0

/-- Griffiths Eq. (4.44) and the normalisation (4.39): `∫₀^a u_N0² dr = 1` for `a > 0`,
`N ≥ 1` (the integrand vanishes for `r > a`, so this is the full integral over `r > 0`). -/
theorem uN0_normalized {a : ℝ} (ha : 0 < a) (N : ℕ) (hN : 1 ≤ N) :
    ∫ r in (0 : ℝ)..a, (uN0 a N r) ^ 2 = 1 := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc : (N : ℝ) * π / a ≠ 0 := by positivity
  have hcongr : ∫ r in (0 : ℝ)..a, (uN0 a N r) ^ 2
      = ∫ r in (0 : ℝ)..a, (2 / a) * Real.sin ((N * π / a) * r) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ha.le] at hr
    simp only [uN0, if_pos hr.2]
    rw [mul_pow, Real.sq_sqrt (by positivity), show (N : ℝ) * π * r / a = (N * π / a) * r by ring]
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hc, integral_sin_sq]
  have hca : (N : ℝ) * π / a * a = N * π := by field_simp
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, smul_eq_mul]
  rw [hca, Real.sin_nat_mul_pi]
  field_simp
  ring

end Griffiths.Ch4
