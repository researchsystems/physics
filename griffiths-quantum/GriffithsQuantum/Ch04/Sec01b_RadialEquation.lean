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
      push Not at hcon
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

/-! ### Spherical Bessel and Neumann functions (Eq. 4.46, Table 4.4) -/

/-- The operator `(1/x) d/dx` appearing in Griffiths Eq. (4.46), acting on real functions. -/
def invXDeriv (f : ℝ → ℝ) : ℝ → ℝ := fun x => (1 / x) * deriv f x

/-- Griffiths Eq. (4.46): the spherical Bessel function of order ℓ,
`j_ℓ(x) ≡ (−x)^ℓ (1/x · d/dx)^ℓ (sin x / x)`. -/
def sphBesselJ (ℓ : ℕ) (x : ℝ) : ℝ := (-x) ^ ℓ * (invXDeriv^[ℓ] (fun y => sin y / y)) x

/-- Griffiths Eq. (4.46): the spherical Neumann function of order ℓ,
`n_ℓ(x) ≡ −(−x)^ℓ (1/x · d/dx)^ℓ (cos x / x)`. -/
def sphNeumannN (ℓ : ℕ) (x : ℝ) : ℝ := -((-x) ^ ℓ * (invXDeriv^[ℓ] (fun y => cos y / y)) x)

lemma hasDerivAt_sinc {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y => sin y / y) ((x * cos x - sin x) / x ^ 2) x := by
  have h := (Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx
  convert h using 1
  ring

lemma hasDerivAt_cosinc {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y => cos y / y) ((-x * sin x - cos x) / x ^ 2) x := by
  have h := (Real.hasDerivAt_cos x).div (hasDerivAt_id' x) hx
  convert h using 1
  ring

/-- Griffiths Eq. (4.46), ℓ = 0: `j_0(x) = sin x / x`. -/
theorem sphBesselJ_zero (x : ℝ) : sphBesselJ 0 x = sin x / x := by
  simp [sphBesselJ]

/-- Griffiths Eq. (4.46), ℓ = 0 and Table 4.4: `n_0(x) = −cos x / x`. -/
theorem sphNeumannN_zero (x : ℝ) : sphNeumannN 0 x = -(cos x / x) := by
  simp [sphNeumannN]

lemma invXDeriv_sinc {x : ℝ} (hx : x ≠ 0) :
    invXDeriv (fun y => sin y / y) x = (x * cos x - sin x) / x ^ 3 := by
  unfold invXDeriv
  rw [(hasDerivAt_sinc hx).deriv]
  field_simp

lemma invXDeriv_cosinc {x : ℝ} (hx : x ≠ 0) :
    invXDeriv (fun y => cos y / y) x = -(x * sin x + cos x) / x ^ 3 := by
  unfold invXDeriv
  rw [(hasDerivAt_cosinc hx).deriv]
  field_simp
  ring

/-- Griffiths Eq. (4.46), ℓ = 1 (and Table 4.4): `j_1(x) = sin x / x² − cos x / x`, `x ≠ 0`. -/
theorem sphBesselJ_one {x : ℝ} (hx : x ≠ 0) :
    sphBesselJ 1 x = sin x / x ^ 2 - cos x / x := by
  have h : (invXDeriv^[1] (fun y => sin y / y)) x = (x * cos x - sin x) / x ^ 3 := by
    simp only [Function.iterate_one]
    exact invXDeriv_sinc hx
  simp only [sphBesselJ, h]
  field_simp
  ring

/-- Griffiths Table 4.4 and Eq. (4.46), ℓ = 1: `n_1(x) = −cos x / x² − sin x / x`, `x ≠ 0`. -/
theorem sphNeumannN_one {x : ℝ} (hx : x ≠ 0) :
    sphNeumannN 1 x = -(cos x / x ^ 2) - sin x / x := by
  have h : (invXDeriv^[1] (fun y => cos y / y)) x = -(x * sin x + cos x) / x ^ 3 := by
    simp only [Function.iterate_one]
    exact invXDeriv_cosinc hx
  simp only [sphNeumannN, h]
  field_simp
  ring

/-- The inner function of `j_2`: `(1/y) d/dy (sin y / y)` equals `(y cos y − sin y)/y³` near
any `x ≠ 0`. -/
lemma invXDeriv_sinc_eventually {x : ℝ} (hx : x ≠ 0) :
    invXDeriv (fun y => sin y / y) =ᶠ[𝓝 x] (fun y => (y * cos y - sin y) / y ^ 3) := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  have hy' : y ≠ 0 := hy
  exact invXDeriv_sinc hy'

/-- Derivative of `(y cos y − sin y)/y³` at `x ≠ 0`. -/
lemma hasDerivAt_g1 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y => (y * cos y - sin y) / y ^ 3)
      ((3 * sin x - 3 * x * cos x - x ^ 2 * sin x) / x ^ 4) x := by
  have hN : HasDerivAt (fun y => y * cos y - sin y) (-(x * sin x)) x := by
    have h1 := (hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)
    have h2 := h1.sub (Real.hasDerivAt_sin x)
    convert h2 using 1
    ring
  have h3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have h := hN.div h3 (pow_ne_zero 3 hx)
  convert h using 1
  field_simp
  ring

/-- Griffiths Eq. (4.46), ℓ = 2 (and Table 4.4):
`j_2(x) = (3 sin x − 3x cos x − x² sin x)/x³`, `x ≠ 0`. -/
theorem sphBesselJ_two {x : ℝ} (hx : x ≠ 0) :
    sphBesselJ 2 x = (3 * sin x - 3 * x * cos x - x ^ 2 * sin x) / x ^ 3 := by
  have hdd : (invXDeriv^[2] (fun y => sin y / y)) x
      = (1 / x) * ((3 * sin x - 3 * x * cos x - x ^ 2 * sin x) / x ^ 4) := by
    show (1 / x) * deriv (invXDeriv (fun y => sin y / y)) x = _
    rw [(invXDeriv_sinc_eventually hx).deriv_eq, (hasDerivAt_g1 hx).deriv]
  simp only [sphBesselJ, hdd]
  field_simp

/-- Griffiths Eq. (4.46), ℓ = 2 and Problem 4.9: `n_2(x) = (x² cos x − 3x sin x − 3 cos x)/x³`,
equivalently `−(3/x³ − 1/x) cos x − (3/x²) sin x`, `x ≠ 0`. -/
theorem sphNeumannN_two {x : ℝ} (hx : x ≠ 0) :
    sphNeumannN 2 x = (x ^ 2 * cos x - 3 * x * sin x - 3 * cos x) / x ^ 3 := by
  have hcos_ev : invXDeriv (fun y => cos y / y) =ᶠ[𝓝 x]
      (fun y => -(y * sin y + cos y) / y ^ 3) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    have hy' : y ≠ 0 := hy
    exact invXDeriv_cosinc hy'
  have hg : HasDerivAt (fun y => -(y * sin y + cos y) / y ^ 3)
      (-(x ^ 2 * cos x - 3 * x * sin x - 3 * cos x) / x ^ 4) x := by
    have hP : HasDerivAt (fun y => y * sin y + cos y) (x * cos x) x := by
      have h1 := (hasDerivAt_id' x).mul (Real.hasDerivAt_sin x)
      have h2 := h1.add (Real.hasDerivAt_cos x)
      convert h2 using 1
      ring
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have hP' : HasDerivAt (fun y => -(y * sin y + cos y)) (-(x * cos x)) x := hP.neg
    have h := hP'.div h3 (pow_ne_zero 3 hx)
    convert h using 1
    field_simp
    ring
  have hdd : (invXDeriv^[2] (fun y => cos y / y)) x
      = (1 / x) * (-(x ^ 2 * cos x - 3 * x * sin x - 3 * cos x) / x ^ 4) := by
    show (1 / x) * deriv (invXDeriv (fun y => cos y / y)) x = _
    rw [hcos_ev.deriv_eq, hg.deriv]
  simp only [sphNeumannN, hdd]
  field_simp

/-- Griffiths Problem 4.9(a): the explicit `n_1` and `n_2`, `x ≠ 0` (see `sphNeumannN_one`,
`sphNeumannN_two`). Small-`x` behaviour (Problem 4.9(b)): `x² n_1(x) → −1` and
`x³ n_2(x) → −3`, so both blow up at the origin. -/
theorem sphNeumannN_one_blowup :
    Tendsto (fun x : ℝ => x ^ 2 * sphNeumannN 1 x) (𝓝[≠] 0) (𝓝 (-1)) := by
  have h : Tendsto (fun x : ℝ => -cos x - x * sin x) (𝓝 0) (𝓝 (-1)) := by
    have hc := (Real.continuous_cos.tendsto 0)
    have hs := (Real.continuous_sin.tendsto 0)
    have := (hc.neg).sub ((continuous_id.mul Real.continuous_sin).tendsto 0)
    simpa using this
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  rw [sphNeumannN_one hx0]
  field_simp

/-- Griffiths Problem 4.9(b): `x³ n_2(x) → −3` as `x → 0`. -/
theorem sphNeumannN_two_blowup :
    Tendsto (fun x : ℝ => x ^ 3 * sphNeumannN 2 x) (𝓝[≠] 0) (𝓝 (-3)) := by
  have h : Tendsto (fun x : ℝ => -((3 - x ^ 2) * cos x + 3 * x * sin x)) (𝓝 0) (𝓝 (-3)) := by
    have hc := Real.continuous_cos
    have hs := Real.continuous_sin
    have : Continuous (fun x : ℝ => -((3 - x ^ 2) * cos x + 3 * x * sin x)) := by fun_prop
    have h0 := this.tendsto 0
    simpa using h0
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  rw [sphNeumannN_two hx0]
  field_simp
  ring

/-! ### Problem 4.10(a): the ℓ = 1 radial solution -/

/-- Auxiliary forms (Problem 4.10(a)): `s ↦ s · j_1(ks)` and its first and second derivatives,
written in elementary functions for `s ≠ 0`. -/
def j1Form (k s : ℝ) : ℝ := sin (k * s) / (k ^ 2 * s) - cos (k * s) / k

/-- First derivative of `j1Form`. -/
def j1Form' (k s : ℝ) : ℝ := (k * s * cos (k * s) - sin (k * s)) / (k ^ 2 * s ^ 2) + sin (k * s)

/-- Second derivative of `j1Form`. -/
def j1Form'' (k s : ℝ) : ℝ :=
  (-(k ^ 2) * s ^ 2 * sin (k * s) - 2 * k * s * cos (k * s) + 2 * sin (k * s)) / (k ^ 2 * s ^ 3)
    + k * cos (k * s)

lemma hasDerivAt_j1Form {k s : ℝ} (hk : k ≠ 0) (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ => j1Form k t) (j1Form' k s) s := by
  have hl : HasDerivAt (fun t : ℝ => k * t) k s := by
    simpa using (hasDerivAt_id s).const_mul k
  have hden : HasDerivAt (fun t : ℝ => k ^ 2 * t) (k ^ 2) s := by
    simpa using (hasDerivAt_id s).const_mul (k ^ 2)
  have hq := (hl.sin).div hden (mul_ne_zero (pow_ne_zero 2 hk) hs)
  have hc := (hl.cos).div_const k
  have h := hq.sub hc
  unfold j1Form j1Form'
  convert h using 1
  field_simp
  ring

lemma hasDerivAt_j1Form' {k s : ℝ} (hk : k ≠ 0) (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ => j1Form' k t) (j1Form'' k s) s := by
  have hl : HasDerivAt (fun t : ℝ => k * t) k s := by
    simpa using (hasDerivAt_id s).const_mul k
  have hN : HasDerivAt (fun t : ℝ => k * t * cos (k * t) - sin (k * t))
      (k * cos (k * s) + k * s * (-sin (k * s) * k) - cos (k * s) * k) s := by
    have h1 := hl.mul (hl.cos)
    exact h1.sub (hl.sin)
  have hD : HasDerivAt (fun t : ℝ => k ^ 2 * t ^ 2) (k ^ 2 * (2 * s)) s := by
    have := (hasDerivAt_pow 2 s).const_mul (k ^ 2)
    simpa using this
  have hq := hN.div hD (mul_ne_zero (pow_ne_zero 2 hk) (pow_ne_zero 2 hs))
  have hsn := hl.sin
  have h := hq.add hsn
  unfold j1Form' j1Form''
  convert h using 1
  field_simp
  ring

/-- Griffiths Problem 4.10(a): `u(r) = A r j_1(kr)` (with `V = 0`, ℓ = 1) satisfies the radial
equation `u'' = [ℓ(ℓ+1)/r² − k²] u = (2/r² − k²) u`, for `k ≠ 0`, `r ≠ 0`. -/
theorem problem4_10a {k : ℝ} (hk : k ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (fun s : ℝ => s * sphBesselJ 1 (k * s))) r
      = (2 / r ^ 2 - k ^ 2) * (r * sphBesselJ 1 (k * r)) := by
  have hkey : ∀ s : ℝ, s ≠ 0 → s * sphBesselJ 1 (k * s) = j1Form k s := by
    intro s hs
    have hks : k * s ≠ 0 := mul_ne_zero hk hs
    rw [sphBesselJ_one hks]
    unfold j1Form
    field_simp
  have hF : (fun s : ℝ => s * sphBesselJ 1 (k * s)) =ᶠ[𝓝 r] (fun t : ℝ => j1Form k t) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    exact hkey s hs
  have hd1 : deriv (fun s : ℝ => s * sphBesselJ 1 (k * s)) =ᶠ[𝓝 r]
      deriv (fun t : ℝ => j1Form k t) := hF.deriv
  have hd2 : deriv (fun t : ℝ => j1Form k t) =ᶠ[𝓝 r] (fun t : ℝ => j1Form' k t) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    exact (hasDerivAt_j1Form hk hs).deriv
  rw [hd1.deriv_eq, hd2.deriv_eq, (hasDerivAt_j1Form' hk hr).deriv, hkey r hr]
  unfold j1Form j1Form''
  field_simp
  ring

/-! ### Problem 4.10(b): the ℓ = 1 energies, graphically -/

/-- For `x ≠ 0`: `j_1(x) = 0` iff `sin x = x cos x` (Problem 4.10(b), hint: `j_1(x) = 0 ⇒ x = tan x`). -/
theorem sphBesselJ_one_eq_zero_iff {x : ℝ} (hx : x ≠ 0) :
    sphBesselJ 1 x = 0 ↔ sin x = x * cos x := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have h : sphBesselJ 1 x = (sin x - x * cos x) / x ^ 2 := by
    rw [sphBesselJ_one hx]
    field_simp
  rw [h, div_eq_zero_iff]
  constructor
  · rintro (h1 | h1)
    · linarith
    · exact absurd h1 hx2
  · intro h1
    exact Or.inl (by linarith)

/-- Problem 4.10(b): where `cos x ≠ 0`, `j_1(x) = 0` is exactly the equation `x = tan x`. -/
theorem sphBesselJ_one_eq_zero_iff_tan {x : ℝ} (hx : x ≠ 0) (hc : cos x ≠ 0) :
    sphBesselJ 1 x = 0 ↔ x = tan x := by
  rw [sphBesselJ_one_eq_zero_iff hx, Real.tan_eq_sin_div_cos, eq_div_iff hc]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Problem 4.10(b), existence: for every `N ≥ 1` the ℓ = 1 root `x = tan x` on the branch
`(Nπ, Nπ + π/2)` exists (intermediate value theorem for `g(x) = sin x − x cos x`, which takes
values of opposite sign at the endpoints). -/
theorem problem4_10b_exists {N : ℕ} (hN : 1 ≤ N) :
    ∃ x ∈ Ioo ((N : ℝ) * π) ((N : ℝ) * π + π / 2), sphBesselJ 1 x = 0 := by
  have hpi := Real.pi_pos
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set g : ℝ → ℝ := fun x => sin x - x * cos x with hg
  have hgc : ContinuousOn g (Icc ((N : ℝ) * π) ((N : ℝ) * π + π / 2)) := by
    apply Continuous.continuousOn
    rw [hg]
    fun_prop
  have hsN : sin ((N : ℝ) * π) = 0 := Real.sin_nat_mul_pi N
  have hc2 : cos ((N : ℝ) * π) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq ((N : ℝ) * π)
    rw [hsN] at this
    nlinarith
  have ha : g ((N : ℝ) * π) = -((N : ℝ) * π) * cos ((N : ℝ) * π) := by
    simp only [hg, hsN]
    ring
  have hb : g ((N : ℝ) * π + π / 2) = cos ((N : ℝ) * π) := by
    simp only [hg, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, hsN]
    ring
  have hprod : g ((N : ℝ) * π) * g ((N : ℝ) * π + π / 2) < 0 := by
    rw [ha, hb]
    have : cos ((N : ℝ) * π) * cos ((N : ℝ) * π) = 1 := by nlinarith
    nlinarith [mul_pos (by positivity : (0 : ℝ) < (N : ℝ) * π) (by norm_num : (0 : ℝ) < 1)]
  have hab : (N : ℝ) * π ≤ (N : ℝ) * π + π / 2 := by linarith
  -- a root in the closed interval
  obtain ⟨x, hxI, hgx⟩ : ∃ x ∈ Icc ((N : ℝ) * π) ((N : ℝ) * π + π / 2), g x = 0 := by
    rcases lt_or_gt_of_ne (show g ((N : ℝ) * π) ≠ 0 by
      intro h0; rw [h0, zero_mul] at hprod; exact lt_irrefl _ hprod) with hneg | hpos
    · have hbpos : 0 < g ((N : ℝ) * π + π / 2) := by
        by_contra hcon; push Not at hcon; nlinarith
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hab hgc ⟨hneg.le, hbpos.le⟩
      exact ⟨x, hx, hx0⟩
    · have hbneg : g ((N : ℝ) * π + π / 2) < 0 := by
        by_contra hcon; push Not at hcon; nlinarith
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hab hgc ⟨hbneg.le, hpos.le⟩
      exact ⟨x, hx, hx0⟩
  have hga : g x ≠ g ((N : ℝ) * π) ∨ True := Or.inr trivial
  have hxa : x ≠ (N : ℝ) * π := by
    intro h; rw [h] at hgx; rw [ha] at hgx
    have : cos ((N : ℝ) * π) ≠ 0 := by intro h0; rw [h0] at hc2; norm_num at hc2
    have hNp : (N : ℝ) * π ≠ 0 := by positivity
    exact (mul_ne_zero (neg_ne_zero.mpr hNp) this) hgx
  have hxb : x ≠ (N : ℝ) * π + π / 2 := by
    intro h; rw [h, hb] at hgx
    have : cos ((N : ℝ) * π) ≠ 0 := by intro h0; rw [h0] at hc2; norm_num at hc2
    exact this hgx
  refine ⟨x, ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩, ?_⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have := hxI.1
    rw [h0] at this
    nlinarith
  rw [sphBesselJ_one_eq_zero_iff hx0]
  simp only [hg] at hgx
  linarith

/-- Problem 4.10(b), location: any root of `j_1` on the branch `(Nπ, Nπ + π/2)` satisfies
`|x − (N + 1/2)π| ≤ 1/(2N)`. Hence the N-th root `β_N1` obeys `β_N1 ≈ (N + 1/2)π` and
`E_N1 = ħ²β_N1²/(2ma²) ≈ ħ²π²(N + 1/2)²/(2ma²)` (the book's large-N approximation), with
relative error `O(1/N²)`. Proof: with `y = x − Nπ`, `z = π/2 − y ∈ (0, π/2)`, the root gives
`cos z = x sin z ≤ 1`, and Jordan's inequality `(2/π) z ≤ sin z` gives `2xz ≤ π`. -/
theorem problem4_10b_bound {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : x ∈ Ioo ((N : ℝ) * π) ((N : ℝ) * π + π / 2)) (h0 : sphBesselJ 1 x = 0) :
    |x - ((N : ℝ) + 1 / 2) * π| ≤ 1 / (2 * N) := by
  obtain ⟨hx1, hx2⟩ := hx
  have hpi := Real.pi_pos
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < (N : ℝ) * π := by positivity
  have hx0 : x ≠ 0 := by intro h; rw [h] at hx1; linarith
  have hsx : sin x = x * cos x := (sphBesselJ_one_eq_zero_iff hx0).mp h0
  set y := x - (N : ℝ) * π with hy
  have hxy : x = y + (N : ℝ) * π := by rw [hy]; ring
  have hsN : sin ((N : ℝ) * π) = 0 := Real.sin_nat_mul_pi N
  have hc2 : cos ((N : ℝ) * π) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq ((N : ℝ) * π)
    rw [hsN] at this
    nlinarith
  have hsin_x : sin x = cos ((N : ℝ) * π) * sin y := by
    rw [hxy, Real.sin_add, hsN]; ring
  have hcos_x : cos x = cos ((N : ℝ) * π) * cos y := by
    rw [hxy, Real.cos_add, hsN]; ring
  have h1 : sin x = x * cos x := hsx
  rw [hsin_x, hcos_x] at h1
  have h2 : cos ((N : ℝ) * π) ^ 2 * (sin y - x * cos y) = 0 := by
    linear_combination (cos ((N : ℝ) * π)) * h1
  have hsy : sin y = x * cos y := by
    linear_combination h2 - (sin y - x * cos y) * hc2
  -- z = π/2 − y lies in [0, π/2]
  have hy0 : 0 < y := by rw [hy]; linarith
  have hy1 : y < π / 2 := by rw [hy]; linarith
  set z := π / 2 - y with hz
  have hz0 : 0 ≤ z := by rw [hz]; linarith
  have hz1 : z ≤ π / 2 := by rw [hz]; linarith
  have hsz : sin z = cos y := by rw [hz, Real.sin_pi_div_two_sub]
  have hcz : cos z = sin y := by rw [hz, Real.cos_pi_div_two_sub]
  have hjor : 2 / π * z ≤ sin z := Real.mul_le_sin hz0 hz1
  have hcos_le : cos z ≤ 1 := Real.cos_le_one z
  have hxsz : x * sin z = cos z := by rw [hsz, hcz]; exact hsy.symm
  have hx_pos : 0 < x := by linarith
  -- 2 x z ≤ π
  have hkey : 2 * x * z ≤ π := by
    have h3 : x * (2 / π * z) ≤ x * sin z := mul_le_mul_of_nonneg_left hjor hx_pos.le
    have h4 : 2 / π * (x * z) * π = 2 * x * z := by field_simp
    have h5 : x * (2 / π * z) * π ≤ 1 * π := by
      apply mul_le_mul_of_nonneg_right _ hpi.le
      linarith
    nlinarith
  have habs : |x - ((N : ℝ) + 1 / 2) * π| = z := by
    have : x - ((N : ℝ) + 1 / 2) * π = -z := by rw [hz, hy]; ring
    rw [this, abs_neg, abs_of_nonneg hz0]
  rw [habs]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-! ### Problem 4.11: the finite spherical well, ℓ = 0 (no bound state) -/

/-- Griffiths Problem 4.11 (ℓ = 0, `V = −V₀` for `r ≤ a`): with interior wave function
`u_in = A sin(kr)` (`u(0) = 0`, Eq. 4.41 solution), exterior `u_out = B e^{−κr}`, `k` and `κ`
from `E + V₀ = ħ²k²/2m` and `−E = ħ²κ²/2m`, continuity of `u` and `u'` at `r = a` gives
`A k cos(ka) = −κ A sin(ka)` (the transcendental matching condition), and
`(ka)² + (κa)² = 2mV₀a²/ħ²`. If `V₀a² < π²ħ²/8m` then `A = 0`: no bound state.
(Solving the matching condition for the ground state, which the book does numerically, is
not formalised.) -/
theorem problem4_11_no_bound_state {ħ m V0 a E A B : ℝ} (hħ : 0 < ħ) (hm : 0 < m)
    (ha : 0 < a) (hE1 : -V0 < E) (hE2 : E < 0)
    (hcont : A * sin (waveNumber ħ m (E + V0) * a)
      = B * Real.exp (-(waveNumber ħ m (-E)) * a))
    (hderiv : A * waveNumber ħ m (E + V0) * cos (waveNumber ħ m (E + V0) * a)
      = -(waveNumber ħ m (-E)) * (B * Real.exp (-(waveNumber ħ m (-E)) * a)))
    (hbound : V0 * a ^ 2 < π ^ 2 * ħ ^ 2 / (8 * m)) :
    A = 0 := by
  set k := waveNumber ħ m (E + V0) with hkdef
  set κ := waveNumber ħ m (-E) with hκdef
  have hk2 : k ^ 2 = 2 * m * (E + V0) / ħ ^ 2 := waveNumber_sq hħ hm (by linarith)
  have hκ2 : κ ^ 2 = 2 * m * (-E) / ħ ^ 2 := waveNumber_sq hħ hm (by linarith)
  have hkpos : 0 < k := by
    rw [hkdef]; unfold waveNumber
    apply div_pos _ hħ
    apply Real.sqrt_pos.mpr
    have : 0 < E + V0 := by linarith
    positivity
  have hκpos : 0 < κ := by
    rw [hκdef]; unfold waveNumber
    apply div_pos _ hħ
    apply Real.sqrt_pos.mpr
    have : 0 < -E := by linarith
    positivity
  have hsum : (k * a) ^ 2 + (κ * a) ^ 2 = 2 * m * V0 * a ^ 2 / ħ ^ 2 := by
    have : (k * a) ^ 2 + (κ * a) ^ 2 = (k ^ 2 + κ ^ 2) * a ^ 2 := by ring
    rw [this, hk2, hκ2]
    field_simp
    ring
  have hħ2 : 0 < ħ ^ 2 := by positivity
  have hlt : (k * a) ^ 2 < (π / 2) ^ 2 := by
    have hb' : 2 * m * V0 * a ^ 2 / ħ ^ 2 < (π / 2) ^ 2 := by
      rw [div_lt_iff₀ hħ2]
      have := hbound
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * m)] at this
      nlinarith
    have hκsq : 0 ≤ (κ * a) ^ 2 := by positivity
    nlinarith
  have hka_pos : 0 < k * a := mul_pos hkpos ha
  have hka_lt : k * a < π / 2 := by nlinarith [Real.pi_pos]
  have hcos_pos : 0 < cos (k * a) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hka_lt⟩
  have hsin_pos : 0 < sin (k * a) :=
    Real.sin_pos_of_pos_of_lt_pi hka_pos (by linarith [Real.pi_pos])
  have hfac : A * (k * cos (k * a) + κ * sin (k * a)) = 0 := by
    linear_combination hderiv + κ * hcont
  rcases mul_eq_zero.mp hfac with h | h
  · exact h
  · have : 0 < k * cos (k * a) + κ * sin (k * a) := by
      have := mul_pos hkpos hcos_pos
      have := mul_pos hκpos hsin_pos
      linarith
    linarith

/-! ### Energies (Eqs. 4.47–4.50) -/

/-- Griffiths Eq. (4.49)–(4.50): if `k = β/a` then `E = ħ²β²/(2ma²)`. -/
theorem energy_of_zero {ħ m a E β : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (ha : 0 < a) (hE : 0 ≤ E)
    (hk : waveNumber ħ m E = β / a) :
    E = ħ ^ 2 * β ^ 2 / (2 * m * a ^ 2) := by
  have h1 := waveNumber_sq hħ hm hE
  rw [hk, div_pow] at h1
  field_simp at h1
  field_simp
  linear_combination (-1 : ℝ) * h1

/-- Griffiths Eq. (4.48): `R(a) = 0` for `R = A j_ℓ(kr)` with `A ≠ 0` iff `j_ℓ(ka) = 0`. -/
theorem boundary_iff_zero_of_bessel (ℓ : ℕ) (k a : ℝ) {A : ℂ} (hA : A ≠ 0) :
    A * (sphBesselJ ℓ (k * a) : ℂ) = 0 ↔ sphBesselJ ℓ (k * a) = 0 := by
  constructor
  · intro h
    have := (mul_eq_zero.mp h).resolve_left hA
    exact_mod_cast this
  · intro h
    rw [h]
    simp

/-! ### Statement-only items (general ℓ) -/

/-- Griffiths Eq. (4.45) (statement only; the general-ℓ ODE proof needs the recursion for the
spherical Bessel functions, not in Mathlib): for every ℓ, `r ↦ r j_ℓ(kr)` and `r ↦ r n_ℓ(kr)`
solve the radial equation `u'' = [ℓ(ℓ+1)/r² − k²] u` for `r ≠ 0`, `k ≠ 0`. -/
def radialGeneralSolution_statement : Prop :=
  ∀ (ℓ : ℕ) (k : ℝ), k ≠ 0 → ∀ r : ℝ, r ≠ 0 →
    deriv (deriv (fun s : ℝ => s * sphBesselJ ℓ (k * s))) r
      = ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 - k ^ 2) * (r * sphBesselJ ℓ (k * r))
    ∧ deriv (deriv (fun s : ℝ => s * sphNeumannN ℓ (k * s))) r
      = ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 - k ^ 2) * (r * sphNeumannN ℓ (k * r))

/-- Griffiths Table 4.4 (statement only; the general-ℓ small-x asymptotics need an induction on
the Rayleigh-type formula): `j_ℓ(x) ~ 2^ℓ ℓ!/(2ℓ+1)! x^ℓ` and
`n_ℓ(x) ~ −(2ℓ)!/(2^ℓ ℓ!) / x^(ℓ+1)` as `x → 0`. Proved only for ℓ = 0 and ℓ = 1
below (`sphNeumannN_one_blowup`, `sphNeumannN_two_blowup`, and the j_1 limit). -/
def smallX_asymptotics_statement : Prop :=
  ∀ ℓ : ℕ,
    Tendsto (fun x : ℝ => sphBesselJ ℓ x / x ^ ℓ) (𝓝[≠] 0)
      (𝓝 ((2 ^ ℓ * (ℓ.factorial : ℝ)) / ((2 * ℓ + 1).factorial : ℝ)))
    ∧ Tendsto (fun x : ℝ => sphNeumannN ℓ x * x ^ (ℓ + 1)) (𝓝[≠] 0)
      (𝓝 (-(((2 * ℓ).factorial : ℝ) / (2 ^ ℓ * (ℓ.factorial : ℝ)))))

/-- Griffiths Problem 4.10(b) and the book's degeneracy remark (p. 142): the number of values of
`m` for given ℓ is `2ℓ + 1` (Eq. 4.29), so each level has `2ℓ + 1` degenerate states. -/
theorem degeneracy_count (ℓ : ℕ) : (Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)).card = 2 * ℓ + 1 := by
  rw [Int.card_Icc]
  omega

/-! ## Problems 4.5–4.8 (angular functions, on the pages of this unit) -/

/-- Griffiths Eq. (4.28): the Legendre polynomial `P_ℓ(x) = (1/(2^ℓ ℓ!)) (d/dx)^ℓ (x² − 1)^ℓ`
(Rodrigues formula), as a real polynomial. -/
def legendrePoly (ℓ : ℕ) : Polynomial ℝ :=
  Polynomial.C (1 / (2 ^ ℓ * (ℓ.factorial : ℝ))) *
    ((Polynomial.derivative : Polynomial ℝ → Polynomial ℝ)^[ℓ] ((Polynomial.X ^ 2 - 1) ^ ℓ))

/-- Griffiths Eq. (4.28), evaluated: `P_ℓ(x)`. -/
def legendreP (ℓ : ℕ) (x : ℝ) : ℝ := (legendrePoly ℓ).eval x

/-- Griffiths Eq. (4.27) for `m ≥ 0`: `P_ℓ^m(x) = (−1)^m (1 − x²)^{m/2} (d/dx)^m P_ℓ(x)`, with
`(1 − x²)^{m/2}` written as `(√(1 − x²))^m` (valid for `|x| ≤ 1`). -/
def assocLegendrePos (ℓ m : ℕ) (x : ℝ) : ℝ :=
  (-1) ^ m * (Real.sqrt (1 - x ^ 2)) ^ m
    * ((Polynomial.derivative : Polynomial ℝ → Polynomial ℝ)^[m] (legendrePoly ℓ)).eval x

/-- Griffiths footnote 5: `P_ℓ^{−m} = (−1)^m ((ℓ−m)!/(ℓ+m)!) P_ℓ^m` for `0 ≤ m ≤ ℓ`. -/
def assocLegendreNeg (ℓ m : ℕ) (x : ℝ) : ℝ :=
  (-1) ^ m * (((ℓ - m).factorial : ℝ) / ((ℓ + m).factorial : ℝ)) * assocLegendrePos ℓ m x

/-- Griffiths Eq. (4.32) for `m ≥ 0`:
`Y_ℓ^m = √((2ℓ+1)/(4π) (ℓ−m)!/(ℓ+m)!) e^{imφ} P_ℓ^m(cos θ)`. -/
def sphHarmPos (ℓ m : ℕ) (θ φ : ℝ) : ℂ :=
  (Real.sqrt ((2 * ℓ + 1) / (4 * π) * ((ℓ - m).factorial : ℝ) / ((ℓ + m).factorial : ℝ)) : ℂ)
    * Complex.exp ((m : ℂ) * φ * Complex.I) * (assocLegendrePos ℓ m (Real.cos θ) : ℂ)

/-- Griffiths Eq. (4.32) for the negative order `−m` (`0 ≤ m ≤ ℓ`), with `P_ℓ^{−m}` from
footnote 5: `Y_ℓ^{−m} = √((2ℓ+1)/(4π) (ℓ+m)!/(ℓ−m)!) e^{−imφ} P_ℓ^{−m}(cos θ)`. -/
def sphHarmNeg (ℓ m : ℕ) (θ φ : ℝ) : ℂ :=
  (Real.sqrt ((2 * ℓ + 1) / (4 * π) * ((ℓ + m).factorial : ℝ) / ((ℓ - m).factorial : ℝ)) : ℂ)
    * Complex.exp (-(m : ℂ) * φ * Complex.I) * (assocLegendreNeg ℓ m (Real.cos θ) : ℂ)

/-- Griffiths Problem 4.6: `Y_ℓ^{−m} = (−1)^m (Y_ℓ^m)*` for `0 ≤ m ≤ ℓ`. -/
theorem problem4_6 (ℓ m : ℕ) (hm : m ≤ ℓ) (θ φ : ℝ) :
    sphHarmNeg ℓ m θ φ = (-1) ^ m * (starRingEnd ℂ) (sphHarmPos ℓ m θ φ) := by
  have key : ∀ c a : ℝ, 0 ≤ c → 0 < a → Real.sqrt (c * a⁻¹) * a = Real.sqrt (c * a) := by
    intro c a hc ha
    rw [show c * a = (c * a⁻¹) * a ^ 2 by field_simp,
      Real.sqrt_mul (show (0 : ℝ) ≤ c * a⁻¹ by positivity) (a ^ 2), Real.sqrt_sq ha.le]
  have hpos : (0 : ℝ) < ((ℓ - m).factorial : ℝ) / ((ℓ + m).factorial : ℝ) := by positivity
  have hc : (0 : ℝ) ≤ (2 * (ℓ : ℝ) + 1) / (4 * π) := by positivity
  have hsq : Real.sqrt ((2 * ℓ + 1) / (4 * π) * ((ℓ + m).factorial : ℝ) / ((ℓ - m).factorial : ℝ))
      * (((ℓ - m).factorial : ℝ) / ((ℓ + m).factorial : ℝ))
      = Real.sqrt ((2 * ℓ + 1) / (4 * π) * ((ℓ - m).factorial : ℝ) / ((ℓ + m).factorial : ℝ)) := by
    have h1 := key ((2 * (ℓ : ℝ) + 1) / (4 * π))
      (((ℓ - m).factorial : ℝ) / ((ℓ + m).factorial : ℝ)) hc hpos
    rw [inv_div] at h1
    have e1 : (2 * (ℓ : ℝ) + 1) / (4 * π) * ((ℓ + m).factorial : ℝ) / ((ℓ - m).factorial : ℝ)
        = (2 * (ℓ : ℝ) + 1) / (4 * π) * (((ℓ + m).factorial : ℝ) / ((ℓ - m).factorial : ℝ)) := by
      ring
    have e2 : (2 * (ℓ : ℝ) + 1) / (4 * π) * ((ℓ - m).factorial : ℝ) / ((ℓ + m).factorial : ℝ)
        = (2 * (ℓ : ℝ) + 1) / (4 * π) * (((ℓ - m).factorial : ℝ) / ((ℓ + m).factorial : ℝ)) := by
      ring
    rw [e1, e2]
    exact h1
  have hcx : Complex.exp (-(m : ℂ) * φ * Complex.I)
      = (starRingEnd ℂ) (Complex.exp ((m : ℂ) * φ * Complex.I)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hreal : Real.sqrt ((2 * ℓ + 1) / (4 * π) * ((ℓ + m).factorial : ℝ) / ((ℓ - m).factorial : ℝ))
      * ((-1) ^ m * (((ℓ - m).factorial : ℝ) / ((ℓ + m).factorial : ℝ))
          * assocLegendrePos ℓ m (Real.cos θ))
      = (-1) ^ m * Real.sqrt ((2 * ℓ + 1) / (4 * π) * ((ℓ - m).factorial : ℝ)
          / ((ℓ + m).factorial : ℝ)) * assocLegendrePos ℓ m (Real.cos θ) := by
    rw [← hsq]
    ring
  have hC := congrArg (fun r : ℝ => (r : ℂ)) hreal
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_natCast] at hC
  unfold sphHarmNeg sphHarmPos assocLegendreNeg
  rw [hcx]
  simp only [map_mul, map_pow, map_neg, map_one, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_natCast]
  linear_combination (starRingEnd ℂ (Complex.exp ((m : ℂ) * φ * Complex.I))) * hC

/-! ### Problem 4.5: the θ equation for ℓ = m = 0 -/

/-- Griffiths Eq. (4.25): the θ equation
`sin θ · d/dθ(sin θ · dΘ/dθ) + [ℓ(ℓ+1) sin²θ − m²] Θ = 0`, at the point `θ`. -/
def thetaEquation (ℓ : ℕ) (m : ℝ) (Θ : ℝ → ℝ) (θ : ℝ) : Prop :=
  sin θ * deriv (fun t => sin t * deriv Θ t) θ
    + ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * sin θ ^ 2 - m ^ 2) * Θ θ = 0

/-- Griffiths Problem 4.5: `Θ(θ) = A ln tan(θ/2)` satisfies the θ equation (4.25) for ℓ = m = 0
at every `θ ∈ (0, π)`. -/
theorem problem4_5 (A : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) :
    thetaEquation 0 0 (fun t => A * Real.log (Real.tan (t / 2))) θ := by
  have hd : ∀ t ∈ Ioo 0 π,
      HasDerivAt (fun t => A * Real.log (Real.tan (t / 2))) (A / sin t) t := by
    intro t ht
    have hs : 0 < sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    have hc : 0 < cos (t / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
    have htan : Real.tan (t / 2) ≠ 0 := by
      rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hs.ne' hc.ne'
    have h1 : HasDerivAt (fun y => Real.tan (y / 2)) (1 / cos (t / 2) ^ 2 * (1 / 2)) t := by
      have := (Real.hasDerivAt_tan hc.ne').comp t ((hasDerivAt_id t).div_const 2)
      convert this using 1
      ext y
      simp
    have h2 := (h1.log htan).const_mul A
    convert h2 using 1
    have hst : sin t = 2 * sin (t / 2) * cos (t / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    rw [Real.tan_eq_sin_div_cos, hst]
    field_simp
  have hF : (fun t => sin t * deriv (fun t => A * Real.log (Real.tan (t / 2))) t)
      =ᶠ[𝓝 θ] fun _ => A := by
    filter_upwards [Ioo_mem_nhds hθ0 hθπ] with t ht
    rw [(hd t ht).deriv]
    have hst : sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    field_simp
  unfold thetaEquation
  rw [hF.deriv_eq, deriv_const]
  simp

/-- Griffiths Problem 4.5 (why the second solution is unacceptable): for `A > 0`,
`A ln tan(θ/2) → −∞` as `θ → 0⁺` (and by symmetry it blows up at `θ = π`), so it is not
bounded, hence not a physical solution. -/
theorem problem4_5_unbounded {A : ℝ} (hA : 0 < A) :
    Tendsto (fun θ : ℝ => A * Real.log (Real.tan (θ / 2))) (𝓝[>] 0) atBot := by
  have h0 : Tendsto (fun θ : ℝ => Real.tan (θ / 2)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun θ : ℝ => Real.sin (θ / 2) / Real.cos (θ / 2)) 0 := by
      apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · simp
    have := hc.tendsto
    simpa [Real.tan_eq_sin_div_cos] using this
  have h1 : Tendsto (fun θ : ℝ => Real.tan (θ / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    have hs : 0 < sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    have hc : 0 < cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos hs hc
  exact (Real.tendsto_log_nhdsGT_zero.comp h1).const_mul_atBot hA

/-! ### Table 4.2 and Problem 4.7: Y_3^2 -/

/-- `(x² − 1)³ = x⁶ − 3x⁴ + 3x² − 1` as polynomials. -/
lemma sq_cube_expand_aux : ((Polynomial.X ^ 2 - 1 : Polynomial ℝ)) ^ 3
    = Polynomial.X ^ 6 - Polynomial.C 3 * Polynomial.X ^ 4 + Polynomial.C 3 * Polynomial.X ^ 2 - 1 := by
  simp only [map_ofNat]
  ring

/-- The Legendre polynomial `P_3(x) = (5x³ − 3x)/2` (Table 4.1), from the Rodrigues formula. -/
lemma legendreP_three_eval (x : ℝ) : legendreP 3 x = (5 * x ^ 3 - 3 * x) / 2 := by
  unfold legendreP legendrePoly
  rw [sq_cube_expand_aux]
  simp [Function.iterate_succ_apply', Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_X_pow, Polynomial.derivative_C, Polynomial.derivative_mul]
  norm_num
  ring

/-- `(d/dx)² P_3 = 15 x`. -/
lemma legendrePoly_three_deriv_two_eval (x : ℝ) :
    ((Polynomial.derivative : Polynomial ℝ → Polynomial ℝ)^[2] (legendrePoly 3)).eval x = 15 * x := by
  unfold legendrePoly
  rw [sq_cube_expand_aux]
  simp [Function.iterate_succ_apply', Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_X_pow, Polynomial.derivative_C, Polynomial.derivative_mul]
  norm_num
  ring

/-- Griffiths Table 4.2: `P_3^2(cos θ) = 3·5 sin²θ cos θ = 15 (1 − x²) x` with `x = cos θ`. -/
lemma assocLegendrePos_three_two (x : ℝ) (hx : x ^ 2 ≤ 1) :
    assocLegendrePos 3 2 x = 15 * (1 - x ^ 2) * x := by
  unfold assocLegendrePos
  rw [legendrePoly_three_deriv_two_eval, Real.sq_sqrt (by linarith)]
  ring

/-- Griffiths Table 4.3 and Problem 4.7: `Y_3^2(θ, φ) = √(105/(32π)) sin²θ cos θ e^{2iφ}`. -/
theorem sphHarmPos_three_two (θ φ : ℝ) :
    sphHarmPos 3 2 θ φ
      = ((Real.sqrt (105 / (32 * π)) * (sin θ ^ 2 * cos θ) : ℝ) : ℂ)
        * Complex.exp (2 * (φ : ℂ) * Complex.I) := by
  have hcos2 : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  have hpre : Real.sqrt ((2 * ((3 : ℕ) : ℝ) + 1) / (4 * π) * (((3 - 2).factorial : ℕ) : ℝ)
      / (((3 + 2).factorial : ℕ) : ℝ)) = Real.sqrt (7 / (480 * π)) := by
    congr 1
    norm_num [Nat.factorial]
    field_simp
    ring
  have h15 : Real.sqrt (7 / (480 * π)) * 15 = Real.sqrt (105 / (32 * π)) := by
    rw [show (15 : ℝ) = Real.sqrt 225 by
      rw [show (225 : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  have hreal : Real.sqrt ((2 * ((3 : ℕ) : ℝ) + 1) / (4 * π) * (((3 - 2).factorial : ℕ) : ℝ)
      / (((3 + 2).factorial : ℕ) : ℝ)) * (15 * (1 - Real.cos θ ^ 2) * Real.cos θ)
      = Real.sqrt (105 / (32 * π)) * (sin θ ^ 2 * cos θ) := by
    rw [hpre, Real.sin_sq, ← h15]
    ring
  have hcomplex : ((Real.sqrt ((2 * ((3 : ℕ) : ℝ) + 1) / (4 * π) * (((3 - 2).factorial : ℕ) : ℝ)
      / (((3 + 2).factorial : ℕ) : ℝ)) : ℝ) : ℂ) * ((15 * (1 - Real.cos θ ^ 2) * Real.cos θ : ℝ) : ℂ)
      = ((Real.sqrt (105 / (32 * π)) * (sin θ ^ 2 * cos θ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hreal]
  unfold sphHarmPos
  rw [assocLegendrePos_three_two (Real.cos θ) hcos2]
  simp only [Nat.cast_ofNat] at hcomplex ⊢
  linear_combination (Complex.exp (2 * (φ : ℂ) * Complex.I)) * hcomplex

/-- Auxiliary: `d/dq exp(2 i q)` for real `q`. -/
lemma hasDerivAt_expTwo (p : ℝ) :
    HasDerivAt (fun q : ℝ => Complex.exp (2 * (q : ℂ) * Complex.I))
      (Complex.exp (2 * (p : ℂ) * Complex.I) * (2 * Complex.I)) p := by
  have h1 : HasDerivAt (fun q : ℝ => 2 * (q : ℂ) * Complex.I) (2 * Complex.I) p := by
    have h := (((hasDerivAt_id p).ofReal_comp).const_mul (2 : ℂ)).mul_const Complex.I
    simpa using h
  exact h1.cexp

/-- Griffiths Problem 4.7: `Y_3^2` satisfies the angular equation (4.18),
`sin θ ∂_θ(sin θ ∂_θ Y) + ∂²_φ Y = −ℓ(ℓ+1) sin²θ Y` with `ℓ = 3`
(`−ℓ(ℓ+1) = −12`). -/
theorem Y32_angular_eq (θ φ : ℝ) :
    sin θ * deriv (fun t => sin t * deriv (fun s => sphHarmPos 3 2 s φ) t) θ
      + deriv (deriv (fun p => sphHarmPos 3 2 θ p)) φ
      = -12 * (sin θ : ℂ) ^ 2 * sphHarmPos 3 2 θ φ := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.sqrt (105 / (32 * π)) := ⟨_, rfl⟩
  have hY : ∀ s p : ℝ, sphHarmPos 3 2 s p
      = ((K * (sin s ^ 2 * cos s) : ℝ) : ℂ) * Complex.exp (2 * (p : ℂ) * Complex.I) := by
    intro s p
    rw [sphHarmPos_three_two, hK]
  simp only [hY]
  -- the θ-part F(t) = K sin²t cos t and its derivative
  have hF : ∀ t : ℝ, HasDerivAt (fun s : ℝ => K * (sin s ^ 2 * cos s))
      (K * (2 * sin t * cos t ^ 2 - sin t ^ 3)) t := by
    intro t
    have h1 := (((Real.hasDerivAt_sin t).pow 2).mul (Real.hasDerivAt_cos t)).const_mul K
    convert h1 using 1
    simp only [Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, Nat.add_one_sub_one]
    ring
  have hG : ∀ t : ℝ, HasDerivAt (fun s : ℝ => sin s * (K * (2 * sin s * cos s ^ 2 - sin s ^ 3)))
      (K * (4 * sin t * cos t ^ 3 - 8 * sin t ^ 3 * cos t)) t := by
    intro t
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    have hA : HasDerivAt (fun s : ℝ => 2 * sin s * cos s ^ 2 - sin s ^ 3)
        (2 * cos t * cos t ^ 2 + 2 * sin t * (2 * cos t * (-sin t)) - 3 * sin t ^ 2 * cos t) t := by
      have h1 := ((hs.const_mul 2).mul (hc.pow 2))
      have h2 := h1.sub (hs.pow 3)
      convert h2 using 1
      simp only [Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have h := hs.mul (hA.const_mul K)
    convert h using 1
    ring
  have hfun1 : ∀ t : ℝ, deriv (fun s => ((K * (sin s ^ 2 * cos s) : ℝ) : ℂ)
      * Complex.exp (2 * (φ : ℂ) * Complex.I)) t
      = ((K * (2 * sin t * cos t ^ 2 - sin t ^ 3) : ℝ) : ℂ) * Complex.exp (2 * (φ : ℂ) * Complex.I) := by
    intro t
    have h := ((hF t).ofReal_comp).mul_const (Complex.exp (2 * (φ : ℂ) * Complex.I))
    exact h.deriv
  have hB : (fun t : ℝ => (sin t : ℂ) * deriv (fun s => ((K * (sin s ^ 2 * cos s) : ℝ) : ℂ)
      * Complex.exp (2 * (φ : ℂ) * Complex.I)) t)
      = fun t => ((sin t * (K * (2 * sin t * cos t ^ 2 - sin t ^ 3)) : ℝ) : ℂ)
          * Complex.exp (2 * (φ : ℂ) * Complex.I) := by
    funext t
    rw [hfun1 t]
    push_cast
    ring
  have hC : deriv (fun t : ℝ => ((sin t * (K * (2 * sin t * cos t ^ 2 - sin t ^ 3)) : ℝ) : ℂ)
      * Complex.exp (2 * (φ : ℂ) * Complex.I)) θ
      = ((K * (4 * sin θ * cos θ ^ 3 - 8 * sin θ ^ 3 * cos θ) : ℝ) : ℂ)
          * Complex.exp (2 * (φ : ℂ) * Complex.I) :=
    (((hG θ).ofReal_comp).mul_const _).deriv
  have hφ1 : deriv (fun p : ℝ => ((K * (sin θ ^ 2 * cos θ) : ℝ) : ℂ)
      * Complex.exp (2 * (p : ℂ) * Complex.I))
      = fun p : ℝ => ((K * (sin θ ^ 2 * cos θ) : ℝ) : ℂ)
          * (Complex.exp (2 * (p : ℂ) * Complex.I) * (2 * Complex.I)) := by
    funext p
    exact ((hasDerivAt_expTwo p).const_mul _).deriv
  have hφ2 : deriv (fun p : ℝ => ((K * (sin θ ^ 2 * cos θ) : ℝ) : ℂ)
      * (Complex.exp (2 * (p : ℂ) * Complex.I) * (2 * Complex.I))) φ
      = ((K * (sin θ ^ 2 * cos θ) : ℝ) : ℂ)
          * ((Complex.exp (2 * (φ : ℂ) * Complex.I) * (2 * Complex.I)) * (2 * Complex.I)) :=
    (((hasDerivAt_expTwo φ).mul_const (2 * Complex.I)).const_mul _).deriv
  rw [hB, hC, hφ1, hφ2]
  push_cast
  have hs : Complex.sin (θ : ℂ) ^ 2 + Complex.cos (θ : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos]
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  linear_combination (4 * (K : ℂ) * Complex.exp (2 * (φ : ℂ) * Complex.I)
    * Complex.sin (θ : ℂ) ^ 2 * Complex.cos (θ : ℂ)) * hs
    + (4 * (K : ℂ) * Complex.exp (2 * (φ : ℂ) * Complex.I)
    * Complex.sin (θ : ℂ) ^ 2 * Complex.cos (θ : ℂ)) * Complex.I_sq

/-! ### Problem 4.8: orthonormality of the Legendre polynomials -/

/-- Griffiths Eq. (4.34) for all ℓ, ℓ' (statement only: the general proof is by repeated
integration by parts from the Rodrigues formula, which is not formalised here). -/
def legendreOrthonormality_statement : Prop :=
  ∀ ℓ ℓ' : ℕ, ∫ x in (-1 : ℝ)..1, legendreP ℓ x * legendreP ℓ' x
    = if ℓ = ℓ' then 2 / (2 * (ℓ : ℝ) + 1) else 0

/-- `P_0 = 1` (Table 4.1). -/
lemma legendreP_zero (x : ℝ) : legendreP 0 x = 1 := by
  simp [legendreP, legendrePoly]

/-- `P_1 = x` (Table 4.1). -/
lemma legendreP_one (x : ℝ) : legendreP 1 x = x := by
  unfold legendreP legendrePoly
  simp [Polynomial.derivative_pow]

/-- Griffiths Problem 4.8, the cases ℓ = ℓ' = 0 and ℓ = ℓ' = 1 and ℓ = 0, ℓ' = 1 (proved special
cases of Eq. 4.34): `∫₋₁¹ P_0² = 2`, `∫₋₁¹ P_1² = 2/3`, `∫₋₁¹ P_0 P_1 = 0`. -/
theorem problem4_8_special :
    (∫ x in (-1 : ℝ)..1, legendreP 0 x * legendreP 0 x = 2)
    ∧ (∫ x in (-1 : ℝ)..1, legendreP 1 x * legendreP 1 x = 2 / 3)
    ∧ (∫ x in (-1 : ℝ)..1, legendreP 0 x * legendreP 1 x = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [legendreP_zero, mul_one]
    norm_num
  · simp only [legendreP_one]
    rw [show (fun x : ℝ => x * x) = fun x => x ^ 2 from funext fun x => (sq x).symm]
    rw [integral_pow]
    norm_num
  · simp only [legendreP_zero, legendreP_one, one_mul]
    rw [integral_id]
    norm_num

/-! ### Problem 4.7 (general ℓ, statement only) and footnote 12 (radial nodes) -/

/-- Griffiths Problem 4.7, general ℓ (statement only: needs the ℓ-th derivative of the
Rodrigues polynomial, `(d/dx)^ℓ P_ℓ = (2ℓ)!/(2^ℓ ℓ!)`, for all ℓ). For `θ ∈ [0, π]`:
`Y_ℓ^ℓ = (−1)^ℓ/(2^ℓ ℓ!) √((2ℓ+1)!/(4π)) sin^ℓθ e^{iℓφ}`. -/
def sphHarm_ell_ell_statement : Prop :=
  ∀ (ℓ : ℕ) (θ φ : ℝ), θ ∈ Icc 0 π →
    sphHarmPos ℓ ℓ θ φ
      = ((((-1 : ℝ)) ^ ℓ / (2 ^ ℓ * (ℓ.factorial : ℝ))
          * Real.sqrt (((2 * ℓ + 1).factorial : ℝ) / (4 * π)) * sin θ ^ ℓ : ℝ) : ℂ)
        * Complex.exp ((ℓ : ℂ) * (φ : ℂ) * Complex.I)

/-- Griffiths footnote 12: the wave function `u_N0` of the infinite well has exactly `N − 1`
radial nodes in `0 < r < a`, at `r = n a / N` for `n = 1, …, N − 1`. -/
theorem uN0_radial_nodes {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) :
    {r : ℝ | r ∈ Ioo 0 a ∧ uN0 a N r = 0}.ncard = N - 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have hset : {r : ℝ | r ∈ Ioo 0 a ∧ uN0 a N r = 0}
      = ↑((Finset.Ico 1 N).image (fun n : ℕ => (n : ℝ) * a / N)) := by
    ext r
    simp only [Set.mem_setOf_eq, Finset.coe_image, Finset.coe_Ico, Set.mem_image, Set.mem_Ico]
    constructor
    · rintro ⟨⟨hr0, hra⟩, hu⟩
      have hle : r ≤ a := hra.le
      simp only [uN0, if_pos hle] at hu
      have hsin : Real.sin (N * π * r / a) = 0 := by
        rcases mul_eq_zero.mp hu with h | h
        · exfalso
          have : (0 : ℝ) < Real.sqrt (2 / a) := Real.sqrt_pos.mpr (by positivity)
          linarith
        · exact h
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      -- k π = N π r / a  ⇒  k = N r / a  (cancel π)
      have hk' : (k : ℝ) = N * r / a := by
        have e : (k : ℝ) * π = π * (N * r / a) := by
          rw [hk]; ring
        apply mul_right_cancel₀ Real.pi_pos.ne'
        linarith [e]
      have hk0 : (0 : ℝ) < k := by
        have : (0 : ℝ) < N * r / a := by positivity
        linarith
      have hkN : (k : ℝ) < N := by
        rw [hk', div_lt_iff₀ ha]
        nlinarith
      have hk0' : 0 < k := by exact_mod_cast hk0
      have hkN' : k < (N : ℤ) := by exact_mod_cast hkN
      refine ⟨k.toNat, ⟨by omega, by omega⟩, ?_⟩
      have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0'.le
        exact_mod_cast this
      rw [hcast, hk']
      field_simp
    · rintro ⟨n, ⟨hn1, hnN⟩, rfl⟩
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hnN' : (n : ℝ) < N := by exact_mod_cast hnN
      have hna : 0 < (n : ℝ) * a / N := by positivity
      refine ⟨⟨hna, ?_⟩, ?_⟩
      · rw [div_lt_iff₀ hNr]
        nlinarith
      · have hle : (n : ℝ) * a / N ≤ a := by
          rw [div_le_iff₀ hNr]
          nlinarith
        simp only [uN0, if_pos hle]
        have : (N : ℝ) * π * ((n : ℝ) * a / N) / a = (n : ℝ) * π := by
          field_simp
        rw [this, Real.sin_nat_mul_pi]
        simp
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective]
  · simp
  · intro m1 m2 h
    have hpos : (0 : ℝ) < a / N := by positivity
    have : ((m1 : ℝ) * a / N) = ((m2 : ℝ) * a / N) := h
    have h2 : (m1 : ℝ) = m2 := by
      have := this
      field_simp at this
      nlinarith
    exact_mod_cast h2

/-! ### Table 4.4: small-x behaviour of j_0 and j_1 -/

/-- Table 4.4: `j_0(x) → 1` as `x → 0`, i.e. `j_0(x) ≈ 1`. -/
theorem sphBesselJ_zero_tendsto : Tendsto (fun x : ℝ => sphBesselJ 0 x) (𝓝[≠] 0) (𝓝 1) := by
  have h := Real.tendsto_sin_div_nhdsNE_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [sphBesselJ_zero]

/-- Sandwich bound for `(sin x − x cos x)/x³ − 1/3`, for `|x| ≤ 1`, `x ≠ 0`, using the Taylor
bounds `|sin x − (x − x³/6)| ≤ |x|⁵/100` and `|cos x − (1 − x²/2)| ≤ |x|⁴·5/96`. -/
lemma j1_div_bound {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| ≤ 1) :
    |(sin x - x * cos x) / x ^ 3 - 1 / 3| ≤ (1 / 100 + 5 / 96) * x ^ 2 := by
  have hA := Real.sin_bound hx1
  have hB := Real.cos_bound hx1
  have hid : (sin x - x * cos x) / x ^ 3 - 1 / 3
      = ((sin x - (x - x ^ 3 / 6)) - x * (cos x - (1 - x ^ 2 / 2))) / x ^ 3 := by
    field_simp
    ring
  have hax : 0 < |x| ^ 3 := by positivity
  have hnum : |(sin x - (x - x ^ 3 / 6)) - x * (cos x - (1 - x ^ 2 / 2))|
      ≤ |x| ^ 5 / 100 + |x| * (|x| ^ 4 * (5 / 96)) := by
    calc _ ≤ |sin x - (x - x ^ 3 / 6)| + |x * (cos x - (1 - x ^ 2 / 2))| := abs_sub _ _
      _ = |sin x - (x - x ^ 3 / 6)| + |x| * |cos x - (1 - x ^ 2 / 2)| := by rw [abs_mul]
      _ ≤ _ := add_le_add hA (mul_le_mul_of_nonneg_left hB (abs_nonneg x))
  have hpoly : |x| ^ 5 / 100 + |x| * (|x| ^ 4 * (5 / 96)) = (1 / 100 + 5 / 96) * x ^ 2 * |x| ^ 3 := by
    rw [← sq_abs x]
    ring
  rw [hid, abs_div, abs_pow, div_le_iff₀ hax]
  linarith [hnum, hpoly]

/-- Table 4.4: `j_1(x) ≈ x/3` as `x → 0`, i.e. `j_1(x)/x → 1/3`. -/
theorem sphBesselJ_one_div_tendsto :
    Tendsto (fun x : ℝ => sphBesselJ 1 x / x) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
  have hbound : Tendsto (fun x : ℝ => (1 / 100 + 5 / 96 : ℝ) * x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => (1 / 100 + 5 / 96 : ℝ) * x ^ 2) := by fun_prop
    have h0 : Tendsto (fun x : ℝ => (1 / 100 + 5 / 96 : ℝ) * x ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using hc.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), |x| ≤ 1 := by
    have h := (continuous_abs.tendsto (0 : ℝ))
    rw [abs_zero] at h
    exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun x hx => hx.le
  have hlim : Tendsto (fun x : ℝ => (sin x - x * cos x) / x ^ 3 - 1 / 3) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with x hx1 hx0
    rw [Real.norm_eq_abs]
    exact j1_div_bound hx0 hx1
  have h2 : Tendsto (fun x : ℝ => (sin x - x * cos x) / x ^ 3) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
    simpa using hlim.add_const (1 / 3 : ℝ)
  refine (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  rw [sphBesselJ_one hx0]
  field_simp

/-! ### Table 4.4 and Eq. (4.46): small-x behaviour of n_0 (sign erratum) and j_2 -/

/-- Griffiths Eq. (4.46) and Table 4.4, ℓ = 0: `x · n_0(x) → −1` as `x → 0`, i.e. `n_0(x) ≈ −1/x`
(from `n_0(x) = −cos x / x`). -/
theorem sphNeumannN_zero_small_x :
    Tendsto (fun x : ℝ => x * sphNeumannN 0 x) (𝓝[≠] 0) (𝓝 (-1)) := by
  have h : Tendsto (fun x : ℝ => -cos x) (𝓝 0) (𝓝 (-1)) := by
    simpa using (Real.continuous_cos.tendsto 0).neg
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  rw [sphNeumannN_zero]
  field_simp

/-- ERRATUM CANDIDATE: Griffiths p. 140 prints the small-x approximation `n_0(x) ≈ 1/x`
(with a plus sign). Eq. (4.46), `n_0(x) = −cos x / x`, and the general Table 4.4 law
`n_ℓ → −(2ℓ)!/(2^ℓ ℓ!) · 1/x^{ℓ+1}` (which gives −1/x for ℓ = 0) both show the correct
approximation is `n_0(x) ≈ −1/x`. Formalised as: `x · n_0(x)` cannot tend to `+1`. -/
theorem sphNeumannN_zero_printed_sign_false :
    ¬ Tendsto (fun x : ℝ => x * sphNeumannN 0 x) (𝓝[≠] 0) (𝓝 1) := by
  intro h
  have h' := tendsto_nhds_unique h sphNeumannN_zero_small_x
  norm_num at h'

/-- Griffiths Table 4.4, ℓ = 2 (statement only): `j_2(x) ≈ x²/15` for small `x`, i.e.
`j_2(x)/x² → 1/15`. The general-ℓ statement is `smallX_asymptotics_statement`. Proof needs the
`x⁵` Taylor coefficients of `sin` and `cos`, which Mathlib's `sin_bound` (error `|x|⁵/100`) is too
crude to give. -/
def sphBesselJ_two_small_x_statement : Prop :=
  Tendsto (fun x : ℝ => sphBesselJ 2 x / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 15))

/-- Griffiths Eq. (4.51), ℓ = 0 (radial part only): with `k = Nπ/a` (Eq. 4.49, `β_{N0} = Nπ`),
`r · R(r) = A j_0(k r) · r = A (a/(Nπ)) sin(Nπ r/a)`, which vanishes at `r = a`. -/
theorem eq451_l0_radial {N : ℕ} {a A : ℝ} (ha : 0 < a) (hN : 1 ≤ N) (r : ℝ) (hr : r ≠ 0) :
    r * (A * sphBesselJ 0 (N * π * r / a)) = A * (a / (N * π)) * sin (N * π * r / a) := by
  have hNp : (N : ℝ) * π ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have hx : N * π * r / a ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have := Real.pi_pos
    positivity
  rw [sphBesselJ_zero]
  field_simp

end Griffiths.Ch4
