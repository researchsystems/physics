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

end Griffiths.Ch4
