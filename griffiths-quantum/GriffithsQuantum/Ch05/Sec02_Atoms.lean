import Mathlib

/-!
# Griffiths & Schroeter §5.2 "Atoms" (book pp. 209–216, PDF pp. 217–224)

Formalised content:

* §5.2 opening: the Hamiltonian of a neutral atom with `N` electrons (Eq. 5.36) and the
  time-independent Schrödinger equation `Ĥψ = Eψ` (Eq. 5.37), with the electron permutation
  calculus needed for Problem 5.12 (symmetrization / antisymmetrization of solutions, and the
  impossibility of a completely antisymmetric spin state for more than two spin-½ electrons).
* §5.2.1 Helium: the helium Hamiltonian (Eq. 5.38), the separable approximation (Eq. 5.39), the
  energies (Eq. 5.40), the product ground state (Eq. 5.41), its energy (Eq. 5.42), the excited
  product states (Eq. 5.43), Problems 5.13, 5.15 and 5.16.
* §5.2.2 The periodic table: the triangle rule for total angular momentum and Hund's rules
  (Problems 5.17(b), 5.18(c)), and the ground state of dysprosium (Problem 5.19).

Conventions. Electron positions are `Fin N → E3` with `E3 = EuclideanSpace ℝ (Fin 3)`; the
nucleus sits at the origin. Physical constants are real parameters: `Z` (nuclear charge),
`k = e²/(4πε₀)`, `a` (Bohr radius). Energies are in electron volts.

Permutations act on wave functions by relabelling the electrons, `(ψ ∘ σ)(r₁,…,r_N) =
ψ(r_{σ(1)},…,r_{σ(N)})`. The kinetic operator `T̂ = −(ħ²/2m)∑ⱼ∇ⱼ²` enters the atomic equation only through an
abstract linear map `T`, which is assumed to commute with relabelling of the electrons
(`PermCommutes T`) when permutation symmetry is used. Its explicit Laplacian form is not
constructed. The radial hydrogenic equation is verified for an explicit `s`-state.

Not formalised (recorded in the coverage report): Figure 5.1 (experimental level diagram),
discursive questions (Problems 5.14, 5.18(a)), the Table 5.1 configurations (Problem 5.17(a)),
the "suggest a configuration" part of 5.19, and the six-dimensional integral of Problem 5.15(a),
which is stated (with `0 < a`) but not evaluated.
-/

noncomputable section

open Real Finset MeasureTheory

namespace Griffiths.Ch5

/-- Three-dimensional position vectors. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Electron permutations (Problem 5.12) -/

/-- Relabelling of `N` electron positions: `(permArg σ r) i = r (σ i)`. -/
def permArg {X : Type*} {N : ℕ} (σ : Equiv.Perm (Fin N)) (r : Fin N → X) : Fin N → X :=
  fun i => r (σ i)

/-- The sign of a permutation as a complex number, `sgn σ = ±1`. -/
def sgnC {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ)

lemma sgnC_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) : sgnC (σ * τ) = sgnC σ * sgnC τ := by
  unfold sgnC
  simp [Equiv.Perm.sign_mul]

lemma sgnC_swap {N : ℕ} {i j : Fin N} (hij : i ≠ j) : sgnC (Equiv.swap i j) = -1 := by
  unfold sgnC
  simp [Equiv.Perm.sign_swap hij]

/-- Antisymmetrizer (Problem 5.12(a)): `(Aψ)(r) = ∑_σ sgn(σ) ψ(r_{σ(1)},…,r_{σ(N)})`. -/
def antisymmetrize {X : Type*} {N : ℕ} (ψ : (Fin N → X) → ℂ) : (Fin N → X) → ℂ :=
  fun r => ∑ σ : Equiv.Perm (Fin N), sgnC σ * ψ (permArg σ r)

/-- Symmetrizer (Problem 5.12(a)): `(Sψ)(r) = ∑_σ ψ(r_{σ(1)},…,r_{σ(N)})`. -/
def symmetrize {X : Type*} {N : ℕ} (ψ : (Fin N → X) → ℂ) : (Fin N → X) → ℂ :=
  fun r => ∑ σ : Equiv.Perm (Fin N), ψ (permArg σ r)

/-- Griffiths Problem 5.12(a), first part: if `ψ` is symmetric under exchange of two
arguments `i ≠ j` (for instance `r₁ ↔ r₂`), then its completely antisymmetric combination
vanishes identically. -/
theorem antisymmetrize_eq_zero_of_swap_sym {X : Type*} {N : ℕ} (ψ : (Fin N → X) → ℂ)
    (i j : Fin N) (hij : i ≠ j)
    (hsym : ∀ r : Fin N → X, ψ (permArg (Equiv.swap i j) r) = ψ r) :
    antisymmetrize ψ = 0 := by
  funext r
  have hperm : ∀ σ : Equiv.Perm (Fin N),
      ψ (permArg (σ * Equiv.swap i j) r) = ψ (permArg σ r) := by
    intro σ
    have h : permArg (σ * Equiv.swap i j) r = permArg (Equiv.swap i j) (permArg σ r) := by
      funext k; rfl
    rw [h, hsym]
  set f : Equiv.Perm (Fin N) → ℂ := fun σ => sgnC σ * ψ (permArg σ r) with hf
  have hfl : ∀ σ, f (σ * Equiv.swap i j) = -f σ := by
    intro σ
    simp only [hf]
    rw [sgnC_mul, hperm σ, sgnC_swap hij]
    ring
  have hsum : ∑ σ, f (σ * Equiv.swap i j) = ∑ σ, f σ :=
    Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) f
  have h1 : ∑ σ, f σ = -∑ σ, f σ := by
    calc ∑ σ, f σ = ∑ σ, f (σ * Equiv.swap i j) := hsum.symm
      _ = -∑ σ, f σ := by simp [hfl]
  have h2 : (2 : ℂ) * ∑ σ, f σ = 0 := by linear_combination h1
  have h3 : ∑ σ, f σ = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
  simpa [antisymmetrize, hf] using h3

/-- Problem 5.12(a): the antisymmetrization of an eigenfunction of a permutation-invariant
Hamiltonian `H` is again an eigenfunction with the same energy (or vanishes).
Hypothesis `hcomm`: `H` commutes with relabelling of the electrons. -/
theorem antisymmetrize_eigen {X : Type*} {N : ℕ}
    (H : ((Fin N → X) → ℂ) →ₗ[ℂ] ((Fin N → X) → ℂ))
    (hcomm : ∀ (σ : Equiv.Perm (Fin N)) (f : (Fin N → X) → ℂ),
      H (fun r => f (permArg σ r)) = fun r => H f (permArg σ r))
    (ψ : (Fin N → X) → ℂ) (E : ℂ) (hψ : H ψ = E • ψ) :
    H (antisymmetrize ψ) = E • antisymmetrize ψ := by
  have hA : antisymmetrize ψ
      = ∑ σ : Equiv.Perm (Fin N), sgnC σ • (fun r => ψ (permArg σ r)) := by
    funext r
    simp [antisymmetrize, Finset.sum_apply]
  have hc : ∀ σ : Equiv.Perm (Fin N),
      H (fun r => ψ (permArg σ r)) = fun r => E * ψ (permArg σ r) := by
    intro σ
    rw [hcomm σ ψ, hψ]
    funext r
    simp
  rw [hA, map_sum]
  simp only [map_smul, hc]
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- Problem 5.12(a): the symmetrization of an eigenfunction is an eigenfunction (or vanishes). -/
theorem symmetrize_eigen {X : Type*} {N : ℕ}
    (H : ((Fin N → X) → ℂ) →ₗ[ℂ] ((Fin N → X) → ℂ))
    (hcomm : ∀ (σ : Equiv.Perm (Fin N)) (f : (Fin N → X) → ℂ),
      H (fun r => f (permArg σ r)) = fun r => H f (permArg σ r))
    (ψ : (Fin N → X) → ℂ) (E : ℂ) (hψ : H ψ = E • ψ) :
    H (symmetrize ψ) = E • symmetrize ψ := by
  have hS : symmetrize ψ = ∑ σ : Equiv.Perm (Fin N), (fun r => ψ (permArg σ r)) := by
    funext r
    simp [symmetrize, Finset.sum_apply]
  have hc : ∀ σ : Equiv.Perm (Fin N),
      H (fun r => ψ (permArg σ r)) = fun r => E * ψ (permArg σ r) := by
    intro σ
    rw [hcomm σ ψ, hψ]
    funext r
    simp
  rw [hS, map_sum]
  simp only [hc]
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Griffiths Problem 5.12(b): for `N > 2` spin-½ electrons (spin values `Fin 2`), a
completely antisymmetric spin state `χ` vanishes identically. Pigeonhole: among any three
electrons two have the same spin, and exchanging those two leaves the spin configuration
unchanged while flipping the sign of `χ`. -/
theorem spin_antisym_eq_zero {N : ℕ} (hN : 2 < N) (χ : (Fin N → Fin 2) → ℂ)
    (hχ : ∀ (σ : Equiv.Perm (Fin N)) (s : Fin N → Fin 2),
      χ (permArg σ s) = sgnC σ * χ s) :
    ∀ s, χ s = 0 := by
  intro s
  have hpig : ∃ i j : Fin N, i ≠ j ∧ s i = s j := by
    let a : Fin N := ⟨0, by omega⟩
    let b : Fin N := ⟨1, by omega⟩
    let c : Fin N := ⟨2, by omega⟩
    have key : ∀ x y z : Fin 2, x = y ∨ x = z ∨ y = z := by decide
    rcases key (s a) (s b) (s c) with h | h | h
    · exact ⟨a, b, by simp [a, b, Fin.ext_iff], h⟩
    · exact ⟨a, c, by simp [a, c, Fin.ext_iff], h⟩
    · exact ⟨b, c, by simp [b, c, Fin.ext_iff], h⟩
  obtain ⟨i, j, hij, hsij⟩ := hpig
  have hsτ : permArg (Equiv.swap i j) s = s := by
    funext k
    simp only [permArg]
    by_cases hk : k = i
    · subst hk; simp [hsij]
    · by_cases hk' : k = j
      · subst hk'; simp [hsij]
      · simp [Equiv.swap_apply_of_ne_of_ne hk hk']
  have h := hχ (Equiv.swap i j) s
  rw [hsτ, sgnC_swap hij] at h
  have h2 : (2 : ℂ) * χ s = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### The atomic Hamiltonian (Eqs. 5.36, 5.37) -/

/-- Griffiths Eq. (5.36): the potential-energy part of the atomic Hamiltonian,
`∑ⱼ (−Z k / rⱼ) + (1/2) ∑_{j≠l} k / |rⱼ − rₗ|`, with `k = e²/(4πε₀)`. The kinetic part
`∑ⱼ −(ħ²/2m)∇ⱼ²` is the abstract operator `T` in `SolvesAtomSE`. -/
def atomPotential {N : ℕ} (Z k : ℝ) (r : Fin N → E3) : ℝ :=
  ∑ j, (-(Z * k) / ‖r j‖) +
    (1 / 2) * ∑ j, ∑ l, (if j = l then (0 : ℝ) else k / ‖r j - r l‖)

/-- Griffiths Eq. (5.37): `Ĥψ = Eψ` for the atomic Hamiltonian `Ĥ = T̂ + V̂` (Eq. 5.36), with
`T̂` the kinetic operator given as an abstract linear map `T` (to be `−(ħ²/2m)∑ⱼ∇ⱼ²`; see
`PermCommutes` for the property of `T` used in Problem 5.12(a)) and `V̂` multiplication by
`atomPotential`. -/
def SolvesAtomSE {N : ℕ} (T : ((Fin N → E3) → ℂ) →ₗ[ℂ] ((Fin N → E3) → ℂ)) (Z k : ℝ)
    (E : ℂ) (ψ : (Fin N → E3) → ℂ) : Prop :=
  ∀ r, T ψ r + (atomPotential Z k r : ℂ) * ψ r = E * ψ r

lemma sum_sum_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (F : Fin N → Fin N → ℝ) :
    ∑ j, ∑ l, F (σ j) (σ l) = ∑ j, ∑ l, F j l := by
  calc ∑ j, ∑ l, F (σ j) (σ l) = ∑ j, ∑ l, F (σ j) l := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Equiv.sum_comp σ (F (σ j))
    _ = ∑ j, ∑ l, F j l := Equiv.sum_comp σ (fun j => ∑ l, F j l)

/-- The potential (5.36) is invariant under relabelling the electrons, so the Hamiltonian
commutes with permutations (the premise of Problem 5.12(a)). -/
theorem atomPotential_perm {N : ℕ} (Z k : ℝ) (σ : Equiv.Perm (Fin N)) (r : Fin N → E3) :
    atomPotential Z k (permArg σ r) = atomPotential Z k r := by
  unfold atomPotential
  have h1 : ∑ j, -(Z * k) / ‖permArg σ r j‖ = ∑ j, -(Z * k) / ‖r j‖ :=
    Equiv.sum_comp σ (fun j => -(Z * k) / ‖r j‖)
  have h2 : ∑ j, ∑ l, (if j = l then (0 : ℝ) else k / ‖permArg σ r j - permArg σ r l‖)
      = ∑ j, ∑ l, (if j = l then (0 : ℝ) else k / ‖r j - r l‖) := by
    have hterm : ∀ j l, (if j = l then (0 : ℝ) else k / ‖permArg σ r j - permArg σ r l‖)
        = (fun a b => if a = b then (0 : ℝ) else k / ‖r a - r b‖) (σ j) (σ l) := by
      intro j l
      by_cases h : j = l
      · simp [h]
      · simp [permArg, h, σ.injective.ne h]
    simp only [hterm]
    exact sum_sum_perm σ (fun a b => if a = b then (0 : ℝ) else k / ‖r a - r b‖)
  rw [h1, h2]

/-- Griffiths Eq. (5.38): the helium potential energy, nuclear charge `2e` (so the nuclear
terms carry `2k`) and electron–electron repulsion `k/|r₁ − r₂|`, with `r₁ = ‖r₁‖`, etc. -/
def heliumPotential (k r₁ r₂ r₁₂ : ℝ) : ℝ := -(2 * k) / r₁ - (2 * k) / r₂ + k / r₁₂

/-- Eq. (5.36) specialised to two electrons (`Z = 2`) reproduces the helium potential (5.38). -/
theorem atomPotential_two (k : ℝ) (r : Fin 2 → E3) :
    atomPotential 2 k r = heliumPotential k ‖r 0‖ ‖r 1‖ ‖r 0 - r 1‖ := by
  unfold atomPotential heliumPotential
  simp [Fin.sum_univ_two, norm_sub_rev]
  ring

/-! ### Helium (§5.2.1) -/

/-- Hydrogen-like ground-state radial wave function with nuclear charge `Z` and Bohr radius
`a`: `ψ₁₀₀ = √((Z/a)³/π) e^{−Z r/a}` (Griffiths Eq. 4.80 for `Z = 1`). -/
def hydroGround (Z a r : ℝ) : ℝ :=
  Real.sqrt ((Z / a) ^ 3 / π) * Real.exp (-(Z * r) / a)

/-- Griffiths Eq. (5.39), abstract form: if `f` is an eigenfunction of an operator `A` acting on
the first variable and `g` of `B` acting on the second, then `ψ(r₁,r₂) = f(r₁) g(r₂)` satisfies
`(A₁ + B₂) ψ = (E₁ + E₂) ψ` pointwise. This is the bookkeeping of the separation; the concrete
hydrogenic operator and its eigenvalue are in `hydrogen_ground_radial` and `helium_level_energy`. -/
theorem separable_eigen {X Y : Type*} (A : (X → ℂ) → (X → ℂ)) (B : (Y → ℂ) → (Y → ℂ))
    (f : X → ℂ) (g : Y → ℂ) (E₁ E₂ : ℂ)
    (hf : ∀ x, A f x = E₁ * f x) (hg : ∀ y, B g y = E₂ * g y) (x : X) (y : Y) :
    A f x * g y + f x * B g y = (E₁ + E₂) * (f x * g y) := by
  rw [hf, hg]
  ring

/-- Griffiths Eq. (5.40) energy: `E = 4 (E_n + E_{n'})` with the hydrogen levels
`E_n = −13.6/n² eV`. -/
def hydrogenEnergy (n : ℕ) : ℝ := -13.6 / (n : ℝ) ^ 2

/-- Helium energy of the separable state with electrons in `n` and `n'` (Eq. 5.40). -/
def heliumEnergy (n n' : ℕ) : ℝ := 4 * (hydrogenEnergy n + hydrogenEnergy n')

/-- Griffiths Eq. (5.41): the ground state `ψ₀ = ψ₁₀₀(r₁) ψ₁₀₀(r₂) = (8/(πa³)) e^{−2(r₁+r₂)/a}`. -/
theorem groundState_product (a : ℝ) (ha : 0 < a) (r₁ r₂ : ℝ) :
    hydroGround 2 a r₁ * hydroGround 2 a r₂
      = 8 / (π * a ^ 3) * Real.exp (-2 * (r₁ + r₂) / a) := by
  have hX : (0 : ℝ) ≤ ((2 : ℝ) / a) ^ 3 / π := by positivity
  have key : Real.sqrt (((2 : ℝ) / a) ^ 3 / π) * Real.sqrt (((2 : ℝ) / a) ^ 3 / π)
      = ((2 : ℝ) / a) ^ 3 / π := Real.mul_self_sqrt hX
  unfold hydroGround
  calc Real.sqrt (((2 : ℝ) / a) ^ 3 / π) * Real.exp (-(2 * r₁) / a)
        * (Real.sqrt (((2 : ℝ) / a) ^ 3 / π) * Real.exp (-(2 * r₂) / a))
      = (Real.sqrt (((2 : ℝ) / a) ^ 3 / π) * Real.sqrt (((2 : ℝ) / a) ^ 3 / π))
        * (Real.exp (-(2 * r₁) / a) * Real.exp (-(2 * r₂) / a)) := by ring
    _ = ((2 : ℝ) / a) ^ 3 / π * Real.exp (-(2 * r₁) / a + -(2 * r₂) / a) := by
        rw [key, ← Real.exp_add]
    _ = 8 / (π * a ^ 3) * Real.exp (-2 * (r₁ + r₂) / a) := by
        congr 1
        · field_simp
          ring
        · congr 1
          ring

/-- Griffiths Eq. (5.42): `E₀ = 4(E₁ + E₁) = 8(−13.6 eV) = −108.8 eV ≈ −109 eV`. -/
theorem heliumE0_value : heliumEnergy 1 1 = 8 * (-13.6) := by
  unfold heliumEnergy hydrogenEnergy
  norm_num

theorem heliumE0_approx : |heliumEnergy 1 1 - (-109)| < 0.5 := by
  rw [heliumE0_value]
  norm_num [abs_of_nonneg]

/-- Definitional unfolding of Eq. (5.40) at the excited energy labels: `heliumEnergy n 1` is
`4(E_n + E_1)`. This is bookkeeping only. It does NOT show that the product
`ψ_{nℓm}(r₁) ψ₁₀₀(r₂)` (Eq. 5.43) is an eigenfunction with this energy; that eigen-equation
is not formalised, and the excited wave functions are not constructed. The symmetrized
combinations of such products are in `antisymmetrize_product_two`. -/
theorem excited_product_energy (n : ℕ) : heliumEnergy n 1 = 4 * (hydrogenEnergy n + hydrogenEnergy 1) := rfl

/-- Griffiths Problem 5.13(a): both electrons start in `n = 2`, total energy `4(E₂+E₂) = −27.2 eV`.
One electron drops to `n = 1` of He⁺ (energy `4E₁ = −54.4 eV`) and, with no photon emitted,
the other is ejected with kinetic energy `4(E₂+E₂) − 4E₁ = 27.2 eV`. -/
theorem problem513a_ejected_energy :
    heliumEnergy 2 2 - 4 * hydrogenEnergy 1 = 27.2 := by
  unfold heliumEnergy hydrogenEnergy
  norm_num

/-- Griffiths Problem 5.13(b): He⁺ photon wavelengths. With `E_n(He⁺) = 4 E_n` and photon
energy `hc/λ = E_{n_i} − E_{n_f}`, the Rydberg-like formula is
`1/λ = (4 · 13.6 eV / hc) (1/n_f² − 1/n_i²)`. -/
theorem heliumIon_wavelength (hc lam : ℝ) (hhc : 0 < hc) (hlam : 0 < lam) (ni nf : ℕ)
    (hni : 0 < ni) (hnf : 0 < nf)
    (h : hc / lam = 4 * hydrogenEnergy ni - 4 * hydrogenEnergy nf) :
    1 / lam = (4 * 13.6 / hc) * (1 / (nf : ℝ) ^ 2 - 1 / (ni : ℝ) ^ 2) := by
  have h1 : 1 / lam = (hc / lam) / hc := by
    field_simp
  rw [h1, h]
  unfold hydrogenEnergy
  field_simp
  ring

/-- The expectation value `⟨1/|r₁ − r₂|⟩` in the ground state `ψ₀` (Eq. 5.41) on `ℝ³ × ℝ³`
(Lebesgue measure), i.e. `∫ |ψ₀|² / |r₁ − r₂| d³r₁ d³r₂`. -/
def expRepulsion (a : ℝ) : ℝ :=
  ∫ p : E3 × E3,
      (8 / (π * a ^ 3) * Real.exp (-2 * (‖p.1‖ + ‖p.2‖) / a)) ^ 2 / ‖p.1 - p.2‖
    ∂(volume : Measure (E3 × E3))

/-- Griffiths Problem 5.15(a) (statement only; the six-dimensional integral is not evaluated
here). For a Bohr radius `a > 0` (the hypothesis is needed: for `a < 0` the integrand is not
integrable and the Bochner integral is `0`), `⟨1/|r₁ − r₂|⟩ = 5/(4a)`. -/
def problem515a_statement : Prop :=
  ∀ a : ℝ, 0 < a → expRepulsion a = 5 / (4 * a)

/-- Griffiths Problem 5.15(b): the first-order electron-repulsion energy is `k ⟨1/|r₁−r₂|⟩`.
Given the result of 5.15(a) (hypothesis `h`) and `k/a = e²/(4πε₀a) = 2·13.6 eV = 27.2 eV`
(the Hartree energy), the first-order corrected energy is
`E₀ + k⟨1/|r₁−r₂|⟩ = −108.8 + 34.0 = −74.8 eV`. Problem 5.15(b) asks to compare this with the
experimental `−78.975 eV`; the two agree to within 5 eV, which is the claim checked here.

Note: the book's p. 211 sentence "brings the total energy up from −109 to −79 eV (see Problem
5.15)" describes the observed value, not this first-order estimate, so it is not flagged as an
erratum. -/
theorem problem515b_corrected_energy (a k : ℝ) (ha : 0 < a) (h : problem515a_statement)
    (hka : k / a = 2 * 13.6) :
    heliumEnergy 1 1 + k * expRepulsion a = -74.8 ∧
      |(-74.8 : ℝ) - (-78.975)| < 5 := by
  have h5 := h a ha
  have hk : k = 2 * 13.6 * a := by
    field_simp at hka
    linarith
  rw [h5, hk]
  constructor
  · unfold heliumEnergy hydrogenEnergy
    field_simp
    norm_num
  · norm_num [abs_of_nonneg]

/-- Griffiths Problem 5.16: ground state of lithium, `1s² 2s` with `Z = 3`, ignoring
electron repulsion. Hydrogenic levels scale as `Z² E_n`, so
`E = 2·(Z² E₁) + Z² E₂ = −275.4 eV`. -/
def liEnergy : ℝ := 2 * ((3 : ℝ) ^ 2 * hydrogenEnergy 1) + (3 : ℝ) ^ 2 * hydrogenEnergy 2

theorem liEnergy_value : liEnergy = -275.4 := by
  unfold liEnergy hydrogenEnergy
  norm_num

/-- Griffiths Problem 5.16 (degeneracy, numeral check only): the spatial `2s` orbital has
`2ℓ+1 = 1` state (`m = 0`), and the spin doublet of the unpaired electron `S = 1/2` has
`2S + 1 = 2` states, so `1 · 2 = 2`. This is an arithmetic identity for the book's chosen
`ψ₂₀₀`, not a model of the lithium degeneracy: with electron repulsion ignored, footnote 16
notes that `ℓ = 1` would serve equally well for the third electron, which would give a larger
count. The antisymmetrized three-electron state is not constructed here. -/
theorem liGround_degeneracy : (2 * 0 + 1) * 2 = 2 := by norm_num

/-! ### Triangle rule and Hund's rules (§5.2.2) -/

/-- Allowed values of `2J` for `J` built from orbital `L` and spin `S` (the triangle rule
`|L−S| ≤ J ≤ L+S` in steps of one). Arguments and result are doubled: `twoL = 2L`, etc. -/
def jTwiceValues (twoL twoS : ℕ) : Finset ℕ :=
  (Finset.range (twoL + twoS + 1)).filter fun k =>
    Int.natAbs ((twoL : ℤ) - twoS) ≤ k ∧ (k + twoL + twoS) % 2 = 0

/-- Hund's third rule (Problem 5.18(c)), doubled: `J = |L−S|` if the subshell (capacity `cap`)
is no more than half filled with `k` electrons (`2k ≤ cap`), `J = L+S` if it is more than half
filled (`2k > cap`). -/
def hund3TwiceJ (twoL twoS k cap : ℕ) : ℕ :=
  if 2 * k ≤ cap then Int.natAbs ((twoL : ℤ) - twoS) else twoL + twoS

/-- Boundary case of Hund's third rule: an exactly half-filled subshell (`2k = cap`) takes the
`|L−S|` branch, as Problem 5.18(c) says ("no more than half filled"). Tested with `L = 1`,
`S = 1/2` (doubled `2, 1`), `k = 3` of `cap = 6`, where the two branches differ (`1` versus `3`). -/
theorem hund3_half_filled_boundary : hund3TwiceJ 2 1 3 6 = 1 := by decide

/-- General boundary case of Hund's third rule (doubled quantities): if the subshell is exactly
half filled, `2k = cap`, then `J = |L − S|`. -/
theorem hund3_half_filled (twoL twoS k cap : ℕ) (h : 2 * k = cap) :
    hund3TwiceJ twoL twoS k cap = Int.natAbs ((twoL : ℤ) - twoS) := by
  unfold hund3TwiceJ
  simp [h]

/-- Hund's third rule for a half-filled subshell with `L = 0` (`2k = cap`): `J = S`. -/
theorem hund3_half_filled_L0 (twoS : ℕ) : hund3TwiceJ 0 twoS 3 6 = twoS := by
  rw [hund3_half_filled 0 twoS 3 6 (by norm_num)]
  simp

/-- Griffiths Problem 5.17(b), boron: a single `2p` electron has `L = 1`, `S = 1/2`, so
`J = 1/2` or `3/2` (doubled values `{1, 3}`). -/
theorem boron_possible_J : jTwiceValues 2 1 = {1, 3} := by
  decide

/-- Problem 5.18(c) applied to boron (`2p¹`, one of six states filled, less than half):
`J = |L−S| = 1/2`, i.e. `²P_{1/2}` as in Table 5.1, a member of the allowed list. -/
theorem boron_hund3 : hund3TwiceJ 2 1 1 6 = 1 ∧ hund3TwiceJ 2 1 1 6 ∈ jTwiceValues 2 1 := by
  constructor
  · decide
  · decide

/-- Problem 5.18(c) applied to carbon (`2p²`, `³P`, `L = S = 1`): less than half filled,
`J = |L−S| = 0`, i.e. `³P₀` as in Table 5.1. -/
theorem carbon_hund3 : hund3TwiceJ 2 2 2 6 = 0 := by decide

/-- Problem 5.18(c) applied to nitrogen (`2p³`, `⁴S`, `L = 0`, `S = 3/2`, exactly half filled, so
the `|L−S|` branch applies): `J = 3/2` (doubled value 3), i.e. `⁴S_{3/2}` as in Table 5.1. -/
theorem nitrogen_hund3 : hund3TwiceJ 0 3 3 6 = 3 := by
  have := hund3_half_filled_L0 3
  simpa using this

/-- Problem 5.18(c) applied to oxygen (`2p⁴`, `³P`, more than half filled): `J = L+S = 2`
(doubled value 4), i.e. `³P₂` as in Table 5.1. -/
theorem oxygen_hund3 : hund3TwiceJ 2 2 4 6 = 4 := by decide

/-- Griffiths Problem 5.19: dysprosium `⁵I₈` has `2S+1 = 5` (`S = 2`), orbital letter `I`
(`L = 6`), and `J = 8`. The `4f¹⁰` subshell (capacity 14) is more than half filled, so Hund's
third rule gives `J = L + S = 8`, consistent with the listed term. -/
theorem dysprosium_term : (2 * 2 + 1 = 5) ∧ hund3TwiceJ 12 4 10 14 = 2 * 8 ∧ 8 = 6 + 2 := by
  refine ⟨by norm_num, by decide, by norm_num⟩

/-! ### Complete (anti)symmetry of the constructed functions (Problem 5.12(a)) -/

lemma permArg_comp {X : Type*} {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (r : Fin N → X) :
    permArg σ (permArg τ r) = permArg (τ * σ) r := by
  funext i
  rfl

lemma sgnC_sq {N : ℕ} (τ : Equiv.Perm (Fin N)) : sgnC τ * sgnC τ = 1 := by
  unfold sgnC
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

/-- Problem 5.12(a): the antisymmetrization is completely antisymmetric,
`(Aψ)(r_{τ(1)},…,r_{τ(N)}) = sgn(τ) (Aψ)(r₁,…,r_N)`. -/
theorem antisymmetrize_perm {X : Type*} {N : ℕ} (ψ : (Fin N → X) → ℂ) (τ : Equiv.Perm (Fin N))
    (r : Fin N → X) :
    antisymmetrize ψ (permArg τ r) = sgnC τ * antisymmetrize ψ r := by
  unfold antisymmetrize
  simp only [permArg_comp]
  have key : ∀ σ : Equiv.Perm (Fin N),
      sgnC σ * ψ (permArg (τ * σ) r)
        = sgnC τ * (sgnC (τ * σ) * ψ (permArg (τ * σ) r)) := by
    intro σ
    rw [sgnC_mul]
    linear_combination (-(sgnC σ * ψ (permArg (τ * σ) r))) * sgnC_sq τ
  rw [Finset.sum_congr rfl (fun σ _ => key σ), ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun ρ => sgnC ρ * ψ (permArg ρ r))

/-- Problem 5.12(a): the symmetrization is completely symmetric. -/
theorem symmetrize_perm {X : Type*} {N : ℕ} (ψ : (Fin N → X) → ℂ) (τ : Equiv.Perm (Fin N))
    (r : Fin N → X) :
    symmetrize ψ (permArg τ r) = symmetrize ψ r := by
  unfold symmetrize
  simp only [permArg_comp]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun ρ => ψ (permArg ρ r))

/-- Two electrons: the permutation group of `Fin 2` is `{1, swap 0 1}`. -/
lemma perm_fin_two_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

/-- For two electrons the antisymmetrizer is `ψ(r₁,r₂) − ψ(r₂,r₁)`. -/
theorem antisymmetrize_two {X : Type*} (ψ : (Fin 2 → X) → ℂ) (r : Fin 2 → X) :
    antisymmetrize ψ r = ψ r - ψ (permArg (Equiv.swap 0 1) r) := by
  unfold antisymmetrize
  rw [perm_fin_two_univ, Finset.sum_insert (by decide), Finset.sum_singleton]
  have h1 : permArg (1 : Equiv.Perm (Fin 2)) r = r := by
    funext i
    rfl
  rw [h1, sgnC_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp [sgnC]
  ring

/-- Eq. (5.43) symmetrization for a product state: the antisymmetric (singlet-type, `-`) and
symmetric (triplet-type, `+`) combinations of `f(r₁) g(r₂)` are `f(r₁)g(r₂) ∓ f(r₂)g(r₁)`. -/
theorem antisymmetrize_product_two (f g : E3 → ℂ) (r : Fin 2 → E3) :
    antisymmetrize (fun s => f (s 0) * g (s 1)) r = f (r 0) * g (r 1) - f (r 1) * g (r 0) := by
  rw [antisymmetrize_two]
  simp [permArg]

/-! ### Kinetic term: permutation covariance and Problem 5.12(a) for Eq. (5.37) -/

/-- A kinetic operator `T` on functions of `N` electron positions commutes with relabelling of
the electrons. This holds for the true kinetic operator `−(ħ²/2m)∑ⱼ∇ⱼ²` (the Laplacian sum is
symmetric in the electrons); it is recorded as a hypothesis because `T` is kept abstract here. -/
def PermCommutes {N : ℕ} (T : ((Fin N → E3) → ℂ) →ₗ[ℂ] ((Fin N → E3) → ℂ)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (f : (Fin N → E3) → ℂ),
    T (fun r => f (permArg σ r)) = fun r => T f (permArg σ r)

/-- Problem 5.12(a) for the full atomic equation (Eq. 5.37): if `ψ` solves `Ĥψ = Eψ` and `T`
commutes with relabelling (`PermCommutes T`), then the antisymmetrized function also solves it
with the same energy `E` (or vanishes). -/
theorem solvesAtomSE_antisymmetrize {N : ℕ} (T : ((Fin N → E3) → ℂ) →ₗ[ℂ] ((Fin N → E3) → ℂ))
    (hT : PermCommutes T) (Z k : ℝ) (E : ℂ) (ψ : (Fin N → E3) → ℂ)
    (h : SolvesAtomSE T Z k E ψ) :
    SolvesAtomSE T Z k E (antisymmetrize ψ) := by
  intro r
  have hA : antisymmetrize ψ = ∑ σ : Equiv.Perm (Fin N), sgnC σ • (fun r => ψ (permArg σ r)) := by
    funext r
    simp [antisymmetrize, Finset.sum_apply]
  have hT' : ∀ (σ : Equiv.Perm (Fin N)) (f : (Fin N → E3) → ℂ),
      T (fun r => f (permArg σ r)) = fun r => T f (permArg σ r) := hT
  have hTA : T (antisymmetrize ψ) = fun r => ∑ σ : Equiv.Perm (Fin N), sgnC σ * T ψ (permArg σ r) := by
    rw [hA, map_sum]
    funext r'
    simp [map_smul, hT', Finset.sum_apply]
  have hpt : ∀ σ : Equiv.Perm (Fin N),
      T ψ (permArg σ r) = (E - (atomPotential Z k (permArg σ r) : ℂ)) * ψ (permArg σ r) := by
    intro σ
    have := h (permArg σ r)
    linear_combination this
  show T (antisymmetrize ψ) r + (atomPotential Z k r : ℂ) * antisymmetrize ψ r
      = E * antisymmetrize ψ r
  rw [hTA]
  simp only [hpt, atomPotential_perm]
  unfold antisymmetrize
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-! ### Hydrogenic radial equation and the Z = 2 energy (Eqs. 5.39, 5.40) -/

/-- The radial part `f'' + (2/r) f'` of the Laplacian acting on an `s`-state `f(r)`. -/
def radialLap (f : ℝ → ℝ) (r : ℝ) : ℝ := deriv (deriv f) r + 2 * deriv f r / r

/-- Hydrogenic ground state, radial part (Eq. 4.80 without normalization). With the Bohr radius
`a = ħ²/(mk)` (`k = e²/(4πε₀)`), `f(r) = e^{−Z r/a}` satisfies
`−(ħ²/2m)∇²f − (Zk/r) f = −(Z²k/(2a)) f`. Hence `Z²k/(2a)` is the magnitude of the level. -/
theorem hydrogen_ground_radial (ħ m k Z a : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hk : 0 < k)
    (ha : a = ħ ^ 2 / (m * k)) (r : ℝ) (hr : r ≠ 0) :
    -(ħ ^ 2 / (2 * m)) * radialLap (fun s => Real.exp (-(Z * s) / a)) r
        - (Z * k / r) * Real.exp (-(Z * r) / a)
      = -(Z ^ 2 * (k / (2 * a))) * Real.exp (-(Z * r) / a) := by
  have ha0 : a ≠ 0 := by
    rw [ha]
    positivity
  have hd1 : deriv (fun s => Real.exp (-(Z * s) / a))
      = fun s => (-(Z / a)) * Real.exp (-(Z * s) / a) := by
    funext s
    have hl : HasDerivAt (fun s : ℝ => -(Z * s) / a) (-(Z / a)) s := by
      have h0 : HasDerivAt (fun s : ℝ => Z * s) Z s := by
        simpa using (hasDerivAt_id s).const_mul Z
      have h1 := (h0.neg).div_const a
      convert h1 using 1
      ring
    exact (hl.exp).deriv.trans (by ring_nf)
  have hd2 : deriv (deriv (fun s => Real.exp (-(Z * s) / a)))
      = fun s => (Z / a) ^ 2 * Real.exp (-(Z * s) / a) := by
    rw [hd1]
    funext s
    have hl : HasDerivAt (fun s : ℝ => -(Z * s) / a) (-(Z / a)) s := by
      have h0 : HasDerivAt (fun s : ℝ => Z * s) Z s := by
        simpa using (hasDerivAt_id s).const_mul Z
      have h1 := (h0.neg).div_const a
      convert h1 using 1
      ring
    have := ((hl.exp).const_mul (-(Z / a))).deriv
    rw [this]
    ring
  unfold radialLap
  rw [hd2, hd1]
  subst ha
  field_simp
  ring

/-- Eq. (5.40) for `Z = 2`: if the Bohr-type constant `k/(2a)` equals `13.6 eV`, the hydrogenic
level of nuclear charge `Z = 2` has energy `−Z²(k/2a) = 4 E₁`, the value used in Eq. (5.40). -/
theorem helium_level_energy (k a : ℝ) (hka : k / (2 * a) = 13.6) :
    -((2 : ℝ) ^ 2 * (k / (2 * a))) = 4 * hydrogenEnergy 1 := by
  rw [hka]
  unfold hydrogenEnergy
  norm_num

/-! ### Electron-configuration counting (Problems 5.17(b), 5.18(b)) -/

/-- Orbital magnetic quantum number `m ∈ {−1, 0, 1}` of the six `2p` spin-orbitals `i ∈ Fin 6`
(`i = 2(m+1) + s`, with spin index `s`). -/
def pOrb (i : Fin 6) : ℤ := ((i.val / 2 : ℕ) : ℤ) - 1

/-- Twice the spin projection of a `2p` spin-orbital: `+1` (spin up) or `−1` (spin down). -/
def pSpin2 (i : Fin 6) : ℤ := if i.val % 2 = 0 then 1 else -1

/-- Number of Pauli-allowed `n`-electron microstates in the `2p` subshell (sets of `n` distinct
spin-orbitals) with total `M_L = ml` and total `2M_S = ms2`. -/
def pMicro (n : ℕ) (ml ms2 : ℤ) : ℕ :=
  (((Finset.univ : Finset (Fin 6)).powersetCard n).filter fun S =>
    ∑ i ∈ S, pOrb i = ml ∧ ∑ i ∈ S, pSpin2 i = ms2).card

/-- Problem 5.17(b), carbon (`2p²`): the microstate counts are consistent with the terms
`¹S`, `¹D`, `³P` (Table 5.1). The term `¹D` contributes one state at `(M_L, 2M_S) = (2, 0)`,
and `³P` contributes one state at `(1, 2)`, one at `(0, 0)`. -/
theorem carbon_microstates_1D : pMicro 2 2 0 = 1 := by decide

theorem carbon_microstates_3P : pMicro 2 1 2 = 1 := by decide

theorem carbon_microstates_0 : pMicro 2 0 0 = 3 := by decide

/-- Problem 5.18(b): carbon has no `L = 2, S = 1` term. The only Pauli-allowed microstate with
`M_L = 2` has both electrons in `m = 1`, which forces opposite spins, so `M_S = 0`; no state has
`M_L = 2` with `M_S = 1`. -/
theorem carbon_no_triplet_D : pMicro 2 2 2 = 0 := by decide

/-- Problem 5.17(b), nitrogen (`2p³`): the quartet `⁴S` (`M_L = 0`, `2M_S = 3`) contributes one
state, the doublet `²D` contributes one state at `(M_L, 2M_S) = (2, 1)`, and there is no
`⁴D` (no state at `(2, 3)`), so the only quartet is `⁴S`. -/
theorem nitrogen_microstates_4S : pMicro 3 0 3 = 1 := by decide

theorem nitrogen_microstates_2D : pMicro 3 2 1 = 1 := by decide

theorem nitrogen_no_quartet_D : pMicro 3 2 3 = 0 := by decide

end Griffiths.Ch5
