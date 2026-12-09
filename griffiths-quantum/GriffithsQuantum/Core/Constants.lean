import Mathlib

/-!
# Physical constants (SI units) quoted in Griffiths

These are plain real numbers, used only for numerical statements
(e.g. "the Bohr radius is 0.529 × 10⁻¹⁰ m"). Symbolic results throughout the
formalisation take `ħ`, `m`, … as real parameters instead.
-/

noncomputable section

namespace Quantum.Constants

/-- Reduced Planck constant `ħ = 1.054573 × 10⁻³⁴ J s` (Griffiths Eq. 1.2). -/
def hbar : ℝ := 1.054573e-34

/-- Speed of light `c = 2.998 × 10⁸ m/s`. -/
def c : ℝ := 2.998e8

/-- Electron mass `m_e = 9.109 × 10⁻³¹ kg`. -/
def electronMass : ℝ := 9.109e-31

/-- Elementary charge `e = 1.602 × 10⁻¹⁹ C`. -/
def elementaryCharge : ℝ := 1.602e-19

/-- Vacuum permittivity `ε₀ = 8.854 × 10⁻¹² C²/J m`. -/
def epsilon0 : ℝ := 8.854e-12

/-- Boltzmann constant `k_B = 1.381 × 10⁻²³ J/K`. -/
def boltzmann : ℝ := 1.381e-23

/-- One electron volt in joules. -/
def eV : ℝ := 1.602e-19

end Quantum.Constants
