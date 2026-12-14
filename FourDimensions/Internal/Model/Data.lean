module

public import FourDimensions.Internal.Geometry.Data
public import FourDimensions.Statements.Model

/-! # Coordinates for the model profiles in §4 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate
namespace FourDimensions.Internal

/-- Total representative, used only where the first coordinate is nonzero. -/
def modelFn (A l : ℝ) (x : Rn 4) : ℝ :=
  ‖eta x‖ ^ 2 * (beta l * (eta x / xi x)).re + A * B x * Real.log ‖xi x‖

/-- The phase on the parameter cover. -/
def wave (θ : ℝ) := Complex.exp (Complex.I * θ)

/-- A normalized lift of a model parameter. -/
def chartLift (p : ℝ × ℂ) := coords (wave p.1) (wave p.1 * p.2)

/-- Second variation of the model on a phase plane in coordinates relative to the lift. -/
def modelQuad (A l : ℝ) (a r : ℂ) (s t : ℝ) : ℝ :=
  2 * t ^ 2 * ‖r‖ ^ 2 * (beta l * a).re +
  4 * t * (conj a * r).re * (beta l * r * (t - a * s)).re +
  2 * ‖a‖ ^ 2 * (beta l * r ^ 2 * s * (a * s - t)).re +
  A * (4 * (r * t + conj r * s * a).im * r.re * s - 2 * a.im * (r ^ 2).re * s ^ 2)

/-- The two complex entries carrying the phase. -/
def entryZero (A l : ℝ) (p : ℝ × ℂ) : ℂ :=
  (conj (wave p.1)) ^ 2 * (beta l * (‖p.2‖ ^ 2 : ℝ) * p.2 + Complex.I * A * p.2.re)

/-- Twice the mixed holomorphic derivative. -/
def entryOne (A l : ℝ) (p : ℝ × ℂ) : ℂ :=
  -(conj (wave p.1)) ^ 2 * (2 * beta l * (‖p.2‖ ^ 2 : ℝ) + Complex.I * A)

end FourDimensions.Internal
end
end
