module

public import Mathlib
public import FourDimensions.Statements.Punctured
public import FourDimensions.Statements.Hopf

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §4.1. In the rotated coordinates the plus sign is used throughout. -/
def rotatedP (x : Punctured) : ℝ := 2 * hopf x 0 * hopf x 1

end FourDimensions
end
end
