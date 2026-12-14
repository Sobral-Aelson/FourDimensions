module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Xi
public import FourDimensions.Statements.Eta

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Unnormalized first Hopf coordinate. -/
def Y1 (x : Rn 4) : ℝ := ‖xi x‖ ^ 2 - ‖eta x‖ ^ 2

end FourDimensions
end
end
