module

public import Mathlib
public import FourDimensions.Statements.B
public import FourDimensions.Statements.Punctured

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- The remaining Hopf coordinate. -/
def z (x : Punctured) : ℝ := B x / ‖x.val‖ ^ 2

end FourDimensions
end
end
