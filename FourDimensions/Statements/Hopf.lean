module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Y1
public import FourDimensions.Statements.Y2
public import FourDimensions.Statements.Punctured

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- The planar part of the Hopf map. -/
def hopf (x : Punctured) : Rn 2 := !₂[Y1 x / ‖x.val‖ ^ 2, Y2 x / ‖x.val‖ ^ 2]

end FourDimensions
end
end
