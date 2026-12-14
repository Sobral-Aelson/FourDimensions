module

public import Mathlib
public import FourDimensions.Statements.Rn

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Unit sphere, with both antipodal representatives available. -/
@[reducible] def Sphere := {x : Rn 4 // ‖x‖ = 1}

end FourDimensions
end
end
