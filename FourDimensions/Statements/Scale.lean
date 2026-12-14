module

public import Mathlib
public import FourDimensions.Statements.Param

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Scale interval of (4.2), including both endpoints. -/
@[reducible] def Scale (a : Param) := Icc (Real.sqrt a.val) 1

end FourDimensions
end
end
