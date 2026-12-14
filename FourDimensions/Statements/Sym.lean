module

public import Mathlib
public import FourDimensions.Statements.Symmetric

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- The carrier of the operators, real symmetric four-by-four matrices. -/
@[reducible] def Sym := ↥symmetric

end FourDimensions
end
end
