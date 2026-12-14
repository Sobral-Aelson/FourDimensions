module

public import Mathlib

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- The positive parameter interval of (1.5). -/
@[reducible] def Param := Ioo (0 : ℝ) 1

end FourDimensions
end
end
