module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Xi

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- The domain of the complex ratio in §4. -/
@[reducible] def ChartPoint := {x : Rn 4 // xi x ≠ 0}

end FourDimensions
end
end
