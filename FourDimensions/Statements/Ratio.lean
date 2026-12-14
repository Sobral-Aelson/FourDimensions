module

public import Mathlib
public import FourDimensions.Statements.Xi
public import FourDimensions.Statements.Eta
public import FourDimensions.Statements.ChartPoint

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §4.1. Complex transverse ratio. -/
def ratio (x : ChartPoint) : ℂ := eta x.val / xi x.val

end FourDimensions
end
end
