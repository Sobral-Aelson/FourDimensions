module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.B
public import FourDimensions.Statements.Param
public import FourDimensions.Statements.Phi

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- (1.6). The logarithmic solution with the specified origin value. -/
def logProfile (a : Param) (x : Rn 4) : ℝ := by
  classical
  exact if h : x = 0 then 0 else phi a ⟨x,h⟩ + a.val * B x * Real.log ‖x‖

end FourDimensions
end
end
