module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Y1
public import FourDimensions.Statements.Param
public import FourDimensions.Statements.Punctured
public import FourDimensions.Statements.Phi
public import FourDimensions.Statements.Rotate

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- (5.1) as a formula on the graph of the rotation, including the prescribed origin. -/
def periodic_formula (a : Param) (ε : Ioi (0 : ℝ)) (v : Rn 4 → ℝ) : Prop :=
  v 0 = 0 ∧ ∀ x : Punctured, ∃ y : Punctured,
    y.val = rotate (ε.val * Real.log ‖x.val‖) x.val ∧
    v x.val = a.val / ε.val * Y1 y.val + phi a y

end FourDimensions
end
end
