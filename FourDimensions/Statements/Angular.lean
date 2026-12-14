module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Sphere
public import FourDimensions.Statements.Direction
public import FourDimensions.Statements.B
public import FourDimensions.Statements.Param

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Theorem 1.3. Perturbation by an angular profile. -/
def angular (a : Param) (h : Sphere → ℝ) (x : Rn 4) : ℝ := by
  classical
  exact if hx : x = 0 then 0 else
    ‖x‖ ^ 2 * h (direction x hx) + a.val * B x * Real.log ‖x‖

end FourDimensions
end
end
