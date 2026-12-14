module

public import Mathlib
public import FourDimensions.Statements.Xi
public import FourDimensions.Statements.Eta
public import FourDimensions.Statements.B
public import FourDimensions.Statements.ChartPoint
public import FourDimensions.Statements.Ratio
public import FourDimensions.Statements.Beta

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- (4.3). The model on the whole chart ξ ≠ 0. -/
def model (A l : ℝ) (x : ChartPoint) : ℝ :=
  ‖eta x.val‖ ^ 2 * (beta l * ratio x).re + A * B x.val * Real.log ‖xi x.val‖

end FourDimensions
end
end
