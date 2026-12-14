module

public import Mathlib
public import FourDimensions.Statements.Punctured
public import FourDimensions.Statements.Hopf
public import FourDimensions.Statements.P

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §3. The separate homogeneous limit, away from zero. -/
def base (x : Punctured) : ℝ := ‖x.val‖ ^ 2 * P (hopf x) / 4

end FourDimensions
end
end
