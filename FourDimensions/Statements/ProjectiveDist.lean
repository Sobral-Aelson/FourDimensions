module

public import Mathlib
public import FourDimensions.Statements.Sphere

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §3. Unit representatives of projective points, modulo the antipodal action. -/
def projectiveDist (x y : Sphere) : ℝ := min ‖x.val - y.val‖ ‖x.val + y.val‖

end FourDimensions
end
end
