module

public import Mathlib

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §5. Distance of phases on the circle of circumference 2π. -/
def phaseDist (t s : ℝ) : ℝ := dist (t : Real.Angle) (s : Real.Angle)

end FourDimensions
end
end
