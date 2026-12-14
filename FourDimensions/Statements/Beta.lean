module

public import Mathlib

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- The coefficient in (4.3). -/
def beta (l : ℝ) : ℂ := -2 * (1 - (l : ℂ)) + 2 * Complex.I * l

end FourDimensions
end
end
