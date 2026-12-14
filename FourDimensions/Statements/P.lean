module

public import Mathlib
public import FourDimensions.Statements.Rn

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §§1, 3. Polynomial on the whole plane. -/
def P (h : Rn 2) : ℝ := h 0 ^ 2 - h 1 ^ 2

end FourDimensions
end
end
