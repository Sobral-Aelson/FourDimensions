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

/-- Second complex coordinate. -/
def eta (x : Rn 4) : ℂ := ⟨x 2, x 3⟩

end FourDimensions
end
end
