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

/-- §1.1. Complex coordinates in the specified order. -/
def xi (x : Rn 4) : ℂ := ⟨x 0, x 1⟩

end FourDimensions
end
end
