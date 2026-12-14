module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.B

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §3. The null cone of B. -/
def cone : Set (Rn 4) := {v | B v = 0}

end FourDimensions
end
end
