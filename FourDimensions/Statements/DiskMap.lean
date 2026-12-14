module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.P

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §3.2. The planar map Jh + P(h)h/2. -/
def diskMap (h : Rn 2) : Rn 2 := !₂[h 0, -h 1] + (P h / 2) • h

end FourDimensions
end
end
