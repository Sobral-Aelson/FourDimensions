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

/-- Inverse real coordinate map. -/
def coords (s t : ℂ) : Rn 4 := !₂[s.re, s.im, t.re, t.im]

end FourDimensions
end
end
