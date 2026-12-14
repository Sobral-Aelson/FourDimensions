module

public import Mathlib
public import FourDimensions.Statements.Sphere
public import FourDimensions.Statements.Punctured

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- A unit point is in the punctured domain. -/
def unitPoint (x : Sphere) : Punctured :=
  ⟨x.val, norm_ne_zero_iff.mp (by rw [x.property]; exact one_ne_zero)⟩

end FourDimensions
end
end
