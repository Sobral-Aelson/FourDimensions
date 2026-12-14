module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Xi
public import FourDimensions.Statements.Eta

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- The indefinite quadratic form, with the conjugate on ξ. -/
def B (x : Rn 4) : ℝ := 2 * (conj (xi x) * eta x).im

end FourDimensions
end
end
