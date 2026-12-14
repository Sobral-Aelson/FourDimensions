module

public import Mathlib
public import FourDimensions.Statements.Punctured
public import FourDimensions.Statements.Hopf
public import FourDimensions.Statements.Z
public import FourDimensions.Statements.P

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §1.1. Degeneracy function. -/
def G (x : Punctured) : ℝ := P (hopf x) ^ 2 + 4 * z x ^ 2

end FourDimensions
end
end
