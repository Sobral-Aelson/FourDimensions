module

public import Mathlib
public import FourDimensions.Statements.Sphere
public import FourDimensions.Statements.Hopf
public import FourDimensions.Statements.G
public import FourDimensions.Statements.UnitPoint

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §3. Same exceptional Hopf fiber, invariant under either change of lift. -/
def same_exception (x y : Sphere) : Prop :=
  G (unitPoint x) = 0 ∧ G (unitPoint y) = 0 ∧ hopf (unitPoint x) = hopf (unitPoint y)

end FourDimensions
end
end
