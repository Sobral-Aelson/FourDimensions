module

public import Mathlib
public import FourDimensions.Statements.Sym
public import FourDimensions.Statements.IdentityMatrix

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §2. Orthogonal complement of the identity line and W together. -/
def normalSpace (W : Submodule ℝ Sym) : Submodule ℝ Sym :=
  (Submodule.span ℝ {identityMatrix} ⊔ W).orthogonal

end FourDimensions
end
end
