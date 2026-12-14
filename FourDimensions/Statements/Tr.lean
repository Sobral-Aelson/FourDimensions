module

public import Mathlib
public import FourDimensions.Statements.Sym

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §2. Diagonal sum. -/
def tr (M : Sym) : ℝ := ∑ i : Fin 4, M.val (i,i)

end FourDimensions
end
end
