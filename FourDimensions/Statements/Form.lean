module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Sym

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §2. Bilinear evaluation in the original coordinates. -/
def form (M : Sym) (v w : Rn 4) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, v i * M.val (i,j) * w j

end FourDimensions
end
end
