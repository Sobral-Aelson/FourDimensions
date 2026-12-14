module

public import Mathlib
public import FourDimensions.Statements.Sym
public import FourDimensions.Statements.NormalSpace

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §2. Orthogonal projection in the trace pairing on symmetric matrices. -/
def project (W : Submodule ℝ Sym) : Sym →L[ℝ] ↥(normalSpace W) :=
  (normalSpace W).orthogonalProjectionOnto

end FourDimensions
end
end
