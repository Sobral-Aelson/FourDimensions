module

public import Mathlib
public import FourDimensions.Statements.Sym
public import FourDimensions.Statements.Form

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Positive semidefiniteness, including singular matrices. -/
def psd (M : Sym) : Prop := ∀ v, 0 ≤ form M v v

end FourDimensions
end
end
