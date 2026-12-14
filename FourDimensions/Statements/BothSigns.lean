module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Cone

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- A real quadratic form has both strict signs on the cone. -/
def both_signs (Q : Rn 4 → ℝ) : Prop :=
  (∃ v ∈ cone, 0 < Q v) ∧ (∃ w ∈ cone, Q w < 0)

end FourDimensions
end
end
