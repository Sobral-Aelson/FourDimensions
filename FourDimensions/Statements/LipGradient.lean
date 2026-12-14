module

public import Mathlib
public import FourDimensions.Statements.Rn

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- A single Lipschitz bound on the actual derivative throughout the indicated open set. -/
def lip_gradient (u : Rn 4 → ℝ) (U : Set (Rn 4)) : Prop :=
  (∀ x ∈ U, DifferentiableAt ℝ u x) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ y ∈ U,
      ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ C * ‖x - y‖

end FourDimensions
end
end
