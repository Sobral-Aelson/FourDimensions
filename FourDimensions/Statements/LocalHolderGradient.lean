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

/-- §1.1. Hölder derivative on every compact set. -/
def local_holder_gradient (u : Rn 4 → ℝ) (α : Ioo (0 : ℝ) 1) : Prop :=
  ContDiff ℝ 1 u ∧ ∀ K : Set (Rn 4), IsCompact K →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ C * ‖x - y‖ ^ α.val

end FourDimensions
end
end
