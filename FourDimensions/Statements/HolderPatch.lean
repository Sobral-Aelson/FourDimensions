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

/-- §6. C²,α control of a scalar difference in one coordinate patch. -/
def holder_patch {n : ℕ} (α : Ioo (0 : ℝ) 1) (δ : ℝ) (K : Set (Rn n)) (f : Rn n → ℝ) : Prop :=
  (∀ x ∈ K, ContDiffAt ℝ 2 f x) ∧
  (∀ j : ℕ, j ≤ 2 → ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ δ) ∧
    (∀ x ∈ K, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ ≤ δ * ‖x - y‖ ^ α.val)

end FourDimensions
end
end
