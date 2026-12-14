module

public import FourDimensions.Statements.Rn

/-! # Open coordinate covers for Hölder fields -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open scoped Manifold

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
    {S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))}

/-- Open coordinate domains with compact closure in the target. -/
@[expose] def openChartCover (S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))) : Prop :=
  (∀ t ∈ S, t.1 ∈ atlas (Rn n) X ∧ IsOpen t.2 ∧ IsCompact (closure t.2) ∧
    closure t.2 ⊆ t.1.target) ∧
  ∀ p : X, ∃ t ∈ S, p ∈ t.1.source ∧ t.1 p ∈ t.2

end FourDimensions.Internal
end
end
