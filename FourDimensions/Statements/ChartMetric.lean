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

/-- Proposition 2.1. Two local bounds on pairs of points in a chart. -/
def chart_metric {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Rn n) X] : Prop :=
  ∀ e ∈ atlas (Rn n) X, ∀ p ∈ e.source,
    ∃ U ∈ 𝓝 p, U ⊆ e.source ∧ ∃ l L : ℝ, 0 < l ∧ 0 < L ∧
      ∀ x ∈ U, ∀ y ∈ U, l * dist x y ≤ ‖e x - e y‖ ∧ ‖e x - e y‖ ≤ L * dist x y

end FourDimensions
end
end
