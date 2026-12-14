module

public import FourDimensions.Internal.Stage.LiftDescend
public import FourDimensions.Statements.ChartMetric

/-! # The classical geometry of projective space and the phase circle -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

namespace FourDimensions.Internal

/-- Local sections of a quotient of punctured Euclidean space. On the
chosen atlas the charts lift smoothly to representatives in S. The map
φ agrees locally with the quotient coordinates at every representative. -/
def quotientCharts {n : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (Rn n) X]
    (p : Punctured → X) (S : Set (Rn 4)) : Prop :=
  ∀ e ∈ atlas (Rn n) X, ∃ (σ : Rn n → Rn 4) (φ : Rn 4 → Rn n),
    ContDiffOn ℝ ∞ σ e.target ∧
    (∀ y ∈ e.target, σ y ∈ S ∧ ∃ hx : σ y ≠ 0, p ⟨σ y,hx⟩ = e.symm y) ∧
    ∀ x : Punctured, p x ∈ e.source → ContDiffAt ℝ ∞ φ x.val ∧
      ∀ᶠ z in 𝓝 x.val, ∃ hz : z ≠ 0, p ⟨z,hz⟩ ∈ e.source ∧ φ z = e (p ⟨z,hz⟩)

/-- Real projective space with the quotient chord metric, and the product
of a metric circle with real projective space. The selected small charts
have local sections. No function, Hessian or equation is specified. -/
structure ClassicalGeometry : Prop where
  projective : ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : ChartedSpace (Rn 3) X)
    (_ : IsManifold 𝓘(ℝ, Rn 3) ∞ X) (p : Punctured → X),
    chart_metric (n := 3) (X := X) ∧ Function.Surjective p ∧ angularFibers p ∧
    (∀ x y : Sphere, dist (p (unitPoint x)) (p (unitPoint y)) = projectiveDist x y) ∧
    quotientCharts (n := 3) p {x | ‖x‖ = 1}
  cylinder : ∀ ε : ℝ, 0 < ε →
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : ChartedSpace (Rn 4) X)
      (_ : IsManifold 𝓘(ℝ, Rn 4) ∞ X) (p : Punctured → X),
    chart_metric (n := 4) (X := X) ∧ Function.Surjective p ∧ periodicFibers ε p ∧
    (∀ x y, dist (p x) (p y) = periodicDist ε x y) ∧ quotientCharts (n := 4) p {x | x ≠ 0}

end FourDimensions.Internal
end
end

