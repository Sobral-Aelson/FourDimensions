module

public import FourDimensions.Internal.Stage.Projective
public import FourDimensions.Internal.Stage.CylinderAtlas

/-! # The two quotient geometries for the rational examples -/

public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Manifold

namespace FourDimensions.Internal

/-- Logarithmic radius modulo 2π/ε and the unoriented angular direction.
The geometry and both chart bounds are constructed for each positive ε. -/
theorem cylinder_quotient (ε : ℝ) (he : 0 < ε) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : ChartedSpace (Rn 4) X)
      (_ : IsManifold 𝓘(ℝ, Rn 4) ∞ X) (p : Punctured → X),
      chart_metric (n := 4) (X := X) ∧ Function.Surjective p ∧ periodicFibers ε p ∧
      (∀ x y, dist (p x) (p y) = periodicDist ε x y) ∧ quotientCharts (n := 4) p {x | x ≠ 0} := by
  let p := ε⁻¹ * (2 * Real.pi)
  let : Fact (0 < p) := ⟨by unfold p; positivity⟩
  obtain ⟨C,hq⟩ := Projective.exists_atlas
  obtain ⟨D,hm,h⟩ := Cylinder.exists_atlas p hq (Projective.chart_comparison hq)
  exact ⟨Cylinder.Space p, inferInstance, inferInstance, D, manifold_of_quotientCharts h,
    Cylinder.project p, hm, Cylinder.project_surjective p, Cylinder.project_fibers he rfl,
    Cylinder.dist_project he rfl, h⟩

/-- Both geometric inputs of the revised joint theorem. -/
theorem classical_geometry : ClassicalGeometry :=
  ⟨projective_quotient, cylinder_quotient⟩

end FourDimensions.Internal
end
end
