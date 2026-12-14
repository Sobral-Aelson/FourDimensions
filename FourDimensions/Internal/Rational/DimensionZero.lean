module

public import FourDimensions.Statements.Rn

/-! # Compact manifolds modeled on the zero vector space -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

/-- Compactness makes the entire system of equations finite when the
chart dimension is zero. No connectedness assumption is needed. -/
theorem finite_zero_dimensional (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace (Rn 0) X] : Finite X := by
  have hd : DiscreteTopology X := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    let e := chartAt (Rn 0) x
    have hx : x ∈ e.source := mem_chart_source _ x
    have he : e.source = {x} :=
      Subset.antisymm (fun y hy => e.injOn hy hx (Subsingleton.elim _ _)) (singleton_subset_iff.mpr hx)
    exact he ▸ e.open_source
  exact finite_of_compact_of_discrete

end FourDimensions.Internal
end
end

