module

public import FourDimensions.Internal.Stage.Recover

/-! # Standard instances for the stereographic target -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

namespace FourDimensions.Internal

/-- The inherited inner product on the normal space. -/
abbrev normalPartInner (W : Submodule ℝ Sym) : InnerProductSpace ℝ ↥(normalSpace W) :=
  inferInstance

/-- The product with the vertical real line. -/
abbrev normalProductInner (W : Submodule ℝ Sym) :
    InnerProductSpace ℝ (WithLp 2 (↥(normalSpace W) × ℝ)) :=
  @WithLp.instProdInnerProductSpace ℝ ↥(normalSpace W) ℝ _ _ (normalPartInner W) _ _

theorem normalProductFinite (W : Submodule ℝ Sym) :
    FiniteDimensional ℝ (WithLp 2 (↥(normalSpace W) × ℝ)) := inferInstance

end FourDimensions.Internal
end
end

