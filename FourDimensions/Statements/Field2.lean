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

/-- §6. Scalar functions admitting a classical two-jet at every point, with C² regularity. -/
@[reducible] def Field2 (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] :=
  {h : X → ℝ // ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) 2 h}

end FourDimensions
end
end
