module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Sphere

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Smooth scalar functions on the embedded sphere, by local smooth extensions. -/
def smooth_sphere (h : Sphere → ℝ) : Prop :=
  ∀ p : Sphere, ∃ (U : Set (Rn 4)) (f : Rn 4 → ℝ),
    IsOpen U ∧ p.val ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      ∀ q : Sphere, q.val ∈ U → h q = f q.val

end FourDimensions
end
end
