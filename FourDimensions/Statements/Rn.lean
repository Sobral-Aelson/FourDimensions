module

public import Mathlib

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Real coordinate spaces with the Euclidean norm. -/
@[reducible] def Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

end FourDimensions
end
end
