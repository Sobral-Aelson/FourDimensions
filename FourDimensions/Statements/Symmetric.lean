module

public import Mathlib

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §1.1. The real symmetric subspace, with the ambient Frobenius inner product. -/
def symmetric : Submodule ℝ (EuclideanSpace ℝ (Fin 4 × Fin 4)) where
  carrier := {m | ∀ i j, m (i,j) = m (j,i)}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i j
    exact congrArg₂ (· + ·) (hx i j) (hy i j)
  smul_mem' := by
    intro c x hx i j
    exact congrArg (c • ·) (hx i j)

end FourDimensions
end
end
