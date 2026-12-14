module

public import Mathlib
public import FourDimensions.Statements.Sym
public import FourDimensions.Statements.Tr
public import FourDimensions.Statements.Psd

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §2. All values in the support maximum, with the trace pairing. -/
def supportValues (W : Submodule ℝ Sym) (M : Sym) : Set ℝ :=
  {r | ∃ A : Sym, psd A ∧ tr A = 1 ∧ (∀ Z ∈ W, ⟪A, Z⟫ = 0) ∧ ⟪A, M⟫ = r}

end FourDimensions
end
end
