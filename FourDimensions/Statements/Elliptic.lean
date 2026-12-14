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

/-- (1.2). Increasing ellipticity with one pair of global constants. -/
def elliptic (F : Sym → ℝ) : Prop :=
  ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ M N : Sym, psd N →
    l * tr N ≤ F (M + N) - F M ∧ F (M + N) - F M ≤ L * tr N

end FourDimensions
end
end
