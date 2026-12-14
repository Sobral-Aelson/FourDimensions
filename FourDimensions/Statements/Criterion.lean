module

public import Mathlib
public import FourDimensions.Statements.Sym
public import FourDimensions.Statements.SupportValues

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- (2.2). The inequalities at the three actual maxima, with one constant. -/
def criterion {X : Type*} [MetricSpace X] (W : Submodule ℝ Sym) (H : X → Sym) : Prop :=
  ∃ b : ℝ, 0 < b ∧
    (∀ p q : X, ∃ m : ℝ, IsGreatest (supportValues W (H p - H q)) m ∧ b * dist p q ≤ m) ∧
    (∀ p : X, ∃ u v : ℝ, IsGreatest (supportValues W (H p)) u ∧ 0 < u ∧
      IsGreatest (supportValues W (-H p)) v ∧ 0 < v)

end FourDimensions
end
end
