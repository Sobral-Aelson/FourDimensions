module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Sym
public import FourDimensions.Statements.Form

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Real Fréchet Hessian at a twice differentiable point, as a relation. -/
def has_hessian (f : Rn 4 → ℝ) (x : Rn 4) (M : Sym) : Prop :=
  (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (fderiv ℝ f) x ∧
    ∀ v w, fderiv ℝ (fderiv ℝ f) x v w = form M v w

end FourDimensions
end
end
