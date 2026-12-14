module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Sym
public import FourDimensions.Statements.HasHessian

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §1.1. Two-sided local contact tests for (1.1) on all of real four-space. -/
def viscosity (F : Sym → ℝ) (u : Rn 4 → ℝ) : Prop :=
  Continuous u ∧ ∀ (x : Rn 4) (φ : Rn 4 → ℝ), ContDiffAt ℝ 2 φ x → φ x = u x →
    ∃ M : Sym, has_hessian φ x M ∧
      ((∀ᶠ y in 𝓝 x, u y ≤ φ y) → 0 ≤ F M) ∧
      ((∀ᶠ y in 𝓝 x, φ y ≤ u y) → F M ≤ 0)

end FourDimensions
end
end
