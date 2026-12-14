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

/-- Remark 4.3. Local contact tests at interior points of the open unit ball. -/
def viscosity_ball (F : Sym → ℝ) (u : Rn 4 → ℝ) : Prop :=
  ContinuousOn u (Metric.ball 0 1) ∧ ∀ x ∈ Metric.ball (0 : Rn 4) 1,
    ∀ φ : Rn 4 → ℝ, ContDiffAt ℝ 2 φ x → φ x = u x →
    ∃ M : Sym, has_hessian φ x M ∧
      ((∀ᶠ y in 𝓝 x, u y ≤ φ y) → 0 ≤ F M) ∧
      ((∀ᶠ y in 𝓝 x, φ y ≤ u y) → F M ≤ 0)

end FourDimensions
end
end
