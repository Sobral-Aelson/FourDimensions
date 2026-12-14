module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Sym
public import FourDimensions.Statements.Elliptic
public import FourDimensions.Statements.Viscosity
public import FourDimensions.Statements.LipGradient
import FourDimensions.Internal.ExistsLipschitzGradient

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Theorem 1.2. Entire singular solution with globally Lipschitz derivative. -/
theorem exists_lipschitz_gradient :
    ∃ (F : Sym → ℝ) (v : Rn 4 → ℝ), elliptic F ∧ ContDiff ℝ ∞ F ∧
      F 0 = 0 ∧ viscosity F v ∧ ContDiffOn ℝ ∞ v {x | x ≠ 0} ∧
      lip_gradient v univ ∧ ¬ DifferentiableAt ℝ (fderiv ℝ v) 0 :=
  by exact FourDimensions.Internal.exists_lipschitz_gradient
end FourDimensions
end
end
