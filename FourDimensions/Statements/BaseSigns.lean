module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Sphere
public import FourDimensions.Statements.Punctured
public import FourDimensions.Statements.G
public import FourDimensions.Statements.UnitPoint
public import FourDimensions.Statements.BothSigns
public import FourDimensions.Statements.Base
public import FourDimensions.Statements.SameException
import FourDimensions.Internal.BaseSigns

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Proposition 3.3. Two signs for the homogeneous Hessian and its tangent derivative. -/
theorem base_signs :
    ∃ f : Rn 4 → ℝ, (∀ x : Punctured, f x.val = base x) ∧
      (let H := fun (x v : Rn 4) => fderiv ℝ (fderiv ℝ f) x v v
       (∀ x y : Sphere, x.val ≠ y.val → x.val ≠ -y.val → ¬ same_exception x y →
        both_signs (fun v => H x.val v - H y.val v)) ∧
      (∀ x : Sphere, G (unitPoint x) ≠ 0 → ∀ X : Rn 4, X ≠ 0 → ⟪x.val, X⟫ = 0 →
        both_signs (fun v => fderiv ℝ (fun y => H y v) x.val X))) :=
  by exact FourDimensions.Internal.base_signs
end FourDimensions
end
end
