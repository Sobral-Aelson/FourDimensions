module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Xi
public import FourDimensions.Statements.Eta
public import FourDimensions.Statements.Coords
public import FourDimensions.Statements.Param
public import FourDimensions.Statements.RotatedLog
public import FourDimensions.Statements.Scale

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- (4.2). Transverse blow-up after subtracting the quadratic term. -/
def rescaled (a : Param) (ρ : Scale a) (x : Rn 4) : ℝ :=
  (rotatedLog a (coords (xi x) (ρ.val • eta x)) -
    ρ.val * (conj (xi x) * eta x).re) / ρ.val ^ 3

end FourDimensions
end
end
