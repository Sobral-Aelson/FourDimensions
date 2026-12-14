module

public import Mathlib
public import FourDimensions.Statements.Param
public import FourDimensions.Statements.Punctured
public import FourDimensions.Statements.Hopf
public import FourDimensions.Statements.Z
public import FourDimensions.Statements.P
public import FourDimensions.Statements.G

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- (1.5). No value of the angular profile is assigned at zero. -/
def phi (a : Param) (x : Punctured) : ℝ :=
  ‖x.val‖ ^ 2 * (P (hopf x) / 4 + (P (hopf x) - 2 * z x) * G x / 32 *
    (Real.log (a.val + G x) / Real.log a.val))

end FourDimensions
end
end
