module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.B
public import FourDimensions.Statements.Param
public import FourDimensions.Statements.Punctured
public import FourDimensions.Statements.Z
public import FourDimensions.Statements.RotatedP

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- (4.1)–(4.2). The logarithmic solution expressed in that chart. -/
def rotatedLog (a : Param) (x : Rn 4) : ℝ := by
  classical
  exact if hx : x = 0 then 0 else
    let y : Punctured := ⟨x,hx⟩
    let p := rotatedP y
    let g := p ^ 2 + 4 * z y ^ 2
    ‖x‖ ^ 2 * (p / 4 + (p - 2 * z y) * g / 32 *
      (Real.log (a.val + g) / Real.log a.val)) + a.val * B x * Real.log ‖x‖

end FourDimensions
end
end
