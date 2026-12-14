module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.B
public import FourDimensions.Statements.Param
public import FourDimensions.Statements.Phi

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Remark 4.3. The power profile with its prescribed value at the origin. -/
def powerProfile (a : Param) (δ : Ioo (0 : ℝ) 1) (x : Rn 4) : ℝ := by
  classical
  exact if h : x = 0 then 0 else ‖x‖ ^ (-δ.val) * (phi a ⟨x,h⟩ - a.val / δ.val * B x)

end FourDimensions
end
end
