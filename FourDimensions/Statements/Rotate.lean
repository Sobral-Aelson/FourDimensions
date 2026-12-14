module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Xi
public import FourDimensions.Statements.Eta
public import FourDimensions.Statements.Coords

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §5. Mixing of the two complex coordinates. -/
def rotate (t : ℝ) (x : Rn 4) : Rn 4 :=
  let c := (Real.cos (t / 2) : ℂ)
  let s := Complex.I * Real.sin (t / 2)
  coords (xi x * c - s * eta x) (eta x * c - s * xi x)

end FourDimensions
end
end
