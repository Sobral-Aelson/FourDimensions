module

public import FourDimensions.Statements.SameException
public import FourDimensions.Statements.BothSigns
public import FourDimensions.Statements.Base
public import FourDimensions.Statements.Coords
public import FourDimensions.Statements.DiskInequalities

/-! # Coordinates for the homogeneous Hessian in §3 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate RealInnerProductSpace
namespace FourDimensions.Internal

/-- Total representative of the homogeneous profile. -/
def homogeneous (x : Rn 4) : ℝ := (Y1 x ^ 2 - Y2 x ^ 2) / (4 * ‖x‖ ^ 2)

/-- Coordinates on the Hopf disk at a unit lift. -/
def planar (x : Rn 4) : Rn 2 := !₂[Y1 x, Y2 x]

/-- Polarization of the first quadratic coordinate. -/
def polOne (x v : Rn 4) : ℝ := (conj (xi x) * xi v - conj (eta x) * eta v).re

/-- Polarization of the second quadratic coordinate. -/
def polTwo (x v : Rn 4) : ℝ := (conj (xi x) * eta v + conj (eta x) * xi v).re

/-- A cone vector with real coefficients and common complex multiplier. -/
def planeVec (w : ℂ) (s t : ℝ) := coords (w * s) (w * t)

/-- The scalar in the rank-one oscillatory term in (3.4). -/
def oscFactor (x : Rn 4) : ℂ :=
  (2 * conj (xi x) * conj (eta x)) ^ 2 - (conj (xi x) ^ 2 - conj (eta x) ^ 2) ^ 2

/-- The oscillatory part evaluated on a real pair. -/
def swing (x : Rn 4) (s t : ℝ) : ℂ :=
  oscFactor x * (xi x * t - eta x * s) ^ 2

/-- Scalar version of the phase-independent part of the split formula. -/
def fixedPart (h : Rn 2) (s t : ℝ) : ℝ :=
  -P h * (s ^ 2 + t ^ 2) + diskMap h 0 * (s ^ 2 - t ^ 2) + diskMap h 1 * (2 * s * t)

/-- Oscillation with complex phase w. -/
def oscPart (x : Rn 4) (w : ℂ) (s t : ℝ) : ℝ :=
  (w ^ 2 * swing x s t).re

end FourDimensions.Internal
end
end
