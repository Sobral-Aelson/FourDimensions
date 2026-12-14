module

public import FourDimensions.Internal.Limits.Parameters
public import FourDimensions.Statements.LogProfile
public import FourDimensions.Statements.Rescaled
public import FourDimensions.Internal.Geometry.Hopf
public import FourDimensions.Internal.Model.Data

/-! # Parameter families for the local limits of §4.1 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace FourDimensions.Internal

/-- The cubic correction evaluated on its two angular arguments. -/
def cubicTerm (s t : ℝ) := (s - t) * (s ^ 2 + t ^ 2)

/-- The smoothing scale is a square root, giving joint C² dependence at zero scale. -/
def cubicLog (b s t : ℝ) := cubicTerm s t * Real.log (b ^ 2 + (s ^ 2 + t ^ 2))

/-- Original angular coordinate P off the origin. -/
def pOrig (x : Rn 4) := (Y1 x / ‖x‖ ^ 2) ^ 2 - (Y2 x / ‖x‖ ^ 2) ^ 2

/-- Twice the normalized third coordinate. -/
def tOrig (x : Rn 4) := 2 * (B x / ‖x‖ ^ 2)

/-- Family with parameters √a and 1/log a. -/
def originalFamily (p : ℝ × ℝ) (x : Rn 4) :=
  ‖x‖ ^ 2 * (pOrig x / 4 + p.2 * cubicLog p.1 (pOrig x) (tOrig x) / 32) +
    p.1 ^ 2 * B x * Real.log ‖x‖

/-- Squared radius after scaling the second component. -/
def scaleNorm (r : ℝ) (x : Rn 4) := ‖xi x‖ ^ 2 + r ^ 2 * ‖eta x‖ ^ 2

/-- Rotated P after division by the scale. -/
def scaleP (r : ℝ) (x : Rn 4) :=
  2 * (‖xi x‖ ^ 2 - r ^ 2 * ‖eta x‖ ^ 2) * Y2 x / scaleNorm r x ^ 2

/-- Twice z after division by the scale. -/
def scaleT (r : ℝ) (x : Rn 4) := 2 * B x / scaleNorm r x

/-- Parameters are ρ, √(a/ρ²), log(ρ²)/log a and 1/log a, in that order. -/
def chartFamily (p : ℝ × ℝ × ℝ × ℝ) (x : Rn 4) :=
  let r := p.1
  let s := scaleP r x
  let t := scaleT r x
  (-Y2 x) * ‖eta x‖ ^ 2 / scaleNorm r x +
    scaleNorm r x / 32 * (p.2.2.1 * cubicTerm s t + p.2.2.2 * cubicLog p.2.1 s t) +
    p.2.1 ^ 2 * B x * (Real.log (scaleNorm r x) / 2)

/-- The actual sequence of parameters used by the rescaling. -/
def scaleParams (a : Param) (ρ : Scale a) : ℝ × ℝ × ℝ × ℝ :=
  (ρ.val, Real.sqrt (a.val / ρ.val ^ 2), Real.log (ρ.val ^ 2) / Real.log a.val,
    1 / Real.log a.val)

end FourDimensions.Internal
end
end
