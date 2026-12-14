module

public import FourDimensions.Internal.Periodic.Profile
public import FourDimensions.Statements.PhaseDist

/-! # Diagonal Hessians for the periodic expansion in §5 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace FourDimensions.Internal

/-- The Hessian of the smooth remainder transported by a fixed phase. -/
def regularH (a : Param) (ε t : ℝ) (x v : Rn 4) :=
  diagH (vRegular a ε) (turn t x) (turn t v)

/-- The diagonal Hessian on the logarithmic lift of a phase. -/
def phaseH (a : Param) (ε t : ℝ) (x v : Rn 4) :=
  diagH (periodicV a ε) (Real.exp (t / ε) • x) v

end FourDimensions.Internal
end
end
