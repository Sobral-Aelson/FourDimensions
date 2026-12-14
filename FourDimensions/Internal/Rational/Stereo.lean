module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Lp.WithLp

/-! # Inverse stereographic coordinates for Proposition 6.1

The orthogonal sum keeps the inner product norm on the ambient space
of the sphere, including in dimension zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace FourDimensions.Internal

/-- Inverse stereographic projection, with the final coordinate negative at zero. -/
def stereo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y : E) :
    WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 ((2 / (1 + ‖y‖ ^ 2)) • y, (‖y‖ ^ 2 - 1) / (1 + ‖y‖ ^ 2))

end FourDimensions.Internal
end
end
