module

public import FourDimensions.Internal.Stage.SphereModel
import FourDimensions.Internal.Stage.RotationClosure
import FourDimensions.Internal.Stage.RotationEvaluation

/-! # The complete spherical parameter space with the exact rotation norm -/

public section
set_option autoImplicit false

namespace FourDimensions.Internal

/-- Complete the arrays of derivatives of smooth functions, then differentiate
the cutoff radial evaluation on the completion. Empty spheres are allowed. -/
theorem sphere_calculus (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : SphereCalculus E := by
  obtain ⟨Q,_,_,_,⟨m⟩⟩ := exists_rotation_model E
  exact ⟨Q,inferInstance,inferInstance,inferInstance,m.exists_sphere_model⟩

end FourDimensions.Internal
end
