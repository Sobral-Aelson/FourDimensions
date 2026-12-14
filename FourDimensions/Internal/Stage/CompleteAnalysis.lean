module

public import FourDimensions.Internal.Stage.AnalysisAssembly
public import FourDimensions.Internal.Stage.ManifoldShift
public import FourDimensions.Internal.Stage.LinearInterior
public import FourDimensions.Internal.Stage.InteriorIteration

/-! # Unconditional analytic inputs for the rational perturbation theorem -/

public section
set_option autoImplicit false
open scoped ContDiff Manifold

namespace FourDimensions.Internal

universe u

/-- Interior smoothness at an elliptic jet, in every dimension. -/
theorem interior_bootstrap (n : ℕ) : InteriorBootstrap n :=
  interior_bootstrap_of_linear_estimate (linear_interior_estimate n)

/-- Transfer interior smoothness to the original chartwise equation. -/
theorem smooth_bootstrap {n : ℕ} {X : Type u} [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] : SmoothBootstrap n X :=
  smooth_bootstrap_of_interior (interior_bootstrap n)

/-- All five analytical inputs, with the original universe and guards. -/
theorem classical_analysis : ClassicalAnalysis.{u} :=
  classical_analysis_of_pde (fun _ _ _ _ _ _ _ hm => shifted_solvability hm)
    (fun n _ => interior_bootstrap n)

end FourDimensions.Internal
end
