module

public import FourDimensions.Internal.Stage.SchauderReduction
public import FourDimensions.Internal.Stage.BootstrapReduction
import FourDimensions.Internal.Stage.SphereCalculus
import FourDimensions.Internal.Stage.HolderAction
import FourDimensions.Internal.Stage.TubularExtension

/-! # Combining shifted solvability and interior regularity -/

public section
set_option autoImplicit false
open scoped ContDiff Manifold

namespace FourDimensions.Internal

universe u

/-- The two PDE results enter as arguments. The other three fields are
supplied by the rotation model, the bounded jet action and local extensions. -/
theorem classical_analysis_of_pde
    (solve : ∀ (n : ℕ) (X : Type u) [MetricSpace X] [CompactSpace X]
      [ChartedSpace (Rn n) X] [IsManifold 𝓘(ℝ, Rn n) ∞ X],
      0 < n → chart_metric (n := n) (X := X) → ShiftedSolvability n X)
    (regular : ∀ n : ℕ, 0 < n → InteriorBootstrap n) :
    ClassicalAnalysis.{u} := by
  refine ⟨fun E _ _ _ => sphere_calculus E, ?_⟩
  intro n X _ _ _ _ hn hm
  exact ⟨holder_action hm, tubular_extension,
    schauder_path_of_solvability hm (solve n X hn hm),
    smooth_bootstrap_of_interior (regular n hn)⟩

end FourDimensions.Internal
end
