module

public import FourDimensions.Internal.Rational.JetSpace

/-! # The inclusion and evaluation maps of the shifted equation -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open scoped Manifold

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
    {S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))}

attribute [local instance] Metric.Sigma.metricSpace arrayModule holderModule

/-- The underlying field is determined by the value coordinates of
a compatible array. Its stored derivatives are its actual derivatives. -/
@[expose] def jetField {hs : openChartCover S} (z : ↥(jetGraph α hs)) : Field2 n X :=
  ⟨fun p => holderEval α ℝ p z.val.1, by
    obtain ⟨u,hu⟩ := z.property
    rw [show (fun p => holderEval α ℝ p z.val.1) = u.val from funext hu.1]
    exact u.property⟩

theorem jetField_spec {hs : openChartCover S} (z : ↥(jetGraph α hs)) :
    matchesJets z.val (jetField z) :=
  by
    obtain ⟨u,hu⟩ := z.property
    have e : jetField z = u := Subtype.ext (funext hu.1)
    exact e.symm ▸ hu

/-- Forgetting the derivatives is continuous for the two chosen norms. -/
@[expose] def jetInclusion (α : Ioo (0 : ℝ) 1) (hs : openChartCover S) :
    ↥(jetGraph α hs) →L[ℝ] HolderSpace α X ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).comp (jetGraph α hs).subtypeL

theorem jetInclusion_eval {hs : openChartCover S} (z : ↥(jetGraph α hs)) (p : X) :
    holderEval α ℝ p (jetInclusion α hs z) = (jetField z).val p :=
  (jetField_spec z).1 p

end FourDimensions.Internal
end
end
