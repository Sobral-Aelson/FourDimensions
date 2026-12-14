module

public import FourDimensions.Internal.Rational.JetShift
public import FourDimensions.Internal.Rational.JetPatch
public import FourDimensions.Internal.Rational.OpenCover

/-! # A concrete domain for the classical input statements -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

namespace FourDimensions.Internal

universe u

variable {n : ℕ} {X : Type u} [MetricSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
  {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]

attribute [local instance] Metric.Sigma.metricSpace arrayModule holderModule

/-- Scalar fields identified isometrically with the concrete compatible
two-jet graph for a finite, relatively compact open chart cover. -/
def JetDomain (u : U → Field2 n X) (i : U →L[ℝ] HolderSpace α X ℝ) : Prop :=
  (∀ v x, holderEval α ℝ x (i v) = (u v).val x) ∧
  ∃ S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n)), S.Finite ∧
    ∃ hs : openChartCover S, ∃ e : U ≃ₗᵢ[ℝ] ↥(jetGraph α hs), ∀ v, matchesJets (e v).val (u v)

/-- For any prescribed neighborhoods we use the actual two-jet space,
with enough open patches to control every request simultaneously. -/
theorem realize_domain [CompactSpace X] (α : Ioo (0 : ℝ) 1)
    (S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))) (hS : S.Finite)
    (hs : ∀ t ∈ S, t.1 ∈ atlas (Rn n) X ∧ IsCompact t.2 ∧ t.2 ⊆ t.1.target) :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (u : V → Field2 n X) (i : V →L[ℝ] HolderSpace α X ℝ), JetDomain u i ∧
      ∀ v δ, ‖v‖ ≤ δ → ∀ t ∈ S, holder_patch α δ t.2 ((u v).val ∘ t.1.symm) := by
  obtain ⟨S',hf,ho,he⟩ := exists_openChartCover hS hs
  let V := ↥(jetGraph α ho)
  refine ⟨V,inferInstance,inferInstance,inferInstance,
    jetField (α := α) (hs := ho),jetInclusion α ho,?_,?_⟩
  · exact ⟨fun v x => jetInclusion_eval v x,S',hf,ho,
      LinearIsometryEquiv.refl ℝ V,fun v => jetField_spec v⟩
  · exact fun v _ hv => (jetField_spec v).patches ho hv he

end FourDimensions.Internal
end
end

