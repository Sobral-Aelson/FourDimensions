module

public import FourDimensions.Internal.Rational.JetLimits

/-! # Completeness of the Hölder two-jet graph -/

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

/-- The norm limit of compatible arrays is the array of a genuine C²
field. Openness gives derivative identities throughout each chart domain. -/
theorem jetGraph_closed (α : Ioo (0 : ℝ) 1) (hs : openChartCover S) :
    IsClosed (jetGraph α hs : Set (JetArray α S)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro z w h hz
  have hf : ∀ i, ∃ u, matchesJets (z i) u := h
  choose u hu using hf
  have hc (t) (ht : t ∈ S) : t.1 ∈ atlas (Rn n) X ∧ t.2 ⊆ t.1.target :=
    ⟨(hs.1 t ht).1,subset_closure.trans (hs.1 t ht).2.2.2⟩
  have hp (p : X) : ∃ t ∈ S, p ∈ t.1.source ∧ t.1 p ∈ interior t.2 := by
    obtain ⟨t,ht,he,hy⟩ := hs.2 p
    exact ⟨t,ht,he,by rwa [(hs.1 t ht).2.1.interior_eq]⟩
  let g := fun p : X => holderEval α ℝ p w.1
  have hg (p : X) : Tendsto (fun i => (u i).val p) atTop (𝓝 (g p)) := by
    have ht := ((holderEval α ℝ p).continuous.comp continuous_fst).tendsto w |>.comp hz
    exact ht.congr (fun i => (hu i).1 p)
  have hd : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) 2 g := by
    refine contMDiff_two_of_tendsto_jet_cover hc hp hg (fun t ht => ?_)
    obtain ⟨A,B,hA,hB,_⟩ := jet_uniform hu hz ⟨t,ht⟩
    exact ⟨A,B,hA,hB⟩
  refine ⟨⟨g,hd⟩, fun _ => rfl, ?_⟩
  intro t y
  obtain ⟨A,B,hA,hB,he⟩ := jet_uniform hu hz t
  obtain ⟨he',hsub⟩ := hc _ t.property
  have hd' (i) : ContDiffOn ℝ 2 ((u i).val ∘ t.val.1.symm) t.val.2 :=
    ((u i).property.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he'))).contDiffOn.mono hsub
  obtain ⟨_,h₁,h₂⟩ := contDiffOn_two_of_tendsto_jet (g := g ∘ t.val.1.symm)
    (hs.1 _ t.property).2.1 hd' (fun x _ => hg (t.val.1.symm x)) hA hB
  exact (he y).trans (congrArg₂ Prod.mk (h₁ y.property).symm (h₂ y.property).symm)

/-- Completeness for the C²,α data on a finite family of patches.
The same closed-graph proof works for uniformly controlled families. -/
instance jetGraph_complete (hs : openChartCover S) :
    CompleteSpace ↥(jetGraph α hs) :=
  (jetGraph_closed α hs).completeSpace_coe

end FourDimensions.Internal
end
end

