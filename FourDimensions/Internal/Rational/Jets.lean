module

public import FourDimensions.Internal.Rational.HolderSpace
public import FourDimensions.Internal.Rational.Linearization
public import FourDimensions.Internal.Rational.Domains

/-! # The Hölder two-jet graph on a manifold -/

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

attribute [local instance] Metric.Sigma.metricSpace
local instance arrayModule {D E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Module ℝ (HolderArray D E) := inferInstance
local instance holderModule {D E : Type*} [MetricSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Module ℝ (HolderSpace α D E) := inferInstance

/-- The nonconstant parts of the coordinate two-jet. -/
abbrev JetPair (n : ℕ) :=
  (Rn n →L[ℝ] ℝ) × (Rn n →L[ℝ] Rn n →L[ℝ] ℝ)

abbrev ChartSites (S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))) :=
  Σ t : ↥S, ↥t.val.2

/-- Function values use the manifold metric. Both derivatives are stored
on each coordinate patch with its Euclidean metric. -/
abbrev JetArray (α : Ioo (0 : ℝ) 1) (S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))) :=
  HolderSpace α X ℝ × HolderSpace α (ChartSites S) (JetPair n)

/-- The graph of values and the two ordinary coordinate derivatives. -/
@[expose] def matchesJets (z : JetArray α S) (u : Field2 n X) : Prop :=
  (∀ x, holderEval α ℝ x z.1 = u.val x) ∧
    ∀ t : ↥S, ∀ y : ↥t.val.2,
      let f := u.val ∘ t.val.1.symm
      holderEval α (JetPair n) (⟨t,y⟩ : ChartSites S) z.2 = (fderiv ℝ f y.val, fderiv ℝ (fderiv ℝ f) y.val)

theorem matchesJets_zero (α : Ioo (0 : ℝ) 1)
    (S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))) :
    matchesJets (0 : JetArray α S) (fieldConst n X 0) := by
  refine ⟨fun x => map_zero (holderEval α ℝ x), fun t y => ?_⟩
  change (0 : JetPair n) = (fderiv ℝ (0 : Rn n → ℝ) y.val,
    fderiv ℝ (fderiv ℝ (0 : Rn n → ℝ)) y.val)
  simp
  rfl

theorem matchesJets.line (hs : openChartCover S)
    {z w : JetArray α S} {u v : Field2 n X} (hu : matchesJets z u)
    (hv : matchesJets w v) (c : ℝ) : matchesJets (z + c • w) (fieldLine u v c) := by
  constructor
  · intro x
    change holderEval α ℝ x (z.1 + c • w.1) = u.val x + c • v.val x
    rw [map_add,map_smul,hu.1,hv.1]
  intro t y
  let e := t.val.1
  have he : e ∈ atlas (Rn n) X := (hs.1 _ t.property).1
  have hy : y.val ∈ e.target := (hs.1 _ t.property).2.2.2 (subset_closure y.property)
  have h (k : Field2 n X) : ContDiffAt ℝ 2 (k.val ∘ e.symm) y.val :=
    (k.property.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he))).contDiffOn
      |>.contDiffAt (e.open_target.mem_nhds hy)
  obtain ⟨h₁,h₂⟩ := line_jet (h u) (h v) c
  change holderEval α (JetPair n) (⟨t,y⟩ : ChartSites S) (z.2 + c • w.2) =
    (fderiv ℝ (u.val ∘ e.symm + c • (v.val ∘ e.symm)) y.val,
      fderiv ℝ (fderiv ℝ (u.val ∘ e.symm + c • (v.val ∘ e.symm))) y.val)
  rw [map_add,map_smul,hu.2,hv.2,h₁,h₂]
  rfl

/-- The C²,α graph. Completeness uses closedness under limits of all
the displayed coordinates, including the values of the underlying field. -/
@[expose] def jetGraph (α : Ioo (0 : ℝ) 1) (hs : openChartCover S) :
    Submodule ℝ (JetArray α S) where
  carrier := {z | ∃ u : Field2 n X, matchesJets z u}
  zero_mem' := ⟨_,matchesJets_zero α S⟩
  add_mem' := by
    rintro z w ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨_,by simpa only [one_smul] using matchesJets.line hs hu hv 1⟩
  smul_mem' := by
    rintro c z ⟨u,hu⟩
    exact ⟨_,by simpa only [zero_add] using matchesJets.line hs (matchesJets_zero α S) hu c⟩

end FourDimensions.Internal
end
end

