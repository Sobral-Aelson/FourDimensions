module

public import FourDimensions.Statements.Field2

/-! # Limits of scalar fields in coordinates

On open sets, the uniform limits of both coordinate derivatives determine
the two-jet of the pointwise limit.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

variable {ι : Type*} {l : Filter ι} [l.NeBot]

section Derivatives

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Closedness of the two-jet on an open set. Only the derivatives need
uniform convergence. No completeness of the codomain is required. -/
theorem contDiffOn_two_of_tendsto_jet {U : Set E} (hU : IsOpen U)
    {f : ι → E → F} {g : E → F} {A : E → E →L[ℝ] F} {B : E → E →L[ℝ] E →L[ℝ] F}
    (hf : ∀ i, ContDiffOn ℝ 2 (f i) U)
    (hg : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hA : TendstoUniformlyOn (fun i => fderiv ℝ (f i)) A l U)
    (hB : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i))) B l U) :
    ContDiffOn ℝ 2 g U ∧ EqOn (fderiv ℝ g) A U ∧ EqOn (fderiv ℝ (fderiv ℝ g)) B U := by
  have h1 (i) : ContDiffOn ℝ 1 (fderiv ℝ (f i)) U :=
    (hf i).fderiv_of_isOpen hU (by norm_num)
  have dg (x) (hx : x ∈ U) : HasFDerivAt g (A x) x :=
    hasFDerivAt_of_tendsto_locally_uniformly_on' hU hA.tendstoLocallyUniformlyOn
      (fun i => (hf i).differentiableOn (by norm_num)) hg hx
  have dA (x) (hx : x ∈ U) : HasFDerivAt A (B x) x :=
    hasFDerivAt_of_tendsto_locally_uniformly_on' hU hB.tendstoLocallyUniformlyOn
      (fun i => (h1 i).differentiableOn one_ne_zero) (fun _ hy => hA.tendsto_at hy) hx
  have eA : EqOn (fderiv ℝ g) A U := fun _ hx => (dg _ hx).fderiv
  have eB : EqOn (fderiv ℝ A) B U := fun _ hx => (dA _ hx).fderiv
  have cB : ContinuousOn B U := hB.continuousOn (Eventually.of_forall fun i =>
    (h1 i).continuousOn_fderiv_of_isOpen hU le_rfl).frequently
  have cA : ContDiffOn ℝ 1 A U := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).mpr
      ⟨fun _ hx => (dA _ hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.mpr (cB.congr eB)
  refine ⟨?_, eA, fun x hx => ?_⟩
  · exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hU).mpr
      ⟨fun _ hx => (dg _ hx).differentiableAt.differentiableWithinAt, by simp, cA.congr eA⟩
  · have he : fderiv ℝ g =ᶠ[𝓝 x] A := (hU.eventually_mem hx).mono fun _ hy => eA hy
    exact he.fderiv_eq.trans (eB hx)

end Derivatives

variable {n : ℕ}

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Rn n) X] [IsManifold 𝓘(ℝ, Rn n) ∞ X]

/-- A pointwise limit of scalar fields is C² when the first two chart
derivatives converge uniformly on patches whose interiors cover. -/
theorem contMDiff_two_of_tendsto_jet_cover
    {S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))}
    (hs : ∀ t ∈ S, t.1 ∈ atlas (Rn n) X ∧ t.2 ⊆ t.1.target)
    (hc : ∀ p : X, ∃ t ∈ S, p ∈ t.1.source ∧ t.1 p ∈ interior t.2)
    {f : ι → Field2 n X} {g : X → ℝ}
    (hg : ∀ p, Tendsto (fun i => (f i).val p) l (𝓝 (g p)))
    (hlim : ∀ t ∈ S, ∃ A B,
      TendstoUniformlyOn (fun i => fderiv ℝ ((f i).val ∘ t.1.symm)) A l t.2 ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ ((f i).val ∘ t.1.symm))) B l t.2) :
    ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) 2 g := by
  intro p
  obtain ⟨t, ht, hsour, hx⟩ := hc p
  obtain ⟨he, hsub⟩ := hs t ht
  obtain ⟨A, B, hA, hB⟩ := hlim t ht
  have hf (i) : ContDiffOn ℝ 2 ((f i).val ∘ t.1.symm) (interior t.2) :=
    ((f i).property.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he))).contDiffOn.mono
        (interior_subset.trans hsub)
  have hd := (contDiffOn_two_of_tendsto_jet (g := g ∘ t.1.symm) isOpen_interior hf
    (fun y _ => hg (t.1.symm y)) (hA.mono interior_subset) (hB.mono interior_subset)).1
  have hp := hd.contDiffAt (isOpen_interior.mem_nhds hx)
  have hchart : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) 2 t.1 p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hsour
  apply (hp.contMDiffAt.comp p hchart).congr_of_eventuallyEq
  exact (t.1.open_source.eventually_mem hsour).mono fun _ hy => congrArg g (t.1.left_inv hy).symm

end FourDimensions.Internal
end
end
