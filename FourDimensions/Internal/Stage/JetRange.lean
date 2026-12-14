module

public import FourDimensions.Internal.Stage.SchauderReduction
public import FourDimensions.Internal.Stage.BootstrapReduction
import FourDimensions.Internal.Stage.HolderChartSites
import FourDimensions.Internal.Stage.LocalHolder

/-! # Realizing local Hölder solutions in an arbitrary two-jet domain -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

universe u

variable {n : ℕ} {X : Type u} [MetricSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
  {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {u : U → Field2 n X} {i : U →L[ℝ] HolderSpace α X ℝ}

attribute [local instance] Metric.Sigma.metricSpace arrayModule holderModule

/-- Local two-point Hölder regularity of the actual Hessian. No jet
realization or auxiliary finite cover is part of this condition. -/
def ChartHolder (α : Ioo (0 : ℝ) 1) (f : Field2 n X) : Prop :=
  ∀ e ∈ atlas (Rn n) X, ∀ y ∈ e.target,
    LocalPower α (fderiv ℝ (fderiv ℝ (f.val ∘ e.symm))) y

private theorem field_holder [CompactSpace X] (hm : chart_metric (n := n) (X := X))
    (f : Field2 n X) (α : Ioo (0 : ℝ) 1) :
    ∃ w : HolderSpace α X ℝ, ∀ x, holderEval α ℝ x w = f.val x := by
  apply exists_holder_of_local
  intro x
  let e := chartAt (Rn n) x
  have he : e ∈ atlas (Rn n) X := chart_mem_atlas _ _
  have hx : x ∈ e.source := mem_chart_source _ _
  have hd : ContDiffAt ℝ 1 (f.val ∘ e.symm) (e x) :=
    ((f.property.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he))).contDiffOn
        |>.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).of_le (by norm_num)
  obtain ⟨s,hs,C,hC,h⟩ := localPower_of_smooth α hd
  obtain ⟨V,hV,hsub,_,L,_,hL,hl⟩ := hm e he x hx
  refine ⟨V ∩ e ⁻¹' s,inter_mem hV ((e.continuousAt hx).preimage_mem_nhds hs),
    C * L ^ α.val,by positivity,fun a ha b hb => ?_⟩
  have h₁ := h (e a) ha.2 (e b) hb.2
  simp only [Function.comp_apply, e.left_inv (hsub ha.1), e.left_inv (hsub hb.1)] at h₁
  have h₂ := Real.rpow_le_rpow (norm_nonneg _) (hl a ha.1 b hb.1).2 α.property.1.le
  rw [Real.mul_rpow hL.le dist_nonneg] at h₂
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hC)

/-- The range is independent of the realization and finite cover.
It is precisely the locally C²,α fields, with the original exponent. -/
theorem JetDomain.mem_range_iff [CompactSpace X] (hu : JetDomain u i)
    (hm : chart_metric (n := n) (X := X)) (f : Field2 n X) :
    f ∈ range u ↔ ChartHolder α f := by
  constructor
  · rintro ⟨v,rfl⟩ e he y hy
    have h := hu.solution_hessian v (h := fieldConst n X 0)
      contMDiff_const he (e.map_target hy)
    have hz : fieldLine (fieldConst n X 0) (u v) 1 = u v := by
      apply Subtype.ext
      funext x
      change (0 : ℝ) + (1 : ℝ) • (u v).val x = _
      rw [one_smul,zero_add]
    rwa [hz,e.right_inv hy] at h
  intro hf
  obtain ⟨_,S,hS,hs,E,hE⟩ := hu
  obtain ⟨w,hw⟩ := field_holder hm f α
  let J := fun (t : ↥S) (y : Rn n) =>
    (fderiv ℝ (f.val ∘ t.val.1.symm) y, fderiv ℝ (fderiv ℝ (f.val ∘ t.val.1.symm)) y)
  have hJ (t : ↥S) (y) (hy : y ∈ closure t.val.2) : LocalPower α (J t) y := by
    obtain ⟨he,_,_,hsub⟩ := hs.1 _ t.property
    have hd : ContDiffAt ℝ 2 (f.val ∘ t.val.1.symm) y :=
      (f.property.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he))).contDiffOn
          |>.contDiffAt (t.val.1.open_target.mem_nhds (hsub hy))
    exact (localPower_of_smooth α (hd.fderiv_right (m := 1) (by norm_num))).prodMk
      (hf _ he y (hsub hy))
  obtain ⟨z,hz⟩ := holder_chart_sites hS hs J hJ
  let a : ↥(jetGraph α hs) := ⟨(w,z), f, hw, hz⟩
  obtain ⟨v,hv⟩ := E.surjective a
  refine ⟨v,Subtype.ext (funext fun x => ?_)⟩
  rw [← (hE v).1 x, hv]
  exact hw x

end FourDimensions.Internal
end
end
