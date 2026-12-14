module

public import FourDimensions.Statements.Rn
import FourDimensions.Internal.Operator.Charts
import FourDimensions.Internal.Operator.Inverse

/-! # Local smooth retractions for the extension in §6

Extend the finitely many chart coordinates of an embedded patch by the
inverse function theorem. The embedding property permits shrinking the
ambient neighborhood so that the inverse identity holds on its entire
intersection with the image.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

universe u

private theorem retract_coordinates {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set (Rn n)} (hs : IsOpen s)
    {p : Rn n} (hp : p ∈ s)
    {f : Rn n → E} (hf : ContDiffOn ℝ ∞ f s) (hi : Function.Injective (fderiv ℝ f p)) :
    ∃ r : E → Rn n, (∀ᶠ y in 𝓝 (f p), ContDiffAt ℝ ∞ r y) ∧
      ∀ᶠ z in 𝓝 p, r (f z) = z := by
  obtain ⟨K,hK⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  have component (i : Fin n) : ∃ g : E → ℝ, (∀ᶠ y in 𝓝 (f p), ContDiffAt ℝ ∞ g y) ∧
      ∀ᶠ z in 𝓝 p, g (f z) = z i := by
    let π : Rn n →L[ℝ] ℝ := EuclideanSpace.proj i
    have hd (v : Rn n) : (π.comp K) (fderiv ℝ f p v) = fderiv ℝ π p v := by
      rw [π.fderiv, ContinuousLinearMap.comp_apply, hK v]
    obtain ⟨g,⟨V,hV,ho,hg⟩,_,hl⟩ :=
      smooth_patch hs hp hf π.contDiff.contDiffOn hi (π.comp K) hd
    refine ⟨g, ?_, hl⟩
    filter_upwards [hV] with y hy
    exact hg.contDiffAt (ho.mem_nhds hy)
  choose g hg hl using component
  refine ⟨fun y => WithLp.toLp 2 (fun i => g i y), ?_, ?_⟩
  · filter_upwards [eventually_all.mpr hg] with y hy
    exact contDiffAt_euclidean.mpr hy
  · filter_upwards [eventually_all.mpr hl] with z hz
    exact PiLp.ext hz

/-- A smooth embedding with injective differential admits a smooth local
left inverse on an ambient neighborhood of each image point. -/
theorem local_retraction {n : ℕ} {X : Type u} [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {j : X → E} (hj : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, E) ∞ j)
    (ht : IsEmbedding j) (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, Rn n) 𝓘(ℝ, E) j x))
    (x : X) : ∃ (r : E → X) (W : Set E), IsOpen W ∧ j x ∈ W ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Rn n) ∞ r W ∧ ∀ y, j y ∈ W → r (j y) = y := by
  let e := chartAt (Rn n) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hd : Function.Injective (fderiv ℝ (j ∘ e.symm) (e x)) := by
    have h := hi x
    rw [(hj.mdifferentiable (by simp) x).mfderiv, ModelWithCorners.range_eq_univ,
      fderivWithin_univ] at h
    intro v w hvw
    apply (tangentSpaceCastModel 𝓘(ℝ, Rn n) x).symm.injective
    apply h
    exact congrArg (tangentSpaceCastModel 𝓘(ℝ, E) (j x)).symm hvw
  obtain ⟨q,hq,hleft⟩ :=
    retract_coordinates (f := j ∘ e.symm) e.open_target (e.map_source hx)
      (manifold_chart_smooth hj x) hd
  have hq' : ∀ᶠ z in 𝓝 (j x), ContDiffAt ℝ ∞ q z := by
    simpa only [Function.comp_apply, e.left_inv hx] using hq
  have recover : ∀ᶠ y in 𝓝 x, q (j y) = e y := by
    filter_upwards [e.open_source.mem_nhds hx, (e.continuousAt hx).tendsto.eventually hleft]
      with y hy he
    simpa only [Function.comp_apply, e.left_inv hy] using he
  have hu : q ⁻¹' e.target ∈ 𝓝 (j x) :=
    hq'.self_of_nhds.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (recover.self_of_nhds.symm ▸ e.map_source hx))
  have hl : {y | e.symm (q (j y)) = y} ∈ 𝓝 x := by
    filter_upwards [recover, e.open_source.mem_nhds hx] with y he hy
    exact (congrArg e.symm he).trans (e.left_inv hy)
  rw [ht.isInducing.nhds_eq_comap] at hl
  obtain ⟨V,hV,hsub⟩ := mem_comap.mp hl
  obtain ⟨W,hW,ho,hxW⟩ := mem_nhds_iff.mp (inter_mem hV (inter_mem hu hq'))
  refine ⟨e.symm ∘ q,W,ho,hxW,?_,fun y hy => hsub (hW hy).1⟩
  intro z hz
  have he : ContMDiffOn 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ e.symm e.target :=
    contMDiffOn_chart_symm
  have hqz : ContDiffAt ℝ ∞ q z := (hW hz).2.2
  exact ((he.contMDiffAt (e.open_target.mem_nhds (hW hz).2.1)).comp z
    hqz.contMDiffAt).contMDiffWithinAt

end FourDimensions.Internal
end
end
