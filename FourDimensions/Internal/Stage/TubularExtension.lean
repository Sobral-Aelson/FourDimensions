module

public import FourDimensions.Internal.Stage.Background
public import FourDimensions.Internal.Stage.GlueEvaluations
import FourDimensions.Internal.Stage.RotationUniform
import FourDimensions.Internal.Stage.LocalRetraction

/-! # Bounded extensions to the sphere for the perturbation argument -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff Manifold

namespace FourDimensions.Internal

universe u
variable {n : ℕ} {X : Type u} [MetricSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
  {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem extend_evaluations [CompactSpace X]
    (u : U → Field2 n X) (i : U →L[ℝ] HolderSpace α X ℝ)
    (hu : JetDomain u i) (j : X → E) (o : E)
    (ht : Topology.IsEmbedding j) (ho : o ∉ range j)
    (hr : ∀ x : X, ∃ (r : E → X) (W : Set E), IsOpen W ∧ j x ∈ W ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Rn n) ∞ r W ∧ ∀ y, j y ∈ W → r (j y) = y) :
    ∃ G : E → U →L[ℝ] ℝ, (∀ v, ContDiff ℝ 2 (fun x => G x v)) ∧ G o = 0 ∧
      ∀ x v, G (j x) v = holderEval α ℝ x (i v) := by
  classical
  let A (x : X) := (holderEval α ℝ x).comp i
  let f : E → U →L[ℝ] ℝ := Function.extend j A 0
  have he (x : X) : f (j x) = A x := ht.injective.extend_apply A 0 x
  have hk := isCompact_range ht.continuous
  have h : ∀ p ∈ range j, ∃ (F : E → U →L[ℝ] ℝ) (W : Set E),
      IsOpen W ∧ p ∈ W ∧ o ∉ W ∧ (∀ v, ContDiffOn ℝ 2 (fun x => F x v) W) ∧
      ∀ x ∈ range j ∩ W, F x = f x := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨r,W,hW,hx,hsm,hi⟩ := hr x
    have hne : j x ≠ o := fun hx => ho ⟨x,hx⟩
    refine ⟨A ∘ r,W ∩ {o}ᶜ,hW.inter isClosed_singleton.isOpen_compl,
      ⟨hx,hne⟩,fun h => h.2 rfl,?_,?_⟩
    · intro v
      have hd := ((u v).property.comp_contMDiffOn (hsm.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp))).contDiffOn
      apply (hd.mono inter_subset_left).congr
      exact fun y _ => hu.1 v (r y)
    · rintro _ ⟨⟨y,rfl⟩,hy⟩
      rw [Function.comp_apply,hi _ hy.1,he]
  obtain ⟨G,hG,hGo,hg⟩ := glue_evaluations hk o f h
  refine ⟨G,hG,hGo,fun x v => ?_⟩
  rw [hg _ (mem_range_self _),he]
  rfl

private theorem sphere_restriction (G : E → U →L[ℝ] ℝ)
    (hG : ∀ v, ContDiff ℝ 2 (fun x => G x v))
    {C : ℝ} (hC : 0 < C) (hb : ∀ v, RotationBound 2 (fun x => G x v) (C * ‖v‖)) :
    ∃ D : U →L[ℝ] C(↥(sphere (0 : E) 1), ℝ), ∀ v x, D v x = G x.val v := by
  let S := ↥(sphere (0 : E) 1)
  let L : U →ₗ[ℝ] C(S, ℝ) :=
    { toFun := fun v => ⟨fun x => G x.val v, (hG v).continuous.comp continuous_subtype_val⟩
      map_add' := by
        intro v w
        exact ContinuousMap.ext (fun x => map_add (G x.val) v w)
      map_smul' := by
        intro c v
        exact ContinuousMap.ext (fun x => map_smul (G x.val) c v) }
  refine ⟨L.mkContinuous C ?_,fun v x => rfl⟩
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg hC.le (norm_nonneg v))).mpr
  intro x
  change ‖G x.val v‖ ≤ _
  rw [Real.norm_eq_abs]
  exact hb v [] (by simp) (by simp) x.val (mem_sphere_zero_iff_norm.mp x.property)

/-- Local left inverses suffice for a simultaneous bounded linear extension.
The closed jet graph supplies completeness for uniform boundedness. -/
theorem tubular_extension [CompactSpace X] : TubularExtension n X := by
  intro α U _ _ u i hu E _ _ _ j o hj ht hi _ ho
  obtain ⟨G,hG,hGo,hg⟩ := extend_evaluations u i hu j o.val ht ho (local_retraction hj ht hi)
  obtain ⟨_,_,_,_,e,_⟩ := hu
  let : CompleteSpace U := e.toIsometryEquiv.completeSpace_iff.mpr inferInstance
  obtain ⟨C,hC,hb⟩ := rotationBound_uniform G hG
  obtain ⟨D,hD⟩ := sphere_restriction G hG hC hb
  refine ⟨D,C,hC,fun v => ⟨fun x => G x v,hG v,?_,hb v,hD v,fun x => hg x v⟩⟩
  exact DFunLike.congr_fun hGo v

end FourDimensions.Internal
end
end
