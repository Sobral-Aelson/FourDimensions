module

public import FourDimensions.Internal.Stage.Domain
import FourDimensions.Internal.Rational.HolderEquation

/-! # The zeroth-order term of the linearization in Hölder space -/

public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Manifold

namespace FourDimensions.Internal

universe u

attribute [local instance] Metric.Sigma.metricSpace arrayModule holderModule

/-- The unit field has a compatible jet with zero derivatives. Its image under
the linearization therefore gives a bounded multiplier on the target space. -/
theorem exists_zeroth_multiplier {n : ℕ} {X : Type u} [MetricSpace X] [CompactSpace X]
    [ChartedSpace (Rn n) X] [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
    {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {u : U → Field2 n X} {i : U →L[ℝ] HolderSpace α X ℝ} (hu : JetDomain u i)
    {F : Sym → ℝ} {H : Field2 n X → X → Sym} {h : Field2 n X}
    (L : U →L[ℝ] HolderSpace α X ℝ)
    (hL : ∀ v x, holderEval α ℝ x (L v) = linearized F H h (u v) x) :
    ∃ M : HolderSpace α X ℝ →L[ℝ] HolderSpace α X ℝ,
      ∀ w x, holderEval α ℝ x (M w) =
        holderEval α ℝ x w * linearized F H h (fieldConst n X 1) x := by
  obtain ⟨_, S, _, hs, e, he⟩ := hu
  obtain ⟨c, hc⟩ := exists_holder_constant α X ℝ
  have hjet : matchesJets ((c 1, 0) : JetArray α S) (fieldConst n X 1) := by
    refine ⟨hc 1, fun t y => ?_⟩
    change (0 : JetPair n) = (fderiv ℝ (Function.const (Rn n) (1 : ℝ)) y.val,
      fderiv ℝ (fderiv ℝ (Function.const (Rn n) (1 : ℝ))) y.val)
    have hzero : fderiv ℝ (0 : Rn n → Rn n →L[ℝ] ℝ) = 0 := fderiv_const 0
    rw [fderiv_const, hzero]
    rfl
  let z : ↥(jetGraph α hs) := ⟨(c 1, 0), _, hjet⟩
  obtain ⟨v, hv⟩ := e.surjective z
  have hone : u v = fieldConst n X 1 := by
    apply Subtype.ext
    funext x
    rw [← (he v).1, hv]
    exact hc 1 x
  let B := holderComp (ContinuousLinearMap.mul ℝ ℝ).flip.contDiff (L v)
  refine ⟨holderApply α X ℝ ℝ B, fun w x => ?_⟩
  unfold B
  rw [holderApply_eval, holderComp_eval, hL, hone]
  rfl

end FourDimensions.Internal
end
end
