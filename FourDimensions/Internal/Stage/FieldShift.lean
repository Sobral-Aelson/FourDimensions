module

public import FourDimensions.Internal.Stage.JetRange
import FourDimensions.Internal.Stage.LocalHolder

/-! # The shifted equation on ordinary scalar fields -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

universe u

variable {n : ℕ} {X : Type u} [MetricSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X]

attribute [local instance] Metric.Sigma.metricSpace arrayModule holderModule

/-- One shift works for all scalar Hölder right-hand sides. The field
and its chart derivatives are ordinary functions, with no chosen graph,
Banach space, operator norm or a priori bound in the assertion. -/
def FieldShiftedSolvability (n : ℕ) (X : Type u) [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] : Prop :=
  ∀ (α : Ioo (0 : ℝ) 1) (F : Sym → ℝ) (H : Field2 n X → X → Sym) (h : Field2 n X),
    ContDiff ℝ ∞ F → ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ (H h) → ellipticCharts F H h →
    ∃ κ : ℝ, 0 < κ ∧ ∀ w : X → ℝ,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖w x - w y‖ ≤ C * dist x y ^ α.val) →
      ∃ f : Field2 n X, ChartHolder α f ∧ ∀ x,
        linearized F H h f x - f.val x * linearized F H h (fieldConst n X 1) x -
          κ * f.val x = w x

/-- The two formulations are equivalent on every guarded manifold.
In particular one shift can be taken independently of the realization. -/
theorem shiftedSolvability_iff_field [CompactSpace X] (hm : chart_metric (n := n) (X := X)) :
    ShiftedSolvability n X ↔ FieldShiftedSolvability n X := by
  constructor
  · intro hs α F H h hF hh he
    obtain ⟨U,_,_,_,u,i,hu,_⟩ := realize_domain (n := n) (X := X) α ∅ finite_empty
      (by simp)
    obtain ⟨κ,hκ,hsolve⟩ := hs u i hu F H h hF hh he
    refine ⟨κ,hκ,?_⟩
    rintro w ⟨C,hC,hw⟩
    obtain ⟨g,hg⟩ := exists_holder_of_local α w
      (fun _ => ⟨univ,univ_mem,C,hC,fun x _ y _ => hw x y⟩)
    obtain ⟨v,hv⟩ := hsolve g
    exact ⟨u v,(hu.mem_range_iff hm _).mp (mem_range_self v),fun x => (hv x).trans (hg x)⟩
  · intro hs α U _ _ u i hu F H h hF hh he
    obtain ⟨κ,hκ,hsolve⟩ := hs α F H h hF hh he
    refine ⟨κ,hκ,fun w => ?_⟩
    obtain ⟨f,hf,hsol⟩ := hsolve (fun x => holderEval α ℝ x w)
      ⟨‖w‖,norm_nonneg _,holderEval_sub w⟩
    obtain ⟨v,rfl⟩ := (hu.mem_range_iff hm f).mpr hf
    exact ⟨v,hsol⟩

end FourDimensions.Internal
end
end
