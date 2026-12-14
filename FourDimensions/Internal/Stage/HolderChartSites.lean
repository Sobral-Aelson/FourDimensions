module

public import FourDimensions.Internal.Stage.Domain
public import FourDimensions.Internal.Stage.LocalPower
import FourDimensions.Internal.Stage.LocalHolder

/-! # Hölder arrays on the disjoint union of relatively compact chart patches -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

universe u

variable {n : ℕ} {X : Type u} [MetricSpace X] [ChartedSpace (Rn n) X]
  {α : Ioo (0 : ℝ) 1}

attribute [local instance] Metric.Sigma.metricSpace arrayModule holderModule

/-- Bounds on each compact closure give one bound for the entire array.
The patches themselves need not be closed. -/
theorem holder_chart_sites
    {S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))}
    (hS : S.Finite) (hs : openChartCover S)
    (J : ↥S → Rn n → JetPair n) (hJ : ∀ t, ∀ y ∈ closure t.val.2, LocalPower α (J t) y) :
    ∃ w : HolderSpace α (ChartSites S) (JetPair n), ∀ t : ↥S, ∀ y : ↥t.val.2,
      holderEval α (JetPair n) (⟨t,y⟩ : ChartSites S) w = J t y.val := by
  have hc (t : ↥S) :
      ∃ w : HolderSpace α (↥(closure t.val.2)) (JetPair n), ∀ y : ↥(closure t.val.2),
        holderEval α (JetPair n) y w = J t y.val := by
    let : CompactSpace (↥(closure t.val.2)) :=
      isCompact_iff_compactSpace.mp (hs.1 _ t.property).2.2.1
    apply exists_holder_of_local α (fun y : ↥(closure t.val.2) => J t y.val)
    intro y
    obtain ⟨s,hy,C,hC,h⟩ := hJ t y.val y.property
    refine ⟨Subtype.val ⁻¹' s, continuous_subtype_val.continuousAt.preimage_mem_nhds hy,
      C,hC,fun a ha b hb => ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm]
    exact h a.val ha b.val hb
  choose W hW using hc
  let : Finite ↥S := hS.to_subtype
  obtain ⟨B,hB⟩ := (Set.finite_range (fun t => ‖W t‖)).bddAbove
  let K := max B 0
  have hk : 0 ≤ K := le_max_right _ _
  have hn (t) : ‖W t‖ ≤ K := (hB (mem_range_self t)).trans (le_max_left _ _)
  let F := fun p : ChartSites S => J p.1 p.2.val
  have hF (p : ChartSites S) : ‖F p‖ ≤ K := by
    obtain ⟨t,y⟩ := p
    let z : ↥(closure t.val.2) := ⟨y.val,subset_closure y.property⟩
    change ‖J t z.val‖ ≤ K
    rw [← hW]
    exact (holderEval_bound _ _).trans (hn t)
  have hd (p q : ChartSites S) :
      ‖F p - F q‖ ≤ (K + K) * dist p q ^ α.val := by
    obtain ⟨t,y⟩ := p
    obtain ⟨s,z⟩ := q
    by_cases h : t = s
    · subst s
      let a : ↥(closure t.val.2) := ⟨y.val,subset_closure y.property⟩
      let b : ↥(closure t.val.2) := ⟨z.val,subset_closure z.property⟩
      change ‖J t a.val - J t b.val‖ ≤ _
      rw [← hW t a, ← hW t b, Metric.Sigma.dist_same]
      exact (holderEval_sub (W t) a b).trans (mul_le_mul_of_nonneg_right
        ((hn t).trans (le_add_of_nonneg_right hk)) (by positivity))
    · refine (norm_sub_le (F ⟨t,y⟩) (F ⟨s,z⟩)).trans ?_
      refine (add_le_add (hF ⟨t,y⟩) (hF ⟨s,z⟩)).trans ?_
      exact le_mul_of_one_le_right (add_nonneg hk hk)
        (Real.one_le_rpow (Metric.Sigma.one_le_dist_of_ne (E := fun t : ↥S => ↥t.val.2) h y z) α.property.1.le)
  obtain ⟨w,_,hw⟩ := (holderSpace_ball (α := α) F (add_nonneg hk hk)).mpr
    ⟨fun p => (hF p).trans (le_add_of_nonneg_right hk),hd⟩
  exact ⟨w,fun t y => hw ⟨t,y⟩⟩

end FourDimensions.Internal
end
end
