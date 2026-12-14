module

public import FourDimensions.Internal.Rational.HolderSpace
import Mathlib.Topology.MetricSpace.Snowflaking

/-! # From local Hölder bounds to the bounded Hölder space -/

public section
set_option autoImplicit false
open Set Topology

namespace FourDimensions.Internal

/-- On a compact metric space, pairwise Hölder estimates on neighborhoods suffice
to realize the function pointwise in the bounded Hölder space. -/
theorem exists_holder_of_local {X E : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (α : Ioo (0 : ℝ) 1) (f : X → E)
    (h : ∀ x : X, ∃ s ∈ 𝓝 x, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ s, ∀ z ∈ s, ‖f y - f z‖ ≤ C * dist y z ^ α.val) :
    ∃ u : HolderSpace α X E, ∀ x, holderEval α E x u = f x := by
  -- The metric d^α gives the same topology and turns the estimates into Lipschitz bounds.
  let Y := Metric.Snowflaking X α.val α.property.1 α.property.2.le
  let e : Y ≃ₜ X := Metric.Snowflaking.homeomorph
  let : CompactSpace Y := e.symm.compactSpace
  have hl : LocallyLipschitzOn univ (f ∘ e) := by
    intro x _
    obtain ⟨s, hs, C, hC, hd⟩ := h (e x)
    refine ⟨⟨C, hC⟩, e ⁻¹' s, mem_nhdsWithin_of_mem_nhds
      (e.continuous.continuousAt.preimage_mem_nhds hs), LipschitzOnWith.of_dist_le_mul ?_⟩
    intro y hy z hz
    rw [dist_eq_norm]
    exact hd (e y) hy (e z) hz
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact isCompact_univ
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have hc : 0 ≤ max B (K : ℝ) := K.property.trans (le_max_right _ _)
  obtain ⟨u, _, hu⟩ := (holderSpace_ball (α := α) f hc).mpr (by
    refine ⟨fun x => (hB (e.symm x) (mem_univ _)).trans (le_max_left _ _), ?_⟩
    intro x y
    rw [← dist_eq_norm]
    exact (hK.dist_le_mul (e.symm x) (mem_univ _) (e.symm y) (mem_univ _)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
  exact ⟨u, hu⟩

end FourDimensions.Internal
end
