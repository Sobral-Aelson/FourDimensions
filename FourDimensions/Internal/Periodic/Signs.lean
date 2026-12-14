module

public import FourDimensions.Internal.Periodic.Leading
public import FourDimensions.Internal.Periodic.Bounds
public import FourDimensions.Internal.Periodic.Expansion

/-! # Comparison of the periodic Hessian with zero in §5 -/

public section
noncomputable section
set_option autoImplicit false
namespace FourDimensions.Internal

/-- The first Hopf form takes both extreme values on the unit sphere. -/
theorem Y1_extremes :
    (∃ v : Rn 4, ‖v‖ = 1 ∧ Y1 v = 1) ∧ (∃ v : Rn 4, ‖v‖ = 1 ∧ Y1 v = -1) := by
  obtain ⟨hn, hy, hb⟩ := first_axis
  refine ⟨⟨_, hn, hy⟩, ⟨turn Real.pi (coords 1 0), ((turn _).norm_map _).trans hn, ?_⟩⟩
  rw [Y1_turn, hy, hb, Real.cos_pi]
  ring

/-- For sufficiently small positive frequency the two extreme values of
the rotating leading form dominate the bounded regular remainder, uniformly
in the phase and the unit base point. -/
theorem phaseH_signs (a : Param) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (t : ℝ) (x : Sphere),
      (∃ v : Rn 4, ‖v‖ = 1 ∧ 0 < phaseH a ε t x.val v) ∧
      (∃ v : Rn 4, ‖v‖ = 1 ∧ phaseH a ε t x.val v < 0) := by
  obtain ⟨M, hM, h⟩ := regularH_bounded a
  refine ⟨min 1 (a.val / M), lt_min zero_lt_one (div_pos a.property.1 hM), ?_⟩
  intro ε he hε t x
  obtain ⟨he₁, he₂⟩ := lt_min_iff.mp hε
  have hm : M < a.val / ε := by
    rw [lt_div_iff₀ he, mul_comm]
    exact (lt_div_iff₀ hM).mp he₂
  have bound (w : Rn 4) (hw : ‖w‖ = 1) :
      |regularH a ε t x.val ((turn t).symm w)| ≤ M := by
    rw [regularH, LinearIsometryEquiv.apply_symm_apply]
    exact h ε ⟨he.le, he₁.le⟩ _ _ (((turn t).norm_map _).trans x.property) hw
  obtain ⟨⟨u, hu, hp⟩, ⟨w, hw, hn⟩⟩ := Y1_extremes
  refine ⟨⟨(turn t).symm u, ((turn t).symm.norm_map _).trans hu, ?_⟩,
    ⟨(turn t).symm w, ((turn t).symm.norm_map _).trans hw, ?_⟩⟩
  · rw [phaseH_expansion a he.ne' t x.val _ (unitPoint x).property,
      LinearIsometryEquiv.apply_symm_apply, hp]
    linarith only [hm, hM, (abs_le.mp (bound u hu)).1]
  · rw [phaseH_expansion a he.ne' t x.val _ (unitPoint x).property,
      LinearIsometryEquiv.apply_symm_apply, hn]
    linarith only [hm, hM, (abs_le.mp (bound w hw)).2]

end FourDimensions.Internal
end
end
