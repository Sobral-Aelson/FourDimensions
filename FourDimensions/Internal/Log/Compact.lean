module

public import FourDimensions.Internal.Log.Image
public import FourDimensions.Internal.Estimate.Failure

/-! # Compactness and the upper distance bound for the logarithmic Hessians

The unit sphere is a compact set of representatives. On it a common
Lipschitz constant follows from local smoothness. Evenness allows either
choice of sign for the second representative.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Metric
namespace FourDimensions.Internal

/-- The shorter of the two antipodal chords is independent of the order. -/
theorem projectiveDist_comm (x y : Sphere) : projectiveDist x y = projectiveDist y x := by
  rw [projectiveDist, projectiveDist, norm_sub_rev, add_comm x.val]

private lemma log_hessian_C1 (a : Param) (x : Rn 4) (hx : x ∈ sphere (0 : Rn 4) 1) :
    ContDiffAt ℝ 1 (hessMatrix (logProfile a)) x := by
  have hn : x ≠ 0 := by
    rintro rfl
    simp at hx
  exact hessMatrix_smooth ((logProfile_smooth a x hn).of_le (by simp))

/-- The logarithmic Hessian image of all unit representatives is compact. -/
theorem logImage_compact (a : Param) : IsCompact (range (logImage a)) := by
  have hc : ContinuousOn (hessMatrix (logProfile a)) (sphere 0 1) :=
    fun x hx => (log_hessian_C1 a x hx).continuousAt.continuousWithinAt
  have he : range (logImage a) = Set.image (hessMatrix (logProfile a)) (sphere 0 1) := by
    ext M
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, by simp [x.property], rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, by simpa using hx⟩, rfl⟩
  rw [he]
  exact (isCompact_sphere _ _).image_of_continuousOn hc

/-- A uniform Lipschitz constant for the projective chord distance. -/
theorem logImage_lip (a : Param) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : Sphere, ‖logImage a x - logImage a y‖ ≤ L * projectiveDist x y := by
  have hl : LocallyLipschitzOn (sphere 0 1) (hessMatrix (logProfile a)) := by
    intro x hx
    obtain ⟨C, U, hU, hC⟩ := (log_hessian_C1 a x hx).exists_lipschitzOnWith
    exact ⟨C, U, mem_nhdsWithin_of_mem_nhds hU, hC⟩
  obtain ⟨C, hC⟩ := hl.exists_lipschitzOnWith_of_compact (isCompact_sphere _ _)
  refine ⟨(C : ℝ) + 1, by positivity, ?_⟩
  intro x y
  obtain ⟨z, hd, hm, hz⟩ := orient_pair x y
  have he : logImage a z = logImage a y := by
    rcases hz with h | h
    · exact congrArg (logImage a) (Subtype.ext h)
    · exact logImage_neg a z y h
  have h := hC.dist_le_mul x.val (by simp [x.property]) z.val (by simp [z.property])
  rw [dist_eq_norm, dist_eq_norm] at h
  rw [← he, ← hd, projectiveDist, min_eq_left hm]
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end FourDimensions.Internal
end
end
