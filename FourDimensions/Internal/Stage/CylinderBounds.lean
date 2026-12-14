module

public import FourDimensions.Statements.Rn

/-! # Metric comparison for the cylinder coordinates -/

public section
set_option autoImplicit false

namespace FourDimensions.Internal.Cylinder

/-- Transfer the sum distance to Euclidean coordinates via a fixed identification.
The same constants work for every pair satisfying the given projective chart bounds. -/
theorem product_bounds (T : (ℝ × Rn 3) ≃L[ℝ] Rn 4) {l L : ℝ} (hl : 0 < l) (hL : 0 < L) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (s t : ℝ) (v w : Rn 3) (d : ℝ),
      0 ≤ d → l * d ≤ ‖v - w‖ → ‖v - w‖ ≤ L * d →
      a * (dist s t + d) ≤ ‖T (s, v) - T (t, w)‖ ∧
      ‖T (s, v) - T (t, w)‖ ≤ b * (dist s t + d) := by
  obtain ⟨M, hM, hT⟩ := T.toContinuousLinearMap.bound
  obtain ⟨N, hN, hS⟩ := T.symm.toContinuousLinearMap.bound
  refine ⟨((1 + l⁻¹) * N)⁻¹, M * max 1 L, by positivity,
    mul_pos hM (lt_max_of_lt_right hL), ?_⟩
  intro s t v w d hd hv hw
  rw [← map_sub]
  have he : ‖(s, v) - (t, w)‖ = max (dist s t) ‖v - w‖ := by
    rw [Prod.norm_def, dist_eq_norm]
    rfl
  constructor
  · have hi : ‖T.symm (T ((s, v) - (t, w)))‖ ≤ N * ‖T ((s, v) - (t, w))‖ := hS _
    rw [T.symm_apply_apply] at hi
    rw [inv_mul_le_iff₀ (by positivity), mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
    rw [he, add_mul, one_mul]
    exact add_le_add (le_max_left _ _) ((le_inv_mul_iff₀ hl).mpr (hv.trans (le_max_right _ _)))
  · refine (hT ((s, v) - (t, w))).trans ?_
    rw [mul_assoc, he]
    apply mul_le_mul_of_nonneg_left _ hM.le
    apply max_le
    · exact (le_add_of_nonneg_right hd).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · exact hw.trans (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left dist_nonneg)
        hd (by positivity))

end FourDimensions.Internal.Cylinder
end
