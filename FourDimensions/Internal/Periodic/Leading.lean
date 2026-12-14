module

public import FourDimensions.Internal.Periodic.Rotations
public import FourDimensions.Internal.Geometry.Hopf

/-! # Extremal directions for the rotating quadratic form in §5 -/

public section
noncomputable section
set_option autoImplicit false
namespace FourDimensions.Internal

/-- On the first real coordinate axis the Hopf pair (Y₁, B) equals (1, 0). -/
theorem first_axis :
    ‖coords 1 0‖ = 1 ∧ Y1 (coords 1 0) = 1 ∧ B (coords 1 0) = 0 := by
  have hξ : xi (coords 1 0) = 1 := rfl
  have hη : eta (coords 1 0) = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← pair_norm_sq, hξ, hη]
    simp
  · simp [Y1, hξ, hη]
  · simp [B, hη]

/-- Two opposite half-gap rotations around the midpoint cancel the cosine terms. -/
theorem Y1_midpoint (t s : ℝ) (v : Rn 4) :
    Y1 (turn t v) - Y1 (turn s v) =
      2 * Real.sin ((t-s)/2) * B (turn ((t+s)/2) v) := by
  have ht : turn t v = turn ((t-s)/2) (turn ((t+s)/2) v) := by
    rw [← turn_add, show (t-s)/2 + (t+s)/2 = t by ring]
  have hs : turn s v = turn (-((t-s)/2)) (turn ((t+s)/2) v) := by
    rw [← turn_add, show -((t-s)/2) + (t+s)/2 = s by ring]
  rw [ht, hs, Y1_turn, Y1_turn (-((t - s) / 2)), Real.cos_neg, Real.sin_neg]
  ring

/-- A quarter turn of the first axis in either orientation selects the
appropriate extreme of B for any signed coefficient. -/
theorem B_extreme (b : ℝ) : ∃ w : Rn 4, ‖w‖ = 1 ∧ b * B w = |b| := by
  obtain ⟨hn, hy, hb⟩ := first_axis
  rcases le_total 0 b with h | h
  · refine ⟨turn (-(Real.pi / 2)) (coords 1 0), ((turn _).norm_map _).trans hn, ?_⟩
    rw [B_turn, hb, hy, Real.sin_neg, Real.sin_pi_div_two, abs_of_nonneg h]
    ring
  · refine ⟨turn (Real.pi / 2) (coords 1 0), ((turn _).norm_map _).trans hn, ?_⟩
    rw [B_turn, hb, hy, Real.sin_pi_div_two, abs_of_nonpos h]
    ring

/-- A unit test detects the gap of phases when the shorter arc is used.
The estimate also holds for coincident phases. -/
theorem Y1_phase_gap (t s : ℝ) (h : |t-s| ≤ Real.pi) :
    ∃ v : Rn 4, ‖v‖ = 1 ∧ |t-s| / Real.pi ≤ Y1 (turn t v) - Y1 (turn s v) := by
  obtain ⟨w, hw, he⟩ := B_extreme (Real.sin ((t-s)/2))
  refine ⟨(turn ((t+s)/2)).symm w, ((turn _).symm.norm_map _).trans hw, ?_⟩
  rw [Y1_midpoint, LinearIsometryEquiv.apply_symm_apply, mul_assoc, he]
  have hhalf : |(t-s)/2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right h (by norm_num)
  calc
    _ = 2 / Real.pi * |(t-s)/2| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ |Real.sin ((t-s)/2)| := Real.mul_abs_le_abs_sin hhalf
    _ ≤ _ := le_mul_of_one_le_left (abs_nonneg _) one_le_two

end FourDimensions.Internal
end
end
