module

public import Mathlib.Analysis.Calculus.MeanValue

/-! # Differentiating a dual-valued map on a dense family of test vectors -/

public section
noncomputable section
set_option autoImplicit false
open Filter Metric Topology

namespace FourDimensions.Internal

/-- If the proposed derivative is continuous in operator norm at `x`, it
suffices to verify the scalar derivatives on a dense family of vectors
throughout a common neighborhood of `x`. -/
theorem hasFDerivAt_of_dense_eval {E Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {s : Set Q} (hs : Dense s) {F : E → Q →L[ℝ] ℝ} {D : E → E →L[ℝ] Q →L[ℝ] ℝ}
    {x : E} (hc : ContinuousAt D x)
    (h : ∀ᶠ y in 𝓝 x, ∀ q ∈ s, HasFDerivAt (fun z => F z q) ((D y).flip q) y) :
    HasFDerivAt F (D x) x := by
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc'
  have hD : ∀ᶠ z in 𝓝 x, ‖D z - D x‖ < c := by
    filter_upwards [hc.eventually (ball_mem_nhds (D x) hc')] with z hz
    exact (dist_eq_norm (D z) (D x)).symm.le.trans_lt hz
  obtain ⟨r, hr, hb⟩ := eventually_nhds_iff_ball.mp (h.and hD)
  filter_upwards [ball_mem_nhds x hr] with y hy
  let R := F y - F x - D x (y - x)
  change ‖R‖ ≤ c * ‖y - x‖
  refine R.opNorm_le_bound (mul_nonneg hc'.le (norm_nonneg _)) (hs.induction ?_ ?_)
  · intro q hq
    have bound (z : E) (hz : z ∈ ball x r) :
        ‖(D z).flip q - (D x).flip q‖ ≤ c * ‖q‖ := by
      change ‖(D z - D x).flip q‖ ≤ c * ‖q‖
      refine ((D z - D x).flip.le_opNorm q).trans ?_
      rw [ContinuousLinearMap.opNorm_flip]
      exact mul_le_mul_of_nonneg_right (hb z hz).2.le (norm_nonneg q)
    have hm := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => ((hb z hz).1 q hq).hasFDerivWithinAt) bound (mem_ball_self hr) hy
    rw [mul_right_comm] at hm
    exact hm
  · exact isClosed_le R.continuous.norm (continuous_const.mul continuous_norm)

end FourDimensions.Internal
end
end
