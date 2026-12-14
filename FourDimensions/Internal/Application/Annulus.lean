module

public import FourDimensions.Internal.Application.Dilation

/-! # Lipschitz gradients under discrete scaling -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open Metric

/-- The same annular bounds apply to all pairs by rescaling the larger
point. For pairs near the diagonal the compact set avoids zero. -/
theorem annular_lip {f : Rn 4 → ℝ} {a b : ℝ}
    (h : annularScales f a b) (h0 : f 0 = 0)
    (hs : ∀ x ≠ 0, ContDiffAt ℝ ∞ f x) : lip_gradient f univ := by
  have hd : Differentiable ℝ f := by
    intro x
    by_cases hx : x = 0
    · subst x
      exact (annular_zero_deriv h h0 (fun y hy => (hs y hy).continuousAt)).differentiableAt
    exact (hs x hx).differentiableAt (by simp)
  let g := fderiv ℝ f
  obtain ⟨C,hc,hC⟩ := annular_gradient_bound h h0 hs hd
  let A := closedBall (0 : Rn 4) b ∩ {x | a / 2 ≤ ‖x‖}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hl : LocallyLipschitzOn A g := by
    intro x hx
    have hx' : x ≠ 0 := norm_pos_iff.mp ((half_pos h.1).trans_le hx.2)
    have hg : ContDiffAt ℝ 1 g x := (hs x hx').fderiv_right (by simp)
    obtain ⟨K, u, hu, hk⟩ := hg.exists_lipschitzOnWith
    exact ⟨K, u, mem_nhdsWithin_of_mem_nhds hu, hk⟩
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact hA
  let L := max (K : ℝ) (4 * C)
  have hu (x y : Rn 4) (hxy : ‖y‖ ≤ ‖x‖) : ‖g x - g y‖ ≤ L * ‖x - y‖ := by
    by_cases hx : x = 0
    · rw [hx, norm_zero] at hxy
      simp [hx, norm_le_zero_iff.mp hxy]
    by_cases hn : ‖x‖ / 2 ≤ ‖y‖
    · obtain ⟨r,hr,he,hx₁,hx₂⟩ := h.2 x hx
      have hxy' : ‖r • y‖ ≤ ‖r • x‖ := by
        rw [norm_smul,norm_smul]
        exact mul_le_mul_of_nonneg_left hxy (norm_nonneg _)
      have hx' : r • x ∈ A := ⟨by simpa using hx₂, (half_le_self h.1.le).trans hx₁⟩
      have hy' : r • y ∈ A := by
        refine ⟨by simpa using hxy'.trans hx₂, ?_⟩
        change a / 2 ≤ ‖r • y‖
        apply (div_le_div_of_nonneg_right hx₁ (by norm_num : (0:ℝ) ≤ 2)).trans
        rw [norm_smul, norm_smul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      have hm := hK.dist_le_mul _ hx' _ hy'
      change dist (fderiv ℝ f (r • x)) (fderiv ℝ f (r • y)) ≤ _ at hm
      rw [dist_eq_norm, dist_eq_norm, dilation_deriv hd hr he, dilation_deriv hd hr he,
        ← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
        mul_left_comm (K : ℝ)] at hm
      exact (le_of_mul_le_mul_left hm hr).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hv : ‖x‖ + ‖y‖ ≤ 4 * ‖x - y‖ := by linarith only [norm_sub_norm_le x y, hn, hxy]
    calc
      _ ≤ ‖g x‖ + ‖g y‖ := norm_sub_le _ _
      _ ≤ C * ‖x‖ + C * ‖y‖ := add_le_add (hC x) (hC y)
      _ = C * (‖x‖ + ‖y‖) := (mul_add _ _ _).symm
      _ ≤ C * (4 * ‖x - y‖) := mul_le_mul_of_nonneg_left hv hc
      _ = 4 * C * ‖x - y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  refine ⟨fun x _ => hd x,L,le_max_of_le_left K.coe_nonneg,?_⟩
  intro x _ y _
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact hu x y h
  · rw [norm_sub_rev, norm_sub_rev x]
    exact hu y x h

end FourDimensions.Internal
end
end

