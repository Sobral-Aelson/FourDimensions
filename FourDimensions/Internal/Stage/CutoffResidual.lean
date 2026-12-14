module

public import FourDimensions.Internal.Stage.UniformFreeze
public import FourDimensions.Internal.Stage.HessianInterpolation

/-! # Local coefficient variation in a frozen estimate -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace FourDimensions.Internal

variable {n : ℕ} {α : Ioo (0 : ℝ) 1} {x : Rn n} {r D N L δ S : ℝ}
attribute [local instance] hessGroup hessSpace


/-- Only the unfrozen residual pays for the gap outside the cutoff.
Across that gap the Hessian difference itself still has bound N. -/
theorem cutoff_residual {f : Rn n → ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (hN : 0 ≤ N) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hS : 0 ≤ S)
    (hs : tsupport f ⊆ closedBall x (r/2))
    (hH : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ N)
    (hH' : ∀ y z, ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) z‖ ≤
      N * dist y z ^ α.val)
    (hI : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ S)
    (A : Rn n → HessOp n) (B : HessOp n)
    (hb : ∀ y ∈ ball x r, ‖B - A y‖ ≤ δ)
    (ha : ∀ y ∈ ball x r, ∀ z ∈ ball x r, ‖A y - A z‖ ≤ L * dist y z ^ α.val)
    (hv : ∀ y ∈ ball x r, ‖A y (fderiv ℝ (fderiv ℝ f) y) - f y‖ ≤ D)
    (hv' : ∀ y ∈ ball x r, ∀ z ∈ ball x r,
      ‖(A y (fderiv ℝ (fderiv ℝ f) y) - f y) - (A z (fderiv ℝ (fderiv ℝ f) z) - f z)‖ ≤
        D * dist y z ^ α.val) :
    let w := fun y => B (fderiv ℝ (fderiv ℝ f) y) - f y
    let M := D + D / (r/2)^α.val + δ*N + L*S
    (∀ y, ‖w y‖ ≤ M) ∧ ∀ y z, ‖w y - w z‖ ≤ M * dist y z ^ α.val := by
  let H := fderiv ℝ (fderiv ℝ f)
  let e := fun y => (B - A y) (H y)
  let v := fun y => A y (H y) - f y
  let w := fun y => B (H y) - f y
  let Q := D + D / (r/2)^α.val
  have hQ : D ≤ Q := le_add_of_nonneg_right (by positivity)
  have heq (y) : w y = v y + e y := by
    change B (H y) - f y = (A y (H y) - f y) + (B (H y) - A y (H y))
    abel
  have hz (y) (hy : y ∉ closedBall x (r/2)) : f y = 0 ∧ H y = 0 := by
    have h := mt (@hs y) hy
    have h' : y ∉ tsupport (fderiv ℝ f) := fun hy => h (tsupport_fderiv_subset ℝ hy)
    exact ⟨image_eq_zero_of_notMem_tsupport h,fderiv_of_notMem_tsupport ℝ h'⟩
  have hball : closedBall x (r/2) ⊆ ball x r := closedBall_subset_ball (half_lt_self hr)
  have hzero (y) (hy : y ∉ ball x r) : H y = 0 ∧ v y = 0 ∧ e y = 0 := by
    obtain ⟨h₀,h₁⟩ := hz _ (mt (@hball y) hy)
    simp [v,e,h₀,h₁]
  have hcross (y z) (hy : y ∈ ball x r) (hz' : z ∉ ball x r) :
      ‖w y - w z‖ ≤ (Q + δ*N + L*S) * dist y z ^ α.val := by
    obtain ⟨hz₀,hz₁,hz₂⟩ := hzero z hz'
    rw [heq,heq,hz₁,hz₂,add_zero,sub_zero]
    have hvb : ‖v y‖ ≤ Q * dist y z ^ α.val := by
      by_cases h : y ∈ closedBall x (r/2)
      · have hrz : r ≤ dist z x := not_lt.mp hz'
        have hg : r/2 ≤ dist y z := by
          linarith only [hrz,mem_closedBall.mp h,dist_triangle_left z x y,dist_comm y z,dist_comm x y]
        refine (hv y hy).trans ?_
        have hpos : 0 < (r/2)^α.val := by positivity
        have hq : D / (r/2)^α.val ≤ Q := le_add_of_nonneg_left hD
        exact ((div_le_iff₀ hpos).mp hq).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hg α.property.1.le) (hD.trans hQ))
      · obtain ⟨h₀,h₁⟩ := hz _ h
        have hQ' := hD.trans hQ
        simp only [v,h₀,h₁,map_zero,sub_zero,norm_zero]
        positivity
    have hhy : ‖H y‖ ≤ N * dist y z ^ α.val := by
      simpa only [hz₀,sub_zero] using (show ‖H y - H z‖ ≤ _ from hH' y z)
    refine (norm_add_le _ _).trans ((add_le_add hvb
      ((hess_bound _ _).trans (mul_le_mul (hb y hy) hhy (norm_nonneg (H y)) hδ))).trans ?_)
    rw [add_mul (Q + δ*N) (L*S),add_mul Q (δ*N),mul_assoc δ N]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨fun y => ?_,fun y z => ?_⟩
  · change ‖w y‖ ≤ Q + δ*N + L*S
    rw [heq]
    by_cases hy : y ∈ ball x r
    · apply (norm_add_le _ _).trans
      refine (add_le_add ((hv y hy).trans hQ) ((hess_bound _ _).trans
        (mul_le_mul (hb y hy) (hH y) (norm_nonneg (H y)) hδ))).trans ?_
      exact le_add_of_nonneg_right (by positivity)
    · rw [(hzero y hy).2.1,(hzero y hy).2.2,add_zero,norm_zero]
      have := hD.trans hQ
      positivity
  · change ‖w y - w z‖ ≤ (Q + δ*N + L*S) * dist y z ^ α.val
    by_cases hy : y ∈ ball x r
    · by_cases ht : z ∈ ball x r
      · have he := op_difference_bound (V := Rn n →L[ℝ] Rn n →L[ℝ] ℝ)
          (B-A y) (B-A z) (H y) (H z)
        rw [sub_sub_sub_cancel_left, norm_sub_rev (A z)] at he
        rw [heq,heq,add_sub_add_comm]
        refine (norm_add_le _ _).trans ((add_le_add ((hv' y hy z ht).trans
          (mul_le_mul_of_nonneg_right hQ (by positivity))) (he.trans (add_le_add
            (mul_le_mul (hb _ hy) (hH' y z) (norm_nonneg (H y - H z)) hδ)
            (mul_le_mul (ha _ hy _ ht) (hI z) (norm_nonneg (H z)) (by positivity))))).trans_eq ?_)
        ring
      · exact hcross y z hy ht
    · by_cases ht : z ∈ ball x r
      · rw [norm_sub_rev,dist_comm]
        exact hcross z y ht hy
      · rw [heq,heq,(hzero _ hy).2.1,(hzero _ hy).2.2,(hzero _ ht).2.1,
          (hzero _ ht).2.2,sub_self,norm_zero]
        have := hD.trans hQ
        positivity

end FourDimensions.Internal
end
end
