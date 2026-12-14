module

public import FourDimensions.Internal.Application.Annulus
public import FourDimensions.Internal.Application.Angular
public import FourDimensions.Internal.Log.Rays
public import FourDimensions.Internal.Log.Holder

/-! # Regularity of the angular perturbation in Theorem 1.3

Subtracting the logarithmic solution cancels the logarithm exactly. The
difference has a Lipschitz gradient on the whole space by dilation.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

private theorem angular_difference (a : Param) {h : Sphere → ℝ} (hh : smooth_sphere h) :
    lip_gradient (angular a h - logProfile a) univ := by
  apply annular_lip (a := 1) (b := 1)
  · refine ⟨one_pos, fun x hx => ?_⟩
    have hu := norm_pos_iff.mpr hx
    have hr : 0 < ‖x‖⁻¹ := inv_pos.mpr hu
    have he : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hu.ne']
    refine ⟨_,hr,?_,he.ge,he.le⟩
    intro y
    rw [Pi.sub_apply, Pi.sub_apply, angular_smul a h hr, logProfile_smul a hr.ne',
      abs_of_pos hr, ← mul_sub, add_sub_add_right_eq_sub]
  · rw [Pi.sub_apply, angular_zero, logProfile_zero, sub_zero]
  · exact fun x hx => (angular_smooth a hh x hx).sub (logProfile_smooth a x hx)

/-- The same smooth perturbation works for all exponents and all radii. -/
theorem angular_regularity (a : Param) {h : Sphere → ℝ} (hh : smooth_sphere h) :
    (∀ α : Ioo (0 : ℝ) 1, local_holder_gradient (angular a h) α) ∧
    (∀ ρ : ℝ, 0 < ρ → ¬ lip_gradient (angular a h) (Metric.ball 0 ρ)) := by
  obtain ⟨_,D,hD,hb⟩ := angular_difference a hh
  have ha := (angular_C1 a hh).differentiable one_ne_zero
  have hl := (logProfile_C1 a).differentiable one_ne_zero
  have hs (x y : Rn 4) :
      ‖(fderiv ℝ (angular a h) x - fderiv ℝ (angular a h) y) -
        (fderiv ℝ (logProfile a) x - fderiv ℝ (logProfile a) y)‖ ≤ D * ‖x - y‖ := by
    have hxy := hb x (mem_univ _) y (mem_univ _)
    rw [fderiv_sub (ha x) (hl x), fderiv_sub (ha y) (hl y), sub_sub_sub_comm] at hxy
    exact hxy
  constructor
  · intro α
    refine ⟨angular_C1 a hh, fun K hK => ?_⟩
    obtain ⟨C,hC,hb⟩ := (log_holder a α).2 K hK
    let β := 1 - α.val
    have hβ : 0 < β := sub_pos.mpr α.property.2
    let R := Metric.diam K
    have hR : 0 ≤ R := Metric.diam_nonneg
    refine ⟨D * R ^ β + C, by positivity, fun x hx y hy => ?_⟩
    have hd : ‖x - y‖ ≤ R := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hK.isBounded hx hy
    have he : ‖x - y‖ ≤ R ^ β * ‖x - y‖ ^ α.val := by
      have ht := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hd hβ.le)
        (Real.rpow_nonneg (norm_nonneg (x-y)) α.val)
      rwa [← Real.rpow_add_of_nonneg (norm_nonneg _) hβ.le α.property.1.le,
        show β + α.val = 1 from sub_add_cancel _ _, Real.rpow_one] at ht
    rw [add_mul, mul_assoc]
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add ((hs x y).trans (mul_le_mul_of_nonneg_left he hD)) (hb x hx y hy))
  · rintro ρ hρ ⟨_,C,hC,hb⟩
    apply log_nonlip_ball a hρ
    refine ⟨fun x _ => hl x,D+C,add_nonneg hD hC,fun x hx y hy => ?_⟩
    have ht := hs x y
    rw [norm_sub_rev] at ht
    rw [add_mul]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add ht (hb x hx y hy))

end FourDimensions.Internal
end
end
