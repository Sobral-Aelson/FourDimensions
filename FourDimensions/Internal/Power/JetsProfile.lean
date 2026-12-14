module

public import FourDimensions.Internal.Periodic.Profile
public import FourDimensions.Statements.PowerProfile

/-! # The power profile and its homogeneity in Remark 4.3 -/

public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace FourDimensions.Internal

variable (a : Param) (δ : Ioo (0 : ℝ) 1)

/-- The prescribed value at the origin. -/
theorem power_zero : powerProfile a δ 0 = 0 := by
  simp [powerProfile]

/-- Using the total homogeneous representative gives a single identity on four-space. -/
theorem power_identity (x : Rn 4) :
    powerProfile a δ x = ‖x‖ ^ (-δ.val) * (phiTotal a x - a.val / δ.val * B x) := by
  by_cases hx : x = 0
  · rw [hx, power_zero, phiTotal_zero]
    simp [B, xi, eta]
  rw [powerProfile, dite_eq_right hx, ← phiTotal_eq]

/-- Exact homogeneity with nonintegral degree. -/
theorem power_smul {r : ℝ} (hr : 0 < r) (x : Rn 4) :
    powerProfile a δ (r • x) = r ^ (2 - δ.val) * powerProfile a δ x := by
  rw [power_identity, power_identity, norm_smul, Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _), phiTotal_smul, B_smul,
    sub_eq_add_neg (2 : ℝ), Real.rpow_add hr, Real.rpow_two]
  ring

/-- Smoothness on the punctured domain. -/
theorem power_smooth (x : Rn 4) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (powerProfile a δ) x := by
  rw [funext (power_identity a δ)]
  exact ((contDiffAt_id.norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).mul
    ((phiTotal_smooth a x hx).sub (contDiffAt_const.mul cross_terms_smooth.1.contDiffAt))

end FourDimensions.Internal
end
end
