module

public import FourDimensions.Internal.Log.Rays
public import FourDimensions.Internal.Log.Image
public import FourDimensions.Statements.Angular
public import FourDimensions.Statements.SmoothSphere

/-! # The perturbed logarithmic profile in Theorem 1.3 -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

theorem angular_value (a : Param) (h : Sphere → ℝ) {x : Rn 4} (hx : x ≠ 0) :
    angular a h x = ‖x‖ ^ 2 * h (direction x hx) + a.val * B x * Real.log ‖x‖ := by
  simp only [angular, dite_eq_right hx]

theorem angular_zero (a : Param) (h : Sphere → ℝ) : angular a h 0 = 0 := by
  simp [angular]

theorem direction_pos_smul {x : Rn 4} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    direction (r • x) (smul_ne_zero hr.ne' hx) = direction x hx := by
  apply Subtype.ext
  change ‖r • x‖⁻¹ • r • x = ‖x‖⁻¹ • x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

/-- The logarithmic correction is unchanged for any angular perturbation. -/
theorem angular_smul (a : Param) (h : Sphere → ℝ) {r : ℝ} (hr : 0 < r) (x : Rn 4) :
    angular a h (r • x) = r ^ 2 * (angular a h x + B x * (a.val * Real.log r)) := by
  by_cases hx : x = 0
  · simp [hx, angular_zero, B, xi, eta]
  rw [angular_value a h (smul_ne_zero hr.ne' hx), angular_value a h hx,
    direction_pos_smul hx hr, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    B_smul, Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hx)]
  ring

/-- Local extensions of h suffice for smoothness on the punctured space. -/
theorem angular_smooth (a : Param) {h : Sphere → ℝ} (hh : smooth_sphere h)
    (x : Rn 4) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (angular a h) x := by
  let N : Rn 4 → Rn 4 := fun y => ‖y‖⁻¹ • y
  obtain ⟨U,f,hu,hxU,hf,he⟩ := hh (direction x hx)
  have hn : ContDiffAt ℝ ∞ (fun y : Rn 4 => ‖y‖) x := contDiffAt_id.norm ℝ hx
  have hd : ContDiffAt ℝ ∞ N x := (hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  have hc : ContDiffAt ℝ ∞ f (N x) := hf.contDiffAt (hu.mem_nhds hxU)
  have hp := (hn.pow 2).mul (hc.comp x hd)
  have hb : ContDiffAt ℝ ∞ (fun y => a.val * B y * Real.log ‖y‖) x :=
    (contDiffAt_const.mul cross_terms_smooth.1.contDiffAt).mul (hn.log (norm_ne_zero_iff.mpr hx))
  apply (hp.add hb).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx, hd.continuousAt.preimage_mem_nhds (hu.mem_nhds hxU)]
    with y hy hyU
  rw [angular_value a h hy, he (direction y hy) hyU]
  rfl

/-- Global C¹ regularity at the logarithmic singularity. -/
theorem angular_C1 (a : Param) {h : Sphere → ℝ} (hh : smooth_sphere h) :
    ContDiff ℝ 1 (angular a h) := by
  refine contDiff_log_scale 1 (g := fun x => a.val * B x)
    (fun x hx => (angular_smooth a hh x hx).of_le (by simp))
    (fun x _ => contDiffAt_const.mul cross_terms_smooth.1.contDiffAt) (angular_zero a h) ?_
  intro r hr x _
  rw [angular_smul a h hr]
  ring

end FourDimensions.Internal
end
end

