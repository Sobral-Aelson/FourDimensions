module

public import FourDimensions.Internal.Power.JetsProfile
public import FourDimensions.Internal.Log.Holder

/-! # Hölder estimates for the power profile

A homogeneous function smooth away from zero obeys a power bound from
its maximum on the sphere. Apply this both to the solution and to its
gradient, then rescale pairs of points to obtain the sharp exponent.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Metric Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

private theorem scaled_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Rn 4 → E) (hg : ∀ x ≠ 0, ContinuousAt g x) (h0 : g 0 = 0)
    (p : ℝ) (h : ∀ r : ℝ, 0 < r → ∀ x, g (r • x) = r ^ p • g x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C * ‖x‖ ^ p := by
  have hc : ContinuousOn g (sphere (0 : Rn 4) 1) := by
    intro x hx
    exact (hg x (by rintro rfl; simp at hx)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, h0, norm_zero]
    positivity
  have hr := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  have he : ‖x‖ • y = x := smul_inv_smul₀ hr.ne' _
  have hb : ‖g y‖ ≤ max C 0 := (hC y (by simpa using hy)).trans (le_max_left _ _)
  have hs := h ‖x‖ hr y
  rw [he] at hs
  rw [hs, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hr.le _)

private theorem tendsto_power_zero (C : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : Rn 4 => C * ‖x‖ ^ p) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun x : Rn 4 => C * ‖x‖ ^ p) :=
    continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr hp.le)
  simpa only [norm_zero, Real.zero_rpow hp.ne', mul_zero] using hc.tendsto 0

variable (a : Param) (δ : Ioo (0 : ℝ) 1)

/-- The exponent is strictly larger than one, so the derivative vanishes at zero. -/
theorem power_zero_deriv : HasFDerivAt (powerProfile a δ) (0 : Rn 4 →L[ℝ] ℝ) 0 := by
  obtain ⟨C, _, hC⟩ := scaled_bound (powerProfile a δ)
    (fun x hx => (power_smooth a δ x hx).continuousAt) (power_zero a δ) (2 - δ.val)
    (fun _ hr => power_smul a δ hr)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hδ := sub_pos.mpr δ.property.2
  filter_upwards [(tendsto_power_zero C hδ).eventually (gt_mem_nhds hc)] with x hx
  simp only [power_zero, sub_zero, zero_apply]
  apply (hC x).trans
  rw [show 2 - δ.val = 1 - δ.val + 1 by ring,
    Real.rpow_add_of_nonneg (norm_nonneg _) hδ.le zero_le_one, Real.rpow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt hx) (norm_nonneg _)

private theorem power_differentiable : Differentiable ℝ (powerProfile a δ) := by
  intro x
  by_cases hx : x = 0
  · subst x
    exact (power_zero_deriv a δ).differentiableAt
  exact (power_smooth a δ x hx).differentiableAt (by simp)

/-- The gradient is homogeneous of degree one minus the power parameter. -/
theorem power_deriv_smul {r : ℝ} (hr : 0 < r) (x : Rn 4) :
    fderiv ℝ (powerProfile a δ) (r • x) = r ^ (1 - δ.val) • fderiv ℝ (powerProfile a δ) x := by
  have he : (fun y => powerProfile a δ (r • y)) = r ^ (2 - δ.val) • powerProfile a δ :=
    funext (power_smul a δ hr)
  have hs := congrArg (fun g : Rn 4 → ℝ => fderiv ℝ g x) he
  rw [fderiv_comp_smul, fderiv_const_smul (power_differentiable a δ x),
    show 2 - δ.val = 1 + (1 - δ.val) by ring,
    Real.rpow_add hr, Real.rpow_one, mul_smul] at hs
  exact smul_right_injective _ hr.ne' hs

/-- Continuity of the derivative follows from its positive degree. -/
theorem power_C1 : ContDiff ℝ 1 (powerProfile a δ) := by
  have hd (x : Rn 4) (hx : x ≠ 0) : ContinuousAt (fderiv ℝ (powerProfile a δ)) x :=
    ((power_smooth a δ x hx).fderiv_right (m := 1) (by simp)).continuousAt
  have h0 := power_zero_deriv a δ
  rw [contDiff_one_iff_fderiv, continuous_iff_continuousAt]
  refine ⟨power_differentiable a δ, ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨C, _, hC⟩ := scaled_bound _ hd h0.fderiv (1 - δ.val)
      (fun _ hr => power_deriv_smul a δ hr)
    rw [ContinuousAt, h0.fderiv, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hC (tendsto_power_zero C (sub_pos.mpr δ.property.2))
  exact hd x hx

private theorem unit_secant_power (x y : Rn 4) (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) :
    ‖x - y‖ ≤ 2 ^ δ.val * ‖x - y‖ ^ (1 - δ.val) := by
  have hdist : ‖x - y‖ ≤ 2 := by
    apply (norm_sub_le x y).trans
    exact (add_le_add hx.le hy).trans_eq one_add_one_eq_two
  calc
    _ = ‖x - y‖ ^ δ.val * ‖x - y‖ ^ (1 - δ.val) := by
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) δ.property.1.le
          (sub_nonneg.mpr δ.property.2.le), add_sub_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) hdist δ.property.1.le) (by positivity)

/-- Normalize the larger point to the sphere and rescale both gradient values
with the same power. This gives one constant for all pairs of points. -/
theorem power_holder :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Rn 4,
      ‖fderiv ℝ (powerProfile a δ) x - fderiv ℝ (powerProfile a δ) y‖ ≤
        C * ‖x - y‖ ^ (1 - δ.val) := by
  let g := fderiv ℝ (powerProfile a δ)
  have hg : Continuous g := (power_C1 a δ).continuous_fderiv one_ne_zero
  have hd (x : Rn 4) (hx : x ≠ 0) : ContDiffAt ℝ 1 g x :=
    (power_smooth a δ x hx).fderiv_right (by simp)
  obtain ⟨C, hc, hC⟩ := normalized_bound g hg hd
  let D := C * 2 ^ δ.val
  have hD : 0 ≤ D := by unfold D; positivity
  have hpair (x y : Rn 4) (hxy : ‖y‖ ≤ ‖x‖) :
      ‖g x - g y‖ ≤ D * ‖x - y‖ ^ (1 - δ.val) := by
    by_cases hx : x = 0
    · rw [hx, norm_zero] at hxy
      rw [hx, norm_le_zero_iff.mp hxy, sub_self, norm_zero]
      positivity
    let X := ‖x‖⁻¹ • x
    let Y := ‖x‖⁻¹ • y
    have hr := norm_pos_iff.mpr hx
    have hX : ‖X‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
    have hY : ‖Y‖ ≤ 1 := by
      rw [show Y = ‖x‖⁻¹ • y from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (inv_mul_le_iff₀ hr).mpr (by rwa [mul_one])
    have heX : ‖x‖ • X = x := smul_inv_smul₀ hr.ne' _
    have heY : ‖x‖ • Y = y := smul_inv_smul₀ hr.ne' _
    have hdist : ‖x‖ * ‖X - Y‖ = ‖x - y‖ := by
      rw [← Real.norm_of_nonneg hr.le, ← norm_smul, smul_sub, heX, heY]
    have H : ‖g X - g Y‖ ≤ D * ‖X - Y‖ ^ (1 - δ.val) := by
      unfold D
      rw [mul_assoc]
      exact (hC X Y hX hY).trans
        (mul_le_mul_of_nonneg_left (unit_secant_power δ X Y hX hY) hc)
    have Hx := power_deriv_smul a δ hr X
    have Hy := power_deriv_smul a δ hr Y
    rw [heX] at Hx
    rw [heY] at Hy
    unfold g
    rw [Hx, Hy, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
      ← hdist, Real.mul_rpow hr.le (norm_nonneg _), mul_left_comm D]
    exact mul_le_mul_of_nonneg_left H (by positivity)
  refine ⟨D, hD, fun x y => ?_⟩
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact hpair x y h
  · rw [norm_sub_rev, norm_sub_rev x]
    exact hpair y x h

end FourDimensions.Internal
end
end
