module

public import FourDimensions.Internal.Log.Regularity
public import FourDimensions.Internal.Estimate.Failure
public import FourDimensions.Statements.LipGradient

/-! # The two logarithmic rays in Theorem 1.1

The unit vectors (1, ±i)/√2 give opposite infinite limits for the
second-order quotient. On the positive ray, the radial derivative divided
by the radius also tends to minus infinity, contradicting a Lipschitz bound.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Metric
open scoped ComplexConjugate

namespace FourDimensions.Internal

/-- The two manuscript directions are obtained by taking s = 1 and s = −1. -/
def logRay (s : ℝ) : Rn 4 := (Real.sqrt 2)⁻¹ • coords 1 (s • Complex.I)

/-- The indefinite form evaluates to the signed coordinate on these rays. -/
theorem B_logRay (s : ℝ) : B (logRay s) = s := by
  rw [logRay, B_smul, inv_pow, Real.sq_sqrt (by norm_num)]
  change (2 : ℝ)⁻¹ * (2 * (conj (1 : ℂ) * (s • Complex.I)).im) = s
  simp [Complex.real_smul]

/-- The two specified directions have unit length. -/
theorem logRay_unit {s : ℝ} (hs : s ^ 2 = 1) : ‖logRay s‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, logRay, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, inv_pow, Real.sq_sqrt (by norm_num), ← pair_norm_sq]
  change (2 : ℝ)⁻¹ * (‖(1 : ℂ)‖ ^ 2 + ‖s • Complex.I‖ ^ 2) = 1 ^ 2
  rw [norm_one, norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs, hs]
  norm_num

/-- Exact scalar quotient of the logarithmic solution on a ray. -/
theorem log_ray_eq (a : Param) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    logProfile a (r • logRay s) / r ^ 2 =
      logProfile a (logRay s) + (s * a.val) * Real.log r := by
  rw [logProfile_smul a hr.ne', abs_of_pos hr, B_logRay,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne'), mul_assoc]

/-- The second-order quotients of the solution have opposite infinite limits. -/
theorem log_ray_limits (a : Param) :
    Tendsto (fun r : ℝ => logProfile a (r • logRay 1) / r ^ 2) (𝓝[>] 0) atBot ∧
    Tendsto (fun r : ℝ => logProfile a (r • logRay (-1)) / r ^ 2) (𝓝[>] 0) atTop := by
  have h (s : ℝ) : (fun r : ℝ => logProfile a (r • logRay s) / r ^ 2) =ᶠ[𝓝[>] 0]
      fun r => logProfile a (logRay s) + (s * a.val) * Real.log r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact log_ray_eq a s hr
  constructor
  · exact (tendsto_const_nhds.add_atBot (Real.tendsto_log_nhdsGT_zero.const_mul_atBot
      (by simpa using a.property.1 : 0 < 1 * a.val))).congr' (h 1).symm
  · exact (tendsto_const_nhds.add_atTop (Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg
      (by simpa using a.property.1 : -1 * a.val < 0))).congr' (h (-1)).symm

/-- Evenness and differentiability give zero derivative at the origin. -/
theorem logProfile_zero_deriv (a : Param) :
    HasFDerivAt (logProfile a) (0 : Rn 4 →L[ℝ] ℝ) 0 := by
  have he : (fun x => logProfile a ((-1 : ℝ) • x)) = logProfile a := by
    funext x
    simpa using logProfile_smul a (c := -1) (by norm_num) x
  have hd := fderiv_comp_smul (f := logProfile a) (x := 0) (-1 : ℝ)
  rw [he, smul_zero, neg_one_smul] at hd
  have h := ((logProfile_C1 a).differentiable one_ne_zero 0).hasFDerivAt
  have hzero : fderiv ℝ (logProfile a) 0 = 0 := by
    ext v
    have hv := DFunLike.congr_fun hd v
    rw [neg_apply] at hv
    exact neg_eq_self.mp hv.symm
  rwa [hzero] at h

private theorem radial_B (w : Rn 4) : fderiv ℝ B w w = 2 * B w := by
  have hline : HasDerivAt (fun r : ℝ => r • w) w 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const w
  have hB := (cross_terms_smooth (n := 1)).1.differentiable one_ne_zero w
  have hd := hB.hasFDerivAt.comp_hasDerivAt_of_eq 1 hline (one_smul ℝ w).symm
  have he : B ∘ (fun r : ℝ => r • w) = fun r => r ^ 2 * B w := funext (fun r => B_smul r w)
  rw [he] at hd
  simpa using hd.unique (((hasDerivAt_id' (1 : ℝ)).fun_pow 2).mul_const (B w))

/-- Every positive-radius ball about zero sees the singularity. -/
theorem log_nonlip_ball (a : Param) {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ lip_gradient (logProfile a) (ball 0 ρ) := by
  rintro ⟨_, C, _, hC⟩
  let w := logRay 1
  have hw : ‖w‖ = 1 := logRay_unit (by norm_num)
  have hB : fderiv ℝ B w w = 2 := by rw [radial_B, B_logRay, mul_one]
  let b := fderiv ℝ (logProfile a) w w
  have hlim : Tendsto (fun r : ℝ => b + (2 * a.val) * Real.log r) (𝓝[>] 0) atBot :=
    tendsto_const_nhds.add_atBot
      (Real.tendsto_log_nhdsGT_zero.const_mul_atBot (mul_pos two_pos a.property.1))
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < ρ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hρ)] with r h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨r, ⟨hr0, hr1⟩, hbad⟩ := (hr.and (hlim.eventually_lt_atBot (-C))).exists
  have hn : ‖r • w‖ = r := by rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hr0.le]
  have h := hC (r • w) (by rw [mem_ball, dist_zero_right, hn]; exact hr1)
    0 (mem_ball_self hρ)
  rw [(logProfile_zero_deriv a).fderiv, sub_zero, sub_zero, hn,
    logProfile_deriv_scale a hr0, norm_smul, Real.norm_of_nonneg hr0.le, mul_comm C] at h
  have hb := le_of_mul_le_mul_left h hr0
  have htest := (fderiv ℝ (logProfile a) w + (a.val * Real.log r) • fderiv ℝ B w).le_opNorm w
  rw [hw, mul_one, add_apply, smul_apply, hB, smul_eq_mul, Real.norm_eq_abs] at htest
  have hle := (abs_le.mp (htest.trans hb)).1
  exact hbad.not_ge (hle.trans_eq (by unfold b; ring))

/-- The unit ball in Theorem 1.1. -/
theorem log_nonlip (a : Param) : ¬ lip_gradient (logProfile a) (ball 0 1) :=
  log_nonlip_ball a one_pos

end FourDimensions.Internal
end
end
