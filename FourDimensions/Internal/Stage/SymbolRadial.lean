module

public import FourDimensions.Internal.Stage.Symbol

/-! # Covectors of the radial projection and logarithmic phase -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

/-- Ambient representative of the direction map, used away from zero. -/
def normalizedDir (x : Rn 4) : Rn 4 := ‖x‖⁻¹ • x

theorem normalizedDir_norm {x : Rn 4} (hx : x ≠ 0) : ‖normalizedDir x‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) hx

private theorem radial_norm_derivative {x : Rn 4} (hx : x ≠ 0) :
    HasFDerivAt (fun z : Rn 4 => ‖z‖) (innerSL ℝ (normalizedDir x)) x := by
  have hn := norm_ne_zero_iff.mpr hx
  have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hd
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro w
  simp only [innerSL_apply_apply, normalizedDir, real_inner_smul_left, smul_apply,
    smul_eq_mul, two_smul, add_apply]
  field_simp
  ring

/-- At every nonzero point the differential is the orthogonal projection
onto the tangential directions divided by the radius. -/
theorem normalizedDir_fderiv {x : Rn 4} (hx : x ≠ 0) (w : Rn 4) :
    fderiv ℝ normalizedDir x w =
      ‖x‖⁻¹ • (w - ⟪normalizedDir x,w⟫ • normalizedDir x) := by
  have hn := norm_ne_zero_iff.mpr hx
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt x (radial_norm_derivative hx)
  have hd := hi.smul (hasFDerivAt_id (𝕜 := ℝ) x)
  have he := congrArg (fun A : Rn 4 →L[ℝ] Rn 4 => A w) hd.fderiv
  apply he.trans
  simp only [Function.comp_apply, id_eq, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul, smul_sub, normalizedDir, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

theorem radial_phase_fderiv {x : Rn 4} (hx : x ≠ 0) (ε : ℝ) (w : Rn 4) :
    fderiv ℝ (fun z : Rn 4 => ε * Real.log ‖z‖) x w =
      ε * (‖x‖⁻¹ * ⟪normalizedDir x,w⟫) := by
  have hd := ((radial_norm_derivative hx).log (norm_ne_zero_iff.mpr hx)).const_mul ε
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]

/-- Pull back a phase and a tangential covector and multiply by the radius.
Taking the phase covector zero gives the angular formula. -/
theorem radial_covector {ε s : ℝ} {x ζ : Rn 4} (hx : x ≠ 0) (ho : ⟪normalizedDir x,ζ⟫ = 0)
    (w : Rn 4) :
    ‖x‖ * (s * (fderiv ℝ (fun z : Rn 4 => ε * Real.log ‖z‖) x w) +
      ⟪ζ, fderiv ℝ normalizedDir x w⟫) = ⟪(ε * s) • normalizedDir x + ζ, w⟫ := by
  have hn := norm_ne_zero_iff.mpr hx
  rw [radial_phase_fderiv hx, normalizedDir_fderiv hx, real_inner_smul_right,
    inner_sub_right, real_inner_smul_right, real_inner_comm (normalizedDir x) ζ, ho,
    mul_zero, sub_zero, inner_add_left, real_inner_smul_left]
  field_simp

theorem angular_covector {x ζ : Rn 4} (hx : x ≠ 0) (ho : ⟪normalizedDir x,ζ⟫ = 0)
    (w : Rn 4) : ‖x‖ * ⟪ζ, fderiv ℝ normalizedDir x w⟫ = ⟪ζ,w⟫ := by
  simpa only [zero_mul,zero_add,zero_smul] using
    radial_covector (ε := 0) (s := 0) hx ho w

end FourDimensions.Internal
end
end
