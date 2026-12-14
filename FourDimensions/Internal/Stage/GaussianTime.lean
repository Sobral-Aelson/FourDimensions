module

public import FourDimensions.Internal.Stage.GaussianDerivatives

/-! # The heat equation for the normalized Gaussian kernel -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

variable {n : ℕ}

private theorem inverse_scale_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => (Real.sqrt s)⁻¹) (-(Real.sqrt t)⁻¹ ^ 3 / 2) t := by
  have h := (Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne'
  convert h using 1
  field_simp

private theorem scale_power_deriv (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => (Real.sqrt s)⁻¹ ^ n)
      (-(n : ℝ) / 2 * (Real.sqrt t)⁻¹ ^ (n + 2)) t := by
  have h := (inverse_scale_deriv ht).pow n
  convert h using 1
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.cast_succ, Nat.add_one_sub_one, pow_add]
    ring

private theorem scale_vector_deriv {t : ℝ} (ht : 0 < t) (x : Rn n) :
    HasDerivAt (fun s => (Real.sqrt s)⁻¹ • x)
      ((-(Real.sqrt t)⁻¹ ^ 2 / 2) • ((Real.sqrt t)⁻¹ • x)) t := by
  rw [smul_smul, show -(Real.sqrt t)⁻¹ ^ 2 / 2 * (Real.sqrt t)⁻¹ =
    -(Real.sqrt t)⁻¹ ^ 3 / 2 by ring]
  exact (inverse_scale_deriv ht).smul_const x

/-- The time derivative is the Laplacian of the spatially rescaled
profile at every positive time. -/
theorem gaussKernel_hasDerivAt {t : ℝ} (ht : 0 < t) (x : Rn n) :
    HasDerivAt (fun s => gaussKernel s x)
      (laplaceTrace n ((Real.sqrt t)⁻¹ ^ (n + 2) •
        fderiv ℝ (fderiv ℝ gaussBase) ((Real.sqrt t)⁻¹ • x))) t := by
  let z := (Real.sqrt t)⁻¹ • x
  have hg : DifferentiableAt ℝ gaussBase z := gaussBase_smooth.differentiable (by simp) z
  have h := hg.hasFDerivAt.comp_hasDerivAt t (scale_vector_deriv ht x)
  convert (scale_power_deriv n ht).mul h using 1
  · rfl
  rw [map_smul, smul_eq_mul, gaussBase_trace, map_smul, smul_eq_mul,
    gaussBase_fderiv_apply, real_inner_self_eq_norm_sq, Function.comp_apply]
  dsimp only [z]
  rw [pow_add]
  ring

end FourDimensions.Internal
end
end
