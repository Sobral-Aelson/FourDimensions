module

public import FourDimensions.Internal.Stage.GaussianProfile

/-! # First and second spatial derivatives of the Gaussian profile -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

variable {n : ℕ}

/-- Differentiating the exponential profile gives the profile times a
linear covector in the spatial argument. -/
theorem gaussBase_fderiv (z : Rn n) :
    fderiv ℝ gaussBase z = gaussBase z • (((-1 / 2 : ℝ) • (innerSL ℝ (E := Rn n))) z) := by
  have h := (((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.const_mul (-(1 / 4) : ℝ)).exp.const_mul
    ((Real.sqrt (Real.pi / (1 / 4)))⁻¹ ^ n))
  rw [show fderiv ℝ gaussBase z = _ from h.fderiv]
  ext y
  simp only [gaussBase, id_eq, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, two_smul, add_apply]
  ring

theorem gaussBase_fderiv_apply (z u : Rn n) :
    fderiv ℝ gaussBase z u = gaussBase z * (-(1 / 2) * ⟪z, u⟫) := by
  rw [gaussBase_fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, neg_div]

/-- Bilinear Hessian of the unit-time profile. -/
theorem gaussBase_hessian_apply (z u v : Rn n) :
    fderiv ℝ (fderiv ℝ gaussBase) z u v =
      gaussBase z * (⟪z, u⟫ * ⟪z, v⟫ / 4 - ⟪u, v⟫ / 2) := by
  let T : Rn n →L[ℝ] Rn n →L[ℝ] ℝ := (-1 / 2 : ℝ) • (innerSL ℝ (E := Rn n))
  have hg : DifferentiableAt ℝ gaussBase z := gaussBase_smooth.differentiable (by simp) z
  have h := hg.hasFDerivAt.smul T.hasFDerivAt
  have he : fderiv ℝ (gaussBase (n := n)) = (gaussBase (n := n)) • (⇑T) := by
    funext y
    exact gaussBase_fderiv y
  rw [he, h.fderiv]
  have hT (p q : Rn n) : T p q = (-1 / 2 : ℝ) * ⟪p, q⟫ := rfl
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    hT, gaussBase_fderiv_apply]
  ring

/-- Trace in the coordinate orthonormal basis. -/
theorem gaussBase_trace (z : Rn n) :
    laplaceTrace n (fderiv ℝ (fderiv ℝ gaussBase) z) = gaussBase z * (‖z‖ ^ 2 / 4 - n / 2) := by
  rw [laplaceTrace_apply]
  simp only [gaussBase_hessian_apply, EuclideanSpace.inner_single_right, starRingEnd_apply,
    star_trivial, one_mul, ← sq]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]
  left
  ring

end FourDimensions.Internal
end
end
