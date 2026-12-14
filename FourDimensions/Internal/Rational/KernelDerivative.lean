module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import FourDimensions.Internal.Rational.KernelFlow

/-! # Averaging commutes with differentiation along rotations

The rotation law moves the flow from the kernel center onto the function.
Compactness of the sphere bounds the derivative uniformly, allowing
differentiation under the integral sign. The argument applies to any smooth
ambient representative of the normalized average, up to an additive constant.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

private theorem sphereAverage_flow {A : E →L[ℝ] E} (hA : ∀ x, ⟪x, A x⟫ = 0)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (n : ℕ) (x : ↥(sphere (0 : E) 1)) :
    HasDerivAt (fun t => sphereAverage (volume : Measure E).toSphere n (fun y => f y.val)
      (sphereTransform (rotationFlow hA t) x))
      (sphereAverage (volume : Measure E).toSphere n (fun y => rotationDerivative A f y.val) x)
      (0 : ℝ) := by
  let μ := (volume : Measure E).toSphere
  let F (t : ℝ) (y : ↥(sphere (0 : E) 1)) := sphereKernel n x y * f (rotationFlow hA t y.val)
  let D (t : ℝ) (y : ↥(sphere (0 : E) 1)) :=
    sphereKernel n x y * rotationDerivative A f (rotationFlow hA t y.val)
  have hd := (rotationDerivative_contDiff A hf (m := 0) (by simp)).continuous
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hd.continuousOn
  have hF (t : ℝ) : Continuous (F t) :=
    (sphereKernel_continuous n x).mul
      (hf.continuous.comp ((rotationFlow hA t).continuous.comp continuous_subtype_val))
  have hD (t : ℝ) : Continuous (D t) :=
    (sphereKernel_continuous n x).mul
      (hd.comp ((rotationFlow hA t).continuous.comp continuous_subtype_val))
  have hB (y : ↥(sphere (0 : E) 1)) (t : ℝ) : ‖D t y‖ ≤ sphereKernel n x y * C := by
    rw [show D t y = _ * _ from rfl, norm_mul, Real.norm_of_nonneg (sphereKernel_nonneg n x y)]
    exact mul_le_mul_of_nonneg_left (hC _ (sphereTransform (rotationFlow hA t) y).property)
      (sphereKernel_nonneg n x y)
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := μ) (x₀ := 0) (s := univ) univ_mem
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    (sphere_integrable μ (hF 0)) (hD 0).aestronglyMeasurable
    (Eventually.of_forall fun y t _ => hB y t)
    ((sphereKernel_integrable μ n x).mul_const C)
    (Eventually.of_forall fun y t _ =>
      (rotationFlow_deriv hA (hf.differentiable one_ne_zero) y.val t).const_mul (sphereKernel n x y))
  have he : D 0 = fun y => sphereKernel n x y * rotationDerivative A f y.val := by
    funext y
    simp only [D, rotationFlow_zero]
  rw [he] at hint
  simp only [sphereAverage_rotate]
  exact hint.2.div_const (kernelMass μ n x)

/-- For any ambient representative equal to a spherical average plus a constant,
a rotation derivative is exactly the average of the rotation derivative. -/
theorem rotationDerivative_average {A : E →L[ℝ] E} (hA : ∀ x, ⟪x, A x⟫ = 0)
    {f q : E → ℝ} (hf : ContDiff ℝ 1 f) (hq : Differentiable ℝ q) {n : ℕ} {c : ℝ}
    (he : ∀ x : ↥(sphere (0 : E) 1), q x.val =
      sphereAverage (volume : Measure E).toSphere n (fun y => f y.val) x + c)
    (x : ↥(sphere (0 : E) 1)) :
    rotationDerivative A q x.val = sphereAverage (volume : Measure E).toSphere n
      (fun y => rotationDerivative A f y.val) x := by
  have hd := rotationFlow_deriv hA hq x.val 0
  rw [rotationFlow_zero] at hd
  have heq : (fun t => q (rotationFlow hA t x.val)) = fun t =>
      sphereAverage (volume : Measure E).toSphere n (fun y => f y.val)
        (sphereTransform (rotationFlow hA t) x) + c := by
    funext t
    exact he (sphereTransform (rotationFlow hA t) x)
  rw [heq] at hd
  exact hd.unique ((sphereAverage_flow hA hf n x).add_const c)

end FourDimensions.Internal
end
end
