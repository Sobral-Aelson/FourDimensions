module

public import FourDimensions.Internal.Rational.KernelMoment

/-! # Uniform approximation by the spherical averages

For a Lipschitz function the pointwise error is at most the Lipschitz
constant times the normalized first moment. Marked-point subtraction
costs at most a second copy of that common estimate.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure ↥(sphere (0 : E) 1)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Normalization fixes constant functions, in particular the constant one. -/
theorem sphereAverage_const (n : ℕ) (c : ℝ) (x : ↥(sphere (0 : E) 1)) :
    sphereAverage μ n (fun _ => c) x = c := by
  rw [sphereAverage, integral_mul_const]
  exact mul_div_cancel_left₀ _ (kernelMass_pos μ n x).ne'

/-- A single error coefficient valid for all centers and all Lipschitz functions. -/
theorem sphereAverage_bound (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {f : ↥(sphere (0 : E) 1) → ℝ} (hf : ∀ x y, |f x - f y| ≤ L * dist x y)
    (x : ↥(sphere (0 : E) 1)) :
    |sphereAverage μ n f x - f x| ≤ L * kernelDelta μ n := by
  have hl : LipschitzWith ⟨L, hL⟩ f := LipschitzWith.of_dist_le_mul fun y z => by
    rw [Real.dist_eq]
    exact hf y z
  have hc := sphereKernel_continuous n x
  have he : sphereAverage μ n f x - f x =
      (∫ y, sphereKernel n x y * (f y - f x) ∂μ) / kernelMass μ n x := by
    have hi : Integrable (fun y => sphereKernel n x y * f y) μ :=
      sphere_integrable μ (hc.mul hl.continuous)
    have hj := (sphereKernel_integrable μ n x).mul_const (f x)
    simp only [mul_sub]
    rw [integral_sub hi hj, sub_div, integral_mul_const]
    exact congrArg (sphereAverage μ n f x - ·)
      (mul_div_cancel_left₀ _ (kernelMass_pos μ n x).ne').symm
  have hbound : |∫ y, sphereKernel n x y * (f y - f x) ∂μ| ≤
      L * ∫ y, dist x y * sphereKernel n x y ∂μ := by
    rw [← integral_const_mul]
    apply abs_integral_le_integral_abs.trans
    apply integral_mono (sphere_integrable μ (hc.mul (hl.continuous.sub continuous_const)).abs)
      (sphere_integrable μ (continuous_const.mul ((continuous_const.dist continuous_id).mul hc)))
    intro y
    change |sphereKernel n x y * (f y - f x)| ≤ L * (dist x y * sphereKernel n x y)
    rw [abs_mul, abs_of_nonneg (sphereKernel_nonneg n x y)]
    apply (mul_le_mul_of_nonneg_left (hf y x) (sphereKernel_nonneg n x y)).trans
    rw [dist_comm y x]
    exact le_of_eq (by ring)
  have hp := kernelMass_pos μ n x
  rw [he, abs_div, abs_of_pos hp]
  apply (div_le_div_of_nonneg_right hbound hp.le).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (kernelMoment_le μ n x) hL

/-- Marked-point subtraction preserves uniform approximation on the functions
which vanish at the marked point. -/
theorem markedAverage_bound (n : ℕ) (o : ↥(sphere (0 : E) 1)) {L : ℝ} (hL : 0 ≤ L)
    {f : ↥(sphere (0 : E) 1) → ℝ} (hf : ∀ x y, |f x - f y| ≤ L * dist x y) (ho : f o = 0)
    (x : ↥(sphere (0 : E) 1)) :
    |markedAverage μ n o f x - f x| ≤ 2 * L * kernelDelta μ n := by
  have hu := sphereAverage_bound μ n hL hf x
  have hv := sphereAverage_bound μ n hL hf o
  rw [ho, sub_zero] at hv
  rw [markedAverage, sub_right_comm, mul_assoc, two_mul]
  exact (abs_sub _ _).trans (add_le_add hu hv)

end FourDimensions.Internal
end
end
