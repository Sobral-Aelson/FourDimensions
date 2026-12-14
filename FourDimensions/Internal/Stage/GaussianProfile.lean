module

public import FourDimensions.Statements.Rn

/-! # Normalized Gaussian profile on Euclidean space -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

variable {n : ℕ}

/-- Unit-time heat kernel for the Euclidean Laplacian. -/
def gaussBase (z : Rn n) : ℝ :=
  (Real.sqrt (Real.pi / (1 / 4)))⁻¹ ^ n * Real.exp (-(1 / 4) * ‖z‖ ^ 2)

/-- Spatial rescaling of the normalized profile at positive times. -/
def gaussKernel (t : ℝ) (x : Rn n) : ℝ :=
  (Real.sqrt t)⁻¹ ^ n * gaussBase ((Real.sqrt t)⁻¹ • x)

/-- Contraction of a bilinear form with the Euclidean metric. -/
def laplaceTrace (n : ℕ) : (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n,
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (Rn n →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)))

theorem laplaceTrace_apply (B : Rn n →L[ℝ] Rn n →L[ℝ] ℝ) :
    laplaceTrace n B = ∑ i : Fin n, B (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) := by
  unfold laplaceTrace
  rw [sum_apply]
  rfl

theorem gaussBase_smooth : ContDiff ℝ ∞ (gaussBase (n := n)) := by
  unfold gaussBase
  exact contDiff_const.mul (contDiff_const.mul (contDiff_id.norm_sq ℝ)).exp

theorem gaussBase_pos (z : Rn n) : 0 < gaussBase z := by
  unfold gaussBase
  positivity

theorem gaussBase_integral (n : ℕ) : ∫ z : Rn n, gaussBase z = 1 := by
  unfold gaussBase
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num),
    finrank_euclideanSpace_fin, inv_pow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast (by positivity), show 1 / 2 * (n : ℝ) = n / 2 by ring]
  rw [inv_mul_cancel₀ (by positivity)]

end FourDimensions.Internal
end
end
