module

public import FourDimensions.Statements.Rn

/-! # Coordinate evaluations of the first and second derivatives -/

public section
noncomputable section
set_option autoImplicit false

namespace FourDimensions.Internal

variable {n : ℕ}

/-- Expand a covector in the standard coordinates of a chart. -/
theorem sum_single_linear (L : Rn n →L[ℝ] ℝ) (v : Rn n) :
    (∑ i, L (EuclideanSpace.single i (1 : ℝ)) * v i) = L v := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hv : (∑ i, v i • e i) = v := e.sum_repr v
  calc
    _ = L (∑ i, v i • e i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, mul_comm, show e i = _ from EuclideanSpace.basisFun_apply _ _ _]
    _ = _ := congrArg L hv

/-- Expand the diagonal evaluation of a bilinear form in the same
ordered pairs of coordinates as the chart's principal part. -/
theorem sum_single_bilinear (B : Rn n →L[ℝ] Rn n →L[ℝ] ℝ) (t : Rn n) :
    (∑ i, ∑ j, B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) *
      (t i * t j)) = B t t := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have ht : (∑ i, t i • e i) = t := e.sum_repr t
  calc
    _ = B (∑ i, t i • e i) t := by
      rw [map_sum,sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_apply,smul_eq_mul,← sum_single_linear (B (e i)) t,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show e i = _ from EuclideanSpace.basisFun_apply _ _ _]
      ring
    _ = _ := by rw [ht]

end FourDimensions.Internal
end
end
