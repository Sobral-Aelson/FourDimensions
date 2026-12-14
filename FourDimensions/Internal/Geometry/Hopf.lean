module

public import FourDimensions.Internal.Geometry.Data

/-! # The Hopf disk and degeneracy of the oscillation -/

public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate
namespace FourDimensions.Internal

/-- Squared Euclidean norm in the two complex components. -/
theorem pair_norm_sq (x : Rn 4) : ‖xi x‖ ^ 2 + ‖eta x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp only [Complex.sq_norm, Complex.normSq_apply, xi, eta]
  ring

/-- The quadratic Hopf identity of §1, valid also at the origin. -/
theorem hopf_quadratic (x : Rn 4) :
    Y1 x ^ 2 + Y2 x ^ 2 + B x ^ 2 = ‖x‖ ^ 4 := by
  have he : (conj (xi x) * eta x).re ^ 2 + (conj (xi x) * eta x).im ^ 2 =
      ‖xi x‖ ^ 2 * ‖eta x‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_mul, Complex.normSq_conj,
      Complex.sq_norm, Complex.sq_norm]
  rw [show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, ← pair_norm_sq]
  unfold Y1 Y2 B
  linarith only [he]

/-- The normalized coordinates land on the two-sphere. -/
theorem hopf_unit (x : Punctured) : ‖hopf x‖ ^ 2 + z x ^ 2 = 1 := by
  have hx := norm_ne_zero_iff.mpr x.property
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (Y1 x.val / ‖x.val‖ ^ 2) ^ 2 + (Y2 x.val / ‖x.val‖ ^ 2) ^ 2 +
    (B x.val / ‖x.val‖ ^ 2) ^ 2 = 1
  field_simp
  linarith only [hopf_quadratic x.val]

/-- On a unit lift, normalization has no effect. -/
theorem planar_eq_hopf (x : Sphere) : planar x.val = hopf (unitPoint x) := by
  simp [planar, hopf, unitPoint, x.property]

/-- The first two Hopf coordinates lie in the closed disk. -/
theorem planar_bound (x : Sphere) : ‖planar x.val‖ ≤ 1 := by
  rw [planar_eq_hopf, ← sq_le_sq₀ (norm_nonneg _) zero_le_one]
  linarith only [hopf_unit (unitPoint x), sq_nonneg (z (unitPoint x))]

/-- The hypothesis on G puts the point in the differential domain of Lemma 3.2. -/
theorem planar_regular (x : Sphere) (h : G (unitPoint x) ≠ 0) :
    ‖planar x.val‖ < 1 ∨ P (planar x.val) ≠ 0 := by
  by_cases hP : P (planar x.val) = 0
  · left
    rw [planar_eq_hopf] at hP ⊢
    have hz : z (unitPoint x) ≠ 0 := by
      intro he
      apply h
      rw [G, hP, he]
      norm_num
    rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one]
    linarith only [hopf_unit (unitPoint x), sq_pos_of_ne_zero hz]
  · exact Or.inr hP

private lemma factor_identity (a b : ℂ) :
    Complex.normSq ((2 * conj a * conj b) ^ 2 - (conj a ^ 2 - conj b ^ 2) ^ 2) =
    ((‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 - (2 * (conj a * b).re) ^ 2) ^ 2 +
      4 * (2 * (conj a * b).im) ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2 := by
  simp only [Complex.sq_norm]
  simp only [Complex.normSq_apply, sq, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
    Complex.im_ofNat]
  ring

/-- The norm of the coefficient in the rank-one formula detects the exceptional fibers. -/
theorem osc_norm_sq (x : Sphere) : ‖oscFactor x.val‖ ^ 2 = G (unitPoint x) := by
  rw [Complex.sq_norm, oscFactor, factor_identity, pair_norm_sq, x.property,
    G, ← planar_eq_hopf]
  change (Y1 x.val ^ 2 - Y2 x.val ^ 2) ^ 2 + 4 * B x.val ^ 2 * ((1 : ℝ) ^ 2) ^ 2 =
    (Y1 x.val ^ 2 - Y2 x.val ^ 2) ^ 2 + 4 * (B x.val / ‖x.val‖ ^ 2) ^ 2
  rw [x.property]
  ring

/-- Equivalence of the degeneracy criteria in the two descriptions. -/
theorem osc_eq_zero_iff (x : Sphere) : oscFactor x.val = 0 ↔ G (unitPoint x) = 0 := by
  rw [← osc_norm_sq, sq_eq_zero_iff, norm_eq_zero]

end FourDimensions.Internal
end
end
