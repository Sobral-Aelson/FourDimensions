module

public import FourDimensions.Internal.Geometry.Data

/-! # Restriction of the homogeneous Hessian to a common complex phase

The factorization of the centered polarizations gives the rank-one oscillation.
Keeping the phase multiplier arbitrary also records the quadratic scaling.
-/

public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace ComplexConjugate
namespace FourDimensions.Internal

private lemma xi_plane_vec (w : ℂ) (s t : ℝ) : xi (planeVec w s t) = w * s := rfl

private lemma eta_plane_vec (w : ℂ) (s t : ℝ) : eta (planeVec w s t) = w * t := rfl

private lemma norm_pieces (x : Rn 4) :
    ‖xi x‖ ^ 2 + ‖eta x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [xi, eta]
  ring

private lemma inner_pieces (x v : Rn 4) :
    ⟪x, v⟫ = (conj (xi x) * xi v + conj (eta x) * eta v).re := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [Real.inner_apply, Complex.add_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, xi, eta]
  ring

private lemma plane_product (w : ℂ) (s t : ℝ) :
    conj (xi (planeVec w s t)) * eta (planeVec w s t) = ↑(‖w‖ ^ 2 * s * t) := by
  rw [xi_plane_vec, eta_plane_vec, map_mul, Complex.conj_ofReal, Complex.sq_norm,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
  ring

/-- Vectors sharing a complex phase belong to the null cone. -/
theorem planeVec_mem (w : ℂ) (s t : ℝ) : planeVec w s t ∈ cone := by
  change B (planeVec w s t) = 0
  rw [B, plane_product, Complex.ofReal_im, mul_zero]

private lemma plane_data (w : ℂ) (s t : ℝ) :
    Y1 (planeVec w s t) = ‖w‖ ^ 2 * (s ^ 2 - t ^ 2) ∧
    Y2 (planeVec w s t) = ‖w‖ ^ 2 * (2 * s * t) ∧
    ‖planeVec w s t‖ ^ 2 = ‖w‖ ^ 2 * (s ^ 2 + t ^ 2) := by
  rw [Y1, Y2, plane_product, Complex.ofReal_re, ← norm_pieces, xi_plane_vec, eta_plane_vec]
  simp only [Complex.sq_norm, Complex.normSq_mul, Complex.normSq_ofReal]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private def alphaOne (x : Rn 4) : ℂ := -(2 * conj (xi x) * conj (eta x))

private def alphaTwo (x : Rn 4) : ℂ := conj (xi x) ^ 2 - conj (eta x) ^ 2

private def transverse (x : Rn 4) (s t : ℝ) : ℂ := xi x * t - eta x * s

private lemma centered (x : Rn 4) (w : ℂ) (s t : ℝ) (hx : ‖x‖ = 1) :
    let v := planeVec w s t
    polOne x v - Y1 x * ⟪x, v⟫ = (w * alphaOne x * transverse x s t).re ∧
    polTwo x v - Y2 x * ⟪x, v⟫ = (w * alphaTwo x * transverse x s t).re := by
  have h : conj (xi x) * xi x + conj (eta x) * eta x = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← Complex.ofReal_add,
      norm_pieces, hx, one_pow, Complex.ofReal_one]
  have h₁ : (Y1 x : ℂ) = conj (xi x) * xi x - conj (eta x) * eta x := by
    rw [Y1, Complex.ofReal_sub, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  have h₂ : (Y2 x : ℂ) = conj (xi x) * eta x + conj (eta x) * xi x := by
    rw [Y2, ← Complex.add_conj, map_mul, starRingEnd_self_apply, mul_comm (xi x)]
  dsimp only
  rw [polOne, polTwo, inner_pieces, xi_plane_vec, eta_plane_vec]
  constructor
  · rw [← Complex.re_ofReal_mul, ← Complex.sub_re]
    apply congrArg Complex.re
    rw [h₁, alphaOne, transverse]
    linear_combination -(conj (xi x) * (w * ↑s) - conj (eta x) * (w * ↑t)) * h
  · rw [← Complex.re_ofReal_mul, ← Complex.sub_re]
    apply congrArg Complex.re
    rw [h₂, alphaTwo, transverse]
    linear_combination -(conj (xi x) * (w * ↑t) + conj (eta x) * (w * ↑s)) * h

private lemma alpha_norm (x : Rn 4) :
    ‖alphaOne x‖ ^ 2 - ‖alphaTwo x‖ ^ 2 = -(Y1 x ^ 2 - Y2 x ^ 2) := by
  rw [alphaOne, alphaTwo, Y1, Y2, norm_neg]
  simp only [Complex.sq_norm, Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_ofNat]
  simp only [Complex.normSq_apply, pow_two, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma transverse_norm (x : Rn 4) (s t : ℝ) (hx : ‖x‖ = 1) :
    2 * ‖transverse x s t‖ ^ 2 =
      s ^ 2 + t ^ 2 - (Y1 x * (s ^ 2 - t ^ 2) + Y2 x * (2 * s * t)) := by
  have h := norm_pieces x
  rw [hx, one_pow] at h
  rw [transverse, Y1, Y2]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im] at h ⊢
  linear_combination (s ^ 2 + t ^ 2) * h

private lemma double_re_sq (z : ℂ) : 2 * z.re ^ 2 = ‖z‖ ^ 2 + (z ^ 2).re := by
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two z, Complex.mul_re]
  ring

private lemma centered_difference (x : Rn 4) (w : ℂ) (s t : ℝ) (hx : ‖x‖ = 1) :
    let v := planeVec w s t
    2 * ((polOne x v - Y1 x * ⟪x, v⟫) ^ 2 - (polTwo x v - Y2 x * ⟪x, v⟫) ^ 2) =
      ‖w‖ ^ 2 * (-(Y1 x ^ 2 - Y2 x ^ 2)) * ‖transverse x s t‖ ^ 2 + oscPart x w s t := by
  obtain ⟨h₁, h₂⟩ := centered x w s t hx
  dsimp only
  rw [h₁, h₂, mul_sub, double_re_sq, double_re_sq, add_sub_add_comm,
    ← Complex.sub_re, ← alpha_norm]
  congr 1
  · simp only [norm_mul]
    ring
  · rw [oscPart, swing, oscFactor]
    apply congrArg Complex.re
    rw [alphaOne, alphaTwo, transverse]
    ring

private lemma fixed_part_eq (x : Rn 4) (s t : ℝ) :
    fixedPart (planar x) s t =
      -(Y1 x ^ 2 - Y2 x ^ 2) * (s ^ 2 + t ^ 2) +
        (Y1 x + ((Y1 x ^ 2 - Y2 x ^ 2) / 2) * Y1 x) * (s ^ 2 - t ^ 2) +
        (-Y2 x + ((Y1 x ^ 2 - Y2 x ^ 2) / 2) * Y2 x) * (2 * s * t) := by
  simp [fixedPart, planar, P, diskMap]

/-- The split formula on the phase plane, with quadratic scaling in the multiplier. -/
theorem split_plane (x : Rn 4) (w : ℂ) (s t : ℝ) (hx : ‖x‖ = 1) :
    let v := planeVec w s t
    Y1 x * Y1 v - Y2 x * Y2 v - (Y1 x ^ 2 - Y2 x ^ 2) / 2 * ‖v‖ ^ 2 +
      2 * ((polOne x v - Y1 x * ⟪x, v⟫) ^ 2 - (polTwo x v - Y2 x * ⟪x, v⟫) ^ 2) =
        ‖w‖ ^ 2 * fixedPart (planar x) s t + oscPart x w s t := by
  obtain ⟨h₁, h₂, hn⟩ := plane_data w s t
  dsimp only
  rw [h₁, h₂, hn, centered_difference x w s t hx, fixed_part_eq]
  linear_combination -(‖w‖ ^ 2 * (Y1 x ^ 2 - Y2 x ^ 2) / 2) * transverse_norm x s t hx

end FourDimensions.Internal
end
end
