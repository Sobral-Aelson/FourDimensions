module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import FourDimensions.Internal.Rational.Stereo

/-! # Differential of inverse stereographic projection in Proposition 6.1

The exact squared length of a chord yields the scale factor of the
differential by taking directional limits. The resulting operator norm
bound also applies to a zero-dimensional domain.
-/

public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inverse stereographic projection is smooth on the entire real inner product space. -/
theorem stereo_smooth : ContDiff ℝ ∞ (stereo (E := E)) := by
  have hn : ContDiff ℝ ∞ (fun y : E => ‖y‖ ^ 2) := contDiff_id.norm_sq ℝ
  have hd : ContDiff ℝ ∞ (fun y : E => 1 + ‖y‖ ^ 2) := contDiff_const.add hn
  have hp (y : E) : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  have hf : ContDiff ℝ ∞ (fun y : E => (2 / (1 + ‖y‖ ^ 2)) • y) :=
    (contDiff_const.div hd hp).smul contDiff_id
  have hg : ContDiff ℝ ∞ (fun y : E => (‖y‖ ^ 2 - 1) / (1 + ‖y‖ ^ 2)) :=
    (hn.sub contDiff_const).div hd hp
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp (hf.prodMk hg)

/-- Every image point lies on the unit sphere for the orthogonal sum norm. -/
theorem stereo_norm (x : E) : ‖stereo x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
  change ‖(2 / (1 + ‖x‖ ^ 2)) • x‖ ^ 2 + ‖(‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2)‖ ^ 2 = 1 ^ 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  field_simp
  ring

/-- Exact squared length of a chord in inverse stereographic coordinates. -/
theorem stereo_chord_sq (x y : E) :
    ‖stereo x - stereo y‖ ^ 2 =
      4 * ‖x - y‖ ^ 2 / ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by
  rw [norm_sub_sq_real, stereo_norm, stereo_norm, norm_sub_sq_real, WithLp.prod_inner_apply]
  simp only [stereo, WithLp.ofLp_toLp, real_inner_smul_left, real_inner_smul_right,
    Real.inner_apply]
  field_simp
  ring

/-- The differential scales every vector by the stereographic conformal factor. -/
theorem stereo_fderiv_norm (x v : E) :
    ‖fderiv ℝ stereo x v‖ = 2 / (1 + ‖x‖ ^ 2) * ‖v‖ := by
  have hf := stereo_smooth.differentiable (by simp) x
  have hs := (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.norm.pow 2
  let f := fun t : ℝ => 4 * ‖v‖ ^ 2 / ((1 + ‖x + t • v‖ ^ 2) * (1 + ‖x‖ ^ 2))
  have hc : Continuous f := by
    unfold f
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    positivity
  have he : f 0 = (2 / (1 + ‖x‖ ^ 2) * ‖v‖) ^ 2 := by
    simp only [f, zero_smul, add_zero]
    field_simp
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity)]
  apply tendsto_nhds_unique_of_eventuallyEq hs
    ((hc.tendsto' 0 _ he).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [norm_smul, mul_pow, stereo_chord_sq, add_sub_cancel_left, norm_smul, mul_pow,
    norm_inv, Real.norm_eq_abs, abs_of_pos ht']
  unfold f
  field_simp

/-- Uniform bound on the differential, with no nontriviality assumption on the domain. -/
theorem stereo_fderiv_bound (x : E) : ‖fderiv ℝ stereo x‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [stereo_fderiv_norm]
  exact mul_le_mul_of_nonneg_right
    (div_le_self (by norm_num) (le_add_of_nonneg_right (sq_nonneg _))) (norm_nonneg _)

end FourDimensions.Internal
end
end
