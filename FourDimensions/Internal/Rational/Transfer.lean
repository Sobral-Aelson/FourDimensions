module

public import FourDimensions.Internal.Rational.StereoDerivative
public import FourDimensions.Internal.Rational.Composition

/-! # Pullback of the derivative error from the sphere -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The differential of σ has no normal component. -/
theorem stereo_tangent (x v : E) : ⟪stereo x, fderiv ℝ stereo x v⟫ = 0 := by
  have hs := (stereo_smooth.differentiable (by simp) x).hasFDerivAt.norm_sq
  have he : (fun y : E => ‖stereo y‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext y
    rw [stereo_norm, one_pow]
  rw [he] at hs
  have hu := DFunLike.congr_fun (hs.unique (hasFDerivAt_const (1 : ℝ) x)) v
  simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, zero_apply] at hu
  linarith only [hu]

/-- Pulling back a uniform first derivative estimate on the unit sphere
costs at most a factor of two. Only tangential derivatives are required. -/
theorem stereo_pullback_bound (A : Sym →L[ℝ] E) (ha : ∀ V, ‖A V‖ ≤ ‖V‖)
    {q : WithLp 2 (E × ℝ) → ℝ} (hq : Differentiable ℝ q)
    {δ : ℝ} (hd : 0 ≤ δ) (he : ∀ z, ‖z‖ = 1 → ∀ v, ⟪z,v⟫ = 0 → ‖fderiv ℝ q z v‖ ≤ δ * ‖v‖) (M : Sym) :
    ‖fderiv ℝ (fun X => q (stereo (A X))) M‖ ≤ 2 * δ := by
  have hs := stereo_smooth.differentiable (by simp) (A M)
  have h := (hq (stereo (A M))).hasFDerivAt.comp M
    (hs.hasFDerivAt.comp M A.hasFDerivAt)
  rw [show fderiv ℝ (fun X => q (stereo (A X))) M = _ from h.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro V
  let T := fderiv ℝ stereo (A M)
  let D := fderiv ℝ q (stereo (A M))
  change ‖D (T (A V))‖ ≤ _
  have hT : ‖T‖ ≤ 2 := stereo_fderiv_bound (A M)
  calc
    _ ≤ δ * ‖T (A V)‖ := he _ (stereo_norm (A M)) _ (stereo_tangent _ _)
    _ ≤ δ * (2 * ‖V‖) := mul_le_mul_of_nonneg_left
      ((T.le_opNorm _).trans (mul_le_mul hT (ha V) (norm_nonneg _) (by norm_num))) hd
    _ = 2 * δ * ‖V‖ := by ring

/-- The derivative comparison for the candidate operator in §6. -/
theorem stereo_derivative_error (A : Sym →L[ℝ] E) (ha : ∀ V, ‖A V‖ ≤ ‖V‖)
    {q q₀ : WithLp 2 (E × ℝ) → ℝ}
    (hq : Differentiable ℝ q) (hq₀ : Differentiable ℝ q₀)
    {F G : Sym → ℝ} (hf : Differentiable ℝ F) (hg : Differentiable ℝ G)
    (hF : ∀ M, F M = tr M / 4 + q₀ (stereo (A M)))
    (hG : ∀ M, G M = tr M / 4 + q (stereo (A M)))
    {δ : ℝ} (hd : 0 ≤ δ) (he : ∀ z, ‖z‖ = 1 → ∀ v, ⟪z,v⟫ = 0 → ‖fderiv ℝ (q - q₀) z v‖ ≤ δ * ‖v‖) (M : Sym) :
    ‖fderiv ℝ G M - fderiv ℝ F M‖ ≤ 2 * δ := by
  have e : G - F = fun X => (q - q₀) (stereo (A X)) := by
    funext X
    simp only [Pi.sub_apply, hG, hF, add_sub_add_left_eq_sub]
  rw [← fderiv_sub (hg M) (hf M), e]
  exact stereo_pullback_bound A ha (hq.sub hq₀) hd he M

end FourDimensions.Internal
end
end

