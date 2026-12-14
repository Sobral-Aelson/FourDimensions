module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! # Mollification with a one-sided slope bound in Proposition 2.1

The normalized bump is nonnegative and has mass one. Integrating the
original inequality at two points translated by the same vector preserves
the one-sided bound, even for an asymmetric controlling function.
-/

public section
noncomputable section
set_option autoImplicit false
open ContinuousLinearMap Metric MeasureTheory
open scoped ContDiff Convolution

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma convolution_slope [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (φ : ContDiffBump (0 : E))
    {m L : E → ℝ} (hm : Continuous m) (h : ∀ x y, m x - m y ≤ L (x - y)) (x y : E) :
    (φ.normed μ ⋆[lsmul ℝ ℝ, μ] m) x - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] m) y ≤ L (x - y) := by
  have hi : ConvolutionExists (φ.normed μ) m (lsmul ℝ ℝ) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right _
      φ.integrable_normed.locallyIntegrable hm
  rw [convolution_def, convolution_def, ← integral_sub (hi x).integrable (hi y).integrable]
  refine le_trans ?_ (φ.integral_normed_smul μ (L (x - y))).le
  apply integral_mono ((hi x).integrable.sub (hi y).integrable)
    (φ.integrable_normed.smul_const _)
  intro z
  simp only [Pi.sub_apply, lsmul_apply, smul_eq_mul, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed z)
  simpa only [sub_sub_sub_cancel_right] using h (x - z) (y - z)

/-- Smooth a function at radius δ while preserving its slope bound and
constancy outside a ball. The uniform approximation error is at most δ. -/
theorem mollify_slope (m L : E → ℝ) (h : ∀ x y, m x - m y ≤ L (x - y))
    (hb : ∀ x, L x ≤ ‖x‖)
    (hc : ∃ R c : ℝ, 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → m x = c)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ x y, f x - f y ≤ L (x - y)) ∧
      (∀ x, |f x - m x| ≤ δ) ∧ ∃ R c : ℝ, 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → f x = c := by
  have hd (x y : E) : dist (m x) (m y) ≤ dist x y := by
    rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
    exact ⟨(h x y).trans (hb _), (h y x).trans ((hb _).trans_eq (norm_sub_rev _ _))⟩
  have hm : Continuous m := (LipschitzWith.mk_one hd).continuous
  borelize E
  let μ : Measure E := Measure.addHaar
  let φ : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  refine ⟨φ.normed μ ⋆[lsmul ℝ ℝ, μ] m, ?_, convolution_slope φ hm h, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hm.locallyIntegrable
  · intro x
    rw [← Real.dist_eq]
    exact φ.dist_normed_convolution_le hm.aestronglyMeasurable
      fun y hy => (hd y x).trans (mem_ball.mp hy).le
  · obtain ⟨R, c, hR, hconst⟩ := hc
    refine ⟨R + δ, c, add_pos hR hδ, fun x hx => ?_⟩
    have hx' : R ≤ ‖x‖ := le_trans (le_add_of_nonneg_right hδ.le) hx
    refine Eq.trans (φ.normed_convolution_eq_right ?_) (hconst x hx')
    intro y hy
    have hy' : ‖x - y‖ < δ := by
      rw [← dist_eq_norm, dist_comm]
      exact mem_ball.mp hy
    have hyR : R ≤ ‖y‖ := by linarith only [hx, hy', norm_sub_norm_le x y]
    exact (hconst y hyR).trans (hconst x hx').symm

end FourDimensions.Internal
end
end
