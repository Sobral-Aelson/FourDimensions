module

public import FourDimensions.Internal.Rational.HolderSpace

/-! # Uniform estimates for small translations on bounded sets -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- A small translation makes the difference of a C¹ map and its translate
Lipschitz with arbitrarily small constant on a fixed compact ball. The
separate term in the estimate allows two different translations. -/
theorem translation_modulus (hf : ContDiff ℝ 1 f) {R : ℝ} (hr : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ a b h k : E,
      ‖a‖ ≤ R → ‖b‖ ≤ R → ‖h‖ < δ → ‖k‖ < δ →
      ‖f (a + h) - f a‖ ≤ B * ‖h‖ ∧
      ‖(f (a + h) - f a) - (f (b + k) - f b)‖ ≤ B * ‖h-k‖ + ε * ‖a-b‖ := by
  let K := closedBall (0 : E) (R+1)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hc := (hf.continuous_fderiv one_ne_zero).continuousOn (s := K)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc
  have hd := hf.differentiable one_ne_zero
  have lip {x y : E} (hx : x ∈ K) (hy : y ∈ K) : ‖f x - f y‖ ≤ B * ‖x-y‖ :=
    (convex_closedBall (0 : E) (R+1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) hB hy hx
  refine ⟨B,(norm_nonneg _).trans (hB 0 (mem_closedBall_self (by positivity))),?_⟩
  intro ε hε
  obtain ⟨r,hr',h⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨min 1 r,by positivity,?_⟩
  intro a b u v ha hb hu hv
  have hk₀ (z : E) (hz : ‖z‖ ≤ R) : z ∈ K :=
    mem_closedBall_zero_iff.mpr (hz.trans (lt_add_one _).le)
  have hk₁ {z w : E} (hz : ‖z‖ ≤ R) (hw : ‖w‖ < min 1 r) : z+w ∈ K :=
    mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans
      (add_le_add hz (lt_min_iff.mp hw).1.le))
  constructor
  · simpa only [add_sub_cancel_left] using lip (hk₁ ha hu) (hk₀ a ha)
  have h₁ : ‖f (a + u) - f (a + v)‖ ≤ B * ‖u-v‖ := by
    simpa only [add_sub_add_left_eq_sub] using lip (hk₁ ha hu) (hk₁ ha hv)
  let g := fun z => f (z + v) - f z
  let A := fun z => fderiv ℝ f (z + v) - fderiv ℝ f z
  have hg (z : E) : HasFDerivAt g (A z) z := by
    have ht := (hd (z+v)).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const v)
    exact ht.sub (hd z).hasFDerivAt
  have hA (z : E) (hz : z ∈ closedBall 0 R) : ‖A z‖ ≤ ε := by
    have hzr := mem_closedBall_zero_iff.mp hz
    have hdv : dist (z+v) z < r := by
      rw [add_comm, dist_add_self_left]
      exact (lt_min_iff.mp hv).2
    exact (dist_eq_norm (fderiv ℝ f (z+v)) (fderiv ℝ f z)).symm.le.trans
      (h _ (hk₁ hzr hv) _ (hk₀ _ hzr) hdv).le
  have h₂ := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hg z).hasFDerivWithinAt) hA
    (mem_closedBall_zero_iff.mpr hb) (mem_closedBall_zero_iff.mpr ha)
  have he : (f (a+u) - f a) - (f (b+v) - f b) =
      (f (a+u) - f (a+v)) + (g a - g b) := by unfold g; abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

end FourDimensions.Internal
end
end

