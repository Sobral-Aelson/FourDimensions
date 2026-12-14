module

public import FourDimensions.Internal.Rational.HolderSpace

/-! # Substitution in bounded Hölder fields -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open Metric

variable {E X F : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : Ioo (0 : ℝ) 1} {f : E → F}

/-- On bounded sets of fields, the range and the first derivative of f
are bounded on a single compact ball in the finite-dimensional fiber. -/
theorem exists_holder_comp (α : Ioo (0 : ℝ) 1) (X : Type*) [MetricSpace X]
    (hf : ContDiff ℝ 1 f) {R : ℝ} (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : HolderSpace α X E, ‖u‖ ≤ R →
      ∃ v : HolderSpace α X F, ‖v‖ ≤ C ∧
        ∀ x, holderEval α F x v = f (holderEval α E x u) := by
  let K := closedBall (0 : E) R
  have hk : IsCompact K := isCompact_closedBall _ _
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (hf.continuous_fderiv one_ne_zero).continuousOn
  have hb := (norm_nonneg _).trans (hB 0 (mem_closedBall_self hr))
  let C := max A (B * R)
  have hc : 0 ≤ C := le_max_of_le_right (by positivity)
  refine ⟨C,hc,?_⟩
  intro u hu
  have hm (x) : holderEval α E x u ∈ K :=
    mem_closedBall_zero_iff.mpr ((holderEval_bound u x).trans hu)
  apply (holderSpace_ball (α := α) (fun x => f (holderEval α E x u)) hc).mpr
  refine ⟨fun x => (hA _ (hm x)).trans (le_max_left _ _), ?_⟩
  intro x y
  have h := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable one_ne_zero z) hB (hm y) (hm x)
  apply h.trans
  calc
    _ ≤ B * (‖u‖ * dist x y ^ α.val) := mul_le_mul_of_nonneg_left (holderEval_sub u x y) hb
    _ ≤ C * dist x y ^ α.val := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hu hb).trans
        (le_max_right _ _)) (by positivity)

/-- Substitution of a C¹ function into a bounded Hölder field. -/
@[expose] def holderComp (hf : ContDiff ℝ 1 f) (u : HolderSpace α X E) : HolderSpace α X F :=
  ((exists_holder_comp α X hf (norm_nonneg u)).choose_spec.2 u le_rfl).choose

theorem holderComp_eval (hf : ContDiff ℝ 1 f) (u : HolderSpace α X E) (x : X) :
    holderEval α F x (holderComp hf u) = f (holderEval α E x u) :=
  ((exists_holder_comp α X hf (norm_nonneg u)).choose_spec.2 u le_rfl).choose_spec.2 x

end FourDimensions.Internal
end
end

