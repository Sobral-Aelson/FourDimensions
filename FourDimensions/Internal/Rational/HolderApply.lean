module

public import FourDimensions.Internal.Rational.HolderSpace

/-! # Pointwise operator evaluation in Hölder spaces -/

public section
noncomputable section
set_option autoImplicit false
open Set

namespace FourDimensions.Internal

variable {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : Ioo (0 : ℝ) 1}

private theorem exists_holder_apply (A : HolderSpace α X (E →L[ℝ] F)) (u : HolderSpace α X E) :
    ∃ v : HolderSpace α X F, ‖v‖ ≤ 2 * ‖A‖ * ‖u‖ ∧
      ∀ x, holderEval α F x v = holderEval α (E →L[ℝ] F) x A (holderEval α E x u) := by
  let a := fun x => holderEval α (E →L[ℝ] F) x A
  let f := fun x => holderEval α E x u
  apply (holderSpace_ball (α := α) (fun x => a x (f x)) (by positivity)).mpr
  constructor
  · intro x
    apply ((a x).le_of_opNorm_le (holderEval_bound A x) (f x)).trans
    exact mul_le_mul (le_mul_of_one_le_left (norm_nonneg _) one_le_two) (holderEval_bound u x)
      (norm_nonneg _) (by positivity)
  intro x y
  have h : a x (f x) - a y (f y) = a x (f x - f y) + (a x - a y) (f y) := by
    rw [map_sub, sub_apply, sub_add_sub_cancel]
  rw [h]
  calc
    _ ≤ ‖a x (f x - f y)‖ + ‖(a x - a y) (f y)‖ := norm_add_le _ _
    _ ≤ ‖A‖ * (‖u‖ * dist x y ^ α.val) + (‖A‖ * dist x y ^ α.val) * ‖u‖ :=
      add_le_add
        (((a x).le_of_opNorm_le (holderEval_bound A x) _).trans
          (mul_le_mul_of_nonneg_left (holderEval_sub u x y) (norm_nonneg _)))
        (((a x - a y).le_of_opNorm_le (holderEval_sub A x y) _).trans
          (mul_le_mul_of_nonneg_left (holderEval_bound u y) (by positivity)))
    _ = _ := by ring

/-- Evaluation of a Hölder operator field on a Hölder vector field is
continuous bilinear for the maximum of the sup norm and the seminorm. -/
def holderApply (α : Ioo (0 : ℝ) 1) (X E F : Type*) [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    HolderSpace α X (E →L[ℝ] F) →L[ℝ] HolderSpace α X E →L[ℝ] HolderSpace α X F := by
  let B := fun (A : HolderSpace α X (E →L[ℝ] F)) (u : HolderSpace α X E) =>
    (exists_holder_apply A u).choose
  have he (A : HolderSpace α X (E →L[ℝ] F)) (u : HolderSpace α X E) (x : X) :
      holderEval α F x (B A u) = holderEval α (E →L[ℝ] F) x A (holderEval α E x u) :=
    (exists_holder_apply A u).choose_spec.2 x
  refine (LinearMap.mk₂ ℝ B ?_ ?_ ?_ ?_).mkContinuous₂ 2
    (fun A u => (exists_holder_apply A u).choose_spec.1)
  · intro A D u
    apply holderEval_ext
    intro x
    rw [he, map_add, map_add, he, he, add_apply]
  · intro c A u
    apply holderEval_ext
    intro x
    rw [he, map_smul, map_smul, he, smul_apply]
  · intro A u v
    apply holderEval_ext
    intro x
    rw [he, map_add, map_add, map_add, he, he]
  · intro A c u
    apply holderEval_ext
    intro x
    rw [he, map_smul, map_smul, map_smul, he]

theorem holderApply_eval (A : HolderSpace α X (E →L[ℝ] F)) (u : HolderSpace α X E) (x : X) :
    holderEval α F x (holderApply α X E F A u) =
      holderEval α (E →L[ℝ] F) x A (holderEval α E x u) :=
  (exists_holder_apply A u).choose_spec.2 x

end FourDimensions.Internal
end
end
