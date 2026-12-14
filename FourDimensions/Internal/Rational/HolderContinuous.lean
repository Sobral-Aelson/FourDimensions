module

public import FourDimensions.Internal.Rational.HolderModulus
public import FourDimensions.Internal.Rational.HolderComp

/-! # Continuity of substitution at the same Hölder exponent -/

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

/-- Continuity for a C¹ map follows from a uniform modulus of its first
derivative, with no loss of Hölder exponent. -/
theorem holderComp_continuous (α : Ioo (0 : ℝ) 1) (X : Type*) [MetricSpace X]
    (hf : ContDiff ℝ 1 f) : Continuous (holderComp (α := α) (X := X) hf) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  obtain ⟨B,hB,h⟩ := translation_modulus hf (norm_nonneg u)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let η := ε / 2 / (‖u‖+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hm⟩ := h η hη
  refine ⟨min δ (ε / 2 / (B+1)),by positivity,?_⟩
  intro v hv
  rw [dist_eq_norm] at hv
  obtain ⟨hv₁,hv₂⟩ := lt_min_iff.mp hv
  have ht : B * ‖v-u‖ + η * ‖u‖ < ε := by
    have hB' := (lt_div_iff₀ (by positivity : 0 < B+1)).mp hv₂
    have hη' : η * (‖u‖ + 1) = ε / 2 := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hη',hη,hB',norm_nonneg (v-u)]
  let w := holderComp hf v - holderComp hf u
  let C := B * ‖v-u‖ + η * ‖u‖
  have hc : 0 ≤ C := by unfold C; positivity
  let a := fun x => holderEval α E x u
  let k := fun x => holderEval α E x (v-u)
  have hk (x) : ‖k x‖ < δ := (holderEval_bound _ _).trans_lt hv₁
  have he (x) : holderEval α F x w = f (a x + k x) - f (a x) := by
    simp only [w, a, k, map_sub, holderComp_eval, add_sub_cancel]
  have hval (x) : ‖holderEval α F x w‖ ≤ C := by
    rw [he]
    have hx := (hm _ _ _ _ (holderEval_bound u x) (holderEval_bound u x) (hk x) (hk x)).1
    exact hx.trans ((mul_le_mul_of_nonneg_left (holderEval_bound _ x) hB).trans
      (le_add_of_nonneg_right (by positivity)))
  have hdiff (x y) : ‖holderEval α F x w - holderEval α F y w‖ ≤ C * dist x y ^ α.val := by
    rw [he, he]
    have hx := (hm _ _ _ _ (holderEval_bound u x) (holderEval_bound u y) (hk x) (hk y)).2
    apply hx.trans
    unfold C
    rw [add_mul, mul_assoc, mul_assoc η]
    exact add_le_add (mul_le_mul_of_nonneg_left (holderEval_sub _ x y) hB)
      (mul_le_mul_of_nonneg_left (holderEval_sub _ x y) hη.le)
  obtain ⟨z,hz,heq⟩ := (holderSpace_ball (α := α) (fun x => holderEval α F x w) hc).mpr
    ⟨hval, hdiff⟩
  have hzw : z = w := holderEval_ext heq
  rw [hzw] at hz
  exact (dist_eq_norm (holderComp hf v) (holderComp hf u)).le.trans_lt (hz.trans_lt ht)

end FourDimensions.Internal
end
end

