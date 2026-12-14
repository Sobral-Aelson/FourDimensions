module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import FourDimensions.Internal.Rational.HolderMean
public import FourDimensions.Internal.Rational.HolderApply
public import FourDimensions.Internal.Rational.HolderContinuous

/-! # Continuous Fréchet differentiability of Hölder substitution -/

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

/-- Candidate derivative given by the field of differentials. -/
@[expose] def holderDifferential (hf : ContDiff ℝ 2 f) (u : HolderSpace α X E) :
    HolderSpace α X E →L[ℝ] HolderSpace α X F :=
  holderApply α X E F (holderComp (hf.fderiv_right (by norm_num)) u)

theorem holderDifferential_eval (hf : ContDiff ℝ 2 f) (u v : HolderSpace α X E) (x : X) :
    holderEval α F x (holderDifferential hf u v) =
      fderiv ℝ f (holderEval α E x u) (holderEval α E x v) := by
  rw [holderDifferential, holderApply_eval, holderComp_eval]

/-- Verification at one point, before passing to the full norm. -/
theorem holderComp_eval_deriv (hf : ContDiff ℝ 2 f) (u : HolderSpace α X E) (x : X) :
    HasFDerivAt (fun v => holderEval α F x (holderComp (hf.of_le (by norm_num)) v))
      ((holderEval α F x).comp (holderDifferential hf u)) u := by
  have he : (holderEval α F x).comp (holderDifferential hf u) =
      (fderiv ℝ f (holderEval α E x u)).comp (holderEval α E x) :=
    ContinuousLinearMap.ext (fun v => holderDifferential_eval hf u v x)
  simp only [he, holderComp_eval]
  exact ((hf.differentiable (by norm_num) _).hasFDerivAt).comp u (holderEval α E x).hasFDerivAt

/-- A second continuous derivative makes substitution C¹ in the full Hölder
norm. No approximation by smooth fields in that norm is used. -/
theorem holderComp_C1 (α : Ioo (0 : ℝ) 1) (X : Type*) [MetricSpace X]
    (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (holderComp (α := α) (X := X) (hf.of_le (by norm_num))) := by
  let G := holderComp (α := α) (X := X) (hf.of_le (by norm_num))
  let D := holderDifferential (α := α) (X := X) hf
  have hc : Continuous D := (holderApply α X E F).continuous.comp
    (holderComp_continuous α X (hf.fderiv_right (m := 1) (by norm_num)))
  have hd (u) : HasFDerivAt G (D u) u :=
    holder_fderiv (G := G) (D := D) (holderComp_eval_deriv hf) hc.continuousAt
  refine contDiff_one_iff_fderiv.mpr ⟨fun u => (hd u).differentiableAt,?_⟩
  have he : fderiv ℝ G = D := funext fun u => (hd u).fderiv
  exact he.symm ▸ hc

end FourDimensions.Internal
end
end

