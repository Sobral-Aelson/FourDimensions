module

public import FourDimensions.Internal.Log.Operator
public import FourDimensions.Internal.Log.Holder
public import FourDimensions.Internal.Log.Rays
public import FourDimensions.Internal.Viscosity.Punctured

/-! # The logarithmic singular solution at a fixed admissible parameter -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

/-- Theorem 1.1 at any parameter covered by Proposition 3.1. -/
theorem log_solution (a : Param) {c : ℝ} (hc : 0 < c) (h : HessianEstimate a c) :
    (∃ F : Sym → ℝ, elliptic F ∧ ContDiff ℝ ∞ F ∧ F 0 = 0 ∧ viscosity F (logProfile a)) ∧
    AnalyticOnNhd ℝ (logProfile a) {x | x ≠ 0} ∧
    (∀ α : Ioo (0 : ℝ) 1, local_holder_gradient (logProfile a) α) ∧
    ¬ lip_gradient (logProfile a) (Metric.ball 0 1) := by
  obtain ⟨F,hF,he,_,h0,hz⟩ := log_operator a hc h
  have hd := (logProfile_C1 a).differentiable (by simp)
  refine ⟨⟨F,he,hF,h0,viscosity_of_punctured hF.continuous he hd (logProfile_C2 a) ?_⟩,
    log_analytic a, log_holder a, log_nonlip a⟩
  intro x hx
  refine ⟨_,hessMatrix_spec (logProfile_C2 a x hx),?_⟩
  rw [logImage_radial a ⟨x,hx⟩]
  exact hz _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton Bmatrix)))

end FourDimensions.Internal
end
end

