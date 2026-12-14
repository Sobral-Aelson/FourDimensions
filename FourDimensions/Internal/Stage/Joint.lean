module

public import FourDimensions.Internal.Stage.Revised
public import FourDimensions.Internal.Stage.Angular
public import FourDimensions.Internal.Stage.Periodic
public import FourDimensions.Internal.Log.Threshold

/-! # The common threshold and both rational examples -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

namespace FourDimensions.Internal


/-- Earlier joint conclusion, retained for compatibility. The revised statement
`common_threshold_revised_of_classical` includes the two regularity assertions and Remark 4.3. -/
theorem common_threshold_of_classical (analysis : ClassicalAnalysis.{0})
    (geometry : ClassicalGeometry) :
    (∃ a₀ : Param, ∃ c : ℝ, 0 < c ∧ ∀ a : Param, a.val < a₀.val →
      ((∀ x y : Sphere, ∃ M N : Sym,
        has_hessian (logProfile a) x.val M ∧ has_hessian (logProfile a) y.val N ∧
        ∃ m : ℝ, IsGreatest {r : ℝ | ∃ v ∈ cone, ‖v‖ = 1 ∧ form (M - N) v v = r} m ∧
          c * a.val ^ (3 / 2 : ℝ) * projectiveDist x y ≤ m) ∧
       ((∃ F : Sym → ℝ, elliptic F ∧ ContDiff ℝ ∞ F ∧ F 0 = 0 ∧ viscosity F (logProfile a)) ∧
        AnalyticOnNhd ℝ (logProfile a) {x | x ≠ 0} ∧
        (∀ α : Ioo (0 : ℝ) 1, local_holder_gradient (logProfile a) α) ∧
        ¬ lip_gradient (logProfile a) (Metric.ball 0 1)) ∧
       (∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ ε : Ioi (0 : ℝ), ε.val < ε₀ →
        ∃ v : Rn 4 → ℝ, periodic_formula a ε v ∧
        ∀ (t s : ℝ) (x y : Sphere), ∃ M N : Sym,
          has_hessian v (Real.exp (t / ε.val) • x.val) M ∧
          has_hessian v (Real.exp (s / ε.val) • y.val) N ∧
          ∃ m : ℝ, IsGreatest {r : ℝ | ∃ w : Rn 4, ‖w‖ = 1 ∧ form (M - N) w w = r} m ∧
            C * (phaseDist t s / ε.val + projectiveDist x y) ≤ m) ∧
       (∃ (h : Sphere → ℝ) (F : Sym → ℝ),
        (∀ x : Sphere, h ⟨-x.val, by rw [norm_neg, x.property]⟩ = h x) ∧ smooth_sphere h ∧
        elliptic F ∧ rational_no_poles F ∧ F 0 = 0 ∧ viscosity F (angular a h)))) ∧
    (∃ (F : Sym → ℝ) (v : Rn 4 → ℝ), elliptic F ∧ ContDiff ℝ ∞ F ∧
      rational_no_poles F ∧ F 0 = 0 ∧ viscosity F v ∧
      ContDiffOn ℝ ∞ v {x | x ≠ 0} ∧ lip_gradient v univ ∧
      ¬ DifferentiableAt ℝ (fderiv ℝ v) 0) := by
  obtain ⟨a₀,c,hc,h⟩ := common_smooth_estimates
  refine ⟨⟨a₀,c,hc,fun a ha =>
    ⟨(h a ha).1,(h a ha).2.1,(h a ha).2.2,angular_relative analysis geometry a hc (h a ha).1⟩⟩,?_⟩
  have ht := half_lt_self a₀.property.1
  let a : Param := ⟨a₀.val / 2,half_pos a₀.property.1,ht.trans a₀.property.2⟩
  exact periodic_relative analysis geometry a hc (h a ht).1

end FourDimensions.Internal
end
end

