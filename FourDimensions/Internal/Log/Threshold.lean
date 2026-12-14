module

public import FourDimensions.Internal.Log.Proof
public import FourDimensions.Internal.Periodic.Proof
public import FourDimensions.Internal.Estimate.Proof

/-! # One threshold for Proposition 3.1, Theorem 1.1 and Lemma 5.1 -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

/-- The first three clauses of the joint result, quantified together.
Theorem 1.3 uses the same threshold for the rational angular example. -/
theorem common_smooth_estimates :
    ∃ a₀ : Param, ∃ c : ℝ, 0 < c ∧ ∀ a : Param, a.val < a₀.val →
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
            C * (phaseDist t s / ε.val + projectiveDist x y) ≤ m)) := by
  obtain ⟨a₀,c,hc,h⟩ := cone_hessian_estimate
  exact ⟨a₀,c,hc,fun a ha =>
    ⟨h a ha, log_solution a hc (h a ha), periodic_hessian_estimate a hc (h a ha)⟩⟩

end FourDimensions.Internal
end
end

