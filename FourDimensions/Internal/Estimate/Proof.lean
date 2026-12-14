module

public import FourDimensions.Internal.Estimate.Compactness
public import FourDimensions.Internal.Estimate.Failure

/-! # The common estimate for Hessian differences in Proposition 3.1 -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

/-- Proposition 3.1 supplies the threshold and uniform constant for the joint
declaration. Its remaining conclusions must use this same threshold. -/
theorem cone_hessian_estimate :
    ∃ a₀ : Param, ∃ c : ℝ, 0 < c ∧ ∀ a : Param, a.val < a₀.val →
      ∀ x y : Sphere, ∃ M N : Sym,
        has_hessian (logProfile a) x.val M ∧ has_hessian (logProfile a) y.val N ∧
        ∃ m : ℝ, IsGreatest {r : ℝ | ∃ v ∈ cone, ‖v‖ = 1 ∧ form (M - N) v v = r} m ∧
          c * a.val ^ (3 / 2 : ℝ) * projectiveDist x y ≤ m := by
  by_contra h
  obtain ⟨a, ε, x, y, ha, he, hs⟩ := estimate_failure h
  exact no_bad_sequence a ε x y ha he hs

end FourDimensions.Internal
end
end

