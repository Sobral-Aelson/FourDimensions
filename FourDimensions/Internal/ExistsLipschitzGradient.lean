module

public import FourDimensions.Internal.Estimate.Proof
public import FourDimensions.Internal.Periodic.Equation
public import FourDimensions.Internal.Periodic.Oscillation

/-! # Four-dimensional singular solutions -/
public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions.Internal

/-- Theorem 1.2. Entire singular solution with globally Lipschitz derivative. -/
theorem exists_lipschitz_gradient :
    ∃ (F : Sym → ℝ) (v : Rn 4 → ℝ), elliptic F ∧ ContDiff ℝ ∞ F ∧
      F 0 = 0 ∧ viscosity F v ∧ ContDiffOn ℝ ∞ v {x | x ≠ 0} ∧
      lip_gradient v univ ∧ ¬ DifferentiableAt ℝ (fderiv ℝ v) 0 := by
  obtain ⟨a₀, c, hc, h⟩ := cone_hessian_estimate
  obtain ⟨r, hr, hr'⟩ := exists_between a₀.property.1
  let a : Param := ⟨r, hr, hr'.trans a₀.property.2⟩
  obtain ⟨ε₀, h₀, he⟩ := periodic_solution a hc (h a hr')
  obtain ⟨ε, hp, hε⟩ := exists_between h₀
  obtain ⟨F, hell, hd, h0, hv⟩ := he ε hp hε
  exact ⟨F, periodicV a ε, hell, hd, h0, hv,
    fun x hx => (periodicV_smooth a ε x hx).contDiffWithinAt,
    periodic_lip a ε, periodic_not_twice a hp⟩

end FourDimensions.Internal
end
end
