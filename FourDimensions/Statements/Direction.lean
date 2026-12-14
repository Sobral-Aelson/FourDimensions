module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Sphere

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Direction of a nonzero point. -/
def direction (x : Rn 4) (hx : x ≠ 0) : Sphere :=
  ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

end FourDimensions
end
end
