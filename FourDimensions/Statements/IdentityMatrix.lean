module

public import Mathlib
public import FourDimensions.Statements.Sym

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §2. The identity matrix. -/
def identityMatrix : Sym :=
  ⟨WithLp.toLp 2 (fun ij => if ij.1 = ij.2 then (1 : ℝ) else 0), by
    intro i j
    change (if i = j then (1 : ℝ) else 0) = if j = i then 1 else 0
    by_cases h : i = j
    · subst j
      rfl
    · simp only [h, Ne.symm h, ↓reduceIte]⟩

end FourDimensions
end
end
