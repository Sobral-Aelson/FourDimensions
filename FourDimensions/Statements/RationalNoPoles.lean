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

/-- §1.1, §6. Polynomials in the entries restricted to symmetric matrices. -/
def rational_no_poles (F : Sym → ℝ) : Prop :=
  ∃ P Q : MvPolynomial (Fin 4 × Fin 4) ℝ, ∀ M : Sym,
    MvPolynomial.eval M.val.ofLp Q ≠ 0 ∧
    F M = MvPolynomial.eval M.val.ofLp P / MvPolynomial.eval M.val.ofLp Q

end FourDimensions
end
end
