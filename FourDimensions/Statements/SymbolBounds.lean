module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Sym

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §6. Uniform ellipticity of the principal symbol in relatively compact chart patches. -/
def symbol_bounds {n : ℕ} {X : Type*} [TopologicalSpace X]
    (F : Sym → ℝ) (H₀ : X → Sym) (e : OpenPartialHomeomorph X (Rn n))
    (a : Fin n → Fin n → Rn n → Sym) : Prop :=
  (∀ y ∈ e.target, DifferentiableAt ℝ F (H₀ (e.symm y))) ∧
  ∀ K : Set (Rn n), IsCompact K → K ⊆ e.target →
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ y ∈ K, ∀ ζ : Rn n,
      let Q := fderiv ℝ F (H₀ (e.symm y)) (∑ i, ∑ j, (ζ i * ζ j) • a i j y)
      l * ‖ζ‖ ^ 2 ≤ Q ∧ Q ≤ L * ‖ζ‖ ^ 2

end FourDimensions
end
end
