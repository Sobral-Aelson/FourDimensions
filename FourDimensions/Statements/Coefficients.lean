module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Sym
public import FourDimensions.Statements.Field2

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- §6. Componentwise affine action on two-jets in one chart. -/
def coefficients {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] (H : Field2 n X → X → Sym)
    (e : OpenPartialHomeomorph X (Rn n)) (_he : e ∈ atlas (Rn n) X)
    (b c : Rn n → Sym) (d : Fin n → Rn n → Sym) (a : Fin n → Fin n → Rn n → Sym) : Prop :=
  ContDiffOn ℝ ∞ b e.target ∧ ContDiffOn ℝ ∞ c e.target ∧
    (∀ i, ContDiffOn ℝ ∞ (d i) e.target) ∧ (∀ i j, ContDiffOn ℝ ∞ (a i j) e.target) ∧
    ∀ (h : Field2 n X) (y : Rn n), y ∈ e.target →
      let f := h.val ∘ e.symm
      let v := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
      H h (e.symm y) = b y + f y • c y +
        (∑ i, fderiv ℝ f y (v i) • d i y) +
        ∑ i, ∑ j, fderiv ℝ (fderiv ℝ f) y (v i) (v j) • a i j y

end FourDimensions
end
end
