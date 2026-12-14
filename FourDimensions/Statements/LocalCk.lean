module

public import Mathlib
public import FourDimensions.Statements.Rn

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Lemma 4.1. Compact convergence of all derivatives, including order zero. -/
def local_ck (k : ℕ) (U : Set (Rn 4)) (u : ℕ → Rn 4 → ℝ) (f : Rn 4 → ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ k f U ∧ (∀ n, ContDiffOn ℝ k (u n) U) ∧
    ∀ K : Set (Rn 4), IsCompact K → K ⊆ U → ∀ j : ℕ, j ≤ k →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (u n) x - iteratedFDeriv ℝ j f x‖ < δ

end FourDimensions
end
end
