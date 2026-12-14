module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Sym
public import FourDimensions.Statements.Tr
public import FourDimensions.Statements.Elliptic
public import FourDimensions.Statements.RationalNoPoles
public import FourDimensions.Statements.NormalSpace
public import FourDimensions.Statements.Project
public import FourDimensions.Statements.Criterion
public import FourDimensions.Statements.ChartMetric
public import FourDimensions.Statements.Field2
public import FourDimensions.Statements.Coefficients
public import FourDimensions.Statements.SymbolBounds
public import FourDimensions.Statements.HolderPatch
import FourDimensions.Internal.Stage.CompleteAnalysis
import FourDimensions.Internal.Stage.Relative

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions.Internal

/-- Proposition 6.1. Rational perturbation in every C²,α neighborhood. -/
theorem exists_rational_perturbation :
    ∀ (n : ℕ) (X : Type*) [MetricSpace X] [CompactSpace X] [ChartedSpace (Rn n) X]
      [IsManifold 𝓘(ℝ, Rn n) ∞ X] (W : Submodule ℝ Sym)
      (H : Field2 n X → X → Sym) (h₀ : Field2 n X) (F : Sym → ℝ),
    (∀ Z ∈ W, tr Z = 0) → chart_metric (n := n) (X := X) →
    ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ h₀.val →
    ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ (H h₀) → criterion W (H h₀) →
    ContDiff ℝ ∞ F → elliptic F →
    (∃ g : ↥(normalSpace W) → ℝ, (∀ M, F M = tr M / 4 + g (project W M)) ∧
      ∃ R k : ℝ, 0 < R ∧ ∀ y, R ≤ ‖y‖ → g y = k) →
    F 0 = 0 → (∀ p : X, ∀ Z ∈ W, F (H h₀ p + Z) = 0) →
    (∀ e, ∀ he : e ∈ atlas (Rn n) X,
      ∃ b c d a, coefficients H e he b c d a ∧ symbol_bounds F (H h₀) e a) →
    ∀ (α : Ioo (0 : ℝ) 1) (S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))),
    S.Finite → (∀ t ∈ S, t.1 ∈ atlas (Rn n) X ∧ IsCompact t.2 ∧ t.2 ⊆ t.1.target) →
    ∀ δ : ℝ, 0 < δ →
      ∃ (h : Field2 n X) (Gstar : Sym → ℝ),
        ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ h.val ∧
        (∀ t ∈ S, holder_patch α δ t.2 (fun y => h.val (t.1.symm y) - h₀.val (t.1.symm y))) ∧
        elliptic Gstar ∧ rational_no_poles Gstar ∧ Gstar 0 = 0 ∧
        ∀ p : X, ∀ Z ∈ W, Gstar (H h p + Z) = 0 :=
  exists_rational_perturbation_of_classical classical_analysis

end FourDimensions.Internal
end
end
