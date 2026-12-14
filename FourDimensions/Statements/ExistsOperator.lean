module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Sym
public import FourDimensions.Statements.Tr
public import FourDimensions.Statements.Elliptic
public import FourDimensions.Statements.NormalSpace
public import FourDimensions.Statements.Project
public import FourDimensions.Statements.Criterion
public import FourDimensions.Statements.ChartMetric
import FourDimensions.Internal.ExistsOperator

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Proposition 2.1. The projected embedding and an operator with the prescribed zeros. -/
theorem exists_operator :
    ∀ (n : ℕ) (X : Type*) [MetricSpace X] [CompactSpace X] [ChartedSpace (Rn n) X]
      [IsManifold 𝓘(ℝ, Rn n) ∞ X] (W : Submodule ℝ Sym) (H : X → Sym),
    (∀ Z ∈ W, tr Z = 0) → chart_metric (n := n) (X := X) →
    ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ H → criterion W H →
    let j := (project W) ∘ H
    ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ↥(normalSpace W)) ∞ j ∧
    Topology.IsEmbedding j ∧
    (∀ p : X, Function.Injective (mfderiv 𝓘(ℝ, Rn n) 𝓘(ℝ, ↥(normalSpace W)) j p)) ∧
    (0 : ↥(normalSpace W)) ∉ range j ∧
    ∃ (F : Sym → ℝ) (g : ↥(normalSpace W) → ℝ),
      ContDiff ℝ ∞ F ∧ elliptic F ∧ (∀ M, F M = tr M / 4 + g (project W M)) ∧
      (∃ R k : ℝ, 0 < R ∧ ∀ y, R ≤ ‖y‖ → g y = k) ∧
      F 0 = 0 ∧ ∀ p : X, ∀ Z ∈ W, F (H p + Z) = 0 :=
  by exact FourDimensions.Internal.exists_operator
end FourDimensions
end
end
