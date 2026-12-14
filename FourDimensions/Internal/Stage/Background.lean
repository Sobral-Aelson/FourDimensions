module

public import FourDimensions.Internal.Stage.Domain
public import FourDimensions.Internal.Stage.Restriction
public import FourDimensions.Internal.Stage.SymbolOpen
public import FourDimensions.Internal.Rational.Embedding
public import FourDimensions.Internal.Rational.Shift

/-! # Analytic statements used in the rational perturbation proof -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

namespace FourDimensions.Internal

universe u

open Metric

/-- Bounded action of an affine differential operator with smooth
coefficients on compact Hölder spaces, in the chosen chart norms. -/
def HolderAction (n : ℕ) (X : Type u) [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] : Prop :=
  ∀ {α : Ioo (0 : ℝ) 1} {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (u : U → Field2 n X) (i : U →L[ℝ] HolderSpace α X ℝ), JetDomain u i →
  ∀ (H : Field2 n X → X → Sym) (h : Field2 n X),
    (∀ e, ∀ he : e ∈ atlas (Rn n) X, ∃ b c d a, coefficients H e he b c d a) →
    ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ (H h) →
    ∃ (M : HolderSpace α X Sym) (A : U →L[ℝ] HolderSpace α X Sym),
      (∀ x, holderEval α Sym x M = H h x) ∧
      ∀ v x, holderEval α Sym x (A v) = H (u v) x - H (fieldConst n X 0) x

/-- Bounded extension by local retractions and smooth cutoffs for
an arbitrary smooth spherical embedding omitting the marked point. -/
def TubularExtension (n : ℕ) (X : Type u) [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] : Prop :=
  ∀ {α : Ioo (0 : ℝ) 1} {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (u : U → Field2 n X) (i : U →L[ℝ] HolderSpace α X ℝ), JetDomain u i →
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (j : X → E) (o : ↥(sphere (0 : E) 1)),
    ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, E) ∞ j → IsEmbedding j →
    (∀ x, Function.Injective (mfderiv 𝓘(ℝ, Rn n) 𝓘(ℝ, E) j x)) →
    (∀ x, ‖j x‖ = 1) → o.val ∉ range j → ExtensionBound i j o

/-- The proof removes the zeroth-order term of the linearization
and rescales the result. Only the extremum signs, the shifted reference inverse
and the uniform Schauder inequality with a C⁰ term enter this statement.
No invertibility of the operator at the far endpoint is assumed. -/
def SchauderPath (n : ℕ) (X : Type u) [MetricSpace X] [CompactSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] : Prop :=
  ∀ {α : Ioo (0 : ℝ) 1} {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (u : U → Field2 n X) (i : U →L[ℝ] HolderSpace α X ℝ), JetDomain u i →
  ∀ (F : Sym → ℝ) (H : Field2 n X → X → Sym) (h : Field2 n X),
    ContDiff ℝ ∞ F → ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ (H h) → ellipticCharts F H h →
    ∀ (L : U →L[ℝ] HolderSpace α X ℝ),
    (∀ v x, holderEval α ℝ x (L v) = linearized F H h (u v) x) →
    ∀ μ : ℝ, 0 < μ →
    ∃ (D : U →L[ℝ] HolderSpace α X ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ v x, (IsLocalMax (u v).val x → holderEval α ℝ x (D v) ≤ 0) ∧
        (IsLocalMin (u v).val x → 0 ≤ holderEval α ℝ x (D v))) ∧
      (D - μ • i).IsInvertible ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ v,
        ‖v‖ ≤ C * (‖((1 - t) • D + t • L - μ • i) v‖ + fieldSup (u v))

/-- Local nonlinear elliptic regularity on a manifold. A smooth field
plus a C²,α variation is C²,α. The symbol is tested at the actual solution. -/
def SmoothBootstrap (n : ℕ) (X : Type u) [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] : Prop :=
  ∀ {α : Ioo (0 : ℝ) 1} {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (u : U → Field2 n X) (i : U →L[ℝ] HolderSpace α X ℝ), JetDomain u i →
  ∀ (F : Sym → ℝ) (H : Field2 n X → X → Sym) (h : Field2 n X) (v : U),
    ContDiff ℝ ∞ F → ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ h.val →
    pointwiseElliptic F H (fieldLine h (u v) 1) →
    (∀ x, F (H (fieldLine h (u v) 1) x) = 0) →
    ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ (fieldLine h (u v) 1).val

/-- All manifold inputs are restricted to compact manifolds with the
specified chart metric. Dimension zero is handled by finite interpolation. -/
structure ClassicalAnalysis : Prop where
  sphere : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E], SphereCalculus E
  manifold : ∀ (n : ℕ) (X : Type u) [MetricSpace X] [CompactSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X], 0 < n → chart_metric (n := n) (X := X) →
    HolderAction n X ∧ TubularExtension n X ∧ SchauderPath n X ∧ SmoothBootstrap n X

end FourDimensions.Internal
end
end

