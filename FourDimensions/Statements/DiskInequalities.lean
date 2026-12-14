module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.P
public import FourDimensions.Statements.DiskMap
import FourDimensions.Internal.DiskInequalities

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Lemma 3.2. Strict two-point and differential bounds on the closed disk. -/
theorem disk_inequalities :
    (∀ h k : Rn 2, ‖h‖ ≤ 1 → ‖k‖ ≤ 1 → h ≠ k → |P h - P k| < ‖diskMap h - diskMap k‖) ∧
    (∀ h : Rn 2, ‖h‖ ≤ 1 → (‖h‖ < 1 ∨ P h ≠ 0) → ∀ d : Rn 2, d ≠ 0 →
      |fderiv ℝ P h d| < ‖fderiv ℝ diskMap h d‖) :=
  by exact FourDimensions.Internal.disk_inequalities
end FourDimensions
end
end
