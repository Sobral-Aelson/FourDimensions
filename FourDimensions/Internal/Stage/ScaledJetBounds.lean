module

public import FourDimensions.Statements.Rn

/-! # Uniform Euclidean estimates at a positive shift -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

/-- Zeroth and first order terms decay with the shift. The Hessian
keeps the full Hölder exponent and a shift-independent bound. -/
def ScaledJetBounds {n : ℕ} (α : Ioo (0 : ℝ) 1) (κ C : ℝ) (f : Rn n → ℝ) : Prop :=
  (∀ x, ‖f x‖ ≤ C / κ) ∧
  (∀ x, ‖fderiv ℝ f x‖ ≤ C * Real.sqrt (1 / κ)) ∧
  (∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * Real.sqrt (1 / κ) * dist x y ^ α.val) ∧
  (∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) ∧
  ∀ x y, ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ C * dist x y ^ α.val

/-- Uniform solvability of the frozen equation. The constant is chosen
before the shift, datum bound and datum. -/
def FrozenSolvability {n : ℕ} (α : Ioo (0 : ℝ) 1)
    (L : (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ κ : ℝ, 1 ≤ κ → ∀ M : ℝ, 0 ≤ M →
  ∀ w : Rn n → ℝ, Continuous w → (∀ x, ‖w x‖ ≤ M) →
    (∀ x y, ‖w x - w y‖ ≤ M * dist x y ^ α.val) →
    ∃ f : Rn n → ℝ, ContDiff ℝ 2 f ∧
      (∀ x, L (fderiv ℝ (fderiv ℝ f) x) - κ * f x = w x) ∧ ScaledJetBounds α κ (K * M) f

end FourDimensions.Internal
end
end
