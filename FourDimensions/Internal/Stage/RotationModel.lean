module

public import FourDimensions.Internal.Stage.SphereModel
public import FourDimensions.Internal.Rational.KernelApprox

/-! # Rotation words as coordinates for the spherical parameter space -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The skew contractions tested in the rotation norm. -/
def admissibleWord (l : List (E →L[ℝ] E)) : Prop :=
  ∀ A ∈ l, (∀ z, ⟪z, A z⟫ = 0) ∧ ‖A‖ ≤ 1

/-- Coordinates before extending evaluation off the unit sphere. Only
admissible words through order three are tested. -/
structure RotationModel (E Q : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  ev : List (E →L[ℝ] E) → E → Q →L[ℝ] ℝ
  ext : ∀ q r, (∀ x, ‖x‖ = 1 → ev [] x q = ev [] x r) → q = r
  smooth : ∀ f : E → ℝ, ContDiff ℝ ∞ f → ∃ q, ∀ x, ‖x‖ = 1 → ev [] x q = f x
  norm : ∀ (q : Q) (f : E → ℝ), ContDiff ℝ ∞ f →
    (∀ x, ‖x‖ = 1 → ev [] x q = f x) → ∀ C : ℝ, 0 ≤ C → (‖q‖ ≤ C ↔ RotationBound 3 f C)
  dense : Dense {q : Q | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
    ∀ l : List (E →L[ℝ] E), l.length ≤ 3 → admissibleWord l → ∀ x, ‖x‖ = 1 → ev l x q = rotationWord l f x}
  lip : ∀ l : List (E →L[ℝ] E), l.length ≤ 2 → admissibleWord l → ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
    ‖ev l x - ev l y‖ ≤ 4 * ‖x - y‖

end FourDimensions.Internal
end
end
