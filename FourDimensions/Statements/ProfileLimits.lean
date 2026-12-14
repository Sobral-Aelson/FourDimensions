module

public import Mathlib
public import FourDimensions.Statements.Rn
public import FourDimensions.Statements.Xi
public import FourDimensions.Statements.Param
public import FourDimensions.Statements.Punctured
public import FourDimensions.Statements.G
public import FourDimensions.Statements.LogProfile
public import FourDimensions.Statements.Base
public import FourDimensions.Statements.Scale
public import FourDimensions.Statements.Rescaled
public import FourDimensions.Statements.ChartPoint
public import FourDimensions.Statements.Ratio
public import FourDimensions.Statements.Model
public import FourDimensions.Statements.LocalCk
import FourDimensions.Internal.ProfileLimits

/-! # Four-dimensional singular solutions -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions

/-- Lemma 4.1. The two local limits, including both higher-regularity regions. -/
theorem profile_limits :
    (∀ a : ℕ → Param, Tendsto (fun n => (a n).val) atTop (𝓝 0) →
      ∃ f : Rn 4 → ℝ, (∀ x : Punctured, f x.val = base x) ∧
        local_ck 2 {x | x ≠ 0} (fun n => logProfile (a n)) f ∧
        local_ck 3 {x | ∃ hx : x ≠ 0, 0 < G ⟨x,hx⟩} (fun n => logProfile (a n)) f) ∧
    (∀ (a : ℕ → Param) (ρ : (n : ℕ) → Scale (a n)) (A l : ℝ),
      Tendsto (fun n => (a n).val) atTop (𝓝 0) →
      Tendsto (fun n => (ρ n).val) atTop (𝓝 0) →
      Tendsto (fun n => (a n).val / (ρ n).val ^ 2) atTop (𝓝 A) →
      Tendsto (fun n => Real.log ((ρ n).val ^ 2) / Real.log (a n).val) atTop (𝓝 l) →
      ∃ f : Rn 4 → ℝ, (∀ x : ChartPoint, f x.val = model A l x) ∧
        local_ck 2 {x | xi x ≠ 0} (fun n => rescaled (a n) (ρ n)) f ∧
        local_ck 3 {x | ∃ hx : xi x ≠ 0, 0 < A + ‖ratio ⟨x,hx⟩‖ ^ 2}
          (fun n => rescaled (a n) (ρ n)) f) :=
  by exact FourDimensions.Internal.profile_limits
end FourDimensions
end
end
