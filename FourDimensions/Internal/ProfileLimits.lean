module

public import FourDimensions.Internal.Limits.Rescaling

/-! # Four-dimensional singular solutions -/
public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions.Internal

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
          (fun n => rescaled (a n) (ρ n)) f) := by
  constructor
  · intro a ha
    refine ⟨originalFamily (0, 0), original_family_base, ?_, ?_⟩
    · exact local_original a ha isOpen_ne (fun _ hx => hx) (fun _ _ => Or.inl rfl)
    · exact local_original a ha positive_G_open (fun _ hx => hx.choose)
        (fun _ hx => Or.inr hx.choose_spec)
  · intro a ρ A l ha hr hA hl
    refine ⟨modelFn A l, fun _ => rfl, ?_, ?_⟩
    · exact local_rescaled a ρ A l ha hr hA hl xi_open (fun _ hx => hx)
        (fun _ _ => Or.inl rfl)
    · exact local_rescaled a ρ A l ha hr hA hl (positive_ratio_open A)
        (fun _ hx => hx.choose) (fun _ hx => Or.inr hx.choose_spec)

end FourDimensions.Internal
end
end
