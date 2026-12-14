module

public import FourDimensions.Internal.Model.Proof

/-! # Four-dimensional singular solutions -/
public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions.Internal

/-- Proposition 4.2. Parameter differences and real parameter derivatives on the cylinder. -/
theorem model_signs :
    ∀ A l : ℝ, A ∈ Icc (0 : ℝ) 1 → l ∈ Icc (0 : ℝ) 1 → (0 < A → l = 1) →
    ∃ f : Rn 4 → ℝ, (∀ x : ChartPoint, f x.val = model A l x) ∧
      (let M := fun (p : ℝ × ℂ) (v : Rn 4) =>
          let e := Complex.exp (Complex.I * p.1)
          fderiv ℝ (fderiv ℝ f) (coords e (e * p.2)) v v
       (∀ p q : ℝ × ℂ, ((p.1 : AddCircle Real.pi) ≠ (q.1 : AddCircle Real.pi) ∨ p.2 ≠ q.2) →
        ¬ (A = 0 ∧ p.2 = 0 ∧ q.2 = 0) →
        both_signs (fun v => M p v - M q v)) ∧
      (∀ p : ℝ × ℂ, ¬ (A = 0 ∧ p.2 = 0) → ∀ d : ℝ × ℂ, d ≠ 0 →
        both_signs (fun v => fderiv ℝ (fun q => M q v) p d))) := by
  intro A l hA _hl hal
  exact ⟨modelFn A l, fun _ => rfl, modelH_pair A l hA.1 hal, modelH_tangent A l hA.1 hal⟩

end FourDimensions.Internal
end
end
