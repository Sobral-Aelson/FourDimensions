module

public import FourDimensions.Internal.Stage.SphereModel
public import FourDimensions.Internal.Rational.HolderSpace

/-! # From rotation estimates to Hölder operator estimates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

open MeasureTheory Metric

variable {E Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

variable {X U : Type*} [MetricSpace X] [NormedAddCommGroup U] [NormedSpace ℝ U]
  {α : Ioo (0 : ℝ) 1}

/-- A bounded C² extension to the sphere that vanishes at the marked
point, with uniform bounds on rotation derivatives. -/
def ExtensionBound (i : U →L[ℝ] HolderSpace α X ℝ) (j : X → E)
    (o : ↥(sphere (0 : E) 1)) : Prop :=
  ∃ (D : U →L[ℝ] C(↥(sphere (0 : E) 1), ℝ)) (C : ℝ), 0 < C ∧ ∀ u : U,
    ∃ f : E → ℝ, ContDiff ℝ 2 f ∧ f o.val = 0 ∧ RotationBound 2 f (C * ‖u‖) ∧
      (∀ x : ↥(sphere (0 : E) 1), D u x = f x.val) ∧
      ∀ x, f (j x) = holderEval α ℝ x (i u)

/-- The restriction estimate into the actual Hölder norm. For long
chords we use the zeroth order error, so no diameter factor is needed. -/
theorem pullback_bound (u : HolderSpace α X ℝ) (j : X → E)
    (hj : ∀ x, ‖j x‖ = 1) {L : ℝ}
    (hlip : ∀ x y, ‖j x - j y‖ ≤ L * dist x y)
    {g : E → ℝ} (hg : Differentiable ℝ g)
    {C : ℝ} (hc : 0 ≤ C) (hb : RotationBound 1 g C)
    (he : ∀ x, holderEval α ℝ x u = g (j x)) :
    ‖u‖ ≤ max 2 (4 * L) * C := by
  let B := max 2 (4 * L) * C
  have hC : 2 * C ≤ B := mul_le_mul_of_nonneg_right (le_max_left _ _) hc
  have h0 (x : E) (hx : ‖x‖ = 1) : |g x| ≤ C := hb [] (by simp) (by simp) x hx
  have hv (x) : ‖g (j x)‖ ≤ C := (Real.norm_eq_abs _).le.trans (h0 _ (hj x))
  have h1 (x : E) (hx : ‖x‖ = 1) (A : E →L[ℝ] E)
      (hs : ∀ z, ⟪z,A z⟫ = 0) (hA : ‖A‖ ≤ 1) : |rotationDerivative A g x| ≤ C :=
    hb [A] le_rfl (by simpa using And.intro hs hA) x hx
  have hd (x y) : ‖g (j x) - g (j y)‖ ≤ B * dist x y ^ α.val := by
    by_cases h : dist x y ≤ 1
    · have hh := rotation_lipschitz hg hc h0 h1
        ⟨j x,by simp [hj]⟩ ⟨j y,by simp [hj]⟩
      rw [Subtype.dist_eq, dist_eq_norm] at hh
      have hd' : dist x y ≤ dist x y ^ α.val := by
        by_cases hxy : x = y
        · rw [hxy,dist_self]; positivity
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr hxy) h α.property.2.le
      rw [Real.norm_eq_abs]
      apply hh.trans
      apply (mul_le_mul_of_nonneg_left (hlip x y) (by positivity : 0 ≤ 4 * C)).trans
      rw [← mul_assoc, mul_right_comm 4 C L]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hc)
        hd' dist_nonneg (hC.trans' (by positivity))
    · have h1' : 1 ≤ dist x y ^ α.val := Real.one_le_rpow (le_of_not_ge h) α.property.1.le
      apply (norm_sub_le _ _).trans
      apply (add_le_add (hv x) (hv y)).trans
      rw [← two_mul]
      exact hC.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ 2 * C).trans hC) h1')
  obtain ⟨v,hn,he'⟩ := (holderSpace_ball (α := α) (fun x => g (j x))
    ((by positivity : 0 ≤ 2 * C).trans hC)).mpr
      ⟨fun x => (hv x).trans (by linarith), hd⟩
  have hu : u = v := holderEval_ext fun x => (he x).trans (he' x).symm
  exact hu.symm ▸ hn

end FourDimensions.Internal
end
end

