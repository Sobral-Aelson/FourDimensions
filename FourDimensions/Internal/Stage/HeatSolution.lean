module

public import FourDimensions.Internal.Stage.HeatResolvent
public import FourDimensions.Internal.Stage.HeatWeight
public import FourDimensions.Internal.Stage.LocalPower

/-! # From heat estimates to a shifted inverse on Euclidean space -/

public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : Ioo (0 : ℝ) 1}

attribute [local instance] hessianContinuousENorm

/-- Pointwise heat estimates suffice for the Euclidean shifted equation,
including the shift decay in the value and the full Hölder gradient.
The heat equation uses a negative initial trace and includes the shift.
No integrability or limit at infinity is required as extra input. -/
theorem heat_solution_of_estimates (L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)
    {κ C : ℝ} (hk : 0 < κ) (hC : 0 ≤ C) (w : E → ℝ)
    {H : E → ℝ → ℝ} {A : E → ℝ → E →L[ℝ] ℝ} {B : E → ℝ → E →L[ℝ] E →L[ℝ] ℝ}
    (hm₀ : ∀ x, ContinuousOn (H x) (Ioi 0))
    (hm₁ : ∀ x, ContinuousOn (A x) (Ioi 0))
    (hm₂ : ∀ x, ContinuousOn (B x) (Ioi 0))
    (h₀ : ∀ x t, 0 < t → ‖H x t‖ ≤ C * Real.exp (-(κ * t)))
    (h₁ : ∀ x t, 0 < t → ‖A x t‖ ≤ C * (t ^ (1 / 2 - 1 : ℝ) * Real.exp (-(κ * t))))
    (h₁' : ∀ x y t, 0 < t → ‖A x t - A y t‖ ≤ C * dist x y ^ α.val *
      (t ^ (1 / 2 - 1 : ℝ) * Real.exp (-(κ * t))))
    (h₂ : ∀ x t, 0 < t → ‖B x t‖ ≤ C * (t ^ (α.val / 2 - 1) * Real.exp (-(κ * t))))
    (h₃ : ∀ x y t, 0 < t → ‖B x t - B y t‖ ≤ C * dist x y * t ^ ((α.val - 3) / 2))
    (hA : ∀ x t, 0 < t → HasFDerivAt (fun y => H y t) (A x t) x)
    (hB : ∀ x t, 0 < t → HasFDerivAt (fun y => A y t) (B x t) x)
    (hinit : ∀ x, H x 0 = -w x) (hc : ∀ x, ContinuousWithinAt (H x) (Ici 0) 0)
    (ht : ∀ x t, 0 < t → HasDerivAt (H x) (L (B x t) - κ * H x t) t) :
    let G := C * (Real.sqrt (1 / κ) * Real.sqrt Real.pi)
    let f := fun x => ∫ t in Ioi 0, H x t
    ContDiff ℝ 2 f ∧ (∀ x, L (fderiv ℝ (fderiv ℝ f) x) - κ * f x = w x) ∧
      (∀ x, ‖f x‖ ≤ C / κ) ∧
      (∀ x, ‖fderiv ℝ f x‖ ≤ G) ∧
      (∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ G * dist x y ^ α.val) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C * ((1 / κ) ^ (α.val / 2) * Real.Gamma (α.val / 2))) ∧
      ∀ x y, ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
        (4 / α.val + 2 / (1 - α.val)) * C * dist x y ^ α.val := by
  have hi (x : E) : IntegrableOn (H x) (Ioi 0) ∧ ‖∫ t in Ioi 0, H x t‖ ≤ C / κ := by
    have h := heat_weight_bound (C := C) (a := 1) zero_lt_one hk (hm₀ x)
      (fun t ht => by simpa only [sub_self,Real.rpow_zero,one_mul] using h₀ x t ht)
    simpa only [Real.rpow_one,Real.Gamma_one,mul_one,mul_one_div] using h
  obtain ⟨hg,hg'⟩ := heat_gradient_bound hk hm₁ h₁ h₁'
  have hp := half_pos α.property.1
  have hj (x : E) := heat_weight_bound (E := E →L[ℝ] E →L[ℝ] ℝ) (f := B x)
    hp hk (hm₂ x) (h₂ x)
  have hs (x : E) (t : ℝ) (ht : 0 < t) : ‖B x t‖ ≤ C * t ^ ((α.val - 2) / 2) := by
    rw [show (α.val - 2) / 2 = α.val / 2 - 1 by ring]
    exact (h₂ x t ht).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hk ht).le))) hC)
  have hinf (x : E) : Tendsto (H x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      ((eventually_gt_atTop 0).mono (fun t ht => h₀ x t ht))
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)).const_mul C
  obtain ⟨hf,hd,hdd,hα,he⟩ := heat_resolvent L κ w (fun x => (hi x).1) (fun x => (hg x).1)
    (fun x => (hj x).1) (heat_weight_integrable (half_pos zero_lt_one) hk C)
    (heat_weight_integrable hp hk C) h₁ h₂ hA hB hC hs h₃ hinit hc hinf ht
  refine ⟨hf,he,fun x => (hi x).2,fun x => ?_,fun x y => ?_,fun x => ?_,hα⟩
  · rw [hd]
    exact (hg x).2
  · rw [hd,hd]
    exact hg' x y
  · rw [hdd]
    exact (hj x).2

end FourDimensions.Internal
end
end
