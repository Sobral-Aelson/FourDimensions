module

public import FourDimensions.Internal.Stage.HeatSplit
public import FourDimensions.Internal.Stage.LocalPower
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Spatial regularity of the time integral of a heat evolution -/

public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : Ioo (0 : ℝ) 1}

-- Resolve the iterated operator space through its normed group instance.
local instance hessianContinuousENorm : ContinuousENorm (E →L[ℝ] E →L[ℝ] ℝ) :=
  (@SeminormedAddGroup.toESeminormedAddMonoid (E →L[ℝ] E →L[ℝ] ℝ) inferInstance).toContinuousENorm

private theorem heat_equation_integral {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (L : G →L[ℝ] ℝ)
    (κ w : ℝ) {H : ℝ → ℝ} {B : ℝ → G}
    (hi : IntegrableOn H (Ioi 0)) (hb : IntegrableOn B (Ioi 0))
    (hinit : H 0 = -w) (hc : ContinuousWithinAt H (Ici 0) 0)
    (hinf : Tendsto H atTop (𝓝 0))
    (ht : ∀ t, 0 < t → HasDerivAt H (L (B t) - κ * H t) t) :
    L (∫ t in Ioi 0, B t) - κ * (∫ t in Ioi 0, H t) = w := by
  have hL := L.integrable_comp hb
  have hH := hi.const_mul κ
  have hi' := integral_Ioi_of_hasDerivAt_of_tendsto hc ht
    (hL.sub hH) hinf
  rw [integral_sub hL hH,integral_const_mul,L.integral_comp_comm hb,
    hinit,sub_neg_eq_add,zero_add] at hi'
  exact hi'

private theorem heat_spatial_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : E → ℝ → G} {A : E → ℝ → E →L[ℝ] G} {D : ℝ → ℝ}
    (hi : ∀ x, IntegrableOn (H x) (Ioi 0))
    (ha : ∀ x, IntegrableOn (A x) (Ioi 0)) (hd : IntegrableOn D (Ioi 0))
    (hb : ∀ x t, 0 < t → ‖A x t‖ ≤ D t)
    (h : ∀ x t, 0 < t → HasFDerivAt (fun y => H y t) (A x t) x) (x : E) :
    HasFDerivAt (fun y => ∫ t in Ioi 0, H y t) (∫ t in Ioi 0, A x t) x := by
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := H) (F' := A) univ_mem
    (Eventually.of_forall (fun y => (hi y).aestronglyMeasurable)) (hi x)
    (ha x).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht y _ => hb y t ht)) hd
    ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht y _ => h y t ht))

/-- Integrate a shifted heat evolution starting at the negative of the
prescribed datum. The operator contracts the full spatial Hessian. -/
theorem heat_resolvent (L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (κ : ℝ) (w : E → ℝ)
    {H : E → ℝ → ℝ} {A : E → ℝ → E →L[ℝ] ℝ} {B : E → ℝ → E →L[ℝ] E →L[ℝ] ℝ}
    {D₁ D₂ : ℝ → ℝ} {C : ℝ}
    (hi : ∀ x, IntegrableOn (H x) (Ioi 0))
    (ha : ∀ x, IntegrableOn (A x) (Ioi 0))
    (hb : ∀ x, IntegrableOn (B x) (Ioi 0))
    (hd₁ : IntegrableOn D₁ (Ioi 0)) (hd₂ : IntegrableOn D₂ (Ioi 0))
    (h₁ : ∀ x t, 0 < t → ‖A x t‖ ≤ D₁ t) (h₂ : ∀ x t, 0 < t → ‖B x t‖ ≤ D₂ t)
    (hA : ∀ x t, 0 < t → HasFDerivAt (fun y => H y t) (A x t) x)
    (hB : ∀ x t, 0 < t → HasFDerivAt (fun y => A y t) (B x t) x)
    (hC : 0 ≤ C)
    (hs : ∀ x t, 0 < t → ‖B x t‖ ≤ C * t ^ ((α.val - 2) / 2))
    (hl : ∀ x y t, 0 < t → ‖B x t - B y t‖ ≤ C * dist x y * t ^ ((α.val - 3) / 2))
    (hinit : ∀ x, H x 0 = -w x) (hc : ∀ x, ContinuousWithinAt (H x) (Ici 0) 0)
    (hinf : ∀ x, Tendsto (H x) atTop (𝓝 0))
    (ht : ∀ x t, 0 < t → HasDerivAt (H x) (L (B x t) - κ * H x t) t) :
    let f := fun x => ∫ t in Ioi 0, H x t
    ContDiff ℝ 2 f ∧
      (∀ x, fderiv ℝ f x = ∫ t in Ioi 0, A x t) ∧
      (∀ x, fderiv ℝ (fderiv ℝ f) x = ∫ t in Ioi 0, B x t) ∧
      (∀ x y, ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
        (4 / α.val + 2 / (1 - α.val)) * C * dist x y ^ α.val) ∧
      ∀ x, L (fderiv ℝ (fderiv ℝ f) x) - κ * f x = w x := by
  let f := fun x => ∫ t in Ioi 0, H x t
  let g := fun x => ∫ t in Ioi 0, A x t
  let k := fun x => ∫ t in Ioi 0, B x t
  have hf (x : E) : HasFDerivAt f (g x) x := heat_spatial_deriv hi ha hd₁ h₁ hA x
  have hg (x : E) : HasFDerivAt g (k x) x := heat_spatial_deriv ha hb hd₂ h₂ hB x
  have he : fderiv ℝ f = g := funext (fun x => (hf x).fderiv)
  have he' : fderiv ℝ (fderiv ℝ f) = k := by
    rw [he]
    exact funext (fun x => (hg x).fderiv)
  have hk : Continuous k := by
    rw [continuous_iff_continuousAt]
    intro x
    refine LocalPower.continuousAt (x := x) (f := k) (α := α) ?_
    have ha₁ := α.property.1
    have ha₂ := sub_pos.mpr α.property.2
    refine ⟨univ,univ_mem,(4 / α.val + 2 / (1 - α.val)) * C,by positivity,
      fun y _ z _ => ?_⟩
    rw [← dist_eq_norm y z]
    exact heat_integral_holder B hb hs hl y z
  refine ⟨?_,congrFun he,congrFun he',?_,?_⟩
  · change ContDiff ℝ (1 + 1) f
    refine contDiff_succ_iff_fderiv.mpr
      ⟨fun x => (hf x).differentiableAt, by simp, contDiff_one_iff_fderiv.mpr ⟨?_,?_⟩⟩
    · rw [he]
      exact fun x => (hg x).differentiableAt
    · rwa [he']
  · intro x y
    rw [congrFun he' x,congrFun he' y]
    exact heat_integral_holder B hb hs hl x y
  · intro x
    rw [congrFun he' x]
    exact heat_equation_integral (G := E →L[ℝ] E →L[ℝ] ℝ) L κ (w x) (hi x) (hb x)
      (hinit x) (hc x) (hinf x) (ht x)

end FourDimensions.Internal
end
end
