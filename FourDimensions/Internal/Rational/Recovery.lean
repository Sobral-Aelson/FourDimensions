module

public import FourDimensions.Internal.Rational.Transfer
public import FourDimensions.Internal.Rational.Stability
public import FourDimensions.Internal.Rational.Extension

/-! # A spherical tolerance for global ellipticity -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A single tolerance on the sphere ensures global ellipticity for
every smooth candidate operator. -/
theorem stereo_tolerance (A : Sym →L[ℝ] E) (hA : ∀ V, ‖A V‖ ≤ ‖V‖)
    {F : Sym → ℝ} (hf : ContDiff ℝ ∞ F) (he : elliptic F)
    {q₀ : WithLp 2 (E × ℝ) → ℝ} (h₀ : ContDiff ℝ ∞ q₀)
    (hr : ∀ M, F M = tr M / 4 + q₀ (stereo (A M))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : WithLp 2 (E × ℝ) → ℝ, ContDiff ℝ ∞ q →
      (∀ z, ‖z‖ = 1 → ∀ v, ⟪z,v⟫ = 0 → ‖fderiv ℝ (q - q₀) z v‖ ≤ δ * ‖v‖) →
      elliptic (fun M => tr M / 4 + q (stereo (A M))) := by
  have hd := hf.differentiable (by simp)
  obtain ⟨δ,hδ,h⟩ := elliptic_stable he hd
  refine ⟨δ / 2,half_pos hδ, fun q hq hp => ?_⟩
  have hs : ContDiff ℝ ∞ (fun M => tr M / 4 + q (stereo (A M))) :=
    (trCLM.contDiff.div_const 4).add (hq.comp (stereo_smooth.comp A.contDiff))
  have hg := hs.differentiable (by simp)
  refine h _ hg (fun M => ?_)
  have hu := stereo_derivative_error A hA (hq.differentiable (by simp))
    (h₀.differentiable (by simp)) hd hg hr (fun _ => rfl) (half_pos hδ).le hp M
  rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hu

end FourDimensions.Internal
end
end

