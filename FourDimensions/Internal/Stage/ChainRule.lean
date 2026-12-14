module

public import FourDimensions.Internal.Stage.ChainCoordinates
public import FourDimensions.Internal.Estimate.HessianConvention

/-! # The weighted second-order chain rule in both quotient applications -/

public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace FourDimensions.Internal

variable {n : ℕ}

/-- The diagonal Hessian product rule, with both mixed terms combined. -/
theorem diagH_mul {r g : Rn 4 → ℝ} {x : Rn 4}
    (hr : ContDiffAt ℝ 2 r x) (hg : ContDiffAt ℝ 2 g x) (w : Rn 4) :
    diagH (r * g) x w = g x * diagH r x w +
      2 * fderiv ℝ r x w * fderiv ℝ g x w + r x * diagH g x w := by
  have he : fderiv ℝ (r * g) =ᶠ[𝓝 x] r • fderiv ℝ g + g • fderiv ℝ r := by
    filter_upwards [hr.eventually (by simp),hg.eventually (by simp)] with y h₁ h₂
    exact fderiv_mul (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))
  have dr := hr.differentiableAt (by simp)
  have dg := hg.differentiableAt (by simp)
  have ddr := (hr.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have ddg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  unfold diagH
  rw [he.fderiv_eq, fderiv_add (dr.smul ddg) (dg.smul ddr),
    fderiv_smul dr ddg, fderiv_smul dg ddr]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- In chart coordinates both the chart's second derivative and the
second derivative of the profile contribute to the Hessian. -/
theorem diagH_pullback {φ : Rn 4 → Rn n} {f : Rn n → ℝ} {x : Rn 4}
    (hφ : ContDiffAt ℝ 2 φ x) (hf : ContDiffAt ℝ 2 f (φ x)) (w : Rn 4) :
    diagH (f ∘ φ) x w = fderiv ℝ f (φ x) (fderiv ℝ (fderiv ℝ φ) x w w) +
      fderiv ℝ (fderiv ℝ f) (φ x) (fderiv ℝ φ x w) (fderiv ℝ φ x w) := by
  have he : fderiv ℝ (f ∘ φ) =ᶠ[𝓝 x] fun y =>
      ((fderiv ℝ f ∘ φ) y).comp (fderiv ℝ φ y) := by
    filter_upwards [hφ.eventually (by simp),
      hφ.continuousAt.preimage_mem_nhds (hf.eventually (by simp))] with y hy hf'
    change ContDiffAt ℝ 2 f (φ y) at hf'
    exact fderiv_comp y (hf'.differentiableAt (by simp)) (hy.differentiableAt (by simp))
  have dφ := hφ.differentiableAt (by simp)
  have ddφ := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have ddf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  rw [diagH, he.fderiv_eq, fderiv_clm_comp (ddf.comp x dφ) ddφ, fderiv_comp x ddf dφ]
  rfl

/-- The zeroth-, first- and second-order terms of the two-jet action for
a weighted pullback and an additive offset. -/
theorem weighted_chain (φ : Rn 4 → Rn n) (r d : Rn 4 → ℝ) (x : Rn 4)
    (hφ : ContDiffAt ℝ 2 φ x) (hr : ContDiffAt ℝ 2 r x) (hd : ContDiffAt ℝ 2 d x)
    (f : Rn n → ℝ) (hf : ContDiffAt ℝ 2 f (φ x)) (w : Rn 4) :
    diagH (fun y => d y + r y * f (φ y)) x w =
      diagH d x w + f (φ x) * diagH r x w +
      fderiv ℝ f (φ x) ((2 * fderiv ℝ r x w) • fderiv ℝ φ x w +
        r x • fderiv ℝ (fderiv ℝ φ) x w w) +
      r x * fderiv ℝ (fderiv ℝ f) (φ x) (fderiv ℝ φ x w) (fderiv ℝ φ x w) := by
  have hsum : diagH (fun y => d y + r y * f (φ y)) x w =
      diagH d x w + diagH (r * (f ∘ φ)) x w := by
    change _ = diagH d x w + diagH (fun y => r y * f (φ y)) x w
    simpa only [one_mul, Function.comp_apply] using
      diagH_linear hd (hr.mul (hf.comp x hφ)) 1 1 w
  rw [hsum, diagH_mul hr (hf.comp x hφ), diagH_pullback hφ hf,
    fderiv_comp x (hf.differentiableAt (by simp)) (hφ.differentiableAt (by simp))]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, smul_eq_mul]
  ring

end FourDimensions.Internal
end
end
