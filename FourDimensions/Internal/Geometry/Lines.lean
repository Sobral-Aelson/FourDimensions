module

public import FourDimensions.Internal.Geometry.Data

/-! # Fréchet Hessians restricted to real lines -/

public section
noncomputable section
set_option autoImplicit false
open Filter Topology

namespace FourDimensions.Internal

/-- The diagonal of the Hessian is the second derivative along an affine line. -/
theorem hessian_on_line (f : Rn 4 → ℝ) (x v : Rn 4) (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (fderiv ℝ f) x v v = deriv (deriv (fun t : ℝ => f (x + t • v))) 0 := by
  let l := fun t : ℝ => x + t • v
  have hl (t : ℝ) : HasDerivAt l v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have h0 : x = l 0 := by simp [l]
  have hc : Tendsto l (𝓝 0) (𝓝 x) := h0.symm ▸ (hl 0).continuousAt
  have eq : deriv (f ∘ l) =ᶠ[𝓝 0] fun t => fderiv ℝ f (l t) v := by
    filter_upwards [hc.eventually (hf.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have dd := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hl 0) h0
  have ev := dd.clm_apply (hasDerivAt_const (0 : ℝ) v)
  rw [map_zero, add_zero] at ev
  exact (eq.deriv_eq.trans ev.deriv).symm

end FourDimensions.Internal
end
end
