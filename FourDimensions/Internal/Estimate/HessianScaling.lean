module

public import FourDimensions.Internal.Estimate.HessianConvention

/-! # Quadratic corrections in the rescaling of Proposition 3.1

A radial dilation adds a multiple of the Hessian of B, invisible on the
cone. The subtracted quadratic contributes the same matrix at both points.
-/

public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate

namespace FourDimensions.Internal

/-- Both real components of the complex cross term are smooth in the original coordinates. -/
theorem cross_terms_smooth {n : WithTop ℕ∞} :
    ContDiff ℝ n B ∧ ContDiff ℝ n (fun y => (conj (xi y) * eta y).re) := by
  have pr (i : Fin 4) : ContDiff ℝ n (fun y : Rn 4 => y i) :=
    contDiff_euclidean.mp (contDiff_id (E := Rn 4)) i
  unfold B
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, xi, eta]
  exact ⟨contDiff_const.mul (((pr 0).mul (pr 3)).add ((pr 1).neg.mul (pr 2))),
    ((pr 0).mul (pr 2)).sub ((pr 1).neg.mul (pr 3))⟩

private theorem diagH_quad {q : Rn 4 → ℝ} {x v : Rn 4} (hq : ContDiffAt ℝ 2 q x)
    (b : ℝ) (hp : ∀ t : ℝ, q (x + t • v) = q x + b * t + q v * t ^ 2) :
    diagH q x v = 2 * q v := by
  have hd (t : ℝ) : HasDerivAt (fun s => q x + b * s + q v * s ^ 2) (b + 2 * q v * t) t := by
    have ht := hasDerivAt_id' t
    convert ((ht.const_mul b).const_add (q x)).add ((ht.fun_pow 2).const_mul (q v)) using 1
    norm_num
    ring
  rw [diagH, hessian_on_line _ _ _ hq, funext hp, funext (fun t => (hd t).deriv)]
  simpa only [mul_one] using (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * q v)).const_add b).deriv

/-- The diagonal Hessian of the indefinite quadratic form is twice that form. -/
theorem diagH_B (x v : Rn 4) : diagH B x v = 2 * B v := by
  apply diagH_quad cross_terms_smooth.1.contDiffAt
    (2 * (conj (xi x) * eta v + conj (xi v) * eta x).im)
  intro t
  simp [B, xi, eta]
  ring

/-- Hessian of the subtracted quadratic in the chart. -/
theorem diagH_cross (x v : Rn 4) :
    diagH (fun y => (conj (xi y) * eta y).re) x v = Y2 v := by
  apply diagH_quad cross_terms_smooth.2.contDiffAt
    (conj (xi x) * eta v + conj (xi v) * eta x).re
  intro t
  simp [xi, eta]
  ring

/-- Radial transport of the Hessian with the full quadratic correction for all vectors. -/
theorem diagH_smul_corrected {f : Rn 4 → ℝ} {x : Rn 4} {c k : ℝ} (hc : c ≠ 0)
    (hf : ContDiffAt ℝ 2 f x) (hf' : ContDiffAt ℝ 2 f (c • x))
    (h : ∀ y, f (c • y) = c ^ 2 * (f y + B y * k)) (v : Rn 4) :
    diagH f (c • x) v = diagH f x v + 2 * B v * k := by
  let T := c • ContinuousLinearMap.id ℝ (Rn 4)
  have he : f ∘ T = (fun y => c ^ 2 * f y + (c ^ 2 * k) * B y) := by
    funext y
    exact (h y).trans (by ring)
  have hd := diagH_comp (f := f) T x v hf'
  rw [he, diagH_linear hf cross_terms_smooth.1.contDiffAt, diagH_B] at hd
  change _ = fderiv ℝ (fderiv ℝ f) (c • x) (c • v) (c • v) at hd
  simp only [map_smul, smul_apply, smul_eq_mul] at hd
  apply mul_left_cancel₀ (pow_ne_zero 2 hc)
  unfold diagH at *
  linear_combination -hd

/-- The Hessian of the rescaled function after subtracting the common quadratic. -/
theorem diagH_quadratic_sub {f : Rn 4 → ℝ} {x : Rn 4} (hf : ContDiffAt ℝ 2 f x)
    (r : ℝ) (v : Rn 4) :
    diagH (fun y => (f y - r * (conj (xi y) * eta y).re) / r ^ 3) x v =
      (diagH f x v - r * Y2 v) / r ^ 3 := by
  have he : (fun y => (f y - r * (conj (xi y) * eta y).re) / r ^ 3) =
      (fun y => (r ^ 3)⁻¹ * f y + (-r / r ^ 3) * (conj (xi y) * eta y).re) := by
    funext y
    simp only [div_eq_mul_inv]
    ring
  rw [he, diagH_linear hf cross_terms_smooth.2.contDiffAt, diagH_cross]
  simp only [div_eq_mul_inv]
  ring

end FourDimensions.Internal
end
end
