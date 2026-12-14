module

public import FourDimensions.Internal.Estimate.Transport

/-! # Analyticity and the first derivative of the logarithmic solution

The regularization parameter makes the argument of the angular logarithm
positive. At the origin the degree-two logarithmic scaling law still gives
one continuous derivative.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

private lemma angular_coordinates_analytic (x : Rn 4) (hx : x ≠ 0) :
    ContDiffAt ℝ ω pOrig x ∧ ContDiffAt ℝ ω tOrig x := by
  have pr (i : Fin 4) : ContDiff ℝ ω (fun y : Rn 4 => y i) :=
    contDiff_euclidean.mp (contDiff_id (E := Rn 4)) i
  have h₁ : ContDiff ℝ ω Y1 := by
    unfold Y1
    simp only [xi, eta, Complex.sq_norm, Complex.normSq_apply]
    fun_prop
  have h₂ : ContDiff ℝ ω Y2 := contDiff_const.mul cross_terms_smooth.2
  have hn : ContDiffAt ℝ ω (fun y : Rn 4 => ‖y‖ ^ 2) x := contDiffAt_id.norm_sq ℝ
  have hpos := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  exact ⟨((h₁.contDiffAt.div hn hpos).pow 2).sub ((h₂.contDiffAt.div hn hpos).pow 2),
    contDiffAt_const.mul (cross_terms_smooth.1.contDiffAt.div hn hpos)⟩

/-- The logarithmic solution is real analytic on the punctured domain. -/
theorem log_analytic (a : Param) : AnalyticOnNhd ℝ (logProfile a) {x | x ≠ 0} := by
  intro x hx
  let p := (Real.sqrt a.val, 1 / Real.log a.val)
  obtain ⟨hu, hv⟩ := angular_coordinates_analytic x hx
  have hq := (hu.pow 2).add (hv.pow 2)
  have hpos : 0 < p.1 ^ 2 + (pOrig x ^ 2 + tOrig x ^ 2) := by
    dsimp only [p]
    rw [Real.sq_sqrt a.property.1.le]
    exact add_pos_of_pos_of_nonneg a.property.1 (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hc : ContDiffAt ℝ ω (fun y => cubicLog p.1 (pOrig y) (tOrig y)) x :=
    ((hu.sub hv).mul hq).mul ((contDiffAt_const.add hq).log hpos.ne')
  have hn : ContDiffAt ℝ ω (fun y : Rn 4 => ‖y‖ ^ 2) x := contDiffAt_id.norm_sq ℝ
  have hl : ContDiffAt ℝ ω (fun y : Rn 4 => Real.log ‖y‖) x :=
    (contDiffAt_id.norm ℝ hx).log (norm_ne_zero_iff.mpr hx)
  have hf : ContDiffAt ℝ ω (originalFamily p) x :=
    (hn.mul ((hu.div_const 4).add ((contDiffAt_const.mul hc).div_const 32))).add
      ((contDiffAt_const.mul cross_terms_smooth.1.contDiffAt).mul hl)
  apply ContDiffAt.analyticAt
  apply hf.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds (show x ≠ 0 from hx)] with y hy
  exact (original_family_eq a y hy).symm

/-- The prescribed value of the logarithmic solution at the origin. -/
theorem logProfile_zero (a : Param) : logProfile a 0 = 0 := by simp [logProfile]

/-- The logarithmic solution has a continuous derivative on all of four-space. -/
theorem logProfile_C1 (a : Param) : ContDiff ℝ 1 (logProfile a) := by
  refine contDiff_log_scale 1 (g := fun x => a.val * B x)
    (fun x hx => (logProfile_smooth a x hx).of_le (by simp))
    (fun x _ => contDiffAt_const.mul cross_terms_smooth.1.contDiffAt) (logProfile_zero a) ?_
  intro r hr x _
  rw [logProfile_smul a hr.ne', abs_of_pos hr]
  ring

/-- Differentiating the radial law gives one power of the radius and a
logarithmic multiple of the derivative of the quadratic form. -/
theorem logProfile_deriv_scale (a : Param) {r : ℝ} (hr : 0 < r) (x : Rn 4) :
    fderiv ℝ (logProfile a) (r • x) =
      r • (fderiv ℝ (logProfile a) x + (a.val * Real.log r) • fderiv ℝ B x) := by
  have hf := (logProfile_C1 a).differentiable one_ne_zero x
  have hg := (cross_terms_smooth (n := 1)).1.differentiable one_ne_zero x
  have h : (fun y => logProfile a (r • y)) =
      r ^ 2 • (logProfile a + (a.val * Real.log r) • B) := by
    funext y
    rw [logProfile_smul a hr.ne', abs_of_pos hr, Pi.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_comm (B y)]
  have he := congrArg (fun f : Rn 4 → ℝ => fderiv ℝ f x) h
  rw [fderiv_comp_smul, fderiv_const_smul (hf.add (hg.const_smul _)),
    fderiv_add hf (hg.const_smul _), fderiv_const_smul hg, sq, mul_smul] at he
  exact smul_right_injective _ hr.ne' he

end FourDimensions.Internal
end
end
