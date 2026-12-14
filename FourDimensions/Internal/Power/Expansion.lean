module

public import FourDimensions.Internal.Power.JetsProfile
public import FourDimensions.Internal.Periodic.Smooth
public import FourDimensions.Internal.Log.Image
public import FourDimensions.Internal.Log.Rays

/-! # Removing the quadratic pole in Remark 4.3 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

/-- The regular part of the power profile, smooth through zero parameter. -/
def powerRegular (a : Param) (d : ℝ) (x : Rn 4) : ℝ :=
  let L := Real.log ‖x‖
  let z := -d * L
  Real.exp z * phiTotal a x + a.val * B x * L * dslope Real.exp 0 z

theorem powerRegular_zero (a : Param) : powerRegular a 0 = logProfile a := by
  funext x
  simp [powerRegular, dslope_same, Real.deriv_exp, phiTotal]

theorem powerRegular_smooth (a : Param) (d : ℝ) (x : Rn 4) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (powerRegular a)) (d,x) := by
  have hl : ContDiffAt ℝ ∞ (fun p : ℝ × Rn 4 => Real.log ‖p.2‖) (d,x) :=
    (contDiffAt_snd.norm ℝ hx).log (norm_ne_zero_iff.mpr hx)
  have ht := contDiffAt_fst.neg.mul hl
  have he := (smooth_dslope analyticAt_rexp Real.contDiff_exp).contDiffAt.comp (d,x) ht
  have hp := (phiTotal_smooth a x hx).comp (d,x) contDiffAt_snd
  have hb := (cross_terms_smooth (n := ∞)).1.contDiffAt.comp (d,x) contDiffAt_snd
  exact (ht.exp.mul hp).add (((contDiffAt_const.mul hb).mul hl).mul he)

private theorem power_split (a : Param) (δ : Ioo (0 : ℝ) 1) :
    powerProfile a δ = fun x => 1 * powerRegular a δ.val x + (-(a.val / δ.val)) * B x := by
  funext x
  by_cases hx : x = 0
  · simp [hx, power_zero, powerRegular, phiTotal_zero, B, xi, eta]
  have hz := sub_smul_dslope Real.exp 0 (-δ.val * Real.log ‖x‖)
  simp only [sub_zero, smul_eq_mul, Real.exp_zero] at hz
  rw [power_identity, Real.rpow_def_of_pos (norm_pos_iff.mpr hx), mul_comm (Real.log _), one_mul]
  dsimp only [powerRegular]
  have hd := δ.property.1.ne'
  field_simp
  simp only [neg_mul] at hz
  linear_combination a.val * B x * hz

/-- The nonsingular Hessian. -/
def powerK (a : Param) (p : ℝ × Rn 4) := hessMatrix (powerRegular a p.1) p.2

theorem powerK_smooth (a : Param) (p : ℝ × Rn 4) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (powerK a) p := by
  have hd := derivative_parameter (f := fun d => fderiv ℝ (powerRegular a d)) (n := ∞)
    (derivative_parameter (f := powerRegular a) ((powerRegular_smooth a p.1 p.2 hp).of_le (by simp)))
  exact symmSecond.contDiff.contDiffAt.comp p hd

/-- Exact pole subtraction on the unit sphere. -/
theorem power_expansion (a : Param) (δ : Ioo (0 : ℝ) 1) (x : Sphere) :
    hessMatrix (powerProfile a δ) x.val =
      powerK a (δ.val,x.val) + (-(a.val / δ.val)) • Bmatrix := by
  have hx := (unitPoint x).property
  have hf : ContDiffAt ℝ 2 (powerRegular a δ.val) x.val :=
    ((powerRegular_smooth a δ.val x.val hx).comp (f := fun y => (δ.val,y))
      x.val (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  have hw := hessMatrix_spec ((power_smooth a δ x.val hx).of_le (by simp))
  apply sym_eq_of_form
  intro v
  rw [← hw.2.2, form_add, form_smul, form_Bmatrix]
  change diagH (powerProfile a δ) x.val v = form (hessMatrix (powerRegular a δ.val) x.val) v v + _
  rw [power_split, diagH_linear hf cross_terms_smooth.1.contDiffAt,
    one_mul, diagH_B, ← (hessMatrix_spec hf).2.2]
  rfl

theorem powerK_even (a : Param) (d : ℝ) (x y : Sphere) (he : x.val = -y.val) :
    powerK a (d,x.val) = powerK a (d,y.val) := by
  let T := -(ContinuousLinearMap.id ℝ (Rn 4))
  have h : powerRegular a d ∘ T = powerRegular a d := by
    funext z
    change powerRegular a d (-z) = _
    have hp : phiTotal a (-z) = phiTotal a z := by simpa using phiTotal_smul a (-1) z
    have hb : B (-z) = B z := by simpa using B_smul (-1) z
    simp only [powerRegular, norm_neg, hp, hb]
  have hs (u : Sphere) : ContDiffAt ℝ 2 (powerRegular a d) u.val :=
    ((powerRegular_smooth a d u.val (unitPoint u).property).comp (f := fun v => (d,v))
      u.val (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  apply sym_eq_of_form
  intro v
  have hx : T y.val = x.val := he.symm
  have hd := diagH_comp (f := powerRegular a d) T y.val v (hx.symm ▸ hs x)
  rw [h,hx] at hd
  change diagH _ _ _ = diagH _ _ (-v) at hd
  unfold powerK
  rw [← (hessMatrix_spec (hs x)).2.2, ← (hessMatrix_spec (hs y)).2.2]
  simpa only [diagH, map_neg, neg_apply, neg_neg] using hd.symm

/-- The full spatial Hessian scales with exponent −δ. -/
theorem power_radial (a : Param) (δ : Ioo (0 : ℝ) 1) (x : Sphere) {r : ℝ} (hr : 0 < r) :
    hessMatrix (powerProfile a δ) (r • x.val) =
      r ^ (-δ.val) • hessMatrix (powerProfile a δ) x.val := by
  let f := powerProfile a δ
  let S := r • ContinuousLinearMap.id ℝ (Rn 4)
  have hx := (unitPoint x).property
  have hS : ContDiffAt ℝ 2 f (S x.val) :=
    (power_smooth a δ _ (smul_ne_zero hr.ne' hx)).of_le (by simp)
  have hf : ContDiffAt ℝ 2 f x.val := (power_smooth a δ _ hx).of_le (by simp)
  have he : f ∘ S = fun y => r ^ (2 - δ.val) * f y + 0 * f y := by
    funext y
    rw [zero_mul, add_zero]
    exact power_smul a δ hr y
  apply sym_eq_of_form
  intro v
  have hd := diagH_comp (f := f) S x.val v hS
  rw [he, diagH_linear hf hf, zero_mul, add_zero, sub_eq_add_neg (2:ℝ),
    Real.rpow_add hr, Real.rpow_two, mul_assoc] at hd
  change _ = diagH f (r • x.val) (r • v) at hd
  rw [diagH_smul_test] at hd
  rw [form_smul]
  change form (hessMatrix f (S x.val)) v v = _ * form (hessMatrix f x.val) v v
  rw [← (hessMatrix_spec hS).2.2, ← (hessMatrix_spec hf).2.2]
  exact mul_left_cancel₀ (pow_ne_zero 2 hr.ne') hd.symm

end FourDimensions.Internal
end
end
