module

public import FourDimensions.Internal.Periodic.Data

/-! # Transport and expansion of the periodic Hessian in §5

The scaling law identifies the Hessian at any radius with a rotation of the
unit-scale Hessian. Separating the leading quadratic gives an exact expansion,
and the regular term has a smooth limit as the frequency tends to zero.
-/

public section
noncomputable section
set_option autoImplicit false
open scoped ContDiff

namespace FourDimensions.Internal

/-- Differentiating the scaling identity twice cancels the two powers of the radius. -/
theorem periodicV_diagH_smul (a : Param) (ε : ℝ) {r : ℝ} (hr : 0 < r)
    (x v : Rn 4) (hx : x ≠ 0) :
    diagH (periodicV a ε) (r • x) v =
      diagH (periodicV a ε) (turn (ε * Real.log r) x) (turn (ε * Real.log r) v) := by
  let f := periodicV a ε
  let S := r • ContinuousLinearMap.id ℝ (Rn 4)
  let T := (turn (ε * Real.log r)).toContinuousLinearEquiv.toContinuousLinearMap
  have hS : ContDiffAt ℝ 2 f (S x) :=
    (periodicV_smooth a ε _ (smul_ne_zero hr.ne' hx)).of_le (by simp)
  have hT : ContDiffAt ℝ 2 f (T x) :=
    (periodicV_smooth a ε _ (mt (turn _).map_eq_zero_iff.mp hx)).of_le (by simp)
  have hg := hT.comp x T.contDiff.contDiffAt
  have he : f ∘ S = fun y => r ^ 2 * (f ∘ T) y + 0 * (f ∘ T) y := by
    funext y
    rw [zero_mul, add_zero]
    exact periodicV_smul a ε hr y
  have hd := diagH_comp (f := f) S x v hS
  rw [he, diagH_linear hg hg, zero_mul, add_zero, diagH_comp T _ _ hT] at hd
  change _ = diagH f (r • x) (r • v) at hd
  rw [diagH_smul_test] at hd
  exact mul_left_cancel₀ (pow_ne_zero 2 hr.ne') hd.symm

/-- At logarithmic radius t/ε the transport angle is exactly t. -/
theorem phaseH_transport (a : Param) {ε : ℝ} (he : ε ≠ 0) (t : ℝ)
    (x v : Rn 4) (hx : x ≠ 0) :
    phaseH a ε t x v = diagH (periodicV a ε) (turn t x) (turn t v) := by
  rw [phaseH, periodicV_diagH_smul a ε (Real.exp_pos _) x v hx, Real.log_exp,
    mul_div_cancel₀ _ he]

/-- At each nonzero spatial point the regular term is twice differentiable in space. -/
theorem vRegular_C2 (a : Param) (ε : ℝ) (x : Rn 4) (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (vRegular a ε) x := by
  have h := (vRegular_smooth a ε x hx).comp (f := fun y => (ε,y))
    x (contDiffAt_const.prodMk contDiffAt_id)
  exact h.of_le (by simp)

/-- Exact leading quadratic and regular part of the lifted Hessian. -/
theorem phaseH_expansion (a : Param) {ε : ℝ} (he : ε ≠ 0) (t : ℝ)
    (x v : Rn 4) (hx : x ≠ 0) :
    phaseH a ε t x v = 2 * (a.val / ε) * Y1 (turn t v) + regularH a ε t x v := by
  have h : periodicV a ε = fun y => a.val / ε * Y1 y + 1 * vRegular a ε y := by
    funext y
    rw [one_mul]
    exact periodicV_eq_regular a he y
  rw [phaseH_transport a he t x v hx, h,
    diagH_linear Y1_smooth.contDiffAt (vRegular_C2 a ε _ (mt (turn t).map_eq_zero_iff.mp hx)),
    diagH_Y1, regularH]
  ring

/-- The periodic Hessian is even in its spatial base point. -/
theorem periodicV_diagH_neg (a : Param) (ε : ℝ) (x v : Rn 4) (hx : x ≠ 0) :
    diagH (periodicV a ε) (-x) v = diagH (periodicV a ε) x v := by
  let T := -(ContinuousLinearMap.id ℝ (Rn 4))
  have h : periodicV a ε ∘ T = periodicV a ε := funext (periodicV_even a ε)
  have hf : ContDiffAt ℝ 2 (periodicV a ε) (T x) :=
    (periodicV_smooth a ε (-x) (neg_ne_zero.mpr hx)).of_le (by simp)
  have hd := diagH_comp T x v hf
  rw [h] at hd
  change _ = diagH (periodicV a ε) (-x) (-v) at hd
  simpa only [diagH, map_neg, neg_apply, neg_neg] using hd.symm

/-- The lifted Hessian is unchanged on the opposite representative of a projective point. -/
theorem phaseH_neg (a : Param) (ε t : ℝ) (x v : Rn 4) (hx : x ≠ 0) :
    phaseH a ε t (-x) v = phaseH a ε t x v := by
  rw [phaseH, phaseH, smul_neg,
    periodicV_diagH_neg a ε _ _ (smul_ne_zero (Real.exp_pos _).ne' hx)]

/-- The lifted Hessian descends to the phase circle of circumference 2π. -/
theorem phaseH_congr (a : Param) {ε : ℝ} (he : ε ≠ 0) {t s : ℝ}
    (ht : (t : Real.Angle) = (s : Real.Angle)) (x v : Rn 4) (hx : x ≠ 0) :
    phaseH a ε t x v = phaseH a ε s x v := by
  have hp : Function.Periodic (fun r => phaseH a ε r x v) (2 * Real.pi) := by
    intro r
    dsimp only
    rw [phaseH_transport a he _ _ _ hx, phaseH_transport a he r _ _ hx,
      turn_two_pi_neg, turn_two_pi_neg,
      periodicV_diagH_neg a ε _ _ (mt (turn r).map_eq_zero_iff.mp hx)]
    simp only [diagH, map_neg, neg_apply, neg_neg]
  exact congrArg hp.lift ht

/-- Bounded real representatives whose separation is exactly the circular distance. -/
theorem phase_reps (t s : ℝ) :
    ∃ u v : ℝ, (u : Real.Angle) = (t : Real.Angle) ∧
      (v : Real.Angle) = (s : Real.Angle) ∧ |u| ≤ 2 * Real.pi ∧ |v| ≤ 2 * Real.pi ∧
      |u - v| = phaseDist t s ∧ |u - v| ≤ Real.pi := by
  let u := (t : Real.Angle).toReal
  let d := ((t : Real.Angle) - (s : Real.Angle)).toReal
  have hu : |u| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
  have hd : |d| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
  have he : ‖(d : Real.Angle)‖ = |d| := by
    apply (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).mpr
    rw [abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_div_cancel_left₀ _ two_ne_zero]
    exact hd
  refine ⟨u, u - d, Real.Angle.coe_toReal _, ?_, by linarith [Real.pi_pos],
    (abs_sub _ _).trans (by linarith only [hu, hd]), ?_, ?_⟩
  · rw [Real.Angle.coe_sub]
    simp only [u, d, Real.Angle.coe_toReal, sub_sub_cancel]
  · rw [sub_sub_cancel, phaseDist, dist_eq_norm, ← he]
    exact congrArg norm (Real.Angle.coe_toReal _)
  · rwa [sub_sub_cancel]

end FourDimensions.Internal
end
end
