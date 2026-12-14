module

public import FourDimensions.Internal.Viscosity.Matrix

/-! # Moving a contact away from the puncture

Adding the fourth power of the norm gives a strict gap on each boundary
sphere without altering the Hessian at the origin. A nonzero linear tilt
of norm smaller than the cube of the radius places a minimum strictly
inside the ball, away from the origin.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Metric Topology

namespace FourDimensions.Internal

/-- The quartic penalty used in the contact test at the origin. -/
def quartic (x : Rn 4) : ℝ := ‖x‖ ^ 4

theorem quartic_C2 : ContDiff ℝ 2 quartic := by
  have h : ContDiff ℝ 2 (fun x : Rn 4 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  unfold quartic
  simpa only [← pow_mul, Nat.reduceMul] using h.pow 2

theorem quartic_hess_zero : hessMatrix quartic 0 = 0 := by
  let q : Rn 4 → ℝ := fun x => ‖x‖ ^ 2
  have hq : ContDiff ℝ 2 q := contDiff_norm_sq ℝ
  have hd : Differentiable ℝ q := hq.differentiable (by simp)
  have hd' := (hessMatrix_spec (hq.contDiffAt (x := 0))).2.1
  have h0 : q 0 = 0 := by simp [q]
  have hm : IsLocalMin q 0 := by
    change ∀ᶠ x in 𝓝 (0 : Rn 4), q 0 ≤ q x
    rw [h0]
    exact Eventually.of_forall fun _ => sq_nonneg _
  have he : quartic = q * q := by
    funext x
    change ‖x‖ ^ 4 = ‖x‖ ^ 2 * ‖x‖ ^ 2
    rw [← pow_add]
  have hD : fderiv ℝ quartic = q • fderiv ℝ q + q • fderiv ℝ q := by
    rw [he]
    funext x
    exact fderiv_mul (hd x) (hd x)
  have hdz : fderiv ℝ (q • fderiv ℝ q) 0 = 0 := by
    rw [fderiv_smul (hd 0) hd', h0, hm.fderiv_eq_zero, zero_smul, zero_add]
    exact ContinuousLinearMap.smulRight_zero _
  have hsm := (hd 0).smul hd'
  rw [hessMatrix, hD, fderiv_add hsm hsm, hdz, add_zero]
  exact map_zero symmSecond

/-- A function separated from its minimum by the quartic penalty has a
nearby nonzero interior contact after adding a small linear functional. -/
theorem tilt_contact {w : Rn 4 → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn w (closedBall 0 r)) (hd : DifferentiableAt ℝ w 0)
    (hw : ∀ x ∈ closedBall (0 : Rn 4) r, w 0 + ‖x‖ ^ 4 ≤ w x) :
    ∃ x ∈ closedBall (0 : Rn 4) r, x ≠ 0 ∧
      ∃ l : Rn 4 →L[ℝ] ℝ, IsLocalMin (w + ⇑l) x := by
  have hr3 : 0 < r ^ 3 := pow_pos hr _
  obtain ⟨l, hl⟩ := exists_norm_eq (Rn 4 →L[ℝ] ℝ) (half_pos hr3).le
  have hc' : ContinuousOn (w + ⇑l) (closedBall 0 r) := hc.add l.continuous.continuousOn
  have hz : (0 : Rn 4) ∈ closedBall 0 r := mem_closedBall_self hr.le
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall (0 : Rn 4) r).exists_isMinOn ⟨0, hz⟩ hc'
  have hx' : x ∈ ball (0 : Rn 4) r := by
    rw [mem_ball, dist_zero_right]
    rcases (show ‖x‖ ≤ r by simpa only [mem_closedBall, dist_zero_right] using hx).lt_or_eq
      with h | h
    · exact h
    have hsmall : -l x < ‖x‖ ^ 4 := by
      calc
        -l x ≤ ‖l x‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
        _ ≤ ‖l‖ * ‖x‖ := l.le_opNorm x
        _ < r ^ 3 * r := by rw [h, hl]; exact mul_lt_mul_of_pos_right (half_lt_self hr3) hr
        _ = ‖x‖ ^ 4 := by rw [h, pow_succ r 3]
    have hle : w x + l x ≤ w 0 + l 0 := hm hz
    rw [map_zero] at hle
    linarith only [hsmall, hw x hx, hle]
  have hlm := hm.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds hx') ball_subset_closedBall)
  refine ⟨x, hx, ?_, l, hlm⟩
  intro he
  subst x
  have hm0 : IsLocalMin w 0 := by
    filter_upwards [closedBall_mem_nhds (0 : Rn 4) hr] with y hy
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ ‖y‖ ^ 4)).trans (hw y hy)
  have hl0 := hlm.hasFDerivAt_eq_zero (hd.hasFDerivAt.add l.hasFDerivAt)
  rw [hm0.fderiv_eq_zero, zero_add] at hl0
  exact (half_pos hr3).ne' (hl.symm.trans (norm_eq_zero.mpr hl0))

end FourDimensions.Internal

end
end
