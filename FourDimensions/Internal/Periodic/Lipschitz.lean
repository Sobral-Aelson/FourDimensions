module

public import FourDimensions.Internal.Periodic.Profile
public import FourDimensions.Statements.LipGradient

/-! # A globally Lipschitz gradient for the periodic solution

A common dilation rotates the arguments in the gradient estimate by
the same orthogonal map. Pairs of comparable radii reduce to one compact
annulus. At disparate radii the linear growth of the gradient suffices.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped Asymptotics ContDiff

namespace FourDimensions.Internal

private theorem unit_normalized {x : Rn 4} (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Growth of the periodic solution is at most quadratic at every radius. -/
theorem periodicV_bound (a : Param) (ε : ℝ) :
    ∃ C : ℝ, ∀ x, ‖periodicV a ε x‖ ≤ C * ‖x‖ ^ 2 := by
  have hc : ContinuousOn (periodicV a ε) (sphere 0 1) := by
    intro x hx
    have hx' : x ≠ 0 := by
      rintro rfl
      simp at hx
    exact (periodicV_smooth a ε x hx').continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hc
  refine ⟨C, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, periodicV_zero]
  have hr := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  let T := turn (ε * Real.log ‖x‖)
  have hy : T y ∈ sphere (0 : Rn 4) 1 := by
    rw [mem_sphere, dist_zero_right, T.norm_map]
    exact unit_normalized hx
  have he : periodicV a ε x = ‖x‖ ^ 2 * periodicV a ε (T y) := by
    simpa only [y, T, smul_inv_smul₀ hr.ne'] using periodicV_smul a ε hr y
  rw [he, norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _ hy) (sq_nonneg _)

/-- The derivative at zero exists and vanishes. -/
theorem periodicV_zero_deriv (a : Param) (ε : ℝ) :
    HasFDerivAt (periodicV a ε) (0 : Rn 4 →L[ℝ] ℝ) 0 := by
  obtain ⟨C, hC⟩ := periodicV_bound a ε
  have hb : periodicV a ε =O[𝓝 (0 : Rn 4)] (fun x => ‖x - 0‖ ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, Eventually.of_forall fun x => ?_⟩
    rw [sub_zero, Real.norm_of_nonneg (sq_nonneg _)]
    exact hC x
  exact hb.hasFDerivAt one_lt_two

theorem periodicV_differentiable (a : Param) (ε : ℝ) : Differentiable ℝ (periodicV a ε) := by
  intro x
  by_cases hx : x = 0
  · subst x
    exact (periodicV_zero_deriv a ε).differentiableAt
  exact (periodicV_smooth a ε x hx).differentiableAt (by simp)

/-- The chain rule supplies a common orthogonal change for nearby covectors. -/
theorem periodicV_deriv_scale (a : Param) (ε : ℝ) {r : ℝ} (hr : 0 < r) (x : Rn 4) :
    let T := turn (ε * Real.log r)
    fderiv ℝ (periodicV a ε) (r • x) =
      r • (fderiv ℝ (periodicV a ε) (T x)).comp T.toContinuousLinearEquiv.toContinuousLinearMap := by
  let T := (turn (ε * Real.log r)).toContinuousLinearEquiv.toContinuousLinearMap
  let f := periodicV a ε
  have hd : Differentiable ℝ f := periodicV_differentiable a ε
  have he : (fun x => f (r • x)) = r ^ 2 • (f ∘ T) := funext (periodicV_smul a ε hr)
  have he' := congrArg (fun g : Rn 4 → ℝ => fderiv ℝ g x) he
  rw [fderiv_comp_smul, fderiv_const_smul ((hd (T x)).comp x T.differentiableAt),
    fderiv_comp x (hd (T x)) T.differentiableAt, T.hasFDerivAt.fderiv, sq, mul_smul] at he'
  exact smul_right_injective _ hr.ne' he'

private theorem gradient_scale (a : Param) (ε : ℝ) {r : ℝ} (hr : 0 < r)
    (x y : Rn 4) :
    let T := turn (ε * Real.log r)
    let g := fderiv ℝ (periodicV a ε)
    ‖g (r • x) - g (r • y)‖ = r * ‖g (T x) - g (T y)‖ := by
  dsimp only
  rw [periodicV_deriv_scale a ε hr x, periodicV_deriv_scale a ε hr y,
    ← smul_sub, ← ContinuousLinearMap.sub_comp, norm_smul, Real.norm_of_nonneg hr.le]
  exact congrArg (r * ·) (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _)

private theorem unit_ball_estimate {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (g : Rn 4 → Z) (hg : ∀ x, x ≠ 0 → ContDiffAt ℝ 1 g x)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ 1 → ‖g x‖ ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, ‖x‖ = 1 → ‖y‖ ≤ 1 → ‖g x - g y‖ ≤ L * ‖x - y‖ := by
  let A := closedBall (0 : Rn 4) 1 ∩ {x | (1 / 2 : ℝ) ≤ ‖x‖}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hl : LocallyLipschitzOn A g := by
    intro x hx
    have hx' : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hx.2)
    obtain ⟨K, u, hu, hk⟩ := (hg x hx').exists_lipschitzOnWith
    exact ⟨K, u, mem_nhdsWithin_of_mem_nhds hu, hk⟩
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact hA
  obtain ⟨C, hc, hC⟩ := hbound
  refine ⟨max (K : ℝ) (4 * C), le_max_of_le_left K.coe_nonneg, ?_⟩
  intro x y hx hy
  by_cases ha : 1 / 2 ≤ ‖y‖
  · have hx' : x ∈ A := by
      exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hx.le, by
        change 1 / 2 ≤ ‖x‖
        rw [hx]
        norm_num⟩
    have hy' : y ∈ A := ⟨by simpa only [mem_closedBall, dist_zero_right] using hy, ha⟩
    have h := hK.dist_le_mul x hx' y hy'
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hd : 1 / 2 ≤ ‖x - y‖ := by linarith only [norm_sub_norm_le x y, hx, ha]
    calc
      _ ≤ ‖g x‖ + ‖g y‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hC x hx.le) (hC y hy)
      _ = 4 * C * (1 / 2) := by ring
      _ ≤ 4 * C * ‖x - y‖ := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Linear control of the gradient, uniform on the unit ball. -/
theorem periodicV_gradient_bound (a : Param) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ (periodicV a ε) x‖ ≤ C * ‖x‖ := by
  let g := fderiv ℝ (periodicV a ε)
  have hc : ContinuousOn g (sphere 0 1) := by
    intro x hx
    have hx' : x ≠ 0 := by
      rintro rfl
      simp at hx
    exact ((periodicV_smooth a ε x hx').continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, (periodicV_zero_deriv a ε).fderiv]
  have hr := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  let T := turn (ε * Real.log ‖x‖)
  have hy : T y ∈ sphere (0 : Rn 4) 1 := by
    rw [mem_sphere, dist_zero_right, T.norm_map]
    exact unit_normalized hx
  have he := gradient_scale a ε hr y 0
  dsimp only at he
  rw [show ‖x‖ • y = x from smul_inv_smul₀ hr.ne' x, smul_zero, map_zero,
    (periodicV_zero_deriv a ε).fderiv, sub_zero, sub_zero] at he
  rw [he, mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left ((hC _ hy).trans (le_max_left _ _)) hr.le

/-- The derivative has a single Lipschitz constant on all of real four-space,
including at the puncture. -/
theorem periodic_lip (a : Param) (ε : ℝ) : lip_gradient (periodicV a ε) univ := by
  let g := fderiv ℝ (periodicV a ε)
  have hg : ∀ x, x ≠ 0 → ContDiffAt ℝ 1 g x :=
    fun x hx => (periodicV_smooth a ε x hx).fderiv_right (by simp)
  obtain ⟨C, hc, hC⟩ := periodicV_gradient_bound a ε
  have hb : ∀ x, ‖x‖ ≤ 1 → ‖g x‖ ≤ C := fun x hx =>
    (hC x).trans (mul_le_of_le_one_right hc hx)
  obtain ⟨L, hl, hL⟩ := unit_ball_estimate g hg ⟨C, hc, hb⟩
  have haux (x y : Rn 4) (hy : ‖y‖ ≤ ‖x‖) : ‖g x - g y‖ ≤ L * ‖x - y‖ := by
    by_cases hx : x = 0
    · rw [hx, norm_zero] at hy
      have hy' := norm_le_zero_iff.mp hy
      simp [hx, hy']
    have hr := norm_pos_iff.mpr hx
    let T := turn (ε * Real.log ‖x‖)
    let X := ‖x‖⁻¹ • x
    let Y := ‖x‖⁻¹ • y
    have hX : ‖T X‖ = 1 := (T.norm_map X).trans (unit_normalized hx)
    have hY : ‖T Y‖ ≤ 1 := by
      rw [T.norm_map, show Y = ‖x‖⁻¹ • y from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ ‖x‖⁻¹)).trans
        (inv_mul_cancel₀ hr.ne').le
    have hX' : ‖x‖ • X = x := smul_inv_smul₀ hr.ne' _
    have hY' : ‖x‖ • Y = y := smul_inv_smul₀ hr.ne' _
    have hd : ‖x‖ * ‖T X - T Y‖ = ‖x - y‖ := by
      rw [← map_sub, T.norm_map, ← Real.norm_of_nonneg hr.le, ← norm_smul, smul_sub,
        hX', hY']
    have he := gradient_scale a ε hr X Y
    dsimp only at he
    rw [hX', hY'] at he
    calc
      _ = ‖x‖ * ‖g (T X) - g (T Y)‖ := he
      _ ≤ ‖x‖ * (L * ‖T X - T Y‖) := mul_le_mul_of_nonneg_left (hL _ _ hX hY) hr.le
      _ = _ := by rw [mul_left_comm, hd]
  refine ⟨fun x _ => periodicV_differentiable a ε x, L, hl, ?_⟩
  intro x _ y _
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact haux x y h
  · rw [norm_sub_rev, norm_sub_rev x]
    exact haux y x h

end FourDimensions.Internal

end
end
