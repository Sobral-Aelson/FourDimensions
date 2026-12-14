module

public import FourDimensions.Internal.Periodic.Lipschitz

/-! # Two distinct second-order quotients on a single ray

The dilation by exp(−2π/ε) repeats the profile, while the dilation by
exp(−π/ε) reverses its first Hopf coordinate. On the ray through (1, 0)
in complex coordinates this gives distinct subsequential limits.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace FourDimensions.Internal

/-- Differentiability of the first derivative forces a second-order
quotient limit on each ray when the constant and linear terms vanish. -/
theorem second_ray_limit {f : Rn 4 → ℝ} (hf : Differentiable ℝ f)
    (h0 : f 0 = 0) (h0' : fderiv ℝ f 0 = 0) (h2 : DifferentiableAt ℝ (fderiv ℝ f) 0)
    (v : Rn 4) :
    Tendsto (fun t : ℝ => f (t • v) / t ^ 2) (𝓝[>] 0) (𝓝 (diagH f 0 v / 2)) := by
  let l : ℝ → Rn 4 := fun t => t • v
  have hl (t : ℝ) : HasDerivAt l v t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
  have hl0 : l 0 = 0 := zero_smul ℝ _
  let d : ℝ → ℝ := fun t => fderiv ℝ f (l t) v
  have hd (t : ℝ) : HasDerivAt (f ∘ l) (d t) t :=
    (hf (l t)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have hd0 : d 0 = 0 := by simp only [d, hl0, h0', zero_apply]
  have hd' : HasDerivAt d (diagH f 0 v) 0 := by
    have h := h2.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hl 0) hl0.symm
    have h' := h.clm_apply (hasDerivAt_const (0 : ℝ) v)
    rw [map_zero, add_zero] at h'
    exact h'
  have ht : Tendsto (fun t : ℝ => d t / (2 * t)) (𝓝[>] 0) (𝓝 (diagH f 0 v / 2)) := by
    have h := (hd'.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))).div_const (2 : ℝ)
    apply h.congr'
    exact Eventually.of_forall fun t => by
      simp only [zero_add, hd0, sub_zero, smul_eq_mul, div_eq_inv_mul, mul_inv_rev]
      ring
  refine HasDerivAt.lhopital_zero_nhdsGT (f := f ∘ l) (f' := d)
    (g := fun t : ℝ => t ^ 2) (g' := fun t => 2 * t)
    (Eventually.of_forall hd) ?_ ?_ ?_ ?_ ht
  · exact Eventually.of_forall fun t => by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
        ((hasDerivAt_id' t).fun_pow 2)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) (show 0 < t from ht).ne'
  · have h := (hd 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0) (a := (0 : ℝ)))
    simpa only [Function.comp_apply, hl0, h0] using h
  · simpa only [id_eq, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (continuousAt_id (x := (0 : ℝ))).tendsto.pow 2 |>.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))

private theorem at_pole {x : Rn 4} (hn : ‖x‖ = 1) (hy : Y1 x ^ 2 = 1) (a : Param) (ε : ℝ) :
    periodicV a ε x = a.val / ε * Y1 x +
      (1 / 4 + 1 / 32 * (Real.log (a.val + 1) / Real.log a.val)) := by
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hY : Y2 x = 0 := by
    rw [← sq_eq_zero_iff]
    have hh := hopf_quadratic x
    rw [hn, hy] at hh
    linarith only [hh, sq_nonneg (Y2 x), sq_nonneg (B x)]
  have hB : B x = 0 := by
    rw [← sq_eq_zero_iff]
    have hh := hopf_quadratic x
    rw [hn, hy] at hh
    linarith only [hh, sq_nonneg (Y2 x), sq_nonneg (B x)]
  let p : Punctured := ⟨x, hx⟩
  have hP : P (hopf p) = 1 := by
    change (Y1 x / ‖x‖ ^ 2) ^ 2 - (Y2 x / ‖x‖ ^ 2) ^ 2 = 1
    rw [hn, hY, one_pow, div_one, hy]
    norm_num
  have hz : z p = 0 := by
    change B x / ‖x‖ ^ 2 = 0
    rw [hB, zero_div]
  have hG : G p = 1 := by norm_num [G, hP, hz]
  dsimp only [periodicV]
  rw [hn, Real.log_one, mul_zero, turn_zero, phiTotal_eq a p, phi, hP, hz, hG]
  change _ + ‖x‖ ^ 2 * _ = _
  rw [hn]
  ring

private theorem half_turn_distinct (a : Param) {ε : ℝ} (he : 0 < ε) :
    periodicV a ε (turn (-Real.pi) (coords 1 0)) ≠ periodicV a ε (coords 1 0) := by
  let v := coords 1 0
  have hv : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← pair_norm_sq]
    change ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 ^ 2
    simp
  have hy : Y1 v = 1 := by
    change ‖(1 : ℂ)‖ ^ 2 - ‖(0 : ℂ)‖ ^ 2 = 1
    simp
  have hyt : Y1 (turn (-Real.pi) v) = -1 := by
    rw [Y1_turn, hy, Real.cos_neg, Real.sin_neg, Real.sin_pi, Real.cos_pi]
    ring
  have ht := ((turn (-Real.pi)).norm_map v).trans hv
  change periodicV a ε (turn (-Real.pi) v) ≠ periodicV a ε v
  rw [at_pole ht (by rw [hyt]; norm_num), at_pole hv (by rw [hy]; norm_num), hyt, hy]
  have hpos := div_pos a.property.1 he
  linarith only [hpos]

/-- Dilation by a full logarithmic period repeats the normalized profile. -/
theorem periodicV_full_period (a : Param) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ (n : ℕ) (x : Rn 4),
      periodicV a ε ((r ^ n) • x) = (r ^ n) ^ 2 * periodicV a ε x := by
  let r := Real.exp (-(2 * Real.pi) / ε)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (by positivity : 0 < 2 * Real.pi)) he)
  have hphase : ε * Real.log r = -(2 * Real.pi) := by
    unfold r
    rw [Real.log_exp, mul_div_cancel₀ _ he.ne']
  have heq (x : Rn 4) : periodicV a ε (r • x) = r ^ 2 * periodicV a ε x := by
    have hturn := turn_two_pi_neg (-(2 * Real.pi)) x
    rw [neg_add_cancel, turn_zero] at hturn
    have ht : turn (-(2 * Real.pi)) x = -x := neg_eq_iff_eq_neg.mp hturn.symm
    rw [periodicV_smul a ε hr, hphase, ht, periodicV_even]
  refine ⟨r, hr, hr', ?_⟩
  intro n x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, heq, ih, mul_pow, mul_assoc]

private theorem ray_value {f : Rn 4 → ℝ} {v : Rn 4} {r L : ℝ}
    (hr : 0 < r) (hr' : r < 1)
    (hscale : ∀ (n : ℕ) (x : Rn 4), f ((r ^ n) • x) = (r ^ n) ^ 2 * f x)
    (hl : Tendsto (fun t : ℝ => f (t • v) / t ^ 2) (𝓝[>] 0) (𝓝 L))
    (s : ℝ) (hs : 0 < s) : f (s • v) / s ^ 2 = L := by
  have ht : Tendsto (fun n : ℕ => r ^ n * s) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul_const s
    · exact mul_pos (pow_pos hr _) hs
  have hh : Tendsto (fun _ : ℕ => f (s • v) / s ^ 2) atTop (𝓝 L) := by
    apply (hl.comp ht).congr'
    filter_upwards with n
    simp only [Function.comp_apply, mul_smul, hscale, mul_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero n hr.ne'))
  exact tendsto_nhds_unique tendsto_const_nhds hh

/-- The periodic example fails to have a differentiable gradient at the origin. -/
theorem periodic_not_twice (a : Param) {ε : ℝ} (he : 0 < ε) :
    ¬ DifferentiableAt ℝ (fderiv ℝ (periodicV a ε)) 0 := by
  intro h2
  let v := coords 1 0
  have hl := second_ray_limit (periodicV_differentiable a ε) (periodicV_zero a ε)
    (periodicV_zero_deriv a ε).fderiv h2 v
  obtain ⟨r, hr, hr', hp⟩ := periodicV_full_period a he
  let s := Real.exp (-Real.pi / ε)
  have hs : 0 < s := Real.exp_pos _
  have hphase : ε * Real.log s = -Real.pi := by
    unfold s
    rw [Real.log_exp, mul_div_cancel₀ _ he.ne']
  have ht := (ray_value hr hr' hp hl s hs).trans (ray_value hr hr' hp hl 1 one_pos).symm
  rw [periodicV_smul a ε hs, hphase, mul_comm (s ^ 2), mul_div_cancel_right₀ _
    (pow_ne_zero _ hs.ne'), one_smul, one_pow, div_one] at ht
  exact half_turn_distinct a he ht

end FourDimensions.Internal

end
end
