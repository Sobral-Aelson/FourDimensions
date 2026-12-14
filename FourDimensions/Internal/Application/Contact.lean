module

public import FourDimensions.Internal.Log.Rays

/-! # Absence of quadratic contact on logarithmic rays -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

private theorem test_limit {f : Rn 4 → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (h0 : f 0 = 0) (h0' : fderiv ℝ f 0 = 0)
    (v : Rn 4) :
    Tendsto (fun t : ℝ => f (t • v) / t ^ 2) (𝓝[>] 0) (𝓝 (diagH f 0 v / 2)) := by
  let l : ℝ → Rn 4 := fun t => t • v
  have hl (t : ℝ) : HasDerivAt l v t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
  have hl0 : l 0 = 0 := zero_smul ℝ _
  let d : ℝ → ℝ := fun t => fderiv ℝ f (l t) v
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hl' : Tendsto l (𝓝[>] 0) (𝓝 0) := by
    have ht := (hl 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0) (a := (0 : ℝ)))
    rwa [hl0] at ht
  have hd : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt (f ∘ l) (d t) t := by
    filter_upwards [hl'.eventually (hf.eventually (by simp))] with t ht
    exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)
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
    hd ?_ ?_ ?_ ?_ ht
  · exact Eventually.of_forall fun t => by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
        ((hasDerivAt_id' t).fun_pow 2)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) (show 0 < t from ht).ne'
  · simpa only [h0] using hf.continuousAt.tendsto.comp hl'
  · simpa only [id_eq, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (continuousAt_id (x := (0 : ℝ))).tendsto.pow 2 |>.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))

private lemma near_ray (v : Rn 4) : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
  have h := ((continuous_id.smul (continuous_const (y := v))) :
    Continuous (fun t : ℝ => t • v)).continuousAt (x := 0)
  have h' : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 ((0:ℝ) • v)) :=
    h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0 : ℝ)))
  rwa [zero_smul] at h'

/-- Opposite infinite limits on the two logarithmic rays exclude
both signs of local C² contact at the origin. -/
theorem no_test_of_log_rays {u : Rn 4 → ℝ} (hu : u 0 = 0)
    (hd0 : HasFDerivAt u (0 : Rn 4 →L[ℝ] ℝ) 0)
    (hb : Tendsto (fun r : ℝ => u (r • logRay 1) / r ^ 2) (𝓝[>] 0) atBot)
    (ha : Tendsto (fun r : ℝ => u (r • logRay (-1)) / r ^ 2) (𝓝[>] 0) atTop)
    (f : Rn 4 → ℝ) (hf : ContDiffAt ℝ 2 f 0) (ht : f 0 = u 0) :
    ¬ (∀ᶠ y in 𝓝 (0 : Rn 4), u y ≤ f y) ∧
    ¬ (∀ᶠ y in 𝓝 (0 : Rn 4), f y ≤ u y) := by
  have h0 := ht.trans hu
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt.sub hd0
  rw [sub_zero] at hd
  constructor
  · intro h
    have hm : IsLocalMin (f - u) 0 := by
      filter_upwards [h] with y hy
      simp only [Pi.sub_apply,ht,sub_self]
      exact sub_nonneg.mpr hy
    let v := logRay (-1)
    let c := diagH f 0 v / 2 + 1
    have hlim := test_limit hf h0 (hm.hasFDerivAt_eq_zero hd) v
    have hu := hlim.eventually (gt_mem_nhds (show diagH f 0 v / 2 < c from lt_add_one _))
    obtain ⟨r,⟨hr,hy⟩,hz⟩ := (((near_ray v).eventually h).and hu |>.and (ha.eventually_gt_atTop c)).exists
    exact (not_lt.mpr (div_le_div_of_nonneg_right hr (sq_nonneg r))) (lt_trans hy hz)
  · intro h
    have hm : IsLocalMax (f - u) 0 := by
      filter_upwards [h] with y hy
      simp only [Pi.sub_apply,ht,sub_self]
      exact sub_nonpos.mpr hy
    let v := logRay 1
    let c := diagH f 0 v / 2 - 1
    have hlim := test_limit hf h0 (hm.hasFDerivAt_eq_zero hd) v
    have hu := hlim.eventually (lt_mem_nhds (show c < diagH f 0 v / 2 from sub_lt_self _ zero_lt_one))
    obtain ⟨r,⟨hr,hy⟩,hz⟩ := (((near_ray v).eventually h).and hu |>.and (hb.eventually_lt_atBot c)).exists
    exact (not_lt.mpr (div_le_div_of_nonneg_right hr (sq_nonneg r))) (lt_trans hz hy)

/-- The two rays of the original logarithmic solution. -/
theorem log_no_test (a : Param) (f : Rn 4 → ℝ) (hf : ContDiffAt ℝ 2 f 0)
    (ht : f 0 = logProfile a 0) :
    ¬ (∀ᶠ y in 𝓝 (0 : Rn 4), logProfile a y ≤ f y) ∧
    ¬ (∀ᶠ y in 𝓝 (0 : Rn 4), f y ≤ logProfile a y) :=
  no_test_of_log_rays (logProfile_zero a) (logProfile_zero_deriv a)
    (log_ray_limits a).1 (log_ray_limits a).2 f hf ht

end FourDimensions.Internal
end
end

