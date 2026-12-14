module

public import FourDimensions.Internal.Power.JetsHolder
public import FourDimensions.Internal.Application.Contact
public import FourDimensions.Internal.Viscosity.Comparison
public import FourDimensions.Statements.ViscosityBall

/-! # Sharpness and contact at the origin for Remark 4.3

The term involving the indefinite quadratic form determines the signs on
the two distinguished rays for small positive parameters. The radial
derivative on one ray rules out every larger exponent at the origin.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable (a : Param) (δ : Ioo (0 : ℝ) 1)

private theorem power_ray_signs :
    ∃ η : ℝ, 0 < η ∧ ∀ d : Ioo (0 : ℝ) 1, d.val < η →
      powerProfile a d (logRay 1) < 0 ∧ 0 < powerProfile a d (logRay (-1)) := by
  have ht : Tendsto (fun t : ℝ => a.val / t) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop a.property.1
  have h₁ := ht.eventually_gt_atTop (phiTotal a (logRay 1))
  have h₂ := ht.eventually_gt_atTop (-phiTotal a (logRay (-1)))
  obtain ⟨η, hη, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h₁.and h₂)
  refine ⟨η, hη, fun d hd => ?_⟩
  obtain ⟨hl, hr⟩ := h (show d.val ∈ Ioo 0 η from ⟨d.property.1, hd⟩)
  rw [power_identity, power_identity, logRay_unit (by norm_num : (1 : ℝ) ^ 2 = 1),
    logRay_unit (by norm_num : (-1 : ℝ) ^ 2 = 1), Real.one_rpow, B_logRay, B_logRay,
    one_mul, one_mul, mul_one, mul_neg_one]
  exact ⟨sub_neg.mpr hl, sub_pos.mpr (neg_lt.mp hr)⟩

private theorem power_ray_limits
    (hl : powerProfile a δ (logRay 1) < 0) (hr : 0 < powerProfile a δ (logRay (-1))) :
    Tendsto (fun r : ℝ => powerProfile a δ (r • logRay 1) / r ^ 2) (𝓝[>] 0) atBot ∧
    Tendsto (fun r : ℝ => powerProfile a δ (r • logRay (-1)) / r ^ 2) (𝓝[>] 0) atTop := by
  have h (v : Rn 4) : (fun r : ℝ => powerProfile a δ (r • v) / r ^ 2) =ᶠ[𝓝[>] 0]
      fun r => r ^ (-δ.val) * powerProfile a δ v := by
    filter_upwards [self_mem_nhdsWithin] with r hp
    have hp' : 0 < r := hp
    rw [power_smul a δ hp', sub_eq_add_neg (2 : ℝ), Real.rpow_add hp', Real.rpow_two,
      mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hp'.ne')]
  have ht := tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr δ.property.1)
  exact ⟨(ht.atTop_mul_const_of_neg hl).congr' (h _).symm,
    (ht.atTop_mul_const hr).congr' (h _).symm⟩

private theorem power_deriv_ne_zero {v : Rn 4} (hv : 0 < powerProfile a δ v) :
    0 < ‖fderiv ℝ (powerProfile a δ) v‖ := by
  have hd := ((power_C1 a δ).differentiable one_ne_zero v).hasFDerivAt
  have hw : HasDerivAt (fun r : ℝ => r ^ (2 - δ.val)) (2 - δ.val) 1 := by
    simpa only [Real.one_rpow, mul_one] using
      (Real.hasDerivAt_rpow_const (x := 1) (p := 2 - δ.val) (Or.inl one_ne_zero))
  have he := hd.apply_self_eq_smul_of_eventuallyEq hw (by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact power_smul a δ ht v)
  have hp : 0 < 2 - δ.val := sub_pos.mpr (δ.property.2.trans one_lt_two)
  apply norm_pos_iff.mpr
  intro h0
  rw [h0, zero_apply, smul_eq_mul] at he
  exact (mul_pos hp hv).ne he

private theorem power_sharp (hv : 0 < powerProfile a δ (logRay (-1))) :
    ∀ β : ℝ, 1 - δ.val < β → ∀ C : ℝ, 0 ≤ C → ∀ r : ℝ, 0 < r →
      ∃ x : Rn 4, 0 < ‖x‖ ∧ ‖x‖ < min r 1 ∧
        C * ‖x‖ ^ β < ‖fderiv ℝ (powerProfile a δ) x - fderiv ℝ (powerProfile a δ) 0‖ := by
  intro β hβ C _ r hr
  let v := logRay (-1)
  have hn : ‖v‖ = 1 := logRay_unit (by norm_num)
  have hlim := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hβ)).atTop_mul_const
    (power_deriv_ne_zero a δ hv)
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (min r 1) :=
    Ioo_mem_nhdsGT (lt_min hr zero_lt_one)
  obtain ⟨t, ⟨ht, ht'⟩, h⟩ := (hs.and (hlim.eventually_gt_atTop C)).exists
  have htv : ‖t • v‖ = t := by rw [norm_smul, hn, mul_one, Real.norm_of_nonneg ht.le]
  refine ⟨t • v, ht.trans_eq htv.symm, htv.trans_lt ht', ?_⟩
  rw [htv, (power_zero_deriv a δ).fderiv, sub_zero, power_deriv_smul a δ ht,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  have he := mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos ht β)
  rw [mul_right_comm _ _ (t ^ β), ← Real.rpow_add ht, sub_add_cancel] at he
  exact he

private theorem power_viscosity
    (hl : powerProfile a δ (logRay 1) < 0) (hr : 0 < powerProfile a δ (logRay (-1)))
    (F : Sym → ℝ) (he : elliptic F)
    (hz : ∀ x : Rn 4, x ≠ 0 → ‖x‖ < 1 → F (hessMatrix (powerProfile a δ) x) = 0) :
    viscosity_ball F (powerProfile a δ) := by
  refine ⟨(power_C1 a δ).continuous.continuousOn, ?_⟩
  intro x hx f hc ht
  refine ⟨_, hessMatrix_spec hc, ?_⟩
  by_cases h0 : x = 0
  · subst x
    obtain ⟨hb, ha⟩ := power_ray_limits a δ hl hr
    obtain ⟨hu, hd⟩ := no_test_of_log_rays (power_zero a δ) (power_zero_deriv a δ)
      hb ha f hc ht
    exact ⟨fun H => (hu H).elim, fun H => (hd H).elim⟩
  have hs : ContDiffAt ℝ 2 (powerProfile a δ) x := (power_smooth a δ x h0).of_le (by simp)
  have hp := hz x h0 (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  constructor
  · intro hu
    rw [← hp]
    apply elliptic_contact he hc hs
    filter_upwards [hu] with y hy
    simp only [Pi.sub_apply, ht, sub_self]
    exact sub_nonneg.mpr hy
  · intro hu
    rw [← hp]
    apply elliptic_contact he hs hc
    filter_upwards [hu] with y hy
    simp only [Pi.sub_apply, ht, sub_self]
    exact sub_nonneg.mpr hy

/-- For all sufficiently small positive parameters, the classical equation
on the punctured unit ball suffices. The Hölder exponent is sharp at zero. -/
theorem power_jets :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : Ioo (0 : ℝ) 1, δ.val < η →
      (∀ F : Sym → ℝ, elliptic F →
        (∀ x : Rn 4, x ≠ 0 → ‖x‖ < 1 → F (hessMatrix (powerProfile a δ) x) = 0) →
        viscosity_ball F (powerProfile a δ)) ∧
      ContDiffOn ℝ 1 (powerProfile a δ) (Metric.ball 0 1) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball (0 : Rn 4) 1, ∀ y ∈ Metric.ball (0 : Rn 4) 1,
        ‖fderiv ℝ (powerProfile a δ) x - fderiv ℝ (powerProfile a δ) y‖ ≤
          C * ‖x - y‖ ^ (1 - δ.val)) ∧
      (∀ β : ℝ, 1 - δ.val < β → ∀ C : ℝ, 0 ≤ C → ∀ r : ℝ, 0 < r →
        ∃ x : Rn 4, 0 < ‖x‖ ∧ ‖x‖ < min r 1 ∧
          C * ‖x‖ ^ β < ‖fderiv ℝ (powerProfile a δ) x - fderiv ℝ (powerProfile a δ) 0‖) := by
  obtain ⟨η, hη, h⟩ := power_ray_signs a
  refine ⟨η, hη, fun d hd => ?_⟩
  obtain ⟨hl, hr⟩ := h d hd
  obtain ⟨C, hc, hC⟩ := power_holder a d
  exact ⟨power_viscosity a d hl hr, (power_C1 a d).contDiffOn,
    ⟨C, hc, fun x _ y _ => hC x y⟩, power_sharp a d hr⟩

end FourDimensions.Internal
end
end
