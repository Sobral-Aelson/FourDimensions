module

public import FourDimensions.Internal.Estimate.RescaledPair
public import FourDimensions.Internal.Estimate.ScaleLimits
public import FourDimensions.Internal.Estimate.Transport

/-! # A normalized pair and its Hessian estimate in the second chart

The maximum of the parameter scale and the two transverse radii simultaneously
normalizes the limit data and absorbs the factor a^(3/2) in the small secant.
-/

public section
noncomputable section
set_option autoImplicit false

namespace FourDimensions.Internal

private lemma bounded_parameter (p : ℝ × ℂ) (hs : |p.1| ≤ 2 * Real.pi)
    {r : ℝ} (hr : 0 < r) (hp : r * ‖p.2‖ ≤ r) :
    ‖p‖ ≤ 2 * Real.pi := by
  have hb : ‖p.2‖ ≤ 1 := le_of_mul_le_mul_left (hp.trans_eq (mul_one r).symm) hr
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact max_le hs (hb.trans (by linarith only [Real.pi_gt_three]))

private lemma normalized_pair (a : Param) (ρ : Scale a) (p q : ℝ × ℂ)
    (h : ρ.val = max (Real.sqrt a.val) (max (ρ.val * ‖p.2‖) (ρ.val * ‖q.2‖))) :
    max (Real.sqrt (a.val / ρ.val ^ 2)) (max ‖p.2‖ ‖q.2‖) = 1 := by
  have hr : 0 < ρ.val := (Real.sqrt_pos.mpr a.property.1).trans_le ρ.property.1
  apply mul_left_cancel₀ hr.ne'
  rw [mul_max_of_nonneg _ _ hr.le, mul_max_of_nonneg _ _ hr.le,
    Real.sqrt_div a.property.1.le, Real.sqrt_sq hr.le, mul_div_cancel₀ _ hr.ne', mul_one]
  exact h.symm

private lemma transported_secant (T : Rn 4 ≃ₗᵢ[ℝ] Rn 4) (hB : ∀ v, B (T v) = B v)
    (a : Param) (he : ∀ v, logProfile a v = rotatedLog a (T v))
    (x y : Sphere) (ε : ℝ) (hε : 0 < ε)
    (hs : ∀ v ∈ cone, diagH (logProfile a) x.val v - diagH (logProfile a) y.val v ≤
      ε * a.val ^ (3 / 2 : ℝ) * projectiveDist x y * ‖v‖ ^ 2)
    (ρ : Scale a) (p q : ℝ × ℂ) (hd : projectiveDist x y ≤ 10 * ‖p - q‖)
    {c d : ℝ} (hc : c ≠ 0) (hd' : d ≠ 0)
    (hp : scaleLinear ρ.val (chartLift p) = c • T x.val)
    (hq : scaleLinear ρ.val (chartLift q) = d • T y.val) :
    ∀ v ∈ cone, diagH (rescaled a ρ) (chartLift p) v - diagH (rescaled a ρ) (chartLift q) v ≤
      (10 * ε) * ‖v‖ ^ 2 * ‖p - q‖ := by
  intro v hv
  have hr : 0 < ρ.val := (Real.sqrt_pos.mpr a.property.1).trans_le ρ.property.1
  let u := T.symm (scaleLinear ρ.val v)
  have hu : u ∈ cone := by
    change B (T.symm (scaleLinear ρ.val v)) = 0
    rw [← hB, T.apply_symm_apply]
    exact scaleLinear_cone _ v hv
  have hn : ‖u‖ ≤ ‖v‖ :=
    (T.symm.norm_map _).le.trans (scaleLinear_norm_le ⟨hr.le, ρ.property.2⟩ v)
  rw [transport_diagH T hB a he ρ _ _ (unitPoint x).property hc hp v hv,
    transport_diagH T hB a he ρ _ _ (unitPoint y).property hd' hq v hv,
    ← sub_div, sub_sub_sub_cancel_right, div_le_iff₀ (pow_pos hr 3)]
  apply (hs u hu).trans
  calc
    _ ≤ ε * ρ.val ^ 3 * (10 * ‖p - q‖) * ‖v‖ ^ 2 := by
      have ha := a.property.1
      have hpow := rpow_scale a ρ
      gcongr
      exact le_min (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

/-- Move a projectively distinct pair to the bounded parameter domain at
the maximum transverse scale. The subtracted quadratic cancels between
the two Hessians, preserving the small secant estimate after rescaling. -/
theorem blowup_pair (T : Rn 4 ≃ₗᵢ[ℝ] Rn 4) (hB : ∀ v, B (T v) = B v)
    (a : Param) (he : ∀ v, logProfile a v = rotatedLog a (T v))
    (x y : Sphere) (hd : 0 < projectiveDist x y)
    (hx : xi (T x.val) ≠ 0) (hy : xi (T y.val) ≠ 0)
    (h1 : ‖wCoord (T x.val)‖ ≤ 1) (h2 : ‖wCoord (T y.val)‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε)
    (hs : ∀ v ∈ cone, diagH (logProfile a) x.val v - diagH (logProfile a) y.val v ≤
      ε * a.val ^ (3 / 2 : ℝ) * projectiveDist x y * ‖v‖ ^ 2) :
    ∃ (ρ : Scale a) (p q : ℝ × ℂ),
      ρ.val = max (Real.sqrt a.val) (max ‖wCoord (T x.val)‖ ‖wCoord (T y.val)‖) ∧
      ‖p‖ ≤ 2 * Real.pi ∧ ‖q‖ ≤ 2 * Real.pi ∧ |p.1 - q.1| ≤ Real.pi / 2 ∧
      p ≠ q ∧ max (Real.sqrt (a.val / ρ.val ^ 2)) (max ‖p.2‖ ‖q.2‖) = 1 ∧
      ∀ v ∈ cone, diagH (rescaled a ρ) (chartLift p) v - diagH (rescaled a ρ) (chartLift q) v ≤
        (10 * ε) * ‖v‖ ^ 2 * ‖p - q‖ := by
  let x' : Sphere := ⟨T x.val, (T.norm_map _).trans x.property⟩
  let y' : Sphere := ⟨T y.val, (T.norm_map _).trans y.property⟩
  have heq : projectiveDist x' y' = projectiveDist x y := by
    change min ‖T x.val - T y.val‖ ‖T x.val + T y.val‖ = _
    rw [← map_sub, ← map_add, T.norm_map, T.norm_map]
    rfl
  have ha : Real.sqrt a.val ≤ 1 := by
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using a.property.2.le⟩
  let ρ : Scale a := ⟨max (Real.sqrt a.val) (max ‖wCoord (T x.val)‖ ‖wCoord (T y.val)‖),
    le_max_left _ _, max_le ha (max_le h1 h2)⟩
  have hr : 0 < ρ.val := (Real.sqrt_pos.mpr a.property.1).trans_le ρ.property.1
  have hx' : ‖wCoord x'.val‖ ≤ ρ.val := (le_max_left _ _).trans (le_max_right _ _)
  have hy' : ‖wCoord y'.val‖ ≤ ρ.val := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨p, q, hp, hq, hgap, hu, hv, ⟨c, hc, hpc⟩, ⟨d, hd', hqd⟩, hl⟩ :=
    rescaled_pair x' y' hx hy ρ.val hr ρ.property.2 hx' hy'
  rw [heq] at hl
  refine ⟨ρ, p, q, rfl, bounded_parameter p hp hr (hu.le.trans hx'),
    bounded_parameter q hq hr (hv.le.trans hy'), hgap, ?_, normalized_pair a ρ p q ?_,
    transported_secant T hB a he x y ε hε hs ρ p q hl hc hd' hpc hqd⟩
  · intro h
    rw [h, sub_self, norm_zero, mul_zero] at hl
    exact hd.not_ge hl
  · rw [hu, hv]

end FourDimensions.Internal
end
end
