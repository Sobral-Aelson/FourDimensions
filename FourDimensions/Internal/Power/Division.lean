module

public import FourDimensions.Internal.Power.Integral
public import FourDimensions.Statements.Rn

/-! # A smooth divided difference in the parameter -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

open Metric
open scoped Interval

private abbrev D := ℝ × Rn 4

private def alongSegment (f : D → ℝ) (p : D × ℝ) : ℝ :=
  fderiv ℝ f (p.2 * p.1.1, p.1.2) (1,0)

private theorem segment_smooth {f : D → ℝ} (p : D) (t : ℝ)
    (hf : ContDiffAt ℝ ∞ f (t * p.1,p.2)) :
    ContDiffAt ℝ ∞ (alongSegment f) (p,t) := by
  have ht : ContDiffAt ℝ ∞ (fun z : D × ℝ => (z.2 * z.1.1,z.1.2)) (p,t) := by fun_prop
  exact ((hf.fderiv_right (m := ∞) (by simp)).comp (p,t) ht).clm_apply contDiffAt_const

/-- Divided difference in the first variable with its derivative at zero. -/
def parameterSlope (f : ℝ × Rn 4 → ℝ) (p : ℝ × Rn 4) : ℝ :=
  if p.1 = 0 then fderiv ℝ f p (1,0) else (f p - f (0,p.2)) / p.1

private theorem slope_integral {f : D → ℝ} (p : D)
    (hf : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ ∞ f (t * p.1,p.2)) :
    parameterSlope f p = ∫ t in (0:ℝ)..1, alongSegment f (p,t) := by
  rcases p with ⟨d,x⟩
  by_cases hd : d = 0
  · subst d
    simp [parameterSlope, alongSegment]
  have hc : ContinuousOn (fun t => alongSegment f ((d,x),t)) (uIcc (0:ℝ) 1) := by
    intro t ht
    exact ((segment_smooth (d,x) t (hf t ht)).continuousAt.comp
      (f := fun u => ((d,x),u)) (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have he (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun u => f (u*d,x)) (d * alongSegment f ((d,x),t)) t := by
    have hl : HasDerivAt (fun u => (u*d,x)) (d • ((1,0) : D)) t := by
      simpa using ((hasDerivAt_id' t).mul_const d).prodMk (hasDerivAt_const t x)
    have hh := ((hf t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t hl
    rw [map_smul, smul_eq_mul] at hh
    exact hh
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt he (continuousOn_const.mul hc).intervalIntegrable
  rw [intervalIntegral.integral_const_mul, one_mul, zero_mul] at H
  simp only [parameterSlope, ite_eq_right hd]
  exact (div_eq_iff hd).mpr (H.symm.trans (mul_comm _ _))

/-- The formula is smooth jointly in parameter and position, including at zero. -/
theorem parameterSlope_smooth {f : ℝ × Rn 4 → ℝ} {x : Rn 4}
    (hf : ∀ᶠ p in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ f p) :
    ∀ᶠ p in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ (parameterSlope f) p := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hf
  let U := ball ((0:ℝ),x) r
  have hall (p : D) (hp : p ∈ U) (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      ContDiffAt ℝ ∞ f (t * p.1,p.2) := by
    apply hs
    rw [uIcc_of_le zero_le_one] at ht
    change dist p ((0:ℝ),x) < r at hp
    rw [Prod.dist_eq, dist_zero_right] at hp
    rw [mem_ball, Prod.dist_eq, dist_zero_right, norm_mul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (max_le_max (mul_le_of_le_one_left (norm_nonneg _) ht.2) le_rfl) hp
  have hi := smooth_segment_integral (f := alongSegment f) (s := U) isOpen_ball
    (fun p hp t ht => segment_smooth p t (hall p hp t ht))
  have hq : ContDiffOn ℝ ∞ (parameterSlope f) U :=
    hi.congr (fun p hp => slope_integral p (hall p hp))
  filter_upwards [ball_mem_nhds ((0:ℝ),x) hr] with p hp
  exact hq.contDiffAt (isOpen_ball.mem_nhds hp)

end FourDimensions.Internal
end
end
