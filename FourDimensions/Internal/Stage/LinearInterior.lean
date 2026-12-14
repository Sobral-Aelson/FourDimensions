module

public import FourDimensions.Internal.Stage.DirectionalGain
import FourDimensions.Internal.Stage.AbsorbCutoff
import FourDimensions.Internal.Stage.InteriorCutoff

/-! # Uniform scalar linear interior Schauder estimate -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace FourDimensions.Internal

variable {n : ℕ} {α : Ioo (0 : ℝ) 1} {x : Rn n} {r D N L δ S : ℝ}
attribute [local instance] hessGroup hessSpace


private theorem freeze_radius (α : Ioo (0 : ℝ) 1) {K : ℝ}
    (hr : 0 < r) (hK : 1 ≤ K) (L : ℝ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∀ d : ℝ, 0 ≤ d → d < s → L * d ^ α.val ≤ 1 / (8*K) := by
  have hp := zero_lt_one.trans_le hK
  have ht : ContinuousAt (fun d : ℝ => L * d ^ α.val) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr α.property.1.le))
  have h : L * (0 : ℝ) ^ α.val < 1 / (8*K) := by
    rw [Real.zero_rpow α.property.1.ne',mul_zero]
    positivity
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp (ht.preimage_mem_nhds (gt_mem_nhds h))
  refine ⟨min r s,lt_min hr hs,min_le_left _ _,fun d hd hds => ?_⟩
  have hd' : d ∈ ball (0 : ℝ) s := by
    rw [mem_ball,dist_zero_right,Real.norm_of_nonneg hd]
    exact hds.trans_le (min_le_right _ _)
  exact (show L * d ^ α.val < 1 / (8*K) from hs' hd').le

/-- The radius and the Hölder bound are fixed before all the coefficient
fields and solutions. Neither symmetry of the coefficients nor a global
Hölder Hessian bound is imposed. -/
theorem linear_interior_estimate (n : ℕ) : LinearInteriorEstimate n := by
  intro α x r l C hr hl hC
  obtain ⟨K,hK,hfreeze⟩ := uniform_freeze n α hl C
  let L := ‖frozenTraceCLM n‖ * C
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg (frozenTraceCLM n)) hC
  obtain ⟨s,hs,hsr,hsmall⟩ := freeze_radius α hr hK L
  obtain ⟨ρ,D,hρ,hρs,hD,hcut⟩ := interior_cutoff α x hs hC
  obtain ⟨Z,hZ,hab⟩ := absorb_cutoff α x hs hK hD hL
  refine ⟨ρ,Z,hρ,hρs.le.trans hsr,hZ,?_⟩
  intro A g q e J hq hh hlower he hb hd
  have hsub : ball x s ⊆ ball x r := ball_subset_ball hsr
  have hx := mem_ball_self hr (x := x)
  have hAx : ‖A x‖ ≤ C := by
    have h := hb x hx
    rw [Prod.norm_def,max_le_iff] at h
    exact (max_le_iff.mp h.1).1
  obtain ⟨b,k,hk,hkk,hb',hbk⟩ := hfreeze (A x) hAx (hlower x hx)
  have hvar (y) (hy : y ∈ ball x s) (z) (hz : z ∈ ball x s) :
      ‖frozenTrace (A y) - frozenTrace (A z)‖ ≤ L * dist y z ^ α.val := by
    have h := hd y (hsub hy) z (hsub hz)
    have hv : ‖A y - A z‖ ≤ C * ‖y-z‖ ^ α.val :=
      (max_le_iff.mp (max_le_iff.mp h).1).1
    rw [dist_eq_norm,mul_assoc]
    exact (frozenTrace_sub_le _ _).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg (frozenTraceCLM n)))
  have hnear (y) (hy : y ∈ ball x s) :
      ‖frozenTrace b - frozenTrace (A y)‖ ≤ 1 / (4*k) := by
    have hk' := zero_lt_one.trans_le hk
    rw [norm_sub_rev]
    have h := (hvar y hy x (mem_ball_self hs)).trans (hsmall _ dist_nonneg hy)
    have h' : 1 / (8*K) ≤ 1 / (8*k) := by gcongr
    refine (norm_sub_le_norm_sub_add_norm_sub _ (frozenTrace (A x)) _).trans
      ((add_le_add (h.trans h') hb').trans_eq ?_)
    ring
  obtain ⟨f,hf,hc,hsupp,hfq,hfα,hgrad,hv,hv'⟩ := hcut A g q (hq.mono hsub)
    (fun y hy => hh _ (hsub hy)) (fun y hy => he _ (hsub hy))
    (fun y hy => hb _ (hsub hy)) (fun y hy z hz => hd _ (hsub hy) _ (hsub hz))
  obtain ⟨h₀,h₁⟩ := hab b k hk hkk hbk (fun y => frozenTrace (A y)) hnear hvar
    f hf hc hsupp hfα hgrad hv (by
      intro y hy z hz
      rw [dist_eq_norm]
      exact hv' y hy z hz)
  have hid (y) (hy : y ∈ ball x ρ) :
      fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ q) y :=
    (hfq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)).fderiv.fderiv_eq
  refine ⟨fun y hy => ?_,fun y hy z hz => ?_⟩
  · rw [← hid y hy]
    exact h₀ y
  · rw [← hid y hy,← hid z hz,← dist_eq_norm y z]
    exact h₁ y z

end FourDimensions.Internal
end
end
