module

public import FourDimensions.Internal.Rational.HolderSpace

/-! # A mean value argument in the full Hölder norm -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open Metric
open scoped ENNReal

variable {P X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {α : Ioo (0 : ℝ) 1}
  {G : P → HolderSpace α X F} {D : P → P →L[ℝ] HolderSpace α X F}

/-- All entries of a compatible array can be differentiated by testing
only the values. The denominators are independent of the parameter. -/
theorem holder_entry_deriv (h : ∀ p x, HasFDerivAt (fun v => holderEval α F x (G v))
    ((holderEval α F x).comp (D p)) p) (i : X ⊕ X × X) :
    ∃ e : HolderSpace α X F →L[ℝ] F, (∀ u, e u = u.val i) ∧
      ∀ p, HasFDerivAt (fun v => e (G v)) (e.comp (D p)) p := by
  rcases i with x | ⟨x,y⟩
  · exact ⟨holderEval α F x, fun _ => rfl, fun p => h p x⟩
  let c := (dist x y ^ α.val)⁻¹
  let e := c • (holderEval α F x - holderEval α F y)
  refine ⟨e,fun u => (u.property x y).symm,?_⟩
  intro p
  have hd := ((h p x).sub (h p y)).const_smul c
  exact hd

/-- Mean value bound into the full Hölder norm from the pointwise
derivative and a uniform operator bound in that same norm. -/
theorem holder_mean_value (h : ∀ p x, HasFDerivAt (fun v => holderEval α F x (G v))
    ((holderEval α F x).comp (D p)) p) {s : Set P} (hs : Convex ℝ s)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ p ∈ s, ‖D p‖ ≤ C)
    {a b : P} (ha : a ∈ s) (hb' : b ∈ s) : ‖G b - G a‖ ≤ C * ‖b-a‖ := by
  apply lp.norm_le_of_forall_le (f := (G b - G a).val) (by positivity)
  intro i
  obtain ⟨e,he,hd⟩ := holder_entry_deriv h i
  have hm (p) (hp : p ∈ s) : ‖e.comp (D p)‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro w
    rw [ContinuousLinearMap.comp_apply, he]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (D p w).val i).trans
      (((D p).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hb p hp) (norm_nonneg _)))
  rw [← he, map_sub]
  exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun p _ => (hd p).hasFDerivWithinAt) hm ha hb'

/-- Continuous dependence of the derivative in the Hölder operator norm
allows differentiation in the Hölder space itself. -/
theorem holder_fderiv (h : ∀ p x, HasFDerivAt (fun v => holderEval α F x (G v))
    ((holderEval α F x).comp (D p)) p) {a : P} (hc : ContinuousAt D a) :
    HasFDerivAt G (D a) a := by
  let H := fun v => G v - D a v
  let A := fun p => D p - D a
  have hh (p x) : HasFDerivAt (fun v => holderEval α F x (H v))
      ((holderEval α F x).comp (A p)) p := by
    simp only [H, map_sub]
    exact (h p x).sub ((holderEval α F x).comp (D a)).hasFDerivAt
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hpos
  obtain ⟨r,hr,hd⟩ := (Metric.continuousAt_iff (f := D) (a := a)).mp hc c hpos
  have hb (p) (hp : p ∈ ball a r) : ‖A p‖ ≤ c := by
    change ‖D p - D a‖ ≤ c
    exact (dist_eq_norm (D p) (D a)).symm.le.trans (hd hp).le
  filter_upwards [ball_mem_nhds a hr] with b hb'
  have hm := holder_mean_value hh (convex_ball a r) hpos.le hb (mem_ball_self hr) hb'
  change ‖G b - G a - D a (b-a)‖ ≤ c * ‖b-a‖
  rw [map_sub, sub_sub_sub_comm]
  exact hm

end FourDimensions.Internal
end
end

