module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Two-point Hölder estimates on neighborhoods -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace FourDimensions.Internal

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {α : Ioo (0 : ℝ) 1}

/-- Both points vary in a common neighborhood, with one constant. -/
def LocalPower (α : Ioo (0 : ℝ) 1) (f : E → F) (x : E) : Prop :=
  ∃ s ∈ 𝓝 x, ∃ C : ℝ, 0 ≤ C ∧
    ∀ a ∈ s, ∀ b ∈ s, ‖f a - f b‖ ≤ C * ‖a - b‖ ^ α.val

theorem localPower_of_smooth (α : Ioo (0 : ℝ) 1) {f : E → F} (hf : ContDiffAt ℝ 1 f x) :
    LocalPower α f x := by
  obtain ⟨K,s,hs,hK⟩ := hf.exists_lipschitzOnWith
  refine ⟨s ∩ ball x (1 / 2), inter_mem hs (ball_mem_nhds x (by norm_num)),
    K,K.coe_nonneg,fun a ha b hb => ?_⟩
  have h₁ : dist a b ≤ 1 := (dist_triangle_right a b x).trans
    ((add_le_add (mem_ball.mp ha.2).le (mem_ball.mp hb.2).le).trans (by norm_num))
  rw [← dist_eq_norm, ← dist_eq_norm]
  refine (hK.dist_le_mul a ha.1 b hb.1).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h₁ α.property.1.le α.property.2.le

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem LocalPower.continuousAt {f : E → F} (hf : LocalPower α f x) : ContinuousAt f x := by
  obtain ⟨s,hs,C,_,h⟩ := hf
  have hlim : ContinuousAt (fun y => C * ‖y - x‖ ^ α.val) x :=
    continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).norm.rpow_const
      (Or.inr α.property.1.le))
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun y => C * ‖y - x‖ ^ α.val) (𝓝 x) (𝓝 0) from ?_)
  · filter_upwards [hs] with y hy
    rw [dist_eq_norm]
    exact h y hy x (mem_of_mem_nhds hs)
  · simpa only [sub_self, norm_zero, Real.zero_rpow α.property.1.ne', mul_zero] using hlim.tendsto

omit [NormedSpace ℝ F] in
theorem LocalPower.precomp {f : G → F} {g : E → G} (hf : LocalPower α f (g x))
    (hg : ContDiffAt ℝ 1 g x) : LocalPower α (f ∘ g) x := by
  obtain ⟨K,t,ht,hK⟩ := hg.exists_lipschitzOnWith
  obtain ⟨s,hs,C,hC,h⟩ := hf
  refine ⟨t ∩ g ⁻¹' s, inter_mem ht (hg.continuousAt.preimage_mem_nhds hs),
    C * K ^ α.val,by positivity,fun a ha b hb => ?_⟩
  have hp := Real.rpow_le_rpow dist_nonneg (hK.dist_le_mul a ha.1 b hb.1) α.property.1.le
  rw [Real.mul_rpow K.coe_nonneg dist_nonneg,dist_eq_norm,dist_eq_norm] at hp
  rw [mul_assoc]
  exact (h _ ha.2 _ hb.2).trans (mul_le_mul_of_nonneg_left hp hC)

omit [NormedSpace ℝ E] in
theorem LocalPower.postcomp {f : E → F} {g : F → G} (hf : LocalPower α f x)
    (hg : ContDiffAt ℝ 1 g (f x)) : LocalPower α (g ∘ f) x := by
  obtain ⟨K,t,ht,hK⟩ := hg.exists_lipschitzOnWith
  have hn := hf.continuousAt.preimage_mem_nhds ht
  obtain ⟨s,hs,C,hC,h⟩ := hf
  refine ⟨s ∩ f ⁻¹' t, inter_mem hs hn,K * C,by positivity,fun a ha b hb => ?_⟩
  have hp := hK.dist_le_mul (f a) ha.2 (f b) hb.2
  rw [dist_eq_norm,dist_eq_norm] at hp
  rw [mul_assoc]
  exact hp.trans (mul_le_mul_of_nonneg_left (h _ ha.1 _ hb.1) K.coe_nonneg)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem LocalPower.prodMk {f : E → F} {g : E → G} (hf : LocalPower α f x)
    (hg : LocalPower α g x) : LocalPower α (fun a => (f a,g a)) x := by
  obtain ⟨s,hs,C,hC,h⟩ := hf
  obtain ⟨t,ht,D,hD,k⟩ := hg
  refine ⟨s ∩ t,inter_mem hs ht,max C D,le_max_of_le_left hC,fun a ha b hb => ?_⟩
  rw [Prod.norm_def,max_mul_of_nonneg _ _ (by positivity)]
  exact max_le_max (h _ ha.1 _ hb.1) (k _ ha.2 _ hb.2)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem LocalPower.congr {f g : E → F} (hf : LocalPower α f x)
    (h : f =ᶠ[𝓝 x] g) : LocalPower α g x := by
  obtain ⟨s,hs,C,hC,k⟩ := hf
  refine ⟨s ∩ {z | f z = g z},inter_mem hs h,C,hC,fun a ha b hb => ?_⟩
  exact (show f a = g a from ha.2) ▸ (show f b = g b from hb.2) ▸ k _ ha.1 _ hb.1

end FourDimensions.Internal
end
end
