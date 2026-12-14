module

public import FourDimensions.Internal.Viscosity.Matrix

/-! # Second derivative comparison at contact points -/

public section
noncomputable section
set_option autoImplicit false
open Filter Topology

namespace FourDimensions.Internal

private lemma second_nonneg {f : ℝ → ℝ} {x : ℝ} (hm : IsLocalMin f x)
    (hc : ContinuousAt f x) : 0 ≤ deriv (deriv f) x := by
  by_contra! hn
  have hM := isLocalMax_of_deriv_deriv_neg hn hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hm, hM] with y hy hy'
    exact le_antisymm hy' hy
  have hzero := he.deriv.deriv_eq
  rw [deriv_const', deriv_const] at hzero
  exact hn.ne hzero

theorem psd_of_local_min {f : Rn 4 → ℝ} {x : Rn 4} {M : Sym}
    (hf : ContDiffAt ℝ 2 f x) (hM : has_hessian f x M) (h : IsLocalMin f x) : psd M := by
  intro v
  rw [← hM.2.2, hessian_on_line f x v hf]
  let l : ℝ → Rn 4 := fun t => x + t • v
  have he : l 0 = x := by simp [l]
  have ht : Tendsto l (𝓝 0) (𝓝 x) := by
    have hl : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [he] using (hl.tendsto 0)
  apply second_nonneg
  · change ∀ᶠ t : ℝ in 𝓝 0, f (l 0) ≤ f (l t)
    rw [he]
    exact ht.eventually h
  · change ContinuousAt (f ∘ l) 0
    rw [ContinuousAt, Function.comp_apply, he]
    exact hf.continuousAt.tendsto.comp ht

theorem elliptic_contact {F : Sym → ℝ} (he : elliptic F) {f g : Rn 4 → ℝ} {x : Rn 4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (h : IsLocalMin (f - g) x) :
    F (hessMatrix g x) ≤ F (hessMatrix f x) := by
  have hd : ContDiffAt ℝ 2 (f - g) x := hf.sub hg
  have hp := psd_of_local_min hd (hessMatrix_spec hd) h
  rw [sub_eq_add_neg f g, hessMatrix_add hf (show ContDiffAt ℝ 2 (-g) x from hg.neg), hessMatrix_neg, ← sub_eq_add_neg] at hp
  obtain ⟨l, _, hl, _, hle⟩ := he
  have hlo := (mul_nonneg hl.le (tr_nonneg _ hp)).trans (hle (hessMatrix g x) _ hp).1
  rw [add_sub_cancel] at hlo
  exact sub_nonneg.mp hlo

end FourDimensions.Internal

end
end
