module

public import FourDimensions.Internal.Stage.LocalPower
public import FourDimensions.Statements.Rn
import FourDimensions.Internal.Stage.LocalHolder

/-! # Interpolation and global Hölder bounds for localized Hessians -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace FourDimensions.Internal

variable {α : Ioo (0 : ℝ) 1} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bound a first derivative by a small multiple of its Hölder seminorm
and a multiple of the sup norm of the underlying function. -/
theorem derivative_interpolation {ε M N : ℝ} (he : 0 < ε) (hM : 0 ≤ M) (hN : 0 ≤ N)
    {g : E → F} (hg : Differentiable ℝ g) (hb : ∀ x, ‖g x‖ ≤ M)
    (hh : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ N * dist x y ^ α.val) (x : E) :
    ‖fderiv ℝ g x‖ ≤ ε * N + (2 / ε ^ α.val⁻¹) * M := by
  let r := ε ^ α.val⁻¹
  have hr : 0 < r := by unfold r; positivity
  have heq : r ^ α.val = ε := Real.rpow_inv_rpow he.le α.property.1.ne'
  have h (y : E) (hy : y ∈ closedBall x r) :
      ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ N * ε :=
    (hh y x).trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow dist_nonneg (mem_closedBall.mp hy) α.property.1.le).trans_eq heq) hN)
  change ‖fderiv ℝ g x‖ ≤ ε * N + (2 / r) * M
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) (fun v hv => ?_)
  let y := x + r • v
  have hy : y - x = r • v := add_sub_cancel_left x _
  have hd : ‖y - x‖ = r := by rw [hy,norm_smul,hv,Real.norm_of_nonneg hr.le,mul_one]
  have hm : y ∈ closedBall x r := mem_closedBall.mpr ((dist_eq_norm y x).trans hd).le
  have ht := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hg z) h (mem_closedBall_self hr.le) hm
  have hu := (norm_le_norm_add_norm_sub (g y - g x) (fderiv ℝ g x (y - x))).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (hb y) (hb x))) ht)
  rw [hd,hy,map_smul,norm_smul,Real.norm_of_nonneg hr.le] at hu
  apply (mul_le_mul_iff_right₀ hr).mp
  exact hu.trans_eq (by field_simp; ring)

/-- The constant is chosen before the field and its two bounds.
It applies to the full bilinear Hessian without a loss of exponent. -/
theorem hessian_interpolation (n : ℕ) (α : Ioo (0 : ℝ) 1) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M N : ℝ}, 0 ≤ M → 0 ≤ N → ∀ f : Rn n → ℝ,
      ContDiff ℝ 2 f → (∀ x, ‖fderiv ℝ f x‖ ≤ M) →
      (∀ x y, ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
        N * dist x y ^ α.val) →
      ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ε * N + C * M := by
  refine ⟨2 / ε ^ α.val⁻¹,by positivity,?_⟩
  intro M N hM hN f hf hb hh
  exact derivative_interpolation he hM hN
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) hb hh

omit [NormedSpace ℝ E] in
/-- Local two-point estimates for a compactly supported map globalize
on a proper space. A compact neighborhood of the support controls all
near pairs for which at least one value is nonzero. -/
theorem compact_localPower_bound [ProperSpace E] {g : E → F} (hc : HasCompactSupport g)
    (hh : ∀ x, LocalPower α g x) :
    ∃ N : ℝ, 0 ≤ N ∧ (∀ x, ‖g x‖ ≤ N) ∧
      ∀ x y, ‖g x - g y‖ ≤ N * dist x y ^ α.val := by
  let S := cthickening 1 (tsupport g)
  have hS : tsupport g ⊆ S := self_subset_cthickening _
  let : CompactSpace ↥S := isCompact_iff_compactSpace.mp hc.isCompact.cthickening
  have he : ∃ w : HolderSpace α ↥S F, ∀ x : ↥S, holderEval α F x w = g x.val := by
    apply exists_holder_of_local α (fun x : ↥S => g x.val)
    intro x
    obtain ⟨s,hs,K,hK,h⟩ := hh x.val
    refine ⟨Subtype.val ⁻¹' s,continuous_subtype_val.continuousAt.preimage_mem_nhds hs,
      K,hK,fun a ha b hb => ?_⟩
    rw [Subtype.dist_eq,dist_eq_norm]
    exact h a.val ha b.val hb
  obtain ⟨w,hw⟩ := he
  have hb (x : E) : ‖g x‖ ≤ ‖w‖ := by
    by_cases hx : x ∈ tsupport g
    · rw [← hw ⟨x,hS hx⟩]
      exact holderEval_bound w _
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact norm_nonneg _
  have hw' : ‖w‖ ≤ ‖w‖ + ‖w‖ := le_add_of_nonneg_right (norm_nonneg _)
  refine ⟨‖w‖ + ‖w‖,by positivity,fun x => (hb x).trans hw',fun x y => ?_⟩
  rcases le_total 1 (dist x y) with h | h
  · exact (norm_sub_le _ _).trans ((add_le_add (hb x) (hb y)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h α.property.1.le)))
  by_cases hm : x ∈ tsupport g ∨ y ∈ tsupport g
  · have hs : x ∈ S ∧ y ∈ S := by
      rcases hm with hx | hy
      · exact ⟨hS hx,mem_cthickening_of_dist_le y x 1 _ hx ((dist_comm y x).trans_le h)⟩
      · exact ⟨mem_cthickening_of_dist_le x y 1 _ hy h,hS hy⟩
    have hd := holderEval_sub w ⟨x,hs.1⟩ ⟨y,hs.2⟩
    rw [hw,hw,Subtype.dist_eq] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right hw' (by positivity))
  · rw [image_eq_zero_of_notMem_tsupport (not_or.mp hm).1,
      image_eq_zero_of_notMem_tsupport (not_or.mp hm).2,sub_self,norm_zero]
    positivity

/-- A compactly supported field with a locally Hölder Hessian admits a
global bound on the Hessian and its seminorm with the same exponent. -/
theorem compact_hessian_holder [ProperSpace E] {f : E → ℝ} (hc : HasCompactSupport f)
    (hh : ∀ x, LocalPower α (fderiv ℝ (fderiv ℝ f)) x) :
    ∃ N : ℝ, 0 ≤ N ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ N) ∧
      ∀ x y, ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
        N * dist x y ^ α.val :=
  compact_localPower_bound (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
    (g := fderiv ℝ (fderiv ℝ f)) ((hc.fderiv ℝ).fderiv ℝ) hh

end FourDimensions.Internal
end
end
