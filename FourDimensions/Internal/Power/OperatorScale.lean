module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Positive cutoff and uniform scale estimates for Remark 4.3

When the matrix is fixed, the relevant dependence on the scale is
t ↦ t f(x/t). A constant tail gives a bound on its Lipschitz constant
independent of x. This avoids differentiating the rescaled operator.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace FourDimensions.Internal

/-- The cutoff equals the identity from one half onwards. It is constant
below one quarter and has a bounded first derivative. -/
theorem power_scale_cutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 < χ x) ∧
      (∀ x, 1 / 2 ≤ x → χ x = x) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖χ x - χ y‖ ≤ K * ‖x - y‖ := by
  let χ := fun x : ℝ => 1 / 4 + (x - 1 / 4) * Real.smoothTransition (4 * x - 1)
  have hm : ContDiff ℝ ∞ χ := contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hl (x : ℝ) (hx : x ≤ 1 / 4) : χ x = 1 / 4 := by
    have h : 4 * x - 1 ≤ 0 := by linarith only [hx]
    simp only [χ, Real.smoothTransition.zero_of_nonpos h, mul_zero, add_zero]
  have hr (x : ℝ) (hx : 1 / 2 ≤ x) : χ x = x := by
    have h : 1 ≤ 4 * x - 1 := by linarith only [hx]
    simp only [χ, Real.smoothTransition.one_of_one_le h, mul_one, add_sub_cancel]
  refine ⟨χ, hm, ?_, hr, ?_⟩
  · intro x
    rcases le_total x (1 / 4) with hx | hx
    · rw [hl x hx]
      norm_num
    exact add_pos_of_pos_of_nonneg (by norm_num)
      (mul_nonneg (sub_nonneg.mpr hx) (Real.smoothTransition.nonneg _))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ) / 4) (b := 1 / 2)).exists_bound_of_continuousOn
    (hm.continuous_fderiv (by simp)).continuousOn
  have hK := zero_le_one.trans (le_max_left (1 : ℝ) C)
  have hb (x : ℝ) (_ : x ∈ univ) : ‖fderiv ℝ χ x‖ ≤ max 1 C := by
    rcases lt_or_ge x (1 / 4) with hx | hx
    · have hh : χ =ᶠ[𝓝 x] fun _ => 1 / 4 := by
        filter_upwards [gt_mem_nhds hx] with y hy using hl y (le_of_lt hy)
      rw [hh.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
      exact hK
    rcases le_or_gt x (1 / 2) with hx' | hx'
    · exact (hC x ⟨hx,hx'⟩).trans (le_max_right _ _)
    have hh : χ =ᶠ[𝓝 x] fun y => y := by
      filter_upwards [lt_mem_nhds hx'] with y hy using hr y (le_of_lt hy)
    rw [hh.fderiv_eq, fderiv_fun_id]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_left _ _)
  exact ⟨_, hK, fun x y =>
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hm.differentiable (by simp) z) hb (mem_univ y) (mem_univ x)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma perspective_ordered {f : E → ℝ} {R k K : ℝ} (hR : 0 ≤ R)
    (hK : 0 ≤ K) (htail : ∀ y, R ≤ ‖y‖ → f y = k)
    (hzero : f 0 = 0) (hlip : ∀ x y, ‖f x - f y‖ ≤ K * ‖x - y‖)
    (x : E) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ‖t * f (t⁻¹ • x) - s * f (s⁻¹ • x)‖ ≤ (‖k‖ + 2 * K * R) * ‖t - s‖ := by
  have ht := hs.trans_le hst
  let y := t⁻¹ • x
  let z := s⁻¹ • x
  have hy : t • y = x := smul_inv_smul₀ ht.ne' _
  have hz : s • z = x := smul_inv_smul₀ hs.ne' _
  rcases le_total R ‖y‖ with h | h
  · have hz' : R ≤ ‖z‖ := by
      have he : t * ‖y‖ = s * ‖z‖ := by
        rw [← Real.norm_of_nonneg ht.le, ← Real.norm_of_nonneg hs.le, ← norm_smul,
          ← norm_smul, hy, hz]
      apply le_of_mul_le_mul_left _ hs
      exact (mul_le_mul hst h hR ht.le).trans_eq he
    rw [htail y h, htail z hz', ← sub_mul, norm_mul, mul_comm ‖t - s‖]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
  have hf : ‖f y‖ ≤ K * R := by
    have hh := hlip y 0
    rw [hzero, sub_zero, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left h hK)
  have hr : s * ‖y - z‖ = ‖t - s‖ * ‖y‖ := by
    calc
      _ = ‖s • (y - z)‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
      _ = ‖(s - t) • y‖ := by rw [smul_sub, sub_smul, hy, hz]
      _ = _ := by rw [norm_smul, norm_sub_rev s t]
  calc
    _ = ‖(t - s) * f y + s * (f y - f z)‖ := by
      change ‖t * f y - s * f z‖ = _
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    _ ≤ ‖(t - s) * f y‖ + ‖s * (f y - f z)‖ := norm_add_le _ _
    _ ≤ ‖t - s‖ * (K * R) + s * (K * ‖y - z‖) := by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hs.le]
      exact add_le_add (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hlip y z) hs.le)
    _ ≤ ‖t - s‖ * (K * R) + K * (‖t - s‖ * R) := by
      rw [mul_left_comm s K, hr]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h (norm_nonneg _)) hK) _
    _ = 2 * K * R * ‖t - s‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)

/-- A smooth correction with compact support in the parameter and space
variables gives uniform scale estimates for the whole perturbed family. -/
theorem power_scale_control [ProperSpace E] (g : E → ℝ) (hg : ContDiff ℝ ∞ g)
    (hg0 : g 0 = 0) (htail : ∃ R k : ℝ, 0 < R ∧ ∀ y, R ≤ ‖y‖ → g y = k)
    (e : ℝ × E → ℝ) (he : ContDiff ℝ ∞ e) (hs : HasCompactSupport e)
    (he0 : ∀ δ : ℝ, e (δ, 0) = 0) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      (∀ (δ : ℝ) (x y : E), ‖e (δ,x) - e (δ,y)‖ ≤ D * ‖x - y‖) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : E, ∀ t s : ℝ, 0 < t → 0 < s →
        let f := fun y => g y + δ * e (δ,y)
        ‖t * f (t⁻¹ • x) - s * f (s⁻¹ • x)‖ ≤ C * ‖t - s‖ := by
  obtain ⟨r, k, hr, hgt⟩ := htail
  have hc : HasCompactSupport (fun y => g y - k) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
    refine Function.support_subset_iff'.mpr ?_
    intro y hy
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact sub_eq_zero.mpr (hgt y hy.le)
  obtain ⟨A, hA⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc (hg.sub contDiff_const)
    (by simp)
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs he (by simp)
  have heL (δ : ℝ) (x y : E) : ‖e (δ,x) - e (δ,y)‖ ≤ D * ‖x - y‖ := by
    have hh := hD.norm_sub_le (δ,x) (δ,y)
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub] at hh
    simpa only [sub_self, norm_zero, max_eq_right (norm_nonneg _)] using hh
  obtain ⟨b, hb⟩ := hs.isCompact.isBounded.subset_closedBall 0
  let R := max r (b + 1)
  let K := (A : ℝ) + D
  have hR : 0 ≤ R := hr.le.trans (le_max_left _ _)
  have hK : 0 ≤ K := add_nonneg A.coe_nonneg D.coe_nonneg
  refine ⟨‖k‖ + 2 * K * R, D, by positivity, D.coe_nonneg, heL, ?_⟩
  intro δ hδ hδ' x t s ht hs'
  let f := fun y => g y + δ * e (δ,y)
  have htail' (y : E) (hy : R ≤ ‖y‖) : f y = k := by
    have hz : e (δ,y) = 0 := by
      by_contra hn
      have hmem := hb (subset_tsupport e (show (δ,y) ∈ Function.support e from hn))
      rw [mem_closedBall_zero_iff, Prod.norm_def] at hmem
      have h₁ := (le_max_right r (b + 1)).trans hy
      have h₂ := (le_max_right ‖δ‖ ‖y‖).trans hmem
      linarith only [h₁,h₂]
    simp only [f, hz, mul_zero, add_zero, hgt y ((le_max_left _ _).trans hy)]
  have hf : f 0 = 0 := by simp only [f, hg0, he0, mul_zero, add_zero]
  have hL (u v : E) : ‖f u - f v‖ ≤ K * ‖u - v‖ := by
    have hh := hA.norm_sub_le u v
    rw [sub_sub_sub_cancel_right] at hh
    change ‖g u + δ * e (δ,u) - (g v + δ * e (δ,v))‖ ≤ _
    rw [add_sub_add_comm, ← mul_sub, show K = (A : ℝ) + D from rfl, add_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul, Real.norm_of_nonneg hδ.le]
    exact add_le_add hh ((mul_le_of_le_one_left (norm_nonneg _) hδ').trans (heL δ u v))
  rcases le_total s t with h | h
  · exact perspective_ordered hR hK htail' hf hL x hs' h
  dsimp only
  rw [norm_sub_rev, norm_sub_rev t s]
  exact perspective_ordered hR hK htail' hf hL x ht h

end FourDimensions.Internal
end
end
