module

public import FourDimensions.Internal.Log.Symmetry
public import FourDimensions.Internal.Periodic.Separation

/-! # Comparison with zero for the logarithmic Hessian image

The orthogonal companion of x has projective distance √2 from x.
The two orders of this pair provide independent positive and negative
tests. In each order the unit tests at the companion pull back to the
same cone at x, with reversed Hessian sign.
-/

public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace FourDimensions.Internal

private lemma orthogonal_distance (x y : Sphere) (ho : ⟪x.val, y.val⟫ = 0) :
    projectiveDist x y = Real.sqrt 2 := by
  have hm : ‖x.val - y.val‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), norm_sub_sq_real, ho,
      x.property, y.property, Real.sq_sqrt (by norm_num)]
    norm_num
  have hp : ‖x.val + y.val‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), norm_add_sq_real, ho,
      x.property, y.property, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [projectiveDist, hm, hp, min_self]

private lemma test_bounds (a : Param) (x : Sphere) (v : Rn 4)
    (hv : v ∈ cone) (hn : ‖v‖ = 1) :
    diagH (logProfile a) x.val v ≤ supportMax Bspace (logImage a x) ∧
      -diagH (logProfile a) x.val v ≤ supportMax Bspace (-logImage a x) := by
  have hb (M : Sym) := form_le_support Bspace_trace M v hn (form_Bspace v hv)
  rw [← logImage_form, ← form_neg]
  exact ⟨hb _, hb _⟩

/-- The two orders of the orthogonal companion pair give the two quantitative
bounds in the proof of Theorem 1.1. -/
theorem log_zero_bounds (a : Param) {c : ℝ} (h : HessianEstimate a c) (x : Sphere) :
    c * a.val ^ (3 / 2 : ℝ) * Real.sqrt 2 ≤ 2 * supportMax Bspace (logImage a x) ∧
    c * a.val ^ (3 / 2 : ℝ) * Real.sqrt 2 ≤ 2 * supportMax Bspace (-logImage a x) := by
  obtain ⟨T, ho, hb, he⟩ := log_symmetry a
  let y : Sphere := ⟨T x.val, (T.norm_map _).trans x.property⟩
  have hxy := orthogonal_distance x y (ho x.val)
  have hyx := orthogonal_distance y x ((real_inner_comm _ _).trans (ho x.val))
  have hy (v : Rn 4) : diagH (logProfile a) y.val v =
      -diagH (logProfile a) x.val (T.symm v) := by
    have hv := he x.val (T.symm v) (unitPoint x).property
    rw [T.apply_symm_apply] at hv
    exact hv
  have hcone (v : Rn 4) (hv : v ∈ cone) : T.symm v ∈ cone := by
    have e := hb (T.symm v)
    change B v = 0 at hv
    rw [T.apply_symm_apply, hv, eq_neg_iff_add_eq_zero, zero_add] at e
    exact e
  have htest := (hessianEstimate_iff a c).mp h
  constructor
  · obtain ⟨v, hv, hn, hl⟩ := htest x y
    rw [hxy, hy] at hl
    have hu := (test_bounds a x v hv hn).1
    have hw := (test_bounds a x (T.symm v) (hcone v hv) ((T.symm.norm_map _).trans hn)).1
    linarith only [hl, hu, hw]
  · obtain ⟨v, hv, hn, hl⟩ := htest y x
    rw [hyx, hy] at hl
    have hu := (test_bounds a x v hv hn).2
    have hw := (test_bounds a x (T.symm v) (hcone v hv) ((T.symm.norm_map _).trans hn)).2
    linarith only [hl, hu, hw]

/-- The cone estimate supplies the support bounds for the logarithmic
Hessian family with translation space spanned by ℬ. -/
theorem log_separated (a : Param) {c : ℝ} (hc : 0 < c) (h : HessianEstimate a c) :
    (∃ C : ℝ, 0 < C ∧ ∀ x y : Sphere, C * projectiveDist x y ≤
      supportMax Bspace (logImage a x - logImage a y)) ∧
    ∀ x : Sphere, 0 < supportMax Bspace (logImage a x) ∧
      0 < supportMax Bspace (-logImage a x) := by
  have hp : 0 < c * a.val ^ (3 / 2 : ℝ) := mul_pos hc (Real.rpow_pos_of_pos a.property.1 _)
  refine ⟨⟨_, hp, ?_⟩, ?_⟩
  · intro x y
    obtain ⟨v, hv, hn, hl⟩ := (hessianEstimate_iff a c).mp h x y
    rw [diagH_sub_form (logImage_spec a x) (logImage_spec a y)] at hl
    exact hl.trans (form_le_support Bspace_trace _ v hn (form_Bspace v hv))
  · intro x
    obtain ⟨h₁, h₂⟩ := log_zero_bounds a h x
    have hz := mul_pos hp (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    exact ⟨by linarith only [h₁, hz], by linarith only [h₂, hz]⟩

end FourDimensions.Internal
end
end
