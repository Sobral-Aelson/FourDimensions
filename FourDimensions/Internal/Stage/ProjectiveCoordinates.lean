module

public import FourDimensions.Statements.Sphere

/-! # Smooth projective coordinates on the complement of a hyperplane -/

public section
noncomputable section
set_option autoImplicit false
open Module
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

/-- Intersect a line with the affine hyperplane of height one along `u`
and use orthonormal coordinates on its translate through the origin.
Normalizing this intersection gives a smooth choice of unit representative. -/
theorem projective_coordinates (u : Sphere) :
    ∃ (σ : Rn 3 → Rn 4) (φ : Rn 4 → Rn 3), ContDiff ℝ ∞ σ ∧
      (∀ y, ‖σ y‖ = 1 ∧ ⟪u.val, σ y⟫ ≠ 0 ∧ φ (σ y) = y) ∧
      (∀ x : Rn 4, ⟪u.val, x⟫ ≠ 0 → ContDiffAt ℝ ∞ φ x ∧
        ∀ c : ℝ, c ≠ 0 → φ (c • x) = φ x) ∧
      (∀ x : Sphere, ⟪u.val, x.val⟫ ≠ 0 → σ (φ x.val) = x.val ∨ σ (φ x.val) = -x.val) := by
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (u.property.trans_ne one_ne_zero)
  have : Fact (finrank ℝ (Rn 4) = 3 + 1) := ⟨by simp [Rn]⟩
  let A : (ℝ ∙ u.val)ᗮ ≃ₗᵢ[ℝ] Rn 3 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3 hu).repr
  let P := (ℝ ∙ u.val)ᗮ.orthogonalProjectionOnto
  let T := fun y : Rn 3 => u.val + (A.symm y).val
  let φ := fun x : Rn 4 => ⟪u.val, x⟫⁻¹ • A (P x)
  have height (y : Rn 3) : ⟪u.val, T y⟫ = 1 := by
    have hy : ⟪u.val, (A.symm y).val⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (A.symm y).property
    unfold T
    rw [inner_add_right, hy, add_zero, real_inner_self_eq_norm_mul_norm, u.property, one_mul]
  have hT (y : Rn 3) : T y ≠ 0 := by
    intro h
    have he := height y
    rw [h, inner_zero_right] at he
    exact zero_ne_one he
  have scale (x : Rn 4) (c : ℝ) (hc : c ≠ 0) : φ (c • x) = φ x := by
    unfold φ
    rw [real_inner_smul_right, map_smul, map_smul, mul_inv_rev, mul_smul, inv_smul_smul₀ hc]
  refine ⟨fun y => NormedSpace.normalize (T y), φ, ?_, ?_, ?_, ?_⟩
  · have hs : ContDiff ℝ ∞ T :=
      contDiff_const.add ((ℝ ∙ u.val)ᗮ.subtypeL.contDiff.comp A.symm.contDiff)
    exact ((hs.norm ℝ hT).inv (fun y => norm_ne_zero_iff.mpr (hT y))).smul hs
  · intro y
    dsimp only
    have hn := inv_ne_zero (norm_ne_zero_iff.mpr (hT y))
    refine ⟨NormedSpace.norm_normalize (hT y), ?_, ?_⟩
    · rw [NormedSpace.normalize, real_inner_smul_right, height, mul_one]
      exact hn
    · rw [NormedSpace.normalize, scale _ _ hn]
      unfold φ
      rw [height, inv_one, one_smul]
      unfold T P
      rw [map_add, Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
        zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, A.apply_symm_apply]
  · intro x hx
    refine ⟨?_, scale x⟩
    exact ((innerSL ℝ u.val).contDiff.contDiffAt.inv hx).smul
      (A.contDiff.comp P.contDiff).contDiffAt
  · intro x hx
    have split : ⟪u.val, x.val⟫ • u.val + (P x.val).val = x.val := by
      rw [← Submodule.starProjection_unit_singleton ℝ u.property]
      exact (ℝ ∙ u.val).starProjection_add_starProjection_orthogonal x.val
    have hrep : T (φ x.val) = ⟪u.val, x.val⟫⁻¹ • x.val := by
      unfold T φ
      rw [map_smul, A.symm_apply_apply, Submodule.coe_smul]
      simpa only [smul_add, inv_smul_smul₀ hx] using
        congrArg (fun v : Rn 4 => ⟪u.val, x.val⟫⁻¹ • v) split
    dsimp only
    rw [hrep]
    have hunit := NormedSpace.normalize_eq_self_of_norm_eq_one x.property
    rcases lt_or_gt_of_ne (inv_ne_zero hx) with hneg | hpos
    · exact Or.inr ((NormedSpace.normalize_smul_of_neg hneg _).trans (congrArg Neg.neg hunit))
    · exact Or.inl ((NormedSpace.normalize_smul_of_pos hpos _).trans hunit)

end FourDimensions.Internal
end
end
