module

public import FourDimensions.Internal.Stage.SymbolPull

/-! # Cotangent representations from surjective chart differentials -/

public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace

namespace FourDimensions.Internal

variable {n : ℕ} {φ : Rn 4 → Rn n} {x : Rn 4} {a : Fin n → Fin n → Sym} {ζ : Rn n}

/-- The transpose of a surjective differential takes nonzero covectors to
nonzero covectors. Represent the pulled-back functional after multiplying
by the radius. -/
theorem section_covector (hx : x ≠ 0) (hs : Function.Surjective (fderiv ℝ φ x))
    (hz : ζ ≠ 0) :
    ∃ u : Rn 4, u ≠ 0 ∧ ∀ w : Rn 4, ‖x‖ * ⟪ζ,fderiv ℝ φ x w⟫ = ⟪u,w⟫ := by
  let l := ‖x‖ • (innerSL ℝ ζ).comp (fderiv ℝ φ x)
  let u := (InnerProductSpace.toDual ℝ (Rn 4)).symm l
  have h (w) : ‖x‖ * ⟪ζ,fderiv ℝ φ x w⟫ = ⟪u,w⟫ :=
    (InnerProductSpace.toDual_symm_apply (y := l) (x := w)).symm
  refine ⟨u,?_,h⟩
  intro hu
  obtain ⟨w,hw⟩ := hs ζ
  have hm := h w
  rw [hw,real_inner_self_eq_norm_sq,hu,inner_zero_left] at hm
  exact (mul_pos (norm_pos_iff.mpr hx) (sq_pos_of_pos (norm_pos_iff.mpr hz))).ne' hm

/-- The angular projection annihilates the radial vector. Its pulled-back
covectors are therefore tangential. -/
theorem angular_section_rank (hx : x ≠ 0)
    (ha : ∀ i j w, form (a i j) w w =
      ‖x‖ ^ 2 * (fderiv ℝ φ x w i * fderiv ℝ φ x w j))
    (hs : Function.Surjective (fderiv ℝ φ x)) (hz : ζ ≠ 0)
    (hzero : fderiv ℝ φ x x = 0) :
    ∃ v : Rn 4, v ≠ 0 ∧
      ∀ w : Rn 4, form (∑ i, ∑ j, (ζ i * ζ j) • a i j) w w = ⟪v,w⟫ ^ 2 := by
  obtain ⟨u,hu,he⟩ := section_covector hx hs hz
  have ho : ⟪normalizedDir x,u⟫ = 0 := by
    rw [normalizedDir, real_inner_smul_left, real_inner_comm u x,
      ← he x, hzero, inner_zero_right, mul_zero, mul_zero]
  apply angular_rank hx ha
  refine ⟨u,ho,hu,fun w => ?_⟩
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hx) ((he w).trans (angular_covector hx ho w).symm)

/-- Decompose the nonzero covector into its radial component with phase
coefficient s and its tangential component. Positive frequency allows
every radial component to be represented this way. -/
theorem phase_section_rank {ε : ℝ} (he : 0 < ε) (hx : x ≠ 0)
    (ha : ∀ i j w, form (a i j) w w =
      ‖x‖ ^ 2 * (fderiv ℝ φ x w i * fderiv ℝ φ x w j))
    (hs : Function.Surjective (fderiv ℝ φ x)) (hz : ζ ≠ 0) :
    ∃ v : Rn 4, v ≠ 0 ∧
      ∀ w : Rn 4, form (∑ i, ∑ j, (ζ i * ζ j) • a i j) w w = ⟪v,w⟫ ^ 2 := by
  obtain ⟨u,hu,h⟩ := section_covector hx hs hz
  let s := ⟪normalizedDir x,u⟫ / ε
  let v := u - (ε*s) • normalizedDir x
  have hc : ε * s = ⟪normalizedDir x,u⟫ := mul_div_cancel₀ _ he.ne'
  have ho : ⟪normalizedDir x,v⟫ = 0 := by
    unfold v
    rw [inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, normalizedDir_norm hx, one_pow, mul_one, hc, sub_self]
  have hv : (ε*s) • normalizedDir x + v = u := add_sub_cancel _ _
  have hn : s ≠ 0 ∨ v ≠ 0 := by
    by_cases hs' : s = 0
    · right
      intro hv'
      apply hu
      rw [← hv,hs',hv',mul_zero,zero_smul,add_zero]
    exact Or.inl hs'
  apply phase_rank he hx ha
  refine ⟨s,v,ho,hn,fun w => ?_⟩
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hx)
  rw [h w,radial_covector hx ho w,hv]

end FourDimensions.Internal
end
end
