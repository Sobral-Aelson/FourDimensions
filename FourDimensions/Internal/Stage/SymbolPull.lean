module

public import FourDimensions.Internal.Stage.SymbolRadial

/-! # Rank-one principal matrices on the lifted angular and periodic charts -/

public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace

namespace FourDimensions.Internal

variable {n : ℕ} {φ : Rn 4 → Rn n} {x : Rn 4} {a : Fin n → Fin n → Sym} {ζ : Rn n}

/-- Contraction with the coordinate covector in both derivative indices
gives the square of the pullback including the quadratic radial weight. -/
theorem principal_pullback
    (ha : ∀ i j w, form (a i j) w w =
      ‖x‖ ^ 2 * (fderiv ℝ φ x w i * fderiv ℝ φ x w j))
    (ζ : Rn n) (w : Rn 4) :
    form (∑ i, ∑ j, (ζ i * ζ j) • a i j) w w = (‖x‖ * ⟪ζ,fderiv ℝ φ x w⟫) ^ 2 := by
  change formCLM w w _ = _
  have he (i j) : formCLM w w (a i j) =
      ‖x‖ ^ 2 * (fderiv ℝ φ x w i * fderiv ℝ φ x w j) := ha i j w
  simp only [map_sum,map_smul,smul_eq_mul,he]
  rw [mul_pow,PiLp.inner_apply,sq (∑ i, _),Finset.sum_mul_sum]
  simp only [Real.inner_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The principal matrix on an angular chart is the dyad of the
nonzero tangent covector on the sphere. -/
theorem angular_rank (hx : x ≠ 0)
    (ha : ∀ i j w, form (a i j) w w =
      ‖x‖ ^ 2 * (fderiv ℝ φ x w i * fderiv ℝ φ x w j))
    (h : ∃ v : Rn 4, ⟪normalizedDir x,v⟫ = 0 ∧ v ≠ 0 ∧
      ∀ w, ⟪ζ,fderiv ℝ φ x w⟫ = ⟪v,fderiv ℝ normalizedDir x w⟫) :
    ∃ v : Rn 4, v ≠ 0 ∧
      ∀ w : Rn 4, form (∑ i, ∑ j, (ζ i * ζ j) • a i j) w w = ⟪v,w⟫ ^ 2 := by
  obtain ⟨v,ho,hv,hv'⟩ := h
  refine ⟨v,hv,fun w => ?_⟩
  rw [principal_pullback ha, hv' w, angular_covector hx ho]

/-- In a periodic chart a nonzero phase component gives a nonzero
radial part, independent of the angular component. -/
theorem phase_rank {ε : ℝ} (he : 0 < ε) (hx : x ≠ 0)
    (ha : ∀ i j w, form (a i j) w w =
      ‖x‖ ^ 2 * (fderiv ℝ φ x w i * fderiv ℝ φ x w j))
    (h : ∃ (s : ℝ) (v : Rn 4), ⟪normalizedDir x,v⟫ = 0 ∧ (s ≠ 0 ∨ v ≠ 0) ∧
      ∀ w, ⟪ζ,fderiv ℝ φ x w⟫ =
        s * fderiv ℝ (fun z : Rn 4 => ε * Real.log ‖z‖) x w + ⟪v,fderiv ℝ normalizedDir x w⟫) :
    ∃ v : Rn 4, v ≠ 0 ∧
      ∀ w : Rn 4, form (∑ i, ∑ j, (ζ i * ζ j) • a i j) w w = ⟪v,w⟫ ^ 2 := by
  obtain ⟨s,v,ho,hv,hv'⟩ := h
  refine ⟨_,(phase_covector he (normalizedDir_norm hx) ho hv).1,fun w => ?_⟩
  rw [principal_pullback ha, hv' w, radial_covector hx ho]

end FourDimensions.Internal
end
end
