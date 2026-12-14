module

public import FourDimensions.Internal.Stage.RotationModel

/-! # Coordinate rotations for the derivative of normalization

The derivative is tangent because the squared norm is locally constant.
Expand its plane generator in a fixed orthonormal basis, dividing each
coordinate rotation by two to make it admissible in the rotation norm.
-/

public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem normalize_smooth {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ NormedSpace.normalize x :=
  ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

private theorem normalize_tangent {x : E} (hx : x ≠ 0) (v : E) :
    ⟪NormedSpace.normalize x, fderiv ℝ NormedSpace.normalize x v⟫ = 0 := by
  have hd := ((normalize_smooth hx).differentiableAt (by simp)).hasFDerivAt.norm_sq
  have he : (fun _ : E => (1 : ℝ)) =ᶠ[𝓝 x] (fun y => ‖NormedSpace.normalize y‖ ^ 2) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [NormedSpace.norm_normalize hy, one_pow]
  have hz := (hd.congr_of_eventuallyEq he).unique (hasFDerivAt_const 1 x)
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L v) hz
  simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, zero_apply, ← two_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left two_ne_zero

private theorem sum_planes {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (u v z : E) :
    (∑ i, ∑ j, ⟪b i,u⟫ • ⟪b j,v⟫ • planeGenerator (b i) (b j) z) =
      planeGenerator u v z := by
  have right (a w : E) :
      (∑ j, ⟪b j,w⟫ • planeGenerator a (b j) z) = planeGenerator a w z := by
    let T := ⟪a,z⟫ • ContinuousLinearMap.id ℝ E - (innerSL ℝ z).smulRight a
    have hT (y : E) : planeGenerator a y z = T y := by
      change ⟪a,z⟫ • y - ⟪y,z⟫ • a = ⟪a,z⟫ • y - ⟪z,y⟫ • a
      rw [real_inner_comm y z]
    simp_rw [hT]
    simpa only [map_sum, map_smul] using congrArg T (b.sum_repr' w)
  have flip (a w : E) : -planeGenerator a w z = planeGenerator w a z := by
    change -(⟪a,z⟫ • w - ⟪w,z⟫ • a) = ⟪w,z⟫ • a - ⟪a,z⟫ • w
    rw [neg_sub]
  simp_rw [← Finset.smul_sum, right]
  rw [← neg_inj, ← Finset.sum_neg_distrib]
  simpa only [← smul_neg, flip] using right v u

/-- A fixed finite family of skew contractions spans every differential of
normalization. The coefficients are smooth covectors on the punctured space. -/
theorem exists_rotation_frame (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → E →L[ℝ] E) (c : ι → E → E →L[ℝ] ℝ),
      (∀ i, admissibleWord [A i]) ∧ (∀ i, ∀ x ≠ 0, ContDiffAt ℝ ∞ (c i) x) ∧
      ∀ x : E, x ≠ 0 → ∀ v : E, fderiv ℝ NormedSpace.normalize x v =
        ∑ i, c i x v • A i (NormedSpace.normalize x) := by
  let I := Fin (Module.finrank ℝ E)
  let b := stdOrthonormalBasis ℝ E
  let A (i : I × I) := (2 : ℝ)⁻¹ • planeGenerator (b i.1) (b i.2)
  let c (i : I × I) (x : E) : E →L[ℝ] ℝ :=
    (2 * ⟪b i.1,NormedSpace.normalize x⟫) • (innerSL ℝ (b i.2)).comp (fderiv ℝ NormedSpace.normalize x)
  refine ⟨I × I, inferInstance, A, c, ?_, ?_, ?_⟩
  · intro i B hB
    obtain rfl := List.mem_singleton.mp hB
    unfold A
    constructor
    · intro z
      rw [smul_apply, real_inner_smul_right, planeGenerator_skew, mul_zero]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by norm_num)]
      simpa only [b.norm_eq_one, mul_one] using planeGenerator_norm (b i.1) (b i.2)
  · intro i x hx
    have h := normalize_smooth hx
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ NormedSpace.normalize) x := h.fderiv_right (by simp)
    exact (contDiffAt_const.mul (contDiffAt_const.inner ℝ h)).smul
      (contDiffAt_const.clm_comp hd)
  · intro x hx v
    let u := NormedSpace.normalize x
    let w := fderiv ℝ NormedSpace.normalize x v
    have ht : planeGenerator u w u = w := planeGenerator_tangent (NormedSpace.norm_normalize hx)
      (normalize_tangent hx v)
    rw [Fintype.sum_prod_type]
    refine (ht.symm.trans (sum_planes b u w u).symm).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ⟪b i,u⟫ • ⟪b j,w⟫ • planeGenerator (b i) (b j) u =
      (2 * ⟪b i,u⟫ * ⟪b j,w⟫) • (2 : ℝ)⁻¹ • planeGenerator (b i) (b j) u
    rw [smul_smul, smul_smul]
    exact congrArg (fun t : ℝ => t • planeGenerator (b i) (b j) u) (by ring)

end FourDimensions.Internal
end
end
