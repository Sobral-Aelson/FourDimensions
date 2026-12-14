module

public import FourDimensions.Internal.Log.Image

/-! # A sign-reversing symmetry of the logarithmic solution

In real coordinates the orthogonal map of §4 exchanges the two planar
Hopf forms and negates the transverse form. Its value at a unit vector
is orthogonal to that vector.
-/

public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace FourDimensions.Internal

private def twist (r : ℝ) (v : Rn 4) : Rn 4 :=
  r • !₂[-v 1 - v 3, v 0 + v 2, v 3 - v 1, v 0 - v 2]

private lemma twist_norm (r : ℝ) (hr : r ^ 2 = 1 / 2) (v : Rn 4) :
    ‖twist r v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), twist, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, hr, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  simp
  ring

private def twistIso (r : ℝ) (hr : r ^ 2 = 1 / 2) : Rn 4 →ₗᵢ[ℝ] Rn 4 where
  toFun := twist r
  map_add' := by
    intro v w
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [twist] <;> ring
  map_smul' := by
    intro c v
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [twist] <;> ring
  norm_map' := twist_norm r hr

private lemma twist_orthogonal (r : ℝ) (v : Rn 4) : ⟪v, twist r v⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [twist]
  ring

private lemma twist_forms (r : ℝ) (hr : r ^ 2 = 1 / 2) (v : Rn 4) :
    Y1 (twist r v) = Y2 v ∧ Y2 (twist r v) = Y1 v ∧ B (twist r v) = -B v := by
  simp [twist, Y1, Y2, B, xi, eta, Complex.sq_norm, Complex.normSq_apply]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination 4 * (v 0 * v 2 + v 1 * v 3) * hr
  · linear_combination 2 * (v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2) * hr
  · linear_combination 4 * (v 1 * v 2 - v 0 * v 3) * hr

private lemma twist_profile (a : Param) (T : Rn 4 ≃ₗᵢ[ℝ] Rn 4)
    (h : ∀ v, Y1 (T v) = Y2 v ∧ Y2 (T v) = Y1 v ∧ B (T v) = -B v)
    (v : Rn 4) : logProfile a (T v) = -logProfile a v := by
  by_cases hv : v = 0
  · simp [hv, logProfile]
  have ht : T v ≠ 0 := mt T.map_eq_zero_iff.mp hv
  obtain ⟨h₁, h₂, hb⟩ := h v
  have hp : pOrig (T v) = -pOrig v := by
    rw [pOrig, pOrig, h₁, h₂, T.norm_map, neg_sub]
  have hz : tOrig (T v) = -tOrig v := by
    rw [tOrig, tOrig, hb, T.norm_map, neg_div, mul_neg]
  rw [← original_family_eq a _ ht, ← original_family_eq a _ hv]
  unfold originalFamily cubicLog cubicTerm
  rw [T.norm_map, hb, hp, hz, neg_sq, neg_sq]
  ring

private lemma twist_hessian (a : Param) (T : Rn 4 ≃ₗᵢ[ℝ] Rn 4)
    (h : ∀ v, logProfile a (T v) = -logProfile a v)
    (x v : Rn 4) (hx : x ≠ 0) :
    diagH (logProfile a) (T x) (T v) = -diagH (logProfile a) x v := by
  let S := T.toContinuousLinearEquiv.toContinuousLinearMap
  have he : logProfile a ∘ S = -(logProfile a) := funext h
  have hs : ContDiffAt ℝ 2 (logProfile a) (S x) :=
    logProfile_C2 a (T x) (mt T.map_eq_zero_iff.mp hx)
  have hl := (diagH_comp S x v hs).symm
  have hd : fderiv ℝ (-(logProfile a)) = -fderiv ℝ (logProfile a) := by
    ext y : 1
    exact fderiv_neg
  rw [he, diagH, diagH, hd, fderiv_neg] at hl
  exact hl

/-- The map i(ξ+η, ξ−η)/√2 reverses B and the diagonal Hessian.
In particular, both the map and its inverse preserve the null cone. -/
theorem log_symmetry (a : Param) :
    ∃ T : Rn 4 ≃ₗᵢ[ℝ] Rn 4, (∀ v, ⟪v, T v⟫ = 0) ∧ (∀ v, B (T v) = -B v) ∧
      ∀ x v : Rn 4, x ≠ 0 → diagH (logProfile a) (T x) (T v) =
        -diagH (logProfile a) x v := by
  let r := Real.sqrt (1 / 2)
  have hr : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  let S := twistIso r hr
  have hs : Function.Surjective S := LinearMap.surjective_of_injective
    (f := S.toLinearMap) S.injective
  let T := LinearIsometryEquiv.ofSurjective S hs
  have hf (v : Rn 4) : Y1 (T v) = Y2 v ∧ Y2 (T v) = Y1 v ∧ B (T v) = -B v :=
    twist_forms r hr v
  exact ⟨T, twist_orthogonal r, fun v => (hf v).2.2, twist_hessian a T (twist_profile a T hf)⟩

end FourDimensions.Internal
end
end
