module

public import FourDimensions.Internal.Estimate.HessianScaling
public import FourDimensions.Internal.Limits.Original

/-! # Transport to the rescaled chart in Proposition 3.1

Allow either sign for the real dilation relating two representatives of
the same projective point. The logarithmic correction uses the absolute
value of the dilation and vanishes on cone directions after differentiation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ComplexConjugate ContDiff

namespace FourDimensions.Internal

/-- The transverse scaling of the second complex component. -/
def scaleLinear (r : ℝ) : Rn 4 →L[ℝ] Rn 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => coords (xi x) (r • eta x)
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        fin_cases i <;> simp [coords, xi, eta] <;> ring
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro i
        fin_cases i <;> simp [coords, xi, eta] <;> ring }

/-- Evaluation of the transverse scaling in complex coordinates. -/
theorem scaleLinear_apply (r : ℝ) (x : Rn 4) :
    scaleLinear r x = coords (xi x) (r • eta x) := rfl

/-- The transverse scaling preserves the null cone, even for zero scale. -/
theorem scaleLinear_cone (r : ℝ) (v : Rn 4) (hv : v ∈ cone) : scaleLinear r v ∈ cone := by
  have he : B (scaleLinear r v) = r * B v := by
    change 2 * (conj (xi v) * (r • eta v)).im = r * (2 * (conj (xi v) * eta v).im)
    rw [Complex.real_smul, mul_left_comm (conj (xi v)), Complex.im_ofReal_mul, mul_left_comm]
  change B v = 0 at hv
  change B (scaleLinear r v) = 0
  rw [he, hv, mul_zero]

/-- The transverse scaling is a contraction for the scales of the blow-up. -/
theorem scaleLinear_norm_le {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (x : Rn 4) :
    ‖scaleLinear r x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← pair_norm_sq, ← pair_norm_sq x]
  change ‖xi x‖ ^ 2 + ‖r • eta x‖ ^ 2 ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact add_le_add_right (pow_le_pow_left₀ (by have := hr.1; positivity)
    (mul_le_of_le_one_left (norm_nonneg _) hr.2) 2) _

/-- Smoothness of the logarithmic profile away from the origin. -/
theorem logProfile_smooth (a : Param) (x : Rn 4) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (logProfile a) x := by
  let p := (Real.sqrt a.val, 1 / Real.log a.val)
  apply contDiffAt_infty.mpr
  intro n
  have h := original_smooth p x hx n (Or.inr (by
    dsimp only [p]
    rw [Real.sq_sqrt a.property.1.le]
    exact add_pos_of_pos_of_nonneg a.property.1 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have e : ContDiffAt ℝ n (fun y : Rn 4 => (p, y)) x := contDiffAt_const.prodMk contDiffAt_id
  have h' : ContDiffAt ℝ n (originalFamily p) x := h.comp x e
  apply h'.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact (original_family_eq a y hy).symm

/-- The regularity required for the matrix Hessian on the punctured domain. -/
theorem logProfile_C2 (a : Param) (x : Rn 4) (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (logProfile a) x := (logProfile_smooth a x hx).of_le (by simp)

private lemma hopf_quadratics_smul (c : ℝ) (x : Rn 4) :
    Y1 (c • x) = c ^ 2 * Y1 x ∧ Y2 (c • x) = c ^ 2 * Y2 x ∧ B (c • x) = c ^ 2 * B x := by
  simp [Y1, Y2, B, xi, eta, Complex.sq_norm, Complex.normSq_apply]
  exact ⟨by ring, by ring, by ring⟩

/-- The exact radial logarithmic identity for either sign, including the value at zero. -/
theorem logProfile_smul (a : Param) {c : ℝ} (hc : c ≠ 0) (x : Rn 4) :
    logProfile a (c • x) = c ^ 2 * (logProfile a x + B x * (a.val * Real.log |c|)) := by
  by_cases hx : x = 0
  · simp [hx, logProfile, B, xi, eta]
  have hcx := smul_ne_zero hc hx
  obtain ⟨h₁, h₂, hb⟩ := hopf_quadratics_smul c x
  have hn : ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hp : pOrig (c • x) = pOrig x := by
    rw [pOrig, h₁, h₂, hn, mul_div_mul_left _ _ (pow_ne_zero 2 hc),
      mul_div_mul_left _ _ (pow_ne_zero 2 hc), pOrig]
  have ht : tOrig (c • x) = tOrig x := by
    rw [tOrig, hb, hn, mul_div_mul_left _ _ (pow_ne_zero 2 hc), tOrig]
  rw [← original_family_eq a _ hcx, ← original_family_eq a _ hx]
  dsimp only [originalFamily]
  rw [Real.sq_sqrt a.property.1.le, hp, ht, hn, hb, norm_smul, Real.norm_eq_abs,
    Real.log_mul (abs_ne_zero.mpr hc) (norm_ne_zero_iff.mpr hx)]
  ring

/-- The full radial Hessian identity for nonzero dilations of either sign. -/
theorem logProfile_diagH_radial (a : Param) (x : Rn 4) (hx : x ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (v : Rn 4) :
    diagH (logProfile a) (c • x) v =
      diagH (logProfile a) x v + 2 * B v * (a.val * Real.log |c|) :=
  diagH_smul_corrected hc (logProfile_C2 a x hx) (logProfile_C2 a _ (smul_ne_zero hc hx))
    (logProfile_smul a hc) v

/-- Evenness of the logarithmic Hessian on all directions. -/
theorem diagH_neg (a : Param) (x v : Rn 4) (hx : x ≠ 0) :
    diagH (logProfile a) (-x) v = diagH (logProfile a) x v := by
  simpa using logProfile_diagH_radial a x hx (c := -1) (by norm_num) v

/-- Independence of the choice of projective representative on a cone direction. -/
theorem logProfile_diagH_smul (a : Param) (x : Rn 4) (hx : x ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (v : Rn 4) (hv : v ∈ cone) :
    diagH (logProfile a) (c • x) v = diagH (logProfile a) x v := by
  change B v = 0 at hv
  rw [logProfile_diagH_radial a x hx hc, hv, mul_zero, zero_mul, add_zero]

/-- Transport a rescaled Hessian evaluation back to the original projective point.
The additive quadratic contribution is independent of the base point. -/
theorem transport_diagH (T : Rn 4 ≃ₗᵢ[ℝ] Rn 4) (hB : ∀ v, B (T v) = B v)
    (a : Param) (he : ∀ v, logProfile a v = rotatedLog a (T v)) (ρ : Scale a)
    (x z : Rn 4) (hx : x ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (hz : scaleLinear ρ.val z = c • T x) (v : Rn 4) (hv : v ∈ cone) :
    diagH (rescaled a ρ) z v =
      (diagH (logProfile a) x (T.symm (scaleLinear ρ.val v)) - ρ.val * Y2 v) / ρ.val ^ 3 := by
  let S := T.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (scaleLinear ρ.val)
  have hS (y : Rn 4) : S y = T.symm (scaleLinear ρ.val y) := rfl
  have hs : S z = c • x := by rw [hS, hz, map_smul, T.symm_apply_apply]
  have hf : ContDiffAt ℝ 2 (logProfile a) (S z) :=
    logProfile_C2 a _ (by rw [hs]; exact smul_ne_zero hc hx)
  have hcone : S v ∈ cone := by
    change B (S v) = 0
    rw [← hB, hS, T.apply_symm_apply]
    exact scaleLinear_cone _ v hv
  have eq : rescaled a ρ = fun y =>
      ((logProfile a ∘ S) y - ρ.val * (conj (xi y) * eta y).re) / ρ.val ^ 3 := by
    funext y
    rw [Function.comp_apply, he, hS, T.apply_symm_apply, scaleLinear_apply]
    rfl
  rw [eq, diagH_quadratic_sub (hf.comp z S.contDiff.contDiffAt), diagH_comp _ _ _ hf,
    hs, logProfile_diagH_smul a x hx hc _ hcone]
  rfl

end FourDimensions.Internal
end
end
