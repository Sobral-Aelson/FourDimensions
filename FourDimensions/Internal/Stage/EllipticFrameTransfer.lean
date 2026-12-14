module

public import FourDimensions.Internal.Stage.EllipticFrame
public import FourDimensions.Internal.Stage.GaussianProfile
public import FourDimensions.Internal.Stage.ScaledJetBounds

/-! # Action of a linear change of coordinates on Euclidean jets -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

variable {n : ℕ}

theorem frame_gradient (S : Rn n →L[ℝ] Rn n) {f : Rn n → ℝ}
    (hf : ContDiff ℝ 2 f) (x : Rn n) :
    fderiv ℝ (f ∘ S) x = (fderiv ℝ f (S x)).comp S := by
  exact ((hf.differentiable (by norm_num) (S x)).hasFDerivAt.comp x S.hasFDerivAt).fderiv

theorem frame_hessian (S : Rn n →L[ℝ] Rn n) {f : Rn n → ℝ}
    (hf : ContDiff ℝ 2 f) (x u v : Rn n) :
    fderiv ℝ (fderiv ℝ (f ∘ S)) x u v = fderiv ℝ (fderiv ℝ f) (S x) (S u) (S v) := by
  let P := (ContinuousLinearMap.compL ℝ (Rn n) (Rn n) ℝ).flip S
  have he : fderiv ℝ (f ∘ S) = P ∘ (fderiv ℝ f ∘ S) := funext (frame_gradient S hf)
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) (S x)
  rw [he, (P.hasFDerivAt.comp x (hd.hasFDerivAt.comp x S.hasFDerivAt)).fderiv]
  rfl

variable {α : Ioo (0 : ℝ) 1} {D κ C : ℝ}

private theorem frame_dist (S : Rn n →L[ℝ] Rn n) (hD : 1 ≤ D) (hs : ‖S‖ ≤ D)
    (x y : Rn n) :
    dist (S x) (S y) ^ α.val ≤ D * dist x y ^ α.val := by
  have hd := zero_le_one.trans hD
  have ht : D ^ α.val ≤ D := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD α.property.2.le
  rw [dist_eq_norm,← map_sub,dist_eq_norm]
  refine (Real.rpow_le_rpow (norm_nonneg _) (S.le_of_opNorm_le hs _) α.property.1.le).trans ?_
  rw [Real.mul_rpow hd (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

private theorem frame_bilinear_norm (S : Rn n →L[ℝ] Rn n) (hs : ‖S‖ ≤ D)
    (A B : Rn n →L[ℝ] Rn n →L[ℝ] ℝ) (he : ∀ u v, A u v = B (S u) (S v)) :
    ‖A‖ ≤ ‖B‖ * D ^ 2 := by
  have hd := (norm_nonneg S).trans hs
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [he]
  refine ((B (S u)).le_opNorm (S v)).trans ?_
  apply (mul_le_mul (B.le_opNorm (S u)) (S.le_of_opNorm_le hs v)
    (norm_nonneg _) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (S.le_of_opNorm_le hs u) (norm_nonneg _)) (by positivity)).trans_eq
  ring

/-- A fixed linear change of variables preserves every shift power
and the full Hölder exponent. -/
theorem ScaledJetBounds.frame {f : Rn n → ℝ}
    (h : ScaledJetBounds α κ C f) (hf : ContDiff ℝ 2 f)
    (hk : 1 ≤ κ) (hc : 0 ≤ C) (S : Rn n →L[ℝ] Rn n) (hD : 1 ≤ D) (hs : ‖S‖ ≤ D) :
    ScaledJetBounds α κ (C * D ^ 3) (f ∘ S) := by
  obtain ⟨h₀,h₁,h₁',h₂,h₂'⟩ := h
  have hd := zero_le_one.trans hD
  have hk' := zero_le_one.trans hk
  have hd₁ : D ≤ D ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hD (by decide : 1 ≤ 3)
  have hd₂ : D ^ 2 ≤ D ^ 3 := pow_le_pow_right₀ hD (by norm_num)
  refine ⟨fun x => ?_,fun x => ?_,fun x y => ?_,fun x => ?_,fun x y => ?_⟩
  · exact (h₀ (S x)).trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hc (one_le_pow₀ hD)) hk')
  · rw [frame_gradient S hf]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_right_comm C]
    exact mul_le_mul (h₁ (S x)) (hs.trans hd₁) (norm_nonneg _) (by positivity)
  · rw [frame_gradient S hf,frame_gradient S hf,← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (h₁' (S x) (S y)) hs (norm_nonneg _) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (frame_dist (α := α) S hD hs x y) (by positivity)) hd).trans ?_
    rw [show C * Real.sqrt (1 / κ) * (D * dist x y ^ α.val) * D =
      C * D ^ 2 * Real.sqrt (1 / κ) * dist x y ^ α.val by ring]
    gcongr
  · refine (frame_bilinear_norm S hs _ _ (frame_hessian S hf x)).trans ?_
    exact mul_le_mul (h₂ (S x)) hd₂ (sq_nonneg _) hc
  · have he (u v) :
        (fderiv ℝ (fderiv ℝ (f ∘ S)) x - fderiv ℝ (fderiv ℝ (f ∘ S)) y) u v =
        (fderiv ℝ (fderiv ℝ f) (S x) - fderiv ℝ (fderiv ℝ f) (S y)) (S u) (S v) := by
      simp only [sub_apply,frame_hessian S hf]
    refine (frame_bilinear_norm S hs _ _ he).trans ?_
    refine (mul_le_mul_of_nonneg_right ((h₂' (S x) (S y)).trans
      (mul_le_mul_of_nonneg_left (frame_dist S hD hs x y) hc)) (sq_nonneg _)).trans_eq ?_
    ring

/-- Transfer the Euclidean Laplacian solver to arbitrary positive
constant coefficients. A single frame is fixed before the shift and
datum, and the coefficient array need not have been symmetrized. -/
theorem frozenSolvability_of_frame (a : Fin n → Fin n → ℝ)
    (ha : ∀ ζ : Rn n, ζ ≠ 0 → 0 < ∑ i, ∑ j, (ζ i * ζ j) * a i j)
    (hs : FrozenSolvability α (laplaceTrace n)) :
    FrozenSolvability α (fun B => ∑ i, ∑ j, a i j * B (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))) := by
  obtain ⟨T,hT⟩ := elliptic_frame a ha
  obtain ⟨K,hK,hsolve⟩ := hs
  let R := T.toContinuousLinearMap
  let S := T.symm.toContinuousLinearMap
  let D := max 1 (max ‖R‖ ‖S‖)
  have hd : 1 ≤ D := le_max_left _ _
  have hp := zero_lt_one.trans_le hd
  have hr : ‖R‖ ≤ D := le_max_of_le_right (le_max_left _ _)
  have hs' : ‖S‖ ≤ D := le_max_of_le_right (le_max_right _ _)
  refine ⟨K * D ^ 4,by positivity,fun κ hk M hM w hw hw₀ hw₁ => ?_⟩
  have hw' (x y : Rn n) :
      ‖(w ∘ R) x - (w ∘ R) y‖ ≤ M * D * dist x y ^ α.val := by
    rw [mul_assoc]
    exact (hw₁ (R x) (R y)).trans
      (mul_le_mul_of_nonneg_left (frame_dist R hd hr x y) hM)
  obtain ⟨f,hf,he,hb⟩ := hsolve κ hk (M * D) (by positivity) (w ∘ R)
    (hw.comp R.continuous) (fun x => (hw₀ _).trans (le_mul_of_one_le_right hM hd)) hw'
  have hg := hf.comp S.contDiff
  refine ⟨f ∘ S,hg,fun x => ?_,?_⟩
  · have hsym : IsSymmSndFDerivAt ℝ (f ∘ S) x :=
      hg.contDiffAt.isSymmSndFDerivAt (by simp)
    dsimp only
    rw [hT _ hsym]
    have he' := he (S x)
    rw [laplaceTrace_apply,Function.comp_apply,show R (S x) = x from T.apply_symm_apply x] at he'
    have hinv (u) : S (T u) = u := T.symm_apply_apply u
    simp only [frame_hessian S hf,hinv,Function.comp_apply]
    exact he'
  · rw [show K * D ^ 4 * M = K * (M * D) * D ^ 3 by ring]
    exact hb.frame hf hk (by positivity) S hd hs'

end FourDimensions.Internal
end
end
