module

public import FourDimensions.Internal.Stage.SphereLimit
public import FourDimensions.Internal.Rational.Approximate

/-! # Uniform recovery of the rational operator from corrected parameters

One radius in the sphere space enforces ellipticity and a prescribed
derivative error on all symmetric matrices. The smooth polynomial
representative is only required to agree on the unit sphere.
-/

public section
noncomputable section
set_option autoImplicit false
open Metric
open scoped RealInnerProductSpace ContDiff
namespace FourDimensions.Internal

private theorem stereo_rotation_error {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Sym →L[ℝ] E) (ha : ∀ V, ‖A V‖ ≤ ‖V‖)
    {F G : Sym → ℝ} (hf : Differentiable ℝ F) (hg : Differentiable ℝ G)
    {f g : WithLp 2 (E × ℝ) → ℝ} (h₀ : ContDiff ℝ ∞ f) (h₁ : ContDiff ℝ ∞ g)
    (hF : ∀ M, F M = tr M / 4 + f (stereo (A M)))
    (hG : ∀ M, G M = tr M / 4 + g (stereo (A M)))
    {r : ℝ} (hr : 0 ≤ r) (hb : RotationBound 3 (g - f) r) (M : Sym) :
    ‖fderiv ℝ G M - fderiv ℝ F M‖ ≤ 2 * (2 * r) :=
  stereo_derivative_error A ha (h₁.differentiable (by simp)) (h₀.differentiable (by simp))
    hf hg hF hG (by positivity) (hb.tangent (by decide) hr) M

private theorem linear_coordinates {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∃ l : ι → E →L[ℝ] ℝ, ∀ i x, l i x = ⟪b i,x⟫ :=
  ⟨fun i => innerSL ℝ (b i), fun _ _ => rfl⟩

/-- Every sufficiently close marked parameter defines a smooth normalized
rational operator whose ellipticity and derivative estimates are global. -/
theorem recover_near (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0) {F : Sym → ℝ}
    (hf : ContDiff ℝ ∞ F) (he : elliptic F) {Q : Type} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] (s : SphereModel (WithLp 2 (↥(normalSpace W) × ℝ)) Q)
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (WithLp 2 (↥(normalSpace W) × ℝ)))
    (q₀ : Q) (f : WithLp 2 (↥(normalSpace W) × ℝ) → ℝ) (hsm : ContDiff ℝ ∞ f)
    (hrep : ∀ M, F M = tr M / 4 + f (stereo (project W M)))
    (hev : ∀ x, ‖x‖ = 1 → s.ev x q₀ = f x) {δ : ℝ} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ q ∈ markedSpace s b
      ⟨stereo 0, mem_sphere_zero_iff_norm.mpr (stereo_norm (0 : ↥(normalSpace W)))⟩,
      ‖q - q₀‖ ≤ η →
      let G := fun M => tr M / 4 + s.ev (stereo (project W M)) q
      ContDiff ℝ ∞ G ∧ elliptic G ∧ rational_no_poles G ∧ G 0 = 0 ∧
        (∀ M Z, Z ∈ W → G (M + Z) = G M) ∧
        ∀ M, ‖fderiv ℝ G M - fderiv ℝ F M‖ ≤ δ := by
  have hF := hf.differentiable (by simp)
  obtain ⟨r,hr,hs⟩ := elliptic_stable he hF
  refine ⟨min r δ / 4, by positivity, ?_⟩
  intro q hq hclose G
  obtain ⟨p,hp,hval,hb⟩ := marked_recovery s b _ q₀ f hsm hev hq
  let g := fun x => MvPolynomial.eval (fun i => ⟪b i,x⟫) p
  have hg : ContDiff ℝ ∞ g := basis_polynomial_contDiff b p ∞
  have hG (M) : G M = tr M / 4 + g (stereo (project W M)) := by
    exact congrArg (fun t => tr M / 4 + t) (hval _ (stereo_norm _))
  have hrat : rational_no_poles G := by
    rw [funext hG]
    obtain ⟨l,hl⟩ := linear_coordinates b
    have hr' := rational_stereo_operator W l p
    simp only [hl] at hr'
    exact hr'
  have hdiff := rational_smooth hrat
  have hdG := hdiff.differentiable (by simp)
  have hbound (M) : ‖fderiv ℝ G M - fderiv ℝ F M‖ ≤ min r δ := by
    apply (@stereo_rotation_error ↥(normalSpace W) inferInstance inferInstance
      (project W) (normalSpace W).norm_orthogonalProjectionOnto_apply_le F G hF hdG
      f g hsm hg hrep hG _ (norm_nonneg _) hb M).trans
    linarith only [hclose]
  refine ⟨hdiff, hs G hdG (fun M => (hbound M).trans (min_le_left _ _)), hrat,
    (hG 0).trans (stereo_operator_zero W g hp), ?_,
    fun M => (hbound M).trans (min_le_right _ _)⟩
  intro M Z hz
  rw [hG, hG, stereo_operator_translate W hw g M Z hz]

end FourDimensions.Internal
end
end
