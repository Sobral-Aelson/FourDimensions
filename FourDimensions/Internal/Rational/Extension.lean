module

public import FourDimensions.Internal.Rational.Stereo
public import FourDimensions.Internal.Operator.Support

/-! # Smooth ambient extension at the north pole in Proposition 6.1

For the inverse stereographic point (u,t) corresponding to y, the quantity
1 − t is 2/(1 + ‖y‖²). A smooth cutoff of this scalar suppresses division
at t = 1 and changes no prescribed value, since g is already constant
outside the radius R.
-/

public section
noncomputable section
set_option autoImplicit false
open Filter Topology Metric
open scoped ContDiff
namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma height_eq (y : E) :
    1 - (stereo y).ofLp.2 = 2 / (1 + ‖y‖ ^ 2) := by
  change 1 - (‖y‖ ^ 2 - 1) / (1 + ‖y‖ ^ 2) = _
  have hn : 0 < 1 + ‖y‖ ^ 2 := by positivity
  field_simp
  ring

private lemma stereo_recover (y : E) :
    (1 - (stereo y).ofLp.2)⁻¹ • (stereo y).ofLp.1 = y := by
  rw [height_eq]
  exact inv_smul_smul₀ (by positivity : (2 : ℝ) / (1 + ‖y‖ ^ 2) ≠ 0) y

/-- A smooth function constant outside a centered ball extends to a smooth
ambient function through inverse stereographic coordinates. The extension
is constant on a full ambient neighborhood of the north pole. -/
theorem stereo_extension {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {R k : ℝ}
    (hR : 0 < R) (hc : ∀ y, R ≤ ‖y‖ → g y = k) :
    ∃ q : WithLp 2 (E × ℝ) → ℝ, ContDiff ℝ ∞ q ∧ (∀ y, q (stereo y) = g y) ∧
      ∀ᶠ z in 𝓝 (WithLp.toLp 2 ((0 : E), (1 : ℝ))), q z = k := by
  let b := 2 / (1 + R ^ 2)
  have hb : 0 < b := by unfold b; positivity
  let χ : ContDiffBump (0 : ℝ) := ⟨b / 2, b, half_pos hb, half_lt_self hb⟩
  let d := fun z : WithLp 2 (E × ℝ) => 1 - z.ofLp.2
  let q := fun z : WithLp 2 (E × ℝ) => k + (1 - χ (d z)) * (g ((d z)⁻¹ • z.ofLp.1) - k)
  have hp : ContDiff ℝ ∞ (fun z : WithLp 2 (E × ℝ) => z.ofLp) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).contDiff
  have hd : ContDiff ℝ ∞ d := contDiff_const.sub (contDiff_snd.comp hp)
  have hq (z : WithLp 2 (E × ℝ)) (hz : d z = 0) : ∀ᶠ w in 𝓝 z, q w = k := by
    have he : d z ∈ ball 0 χ.rIn := hz.symm ▸ mem_ball_self χ.rIn_pos
    filter_upwards [hd.continuous.continuousAt.tendsto.eventually
      (χ.eventuallyEq_one_of_mem_ball he)] with w hw
    change χ (d w) = 1 at hw
    simp [q, hw]
  refine ⟨q, contDiff_iff_contDiffAt.mpr ?_, ?_, hq _ (sub_self 1)⟩
  · intro z
    by_cases hz : d z = 0
    · exact contDiffAt_const.congr_of_eventuallyEq (hq z hz)
    have hu : ContDiffAt ℝ ∞ (fun w => (d w)⁻¹ • w.ofLp.1) z :=
      (hd.contDiffAt.inv hz).smul (contDiff_fst.comp hp).contDiffAt
    exact contDiffAt_const.add ((contDiffAt_const.sub (χ.contDiff.comp hd).contDiffAt).mul
      ((hg.contDiffAt.comp z hu).sub contDiffAt_const))
  · intro y
    dsimp only [q, d]
    rw [stereo_recover, height_eq]
    rcases le_total R ‖y‖ with hy | hy
    · rw [hc y hy, sub_self, mul_zero, add_zero]
    have hdist : χ.rOut ≤ dist (2 / (1 + ‖y‖ ^ 2)) (0 : ℝ) := by
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
      change 2 / (1 + R ^ 2) ≤ _
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hy 2) _)
    rw [χ.zero_of_le_dist hdist]
    ring

/-- The correction g is smooth because it is the restriction of F to the
trace-free normal space, on which the projection is the identity. -/
theorem smooth_of_representation (W : Submodule ℝ Sym) {F : Sym → ℝ}
    {g : ↥(normalSpace W) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hrep : ∀ M, F M = tr M / 4 + g (project W M)) : ContDiff ℝ ∞ g := by
  have he : g = F ∘ (normalSpace W).subtypeL := by
    funext y
    change g y = F y.val
    rw [hrep, tr_normal, zero_div, zero_add, project,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [he]
  exact hF.comp (@ContinuousLinearMap.contDiff ℝ ↥(normalSpace W) Sym _ inferInstance
    inferInstance inferInstance inferInstance ∞ (normalSpace W).subtypeL)

/-- The original operator has a smooth ambient stereographic representation
normalized at the point σ(0). -/
theorem stereo_representation (W : Submodule ℝ Sym) {F : Sym → ℝ}
    (hF : ContDiff ℝ ∞ F)
    (hg : ∃ g : ↥(normalSpace W) → ℝ, (∀ M, F M = tr M / 4 + g (project W M)) ∧
      ∃ R k : ℝ, 0 < R ∧ ∀ y, R ≤ ‖y‖ → g y = k) (h0 : F 0 = 0) :
    ∃ q : WithLp 2 (↥(normalSpace W) × ℝ) → ℝ, ContDiff ℝ ∞ q ∧ q (stereo 0) = 0 ∧
      ∀ M, F M = tr M / 4 + q (stereo (project W M)) := by
  obtain ⟨g, hrep, R, k, hR, hc⟩ := hg
  obtain ⟨q, hq, he, _⟩ := @stereo_extension ↥(normalSpace W) inferInstance inferInstance g
    (smooth_of_representation W hF hrep) R k hR hc
  refine ⟨q, hq, ?_, fun M => by rw [he, hrep]⟩
  rw [hrep, tr_zero, map_zero, zero_div, zero_add] at h0
  exact (he _).trans h0

end FourDimensions.Internal
end
end
