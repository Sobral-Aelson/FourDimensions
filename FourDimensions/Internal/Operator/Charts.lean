module

public import FourDimensions.Statements.ChartMetric

/-! # Chart estimates for the projected embedding in Proposition 2.1

An upper chart estimate transfers local Lipschitz bounds to the manifold.
The same estimate turns a lower bound on the manifold into a lower bound
in coordinates. Directional limits then yield injectivity of the differential.
-/

public section
noncomputable section
set_option autoImplicit false
open Topology Filter Set
open scoped ContDiff Manifold

namespace FourDimensions.Internal

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinate expression on the whole target of the preferred chart. -/
theorem manifold_chart_smooth {H : X → E}
    (hH : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, E) ∞ H) (x : X) :
    ContDiffOn ℝ ∞ (H ∘ (chartAt (Rn n) x).symm) (chartAt (Rn n) x).target :=
  (hH.comp_contMDiffOn (contMDiffOn_chart_symm (x := x))).contDiffOn

private lemma manifold_lip_local (hc : chart_metric (n := n) (X := X)) {H : X → E}
    (hH : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, E) ∞ H) : LocallyLipschitz H := by
  intro x
  let e := chartAt (Rn n) x
  have hx : x ∈ e.source := mem_chart_source _ _
  obtain ⟨U, hU, hUs, _, L, _, _, hL⟩ := hc e (chart_mem_atlas _ x) x hx
  have hF : ContDiffAt ℝ 1 (H ∘ e.symm) (e x) :=
    ((manifold_chart_smooth hH x).contDiffAt
      (e.open_target.mem_nhds (e.map_source hx))).of_le (by simp)
  obtain ⟨K, V, hV, hK⟩ := hF.exists_lipschitzOnWith
  refine ⟨Real.toNNReal (K * L), U ∩ e ⁻¹' V,
    inter_mem hU ((e.continuousAt hx).preimage_mem_nhds hV), ?_⟩
  apply LipschitzOnWith.of_dist_le'
  intro y hy z hz
  have h := hK.dist_le_mul (e y) hy.2 (e z) hz.2
  rw [Function.comp_apply, Function.comp_apply, e.left_inv (hUs hy.1), e.left_inv (hUs hz.1),
    dist_eq_norm (e y)] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (hL _ hy.1 _ hz.1).2 K.coe_nonneg)

/-- A global Lipschitz constant exists on a compact manifold with the specified chart metric. -/
theorem manifold_lip [CompactSpace X] (hc : chart_metric (n := n) (X := X)) {H : X → E}
    (hH : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, E) ∞ H) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y, ‖H x - H y‖ ≤ L * dist x y := by
  obtain ⟨K, hK⟩ := (manifold_lip_local hc hH).locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact isCompact_univ
  refine ⟨(K : ℝ) + 1, by positivity, fun x y => ?_⟩
  rw [← dist_eq_norm]
  exact (hK.dist_le_mul x (mem_univ _) y (mem_univ _)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

private lemma lower_fderiv {f : Rn n → E} {x : Rn n} (hf : DifferentiableAt ℝ f x)
    {c : ℝ} (h : ∀ᶠ y in 𝓝 x, c * ‖y - x‖ ≤ ‖f y - f x‖) (v : Rn n) :
    c * ‖v‖ ≤ ‖fderiv ℝ f x v‖ := by
  have hlim := (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.norm
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    exact ((show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto' _ _ (by simp))
      |>.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [ht.eventually h, self_mem_nhdsWithin] with t h₁ h₂
  have hpos : 0 < t := h₂
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at h₁
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hpos.le))
  rw [mul_left_comm c, inv_mul_cancel_left₀ hpos.ne']

/-- The differential of the coordinate expression is injective at the center of the chart. -/
theorem inj_chart_fderiv_of_lower (hc : chart_metric (n := n) (X := X)) {H : X → E}
    (hH : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, E) ∞ H) {b : ℝ} (hb : 0 < b)
    (hl : ∀ x y, b * dist x y ≤ ‖H x - H y‖) (x : X) :
    Function.Injective (fderiv ℝ (H ∘ (chartAt (Rn n) x).symm) (chartAt (Rn n) x x)) := by
  let e := chartAt (Rn n) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have ht : e x ∈ e.target := e.map_source hx
  obtain ⟨U, hU, _, _, L, _, hL, hpair⟩ := hc e (chart_mem_atlas _ x) x hx
  have hp : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    (e.continuousAt_symm ht).preimage_mem_nhds (by rw [e.left_inv hx]; exact hU)
  have h : ∀ᶠ y in 𝓝 (e x), b / L * ‖y - e x‖ ≤ ‖(H ∘ e.symm) y - (H ∘ e.symm) (e x)‖ := by
    filter_upwards [hp, e.open_target.mem_nhds ht] with y hy hyt
    have hyx := (hpair (e.symm y) hy x (mem_of_mem_nhds hU)).2
    rw [e.right_inv hyt] at hyx
    rw [Function.comp_apply, Function.comp_apply, e.left_inv hx]
    refine le_trans (mul_le_mul_of_nonneg_left hyx (div_pos hb hL).le) ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hL.ne']
    exact hl _ _
  have hd : DifferentiableAt ℝ (H ∘ e.symm) (e x) :=
    ((manifold_chart_smooth hH x).contDiffAt (e.open_target.mem_nhds ht)).differentiableAt
      (by simp)
  intro u v huv
  have h' := lower_fderiv hd h (u - v)
  rw [map_sub, huv, sub_self, norm_zero] at h'
  by_contra hne
  exact (mul_pos (div_pos hb hL) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).not_ge h'

/-- A metric lower Lipschitz bound gives injectivity of the manifold differential. -/
theorem inj_mfderiv_of_lower (hc : chart_metric (n := n) (X := X)) {H : X → E}
    (hH : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, E) ∞ H) {b : ℝ} (hb : 0 < b)
    (hl : ∀ x y, b * dist x y ≤ ‖H x - H y‖) (x : X) :
    Function.Injective (mfderiv 𝓘(ℝ, Rn n) 𝓘(ℝ, E) H x) := by
  rw [(hH.mdifferentiable (by simp) x).mfderiv, ModelWithCorners.range_eq_univ,
    fderivWithin_univ]
  exact (tangentSpaceCastModel 𝓘(ℝ, E) (H x)).symm.injective.comp
    ((inj_chart_fderiv_of_lower hc hH hb hl x).comp
      (tangentSpaceCastModel 𝓘(ℝ, Rn n) x).injective)

end FourDimensions.Internal
end
end
