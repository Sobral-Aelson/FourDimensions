module

public import FourDimensions.Internal.Stage.ProjectiveAtlas

/-! # Local metric comparison and the projective quotient in §6

Within any given chart, the smooth section sends nearby pairs to
points whose ordinary chord realizes the projective distance.
The two local Lipschitz estimates therefore compare chart and
projective distances in both directions.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

namespace Projective

private theorem short_chords {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : ‖x‖ = 1) :
    ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, ‖a - b‖ ≤ ‖a + b‖ := by
  let V := {p : E × E | ‖p.1 - p.2‖ < ‖p.1 + p.2‖}
  have ho : IsOpen V := isOpen_lt (continuous_fst.sub continuous_snd).norm
    (continuous_fst.add continuous_snd).norm
  have hm : (x,x) ∈ V := by
    change ‖x - x‖ < ‖x + x‖
    rw [sub_self, norm_zero, ← two_smul ℝ, norm_smul, hx]
    norm_num [Real.norm_eq_abs]
  obtain ⟨U,hU,hu,hs⟩ := exists_nhds_square (ho.mem_nhds hm)
  refine ⟨U,hU.mem_nhds hu, fun a ha b hb => ?_⟩
  exact (show ‖a - b‖ < ‖a + b‖ from hs (show (a,b) ∈ U ×ˢ U from ⟨ha,hb⟩)).le

/-- On a small neighborhood the smooth unit lift is an isometry onto its
image. Its local Lipschitz bound and that of the ambient coordinate map
give the two chart bounds, with one pair of constants for the neighborhood. -/
theorem chart_comparison [ChartedSpace (Rn 3) Space]
    (h : quotientCharts (n := 3) project {x | ‖x‖ = 1}) :
    chart_metric (n := 3) (X := Space) := by
  intro e he z hz
  obtain ⟨σ,φ,hσ,hs,hφ⟩ := h e he
  have lift (x : Space) (hx : x ∈ e.source) :
      ‖σ (e x)‖ = 1 ∧ ∃ hn : σ (e x) ≠ 0, project ⟨σ (e x),hn⟩ = x := by
    obtain ⟨hu,hn,hp⟩ := hs (e x) (e.map_source hx)
    exact ⟨hu,hn,hp.trans (e.left_inv hx)⟩
  have coord (x : Space) (hx : x ∈ e.source) :
      ContDiffAt ℝ ∞ φ (σ (e x)) ∧ φ (σ (e x)) = e x := by
    obtain ⟨_,hn,hp⟩ := lift x hx
    obtain ⟨hd,ha⟩ := hφ ⟨σ (e x),hn⟩ (hp.symm ▸ hx)
    obtain ⟨_,_,heq⟩ := ha.self_of_nhds
    exact ⟨hd,heq.trans (congrArg e hp)⟩
  have h₁ : ContDiffAt ℝ 1 σ (e z) :=
    (hσ.contDiffAt (e.open_target.mem_nhds (e.map_source hz))).of_le (by simp)
  have h₂ : ContDiffAt ℝ 1 φ (σ (e z)) := (coord z hz).1.of_le (by simp)
  obtain ⟨K,V,hV,hK⟩ := h₁.exists_lipschitzOnWith
  obtain ⟨L,W,hW,hL⟩ := h₂.exists_lipschitzOnWith
  obtain ⟨T,hT,hpair⟩ := short_chords (lift z hz).1
  have hc := h₁.continuousAt.comp (e.continuousAt hz)
  let U := e.source ∩ e ⁻¹' V ∩ (σ ∘ e) ⁻¹' (W ∩ T)
  have hU : U ∈ 𝓝 z :=
    inter_mem (inter_mem (e.open_source.mem_nhds hz) ((e.continuousAt hz).preimage_mem_nhds hV))
      (hc.preimage_mem_nhds (inter_mem hW hT))
  have hk : 0 < (K : ℝ) + 1 := by positivity
  refine ⟨U,hU,fun _ hx => hx.1.1,((K : ℝ) + 1)⁻¹,(L : ℝ) + 1,inv_pos.mpr hk,
    by positivity, ?_⟩
  intro x hx y hy
  have hd : dist x y = dist (σ (e x)) (σ (e y)) := by
    obtain ⟨hxu,_,hxp⟩ := lift x hx.1.1
    obtain ⟨hyu,_,hyp⟩ := lift y hy.1.1
    let u : Sphere := ⟨σ (e x),hxu⟩
    let v : Sphere := ⟨σ (e y),hyu⟩
    calc
      _ = dist (project (unitPoint u)) (project (unitPoint v)) := congrArg₂ dist hxp.symm hyp.symm
      _ = projectiveDist u v := dist_project_unit u v
      _ = ‖σ (e x) - σ (e y)‖ := min_eq_left (hpair _ hx.2.2 _ hy.2.2)
      _ = _ := (dist_eq_norm _ _).symm
  rw [hd, ← dist_eq_norm]
  constructor
  · rw [inv_mul_le_iff₀ hk]
    exact (hK.dist_le_mul (e x) hx.1.2 (e y) hy.1.2).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  · have hb := hL.dist_le_mul (σ (e x)) hx.2.1 (σ (e y)) hy.2.1
    rw [(coord x hx.1.1).2, (coord y hy.1.1).2] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

end Projective

/-- Projective three-space with the quotient chord metric of §4 and smooth
local representatives of the angular quotient used in §6. -/
theorem projective_quotient :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : ChartedSpace (Rn 3) X)
      (_ : IsManifold 𝓘(ℝ, Rn 3) ∞ X) (p : Punctured → X),
      chart_metric (n := 3) (X := X) ∧ Function.Surjective p ∧ angularFibers p ∧
      (∀ x y : Sphere, dist (p (unitPoint x)) (p (unitPoint y)) = projectiveDist x y) ∧
      quotientCharts (n := 3) p {x | ‖x‖ = 1} := by
  obtain ⟨C,h⟩ := Projective.exists_atlas
  exact ⟨Projective.Space, inferInstance, inferInstance, C, manifold_of_quotientCharts h,
    Projective.project, Projective.chart_comparison h, Projective.project_surjective,
    Projective.project_fibers, Projective.dist_project_unit, h⟩

end FourDimensions.Internal
end
end
