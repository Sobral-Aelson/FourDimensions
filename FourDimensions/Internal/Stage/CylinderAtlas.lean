module

public import FourDimensions.Internal.Stage.CylinderMetric
public import FourDimensions.Internal.Stage.ProjectiveAtlas
import FourDimensions.Internal.Stage.PhaseCharts
import FourDimensions.Internal.Stage.CylinderBounds

/-! # The phase and direction atlas in §6

The circle coordinate is the logarithmic radius. The logarithmic period
carries the frequency, so the same lift and chart formulas work for all
positive periods.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal
namespace Cylinder

variable {p : ℝ} [Fact (0 < p)]

private def pairChart (T : (ℝ × Rn 3) ≃L[ℝ] Rn 4)
    (e : OpenPartialHomeomorph (AddCircle p) ℝ)
    (f : OpenPartialHomeomorph Projective.Space (Rn 3)) :
    OpenPartialHomeomorph (Space p) (Rn 4) :=
  ((e.prod f).symm.transHomeomorph (WithLp.homeomorphProd 1 _ _).symm).symm.transHomeomorph
    T.toHomeomorph

private theorem radial_lift (p : ℝ) [Fact (0 < p)] (s : ℝ) {v : Rn 4}
    (hv : ‖v‖ = 1) (hn : v ≠ 0) :
    ∃ h : Real.exp s • v ≠ 0, project p ⟨Real.exp s • v,h⟩ =
      WithLp.toLp 1 ((↑s : AddCircle p),Projective.project ⟨v,hn⟩) := by
  have h := smul_ne_zero (Real.exp_pos s).ne' hn
  refine ⟨h, ?_⟩
  have hnorm : ‖Real.exp s • v‖ = Real.exp s := by
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (Real.exp_pos s).le]
  have hd : periodicDir ⟨Real.exp s • v,h⟩ = periodicDir ⟨v,hn⟩ := by
    apply Subtype.ext
    change ‖Real.exp s • v‖⁻¹ • Real.exp s • v = ‖v‖⁻¹ • v
    rw [hnorm, inv_smul_smul₀ (Real.exp_pos s).ne', hv, inv_one, one_smul]
  unfold project Projective.project
  dsimp only
  rw [hnorm, Real.log_exp, hd]

variable [ChartedSpace (Rn 3) Projective.Space]

private theorem pairChart_lifts
    (hq : quotientCharts (n := 3) Projective.project {v | ‖v‖ = 1})
    (T : (ℝ × Rn 3) ≃L[ℝ] Rn 4) (e : OpenPartialHomeomorph (AddCircle p) ℝ)
    (he : ∀ s ∈ e.target, e.symm s = (↑s : AddCircle p))
    (he' : ∀ t : ℝ, (↑t : AddCircle p) ∈ e.source →
      ContDiffAt ℝ ∞ (fun s : ℝ => e (↑s : AddCircle p)) t)
    (f : OpenPartialHomeomorph Projective.Space (Rn 3)) (hf : f ∈ atlas (Rn 3) Projective.Space) :
    let g := pairChart T e f
    ∃ (σ φ : Rn 4 → Rn 4), ContDiffOn ℝ ∞ σ g.target ∧
      (∀ y ∈ g.target, σ y ≠ 0 ∧ ∃ hx : σ y ≠ 0, project p ⟨σ y,hx⟩ = g.symm y) ∧
      ∀ x : Punctured, project p x ∈ g.source → ContDiffAt ℝ ∞ φ x.val ∧
        ∀ᶠ z in 𝓝 x.val, ∃ hz : z ≠ 0, project p ⟨z,hz⟩ ∈ g.source ∧
          φ z = g (project p ⟨z,hz⟩) := by
  obtain ⟨σ,φ,hσ,hs,hφ⟩ := hq f hf
  let k := fun z : Rn 4 => (Real.log ‖z‖ : AddCircle p)
  refine ⟨fun y => Real.exp (T.symm y).1 • σ (T.symm y).2,
    fun z => T (e (k z), φ z), ?_, ?_, ?_⟩
  · intro y hy
    have hy' : (T.symm y).2 ∈ f.target := hy.2
    have h₁ : ContDiffAt ℝ ∞ (fun w => Real.exp (T.symm w).1) y :=
      T.symm.contDiff.contDiffAt.fst.exp
    have h₂ : ContDiffAt ℝ ∞ (fun w => σ (T.symm w).2) y :=
      (hσ.contDiffAt (f.open_target.mem_nhds hy')).comp y T.symm.contDiff.contDiffAt.snd
    exact (h₁.smul h₂).contDiffWithinAt
  · intro y hy
    obtain ⟨hv,hn,hp⟩ := hs (T.symm y).2 hy.2
    obtain ⟨hn',hproj⟩ := radial_lift p (T.symm y).1 hv hn
    refine ⟨hn',hn',hproj.trans ?_⟩
    change WithLp.toLp 1 (_,_) = WithLp.toLp 1 (e.symm (T.symm y).1, f.symm (T.symm y).2)
    rw [hp, he (T.symm y).1 hy.1]
  · intro x hx
    obtain ⟨hd,ha⟩ := hφ x hx.2
    have hlog : ContDiffAt ℝ ∞ (fun z : Rn 4 => Real.log ‖z‖) x.val :=
      (contDiffAt_id.norm ℝ x.property).log (norm_ne_zero_iff.mpr x.property)
    have hk : ContinuousAt k x.val := (AddCircle.continuous_mk' p).continuousAt.comp
      hlog.continuousAt
    have hθ := (he' (Real.log ‖x.val‖) hx.1).comp x.val hlog
    refine ⟨T.contDiff.contDiffAt.comp x.val (hθ.prodMk hd), ?_⟩
    filter_upwards [hk.preimage_mem_nhds (e.open_source.mem_nhds hx.1), ha] with z hz h
    obtain ⟨hn,hm,heq⟩ := h
    exact ⟨hn,⟨hz,hm⟩,congrArg (fun v => T (e (k z),v)) heq⟩

private theorem pairChart_metric (hm : chart_metric (n := 3) (X := Projective.Space))
    (T : (ℝ × Rn 3) ≃L[ℝ] Rn 4) (e : OpenPartialHomeomorph (AddCircle p) ℝ)
    (he : ∀ y ∈ e.source, ∀ z ∈ e.source, dist (e y) (e z) = dist y z)
    (f : OpenPartialHomeomorph Projective.Space (Rn 3)) (hf : f ∈ atlas (Rn 3) Projective.Space)
    (z : Space p) (hz : z ∈ (pairChart T e f).source) :
    let g := pairChart T e f
    ∃ V ∈ 𝓝 z, V ⊆ g.source ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ x ∈ V, ∀ y ∈ V, a * dist x y ≤ ‖g x - g y‖ ∧ ‖g x - g y‖ ≤ b * dist x y := by
  obtain ⟨W,hW,_,l,L,hl,hL,hpair⟩ := hm f hf z.snd hz.2
  obtain ⟨a,b,ha,hb,hbound⟩ := product_bounds T hl hL
  let g := pairChart T e f
  have nh : {x : Space p | x.snd ∈ W} ∈ 𝓝 z :=
    (WithLp.continuous_snd 1 (AddCircle p) Projective.Space).continuousAt.preimage_mem_nhds hW
  refine ⟨g.source ∩ {x : Space p | x.snd ∈ W}, inter_mem (g.open_source.mem_nhds hz) nh,
    inter_subset_left, a,b,ha,hb,fun x hx y hy => ?_⟩
  obtain ⟨h₁,h₂⟩ := hpair x.snd hx.2 y.snd hy.2
  have h := hbound (e x.fst) (e y.fst) _ _ _ dist_nonneg h₁ h₂
  rw [he x.fst hx.1.1 y.fst hy.1.1] at h
  rw [WithLp.prod_dist_eq_add (by simp)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
  exact h

/-- Use short phase intervals so the distance comparison is pairwise,
even when the chart meets a seam of another choice of real lift. -/
theorem exists_atlas (p : ℝ) [Fact (0 < p)]
    (hq : quotientCharts (n := 3) Projective.project {v | ‖v‖ = 1})
    (hm : chart_metric (n := 3) (X := Projective.Space)) :
    ∃ (_ : ChartedSpace (Rn 4) (Space p)), chart_metric (n := 4) (X := Space p) ∧
      quotientCharts (n := 4) (project p) {z | z ≠ 0} := by
  choose e hx he hd hi using phase_chart p
  let T : (ℝ × Rn 3) ≃L[ℝ] Rn 4 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Rn, Module.finrank_prod])
  let g (z : Space p) := pairChart T (e z.fst) (chartAt (Rn 3) z.snd)
  let C : ChartedSpace (Rn 4) (Space p) :=
    { atlas := range g
      chartAt := g
      mem_chart_source := fun z => ⟨hx _, mem_chart_source _ _⟩
      chart_mem_atlas := fun z => ⟨z,rfl⟩ }
  refine ⟨C,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact pairChart_metric hm T _ (hi z.fst) _ (chart_mem_atlas _ z.snd)
  · rintro _ ⟨z,rfl⟩
    exact pairChart_lifts hq T _ (he z.fst) (hd z.fst) _ (chart_mem_atlas _ z.snd)

end Cylinder
end FourDimensions.Internal
end
end
