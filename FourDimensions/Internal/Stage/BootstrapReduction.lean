module

public import FourDimensions.Internal.Stage.Background
public import FourDimensions.Internal.Stage.LocalPower
import FourDimensions.Internal.Stage.JetTransition

/-! # The Euclidean regularity problem in a witnessing chart -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

universe u
variable {n : ℕ} {X : Type u} [MetricSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
  {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]

attribute [local instance] Metric.Sigma.metricSpace arrayModule holderModule

private theorem local_graph_hessian {S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))}
    (hs : openChartCover S) {z : JetArray α S} {f : Field2 n X} (hz : matchesJets z f)
    (t : ↥S) {y : Rn n} (hy : y ∈ t.val.2) :
    LocalPower α (fderiv ℝ (fderiv ℝ (f.val ∘ t.val.1.symm))) y := by
  refine ⟨t.val.2, (hs.1 _ t.property).2.1.mem_nhds hy, ‖z.2‖, norm_nonneg _,
    fun a ha b hb => ?_⟩
  have hd := holderEval_sub z.2 (⟨t,⟨a,ha⟩⟩ : ChartSites S) (⟨t,⟨b,hb⟩⟩ : ChartSites S)
  rw [hz.2, hz.2, Prod.norm_def, max_le_iff, Metric.Sigma.dist_same, Subtype.dist_eq,
    dist_eq_norm] at hd
  exact hd.2

private theorem chart_transition {e d : OpenPartialHomeomorph X (Rn n)}
    (he : e ∈ atlas (Rn n) X) (hd : d ∈ atlas (Rn n) X)
    {x : X} (hx : x ∈ e.source) (hx' : x ∈ d.source) :
    ContDiffAt ℝ ∞ (d ∘ e.symm) (e x) := by
  have ha : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ e.symm (e x) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hx))
  have hb : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ d (e.symm (e x)) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hd)
      (by rw [e.left_inv hx]; exact hx')
  exact (hb.comp _ ha).contDiffAt

private theorem hessian_add_smooth {f g : Rn n → ℝ} {x : Rn n}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ 2 g x)
    (hh : LocalPower α (fderiv ℝ (fderiv ℝ g)) x) :
    LocalPower α (fderiv ℝ (fderiv ℝ (f + (1 : ℝ) • g))) x := by
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp))
  have hp := (localPower_of_smooth α h₁).prodMk hh
  have hsum : ContDiff ℝ 1 (fun p : (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) ×
      (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) => p.1 + p.2) := contDiff_fst.add contDiff_snd
  apply (hp.postcomp hsum.contDiffAt).congr
  filter_upwards [(hf.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
    hg.eventually (by simp)] with y hy hy'
  simpa only [one_smul, Function.comp_apply, Pi.add_apply] using (line_jet hy hy' 1).2.symm

/-- A graph variation added to any smooth base field is locally C²,α
in every chart, including charts outside the graph's chosen cover. -/
theorem JetDomain.solution_hessian {u : U → Field2 n X} {i : U →L[ℝ] HolderSpace α X ℝ}
    (hu : JetDomain u i) (v : U) {h : Field2 n X}
    (hh : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ h.val)
    {e : OpenPartialHomeomorph X (Rn n)} (he : e ∈ atlas (Rn n) X)
    {x : X} (hx : x ∈ e.source) :
    LocalPower α (fderiv ℝ (fderiv ℝ ((fieldLine h (u v) 1).val ∘ e.symm))) (e x) := by
  have hs : ContMDiffOn 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
  have ht := e.open_target.mem_nhds (e.map_source hx)
  apply hessian_add_smooth (f := h.val ∘ e.symm) (g := (u v).val ∘ e.symm)
    ((hh.comp_contMDiffOn hs).contDiffOn.contDiffAt ht)
    (((u v).property.comp_contMDiffOn (hs.of_le (by simp))).contDiffOn.contDiffAt ht)
  obtain ⟨_,S,_,hc,E,hE⟩ := hu
  obtain ⟨t,st,hxt,hyt⟩ := hc.2 x
  obtain ⟨hd,_,_,_⟩ := hc.1 t st
  let g := t.1 ∘ e.symm
  let f := (u v).val ∘ t.1.symm
  have hg := chart_transition he hd hx hxt
  have heq : g (e x) = t.1 x := congrArg t.1 (e.left_inv hx)
  have hd' : ContDiffAt ℝ 2 f (g (e x)) := by
    rw [heq]
    exact ((u v).property.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hd))).contDiffOn
        |>.contDiffAt (t.1.open_target.mem_nhds (t.1.map_source hxt))
  have hlocal : LocalPower α (fderiv ℝ (fderiv ℝ f)) (g (e x)) := by
    rw [heq]
    exact local_graph_hessian hc (hE v) ⟨t,st⟩ hyt
  have hfg : f ∘ g =ᶠ[𝓝 (e x)] (u v).val ∘ e.symm := by
    have hmem : e.symm (e x) ∈ t.1.source := by rw [e.left_inv hx]; exact hxt
    filter_upwards [(e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds
      (t.1.open_source.mem_nhds hmem)] with y hy
    exact congrArg (u v).val (t.1.left_inv hy)
  exact (holder_hessian_comp hg hd' hlocal).congr hfg.fderiv.fderiv

/-- The affine two-jet expression on an open Euclidean chart. -/
def chartMatrix (b c : Rn n → Sym) (d : Fin n → Rn n → Sym)
    (a : Fin n → Fin n → Rn n → Sym) (f : Rn n → ℝ) (y : Rn n) : Sym :=
  let v := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  b y + f y • c y + (∑ i, fderiv ℝ f y (v i) • d i y) +
    ∑ i, ∑ j, fderiv ℝ (fderiv ℝ f) y (v i) (v j) • a i j y

/-- Local regularity proved by `interior_bootstrap`. The symbol test is at the
actual solution and only at the center. No uniform ellipticity in all jet
variables or smoothness beyond C²,α is part of the data. -/
def InteriorBootstrap (n : ℕ) : Prop :=
  ∀ (α : Ioo (0 : ℝ) 1) (V : Set (Rn n)) (x : Rn n), IsOpen V → x ∈ V →
  ∀ (F : Sym → ℝ) (b c : Rn n → Sym) (d : Fin n → Rn n → Sym)
    (a : Fin n → Fin n → Rn n → Sym) (f : Rn n → ℝ),
    ContDiff ℝ ∞ F → ContDiffOn ℝ ∞ b V → ContDiffOn ℝ ∞ c V →
    (∀ i, ContDiffOn ℝ ∞ (d i) V) → (∀ i j, ContDiffOn ℝ ∞ (a i j) V) →
    ContDiffOn ℝ 2 f V → LocalPower α (fderiv ℝ (fderiv ℝ f)) x →
    (∀ y ∈ V, F (chartMatrix b c d a f y) = 0) →
    (∀ ζ : Rn n, ζ ≠ 0 → 0 < fderiv ℝ F (chartMatrix b c d a f x)
      (∑ i, ∑ j, (ζ i * ζ j) • a i j x)) →
    ContDiffAt ℝ ∞ f x

/-- Apply the local result in the chart witnessing ellipticity at each
point. All coefficient, solution and symbol data use this same chart. -/
theorem smooth_bootstrap_of_interior (hreg : InteriorBootstrap n) : SmoothBootstrap n X := by
  intro α U _ _ u i hu F H h v hf hh hpos heq x
  obtain ⟨e,he,hx,b,c,d,a,hc,hζ⟩ := hpos x
  let k := fieldLine h (u v) 1
  let f := k.val ∘ e.symm
  have hk : ContDiffOn ℝ 2 f e.target :=
    (k.property.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he))).contDiffOn
  have hm (y : Rn n) (hy : y ∈ e.target) :
      chartMatrix b c d a f y = H k (e.symm y) := (hc.2.2.2.2 k y hy).symm
  have h₁ (y : Rn n) (hy : y ∈ e.target) : F (chartMatrix b c d a f y) = 0 := by
    rw [hm y hy]
    exact heq _
  have h₂ := hm (e x) (e.map_source hx)
  rw [e.left_inv hx] at h₂
  have hlocal := hreg α e.target (e x) e.open_target (e.map_source hx) F b c d a f
    hf hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hk (hu.solution_hessian v hh he hx) h₁
    (by rw [h₂]; exact hζ)
  have hchart : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hx
  apply (hlocal.contMDiffAt.comp x hchart).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact congrArg k.val (e.left_inv hy).symm

end FourDimensions.Internal
end
end
