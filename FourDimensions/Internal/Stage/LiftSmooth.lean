module

public import FourDimensions.Internal.Stage.Quotient

/-! # Smoothness through quotient charts -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

variable {n : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] {p : Punctured → X} {S : Set (Rn 4)}

/-- In local quotient coordinates the scalar pullback has the same
differentiability as the field, up to the smoothness of the charts. -/
theorem quotient_pull (hp : quotientCharts (n := n) p S) {k : WithTop ℕ∞} (hk : k ≤ ∞)
    {h : X → ℝ} (hh : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) k h) :
    ∀ x ≠ 0, ContDiffAt ℝ k (liftScalar p h) x := by
  intro x hx
  let u : Punctured := ⟨x,hx⟩
  let e := chartAt (Rn n) (p u)
  have hu : p u ∈ e.source := mem_chart_source _ _
  obtain ⟨_,φ,_,_,hφ⟩ := hp e (chart_mem_atlas _ _)
  obtain ⟨hd,he⟩ := hφ u hu
  have ht : φ u.val ∈ e.target := by
    rw [he.self_of_nhds.choose_spec.2]
    exact e.map_source he.self_of_nhds.choose_spec.1
  have hs : ContDiffOn ℝ k (h ∘ e.symm) e.target :=
    (hh.comp_contMDiffOn ((contMDiffOn_chart_symm (x := p u)).of_le hk)).contDiffOn
  have hf := hs.contDiffAt (e.open_target.mem_nhds ht)
  apply (hf.comp u.val (hd.of_le hk)).congr_of_eventuallyEq
  filter_upwards [he] with z hz
  obtain ⟨hz,hm,hz'⟩ := hz
  rw [Function.comp_apply, Function.comp_apply, hz', e.left_inv hm]
  exact liftScalar_value p h ⟨z,hz⟩

/-- Smoothness on the quotient only requires agreement on the chosen
representatives, even for vector-valued fields. -/
theorem quotient_desc (hp : quotientCharts (n := n) p S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : X → E} {g : Rn 4 → E}
    (hg : ∀ x ≠ 0, ContDiffAt ℝ ∞ g x)
    (he : ∀ x : Punctured, x.val ∈ S → h (p x) = g x.val) :
    ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, E) ∞ h := by
  intro x
  let e := chartAt (Rn n) x
  have hx : x ∈ e.source := mem_chart_source _ _
  obtain ⟨σ,_,hs,hr,_⟩ := hp e (chart_mem_atlas _ x)
  have ht := e.map_source hx
  obtain ⟨_,hn,_⟩ := hr (e x) ht
  have hf := (hg _ hn).comp (e x) (hs.contDiffAt (e.open_target.mem_nhds ht))
  have hc : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x)) hx
  apply (hf.contMDiffAt.comp x hc).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hx] with y hy
  obtain ⟨hm,hn,hy'⟩ := hr (e y) (e.map_source hy)
  rw [e.left_inv hy] at hy'
  exact (congrArg h hy'.symm).trans (he ⟨σ (e y),hn⟩ hm)

end FourDimensions.Internal
end
end
