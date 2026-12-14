module

public import FourDimensions.Internal.Operator.Charts
public import FourDimensions.Internal.Operator.Inverse
public import FourDimensions.Internal.Operator.Tube

/-! # Local representatives of the prescribed data in Proposition 2.1 -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Manifold

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X]

private theorem chart_patch {L : E → ℝ} (h : SlopeControl L)
    (hc : chart_metric (n := n) (X := X)) {j : X → E}
    (hj : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, E) ∞ j) {b : ℝ} (hb : 0 < b)
    (hl : ∀ x y, b * dist x y ≤ ‖j x - j y‖)
    {f : E → ℝ} (hg : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ (f ∘ j))
    {κ : ℝ} (hk : 0 ≤ κ)
    (hs : ∀ x y, f (j x) - f (j y) ≤ κ * L (j x - j y)) (x : X) :
    ∃ F : E → ℝ, (∃ u ∈ 𝓝 (j x), IsOpen u ∧ ContDiffOn ℝ ∞ F u) ∧
      (∀ v, fderiv ℝ F (j x) v ≤ κ * L v) ∧ ∀ᶠ y in 𝓝 x, F (j y) = f (j y) := by
  let e := chartAt (Rn n) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have ht := e.map_source hx
  have hu := e.open_target.mem_nhds ht
  have hj' := manifold_chart_smooth hj x
  have hg' := manifold_chart_smooth hg x
  have hi := inj_chart_fderiv_of_lower hc hj hb hl x
  obtain ⟨l, he, hdom⟩ := h.tangent_extension hk
    ((hj'.contDiffAt hu).differentiableAt (by simp))
    ((hg'.contDiffAt hu).differentiableAt (by simp)) hi
    (Eventually.of_forall fun y => hs (e.symm y) (e.symm (e x)))
  obtain ⟨F, hF, hd, hv⟩ := smooth_patch e.open_target ht hj' hg' hi l he
  have h0 : (j ∘ e.symm) (e x) = j x := congrArg j (e.left_inv hx)
  rw [h0] at hF hd
  refine ⟨F, hF, by rwa [hd], ?_⟩
  filter_upwards [(e.continuousAt hx).eventually hv, e.open_source.mem_nhds hx] with y hy hy'
  change F (j (e.symm (e y))) = f (j (e.symm (e y))) at hy
  rwa [e.left_inv hy'] at hy

/-- Local smooth extensions on the image and at the isolated point. The derivative
bound holds throughout each chosen neighbourhood, including on nearby image points. -/
theorem local_patches [CompactSpace X] {L : E → ℝ} (h : SlopeControl L)
    (hc : chart_metric (n := n) (X := X)) {j : X → E}
    (hj : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, E) ∞ j) (hj' : IsEmbedding j)
    {b : ℝ} (hb : 0 < b) (hl : ∀ x y, b * dist x y ≤ ‖j x - j y‖)
    (hz : (0:E) ∉ range j)
    {f : E → ℝ} (hg : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ (f ∘ j))
    {κ θ : ℝ} (hk : 0 < κ) (hθ : κ < θ)
    (hs : ∀ x y, f (j x) - f (j y) ≤ κ * L (j x - j y)) :
    ∀ p ∈ insert 0 (range j), ∃ (F : E → ℝ) (u : Set E),
      IsOpen u ∧ p ∈ u ∧ ContDiffOn ℝ ∞ F u ∧ ∀ z ∈ insert 0 (range j) ∩ u,
        F z = f z ∧ ∀ v, fderiv ℝ F z v ≤ θ * L v := by
  intro p hp
  rcases hp with rfl | ⟨x, rfl⟩
  · refine ⟨fun _ => f 0, (range j)ᶜ, (isCompact_range hj.continuous).isClosed.isOpen_compl,
      hz, contDiffOn_const, ?_⟩
    rintro z ⟨h₁, h₂⟩
    have he : z = 0 := h₁.resolve_right h₂
    refine ⟨congrArg f he.symm, fun v => ?_⟩
    simpa using mul_nonneg (hk.trans hθ).le (h.nonneg v)
  obtain ⟨F, ⟨u, hu, hu', hf⟩, hd, he⟩ := chart_patch h hc hj hb hl hg hk.le hs x
  rw [hj'.toIsInducing.nhds_eq_comap x, eventually_comap] at he
  have hn : ∀ᶠ z in 𝓝 (j x), z ≠ 0 := eventually_ne_nhds (by
    intro h0
    exact hz ⟨x,h0⟩)
  have hav : ∀ᶠ z in 𝓝 (j x), z ∈ u ∧ (z ∈ insert 0 (range j) →
      F z = f z ∧ ∀ v, fderiv ℝ F z v ≤ θ * L v) := by
    filter_upwards [hu, hn, he, h.slope_near hθ (hf.contDiffAt hu) hd] with z hzu hne hz' hdz
    refine ⟨hzu, fun hmem => ?_⟩
    obtain ⟨y, rfl⟩ := (show z = 0 ∨ z ∈ range j from hmem).resolve_left hne
    exact ⟨hz' y rfl, hdz⟩
  obtain ⟨v, hv, hv', hx⟩ := mem_nhds_iff.mp hav
  exact ⟨F, v, hv', hx, hf.mono (fun _ hmem => (hv hmem).1),
    fun _ hz' => (hv hz'.2).2 hz'.1⟩

end FourDimensions.Internal
end
end

