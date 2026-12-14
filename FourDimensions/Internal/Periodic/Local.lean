module

public import FourDimensions.Statements.Rn
public import FourDimensions.Internal.Operator.Inverse
public import FourDimensions.Internal.Operator.Extension

/-! # Extension on a regular cover of the compact image -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact image is covered by regular parametrizations. The lifting
condition allows many preimages, but each one parametrizes a whole local piece. -/
private theorem image_patches {L : E → ℝ} (h : SlopeControl L)
    {U : Set (Rn 4)} (hu : IsOpen U) {j : Rn 4 → E} (hj : ContDiffOn ℝ ∞ j U)
    (hi : ∀ x ∈ U, Function.Injective (fderiv ℝ j x))
    (ho : ∀ x ∈ U, ∀ V ∈ 𝓝 x, ∀ᶠ z in 𝓝 (j x), z ∈ Set.image j U → z ∈ Set.image j V)
    (hk : IsCompact (Set.image j U)) (hz : (0:E) ∉ Set.image j U) {f : E → ℝ}
    (hg : ContDiffOn ℝ ∞ (f ∘ j) U) {κ θ : ℝ} (hp : 0 < κ) (ht : κ < θ)
    (hs : ∀ x ∈ insert 0 (Set.image j U), ∀ y ∈ insert 0 (Set.image j U), f x - f y ≤ κ * L (x-y)) :
    ∀ p ∈ insert 0 (Set.image j U), ∃ (F : E → ℝ) (u : Set E),
      IsOpen u ∧ p ∈ u ∧ ContDiffOn ℝ ∞ F u ∧ ∀ z ∈ insert 0 (Set.image j U) ∩ u,
        F z = f z ∧ ∀ v, fderiv ℝ F z v ≤ θ * L v := by
  intro p hmem
  rcases hmem with rfl | ⟨x, hx, rfl⟩
  · refine ⟨fun _ => f 0, (Set.image j U)ᶜ, hk.isClosed.isOpen_compl, hz, contDiffOn_const, ?_⟩
    rintro z ⟨h₁, h₂⟩
    have he : z = 0 := h₁.resolve_right h₂
    refine ⟨congrArg f he.symm, fun v => ?_⟩
    simpa using mul_nonneg (hp.trans ht).le (h.nonneg v)
  have hux := hu.mem_nhds hx
  have hjx (a) (ha : a ∈ U) : j a ∈ insert 0 (Set.image j U) :=
    Or.inr (mem_image_of_mem j ha)
  obtain ⟨l, hlin, hbound⟩ := h.tangent_extension hp.le
    ((hj.contDiffAt hux).differentiableAt (by simp))
    ((hg.contDiffAt hux).differentiableAt (by simp)) (hi x hx)
    (eventually_of_mem hux fun y hy => hs _ (hjx y hy) _ (hjx x hx))
  obtain ⟨F, ⟨u, huf, hu', hf⟩, hd, he⟩ := smooth_patch hu hx hj hg (hi x hx) l hlin
  have hne : j x ≠ 0 := fun e => hz ⟨x, hx, e⟩
  have hdom : ∀ v, fderiv ℝ F (j x) v ≤ κ * L v := by rwa [hd]
  have hav : ∀ᶠ z in 𝓝 (j x), z ∈ u ∧ (z ∈ insert 0 (Set.image j U) →
      F z = f z ∧ ∀ v, fderiv ℝ F z v ≤ θ * L v) := by
    filter_upwards [huf, eventually_ne_nhds hne, ho x hx _ he,
      h.slope_near ht (hf.contDiffAt huf) hdom] with z hzu hne' hloc hdz
    refine ⟨hzu, fun hmem => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hloc ((show z = 0 ∨ z ∈ Set.image j U from hmem).resolve_left hne')
    exact ⟨hy, hdz⟩
  obtain ⟨v, hv, hv', hx'⟩ := mem_nhds_iff.mp hav
  exact ⟨F, v, hv', hx', hf.mono (fun _ hmem => (hv hmem).1),
    fun _ hz' => (hv hz'.2).2 hz'.1⟩

/-- Version of the extension used on the logarithmic phase cover. -/
theorem extend_image {L : E → ℝ} (h : SlopeControl L)
    {U : Set (Rn 4)} (hu : IsOpen U) {j : Rn 4 → E} (hj : ContDiffOn ℝ ∞ j U)
    (hi : ∀ x ∈ U, Function.Injective (fderiv ℝ j x))
    (ho : ∀ x ∈ U, ∀ V ∈ 𝓝 x, ∀ᶠ z in 𝓝 (j x), z ∈ Set.image j U → z ∈ Set.image j V)
    (hk : IsCompact (Set.image j U)) (hz : (0:E) ∉ Set.image j U) {f : E → ℝ}
    (hg : ContDiffOn ℝ ∞ (f ∘ j) U) {κ : ℝ} (hp : 0 < κ) (h1 : κ < 1)
    (hs : ∀ x ∈ insert 0 (Set.image j U), ∀ y ∈ insert 0 (Set.image j U), f x - f y ≤ κ * L (x-y)) :
    ∃ (g : E → ℝ) (k : ℝ), 0 < k ∧ k < 1 ∧ ContDiff ℝ ∞ g ∧
      (∀ x y, g x - g y ≤ k * L (x-y)) ∧
      (∃ R c : ℝ, 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → g x = c) ∧
      ∀ x ∈ insert 0 (Set.image j U), g x = f x := by
  obtain ⟨θ, ht, ht'⟩ := exists_between h1
  exact smooth_extension h (hk.insert _) ⟨0,mem_insert _ _⟩ hp ht ht' hs
    (image_patches h hu hj hi ho hk hz hg hp ht hs)

end FourDimensions.Internal
end
end

