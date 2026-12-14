module

public import FourDimensions.Internal.Log.Patch
public import FourDimensions.Internal.Operator.Extension

/-! # Extension from a projective image -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The projection of a smooth field on the sphere can be treated directly
on a cap at each representative, including when it identifies antipodes. -/
theorem extend_sphere {L : E → ℝ} (h : SlopeControl L)
    {j : Rn 4 → E} (hj : ∀ x : Sphere, ContDiffAt ℝ ∞ j x.val)
    (he : ∀ x y : Sphere, x.val = -y.val → j x.val = j y.val)
    {b : ℝ} (hb : 0 < b) (hl : ∀ x y : Sphere, b * projectiveDist x y ≤ ‖j x.val - j y.val‖)
    {f : E → ℝ} {g : Rn 4 → ℝ} (hg : ∀ x : Sphere, ContDiffAt ℝ ∞ g x.val)
    (hmatch : ∀ x : Sphere, f (j x.val) = g x.val)
    (hk : IsCompact (range (fun x : Sphere => j x.val)))
    (hz : 0 ∉ range (fun x : Sphere => j x.val))
    {κ : ℝ} (hp : 0 < κ) (h1 : κ < 1)
    (hs : ∀ x ∈ insert 0 (range (fun z : Sphere => j z.val)),
      ∀ y ∈ insert 0 (range (fun z : Sphere => j z.val)), f x - f y ≤ κ * L (x-y)) :
    ∃ (G : E → ℝ) (k : ℝ), 0 < k ∧ k < 1 ∧ ContDiff ℝ ∞ G ∧
      (∀ x y, G x - G y ≤ k * L (x-y)) ∧
      (∃ R c : ℝ, 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → G x = c) ∧
      ∀ x ∈ insert 0 (range (fun z : Sphere => j z.val)), G x = f x := by
  let K := range (fun x : Sphere => j x.val)
  have hmem (x : Sphere) : j x.val ∈ insert 0 K := Or.inr ⟨x,rfl⟩
  obtain ⟨θ,ht,ht'⟩ := exists_between h1
  refine smooth_extension h (hk.insert 0) ⟨0,mem_insert _ _⟩ hp ht ht' hs ?_
  intro p hmem'
  rcases hmem' with rfl | ⟨x,rfl⟩
  · refine ⟨fun _ => f 0, Kᶜ, hk.isClosed.isOpen_compl, hz, contDiffOn_const, ?_⟩
    rintro z ⟨h₁, h₂⟩
    have he' : z = 0 := h₁.resolve_right h₂
    refine ⟨congrArg f he'.symm, fun v => ?_⟩
    simpa using mul_nonneg (hp.trans ht).le (h.nonneg v)
  obtain ⟨F,⟨u,hu,hu',hf⟩,hd,heq⟩ :=
    sphere_patch h hj he hb hl hg hmatch hp (fun x y => hs _ (hmem x) _ (hmem y)) x
  have hne : j x.val ≠ 0 := fun e => hz ⟨x,e⟩
  have hav : ∀ᶠ z in 𝓝 (j x.val), z ∈ u ∧ (z ∈ insert 0 K →
      F z = f z ∧ ∀ v, fderiv ℝ F z v ≤ θ * L v) := by
    filter_upwards [hu, eventually_ne_nhds hne, heq,
      h.slope_near ht (hf.contDiffAt hu) hd] with z hzu hne' hloc hdz
    exact ⟨hzu, fun hz' => ⟨hloc ((show z = 0 ∨ z ∈ K from hz').resolve_left hne'),hdz⟩⟩
  obtain ⟨v,hv,hv',hx⟩ := mem_nhds_iff.mp hav
  exact ⟨F,v,hv',hx,hf.mono (fun _ hmem => (hv hmem).1),
    fun _ hz' => (hv hz'.2).2 hz'.1⟩

end FourDimensions.Internal
end
end

