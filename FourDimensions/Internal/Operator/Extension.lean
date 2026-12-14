module

public import FourDimensions.Internal.Operator.Tube
public import FourDimensions.Internal.Operator.Glue
public import FourDimensions.Internal.Operator.Envelope
public import FourDimensions.Internal.Operator.Blend

/-! # A smooth extension with a strict one-sided slope bound -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Extend prescribed values by first making the function smooth near the compact
set, and then smoothing the capped envelope only away from it. -/
theorem smooth_extension {L : E → ℝ} (h : SlopeControl L) {K : Set E}
    (hK : IsCompact K) (hne : K.Nonempty) {f : E → ℝ} {κ θ : ℝ}
    (hk : 0 < κ) (ht : κ < θ) (h1 : θ < 1)
    (hs : ∀ x ∈ K, ∀ y ∈ K, f x - f y ≤ κ * L (x-y))
    (hp : ∀ p ∈ K, ∃ (F : E → ℝ) (u : Set E),
      IsOpen u ∧ p ∈ u ∧ ContDiffOn ℝ ∞ F u ∧ ∀ z ∈ K ∩ u,
        F z = f z ∧ ∀ v, fderiv ℝ F z v ≤ θ * L v) :
    ∃ (g : E → ℝ) (k : ℝ), 0 < k ∧ k < 1 ∧ ContDiff ℝ ∞ g ∧
      (∀ x y, g x - g y ≤ k * L (x-y)) ∧
      (∃ R c : ℝ, 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → g x = c) ∧ ∀ x ∈ K, g x = f x := by
  obtain ⟨G, hG, hG'⟩ := glue_patches L θ hK f hp
  have hsec : ∀ x ∈ K, ∀ y ∈ K, G x - G y ≤ θ * L (x-y) := by
    intro x hx y hy
    rw [(hG' x hx).1, (hG' y hy).1]
    exact (hs x hx y hy).trans (mul_le_mul_of_nonneg_right ht.le (h.nonneg _))
  obtain ⟨t, ht', ht1⟩ := exists_between h1
  obtain ⟨V, hV, hi, hv⟩ :=
    h.slope_tube ht' hK hG hsec (fun x hx => (hG' x hx).2)
  have hkv : K ⊆ V := hi.trans interior_subset
  have hpos := (hk.trans ht).trans ht'
  obtain ⟨m, hm, hc, he⟩ :=
    capped_extension h hpos hV (hne.mono hkv) hG.continuous hv
  obtain ⟨g, k, hp', hk', hg, hl, hconst, heq⟩ :=
    smooth_blend h hpos ht1 hK hm hc ⟨interior V, isOpen_interior, hi,
      hG.contDiffOn.congr fun x hx => he x (interior_subset hx)⟩
  exact ⟨g, k, hp', hk', hg, hl, hconst, fun x hx =>
    (heq x hx).trans ((he x (hkv hx)).trans (hG' x hx).1)⟩

end FourDimensions.Internal
end
end

