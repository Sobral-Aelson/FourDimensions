module

public import FourDimensions.Internal.Operator.Local
public import FourDimensions.Internal.Operator.Extension

/-! # Extension from a compact embedded image and an isolated point -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Manifold

/-- The embedding and extension arguments use only metric estimates on the image. -/
theorem extend_embedding {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
    [ChartedSpace (Rn n) X] [IsManifold 𝓘(ℝ, Rn n) ∞ X]
    (hc : chart_metric (n := n) (X := X)) {j : X → E}
    (hj : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, E) ∞ j)
    {b : ℝ} (hb : 0 < b) (hl : ∀ x y, b * dist x y ≤ ‖j x - j y‖)
    (hz : (0:E) ∉ range j) {f : E → ℝ}
    (hs : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ (f ∘ j))
    {L : E → ℝ} (hL : SlopeControl L) {κ : ℝ} (hk : 0 < κ) (h1 : κ < 1)
    (hsec : ∀ x ∈ insert 0 (range j), ∀ y ∈ insert 0 (range j),
      f x - f y ≤ κ * L (x - y)) :
    IsEmbedding j ∧ (∀ x : X, Function.Injective (mfderiv 𝓘(ℝ, Rn n) 𝓘(ℝ, E) j x)) ∧
    ∃ (g : E → ℝ) (k : ℝ), 0 < k ∧ k < 1 ∧ ContDiff ℝ ∞ g ∧
      (∀ x y, g x - g y ≤ k * L (x-y)) ∧
      (∃ R c : ℝ, 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → g x = c) ∧
      ∀ x ∈ insert 0 (range j), g x = f x := by
  have hinj : Function.Injective j := by
    intro x y hxy
    have h := hl x y
    rw [hxy, sub_self, norm_zero] at h
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right h hb)
  have hemb := (hj.continuous.isClosedEmbedding hinj).isEmbedding
  refine ⟨hemb, inj_mfderiv_of_lower hc hj hb hl, ?_⟩
  let K : Set E := insert 0 (range j)
  have hK : IsCompact K := (isCompact_range hj.continuous).insert _
  have hjK (x) : j x ∈ K := Or.inr (mem_range_self _)
  have h0 : (0 : E) ∈ K := mem_insert _ _
  obtain ⟨θ, hθ, hθ1⟩ := exists_between h1
  have hp := local_patches hL hc hj hemb hb hl hz hs hk hθ
    (fun x y => hsec _ (hjK x) _ (hjK y))
  exact smooth_extension hL hK ⟨_, h0⟩ hk hθ hθ1 hsec hp

end FourDimensions.Internal
end
end

