module

public import FourDimensions.Statements.Coefficients
public import FourDimensions.Internal.Stage.ChainMatrix
public import FourDimensions.Internal.Stage.JetCoeff

/-! # Smooth matrix coefficients on local sections -/

public section
noncomputable section
set_option autoImplicit false
open scoped ContDiff Manifold

namespace FourDimensions.Internal

variable {n : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X]

/-- Compute the coefficients along a smooth right inverse of the coordinates.
The leading matrices in the symbol formula are those of the chart operator. -/
theorem chart_matrices (H : Field2 n X → X → Sym)
    (e : OpenPartialHomeomorph X (Rn n)) (he : e ∈ atlas (Rn n) X)
    (σ : Rn n → Rn 4) (φ : Rn 4 → Rn n) (d : Rn 4 → ℝ)
    (hs : ContDiffOn ℝ ∞ σ e.target) (hp : ∀ y ∈ e.target, φ (σ y) = y)
    (hφ : ∀ y ∈ e.target, ContDiffAt ℝ ∞ φ (σ y))
    (hd : ∀ y ∈ e.target, ContDiffAt ℝ ∞ d (σ y))
    (hH : ∀ (h : Field2 n X) y, y ∈ e.target →
      H h (e.symm y) = hessMatrix (fun z => d z + ‖z‖ ^ 2 * h.val (e.symm (φ z))) (σ y)) :
    ∃ b c d' a, coefficients H e he b c d' a ∧ ∀ y ∈ e.target, ∀ i j w,
      form (a i j y) w w = ‖σ y‖ ^ 2 * (fderiv ℝ φ (σ y) w i * fderiv ℝ φ (σ y) w j) := by
  let r := fun z : Rn 4 => ‖z‖ ^ 2
  have hr : ContDiff ℝ ∞ r := contDiff_norm_sq ℝ
  obtain ⟨b,a,hm⟩ := local_matrices φ r
  have hm' (y : Rn n) (hy : y ∈ e.target) := hm (σ y) (hφ y hy) hr.contDiffAt
  have pull (g : Rn 4 → Sym) (hg : ∀ y ∈ e.target, ContDiffAt ℝ ∞ g (σ y)) :
      ContDiffOn ℝ ∞ (g ∘ σ) e.target :=
    fun y hy => ((hg y hy).comp y (hs.contDiffAt (e.open_target.mem_nhds hy))).contDiffWithinAt
  refine ⟨hessMatrix d ∘ σ, hessMatrix r ∘ σ, fun i => b i ∘ σ, fun i j => a i j ∘ σ,
    ⟨pull _ ?_, pull _ ?_, fun i => pull _ ?_, fun i j => pull _ ?_, ?_⟩,
    fun y hy => (hm' y hy).2.2.2⟩
  · exact fun y hy => hessMatrix_smooth ((hd y hy).of_le (by simp))
  · exact fun _ _ => hessMatrix_smooth (hr.contDiffAt.of_le (by simp))
  · exact fun y hy => (hm' y hy).1 i
  · exact fun y hy => (hm' y hy).2.1 i j
  intro h y hy
  let f := h.val ∘ e.symm
  have hf : ContDiffAt ℝ 2 f (φ (σ y)) := by
    rw [hp y hy]
    exact (h.property.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he))).contDiffOn
      |>.contDiffAt (e.open_target.mem_nhds hy)
  obtain ⟨_,_,hb,ha⟩ := hm' y hy
  have heq := weighted_matrix φ r d (σ y) ((hφ y hy).of_le (by simp))
    (hr.contDiffAt.of_le (by simp)) ((hd y hy).of_le (by simp)) f hf
    (fun i => b i (σ y)) (fun i j => a i j (σ y)) hb ha
  rw [hp y hy] at heq
  exact (hH h y hy).trans heq

end FourDimensions.Internal
end
end
