module

public import FourDimensions.Internal.Rational.Zero
public import FourDimensions.Internal.Rational.DimensionZero
public import FourDimensions.Internal.Rational.FiniteInterpolation

/-! # Exact rational perturbations on compact zero-dimensional manifolds -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open scoped Manifold

/-- Proposition 6.1 in dimension zero. Finitely many exact interpolation
conditions suffice. The same smooth field works for every neighborhood. -/
theorem perturbation_zero_dimensional (X : Type*) [MetricSpace X] [CompactSpace X]
    [ChartedSpace (Rn 0) X] [IsManifold 𝓘(ℝ, Rn 0) ∞ X] (W : Submodule ℝ Sym)
    (H : Field2 0 X → X → Sym) (h₀ : Field2 0 X) (F : Sym → ℝ)
    (hw : ∀ Z ∈ W, tr Z = 0) (hh : ContMDiff 𝓘(ℝ, Rn 0) 𝓘(ℝ, ℝ) ∞ h₀.val)
    (hf : ContDiff ℝ ∞ F) (he : elliptic F)
    (hg : ∃ g : ↥(normalSpace W) → ℝ, (∀ M, F M = tr M / 4 + g (project W M)) ∧
      ∃ R k : ℝ, 0 < R ∧ ∀ y, R ≤ ‖y‖ → g y = k)
    (h0 : F 0 = 0) (hz : ∀ p : X, ∀ Z ∈ W, F (H h₀ p + Z) = 0)
    (α : Ioo (0 : ℝ) 1) (S : Set (OpenPartialHomeomorph X (Rn 0) × Set (Rn 0)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (h : Field2 0 X) (Gstar : Sym → ℝ),
      ContMDiff 𝓘(ℝ, Rn 0) 𝓘(ℝ, ℝ) ∞ h.val ∧
      (∀ t ∈ S, holder_patch α δ t.2 (fun y => h.val (t.1.symm y) - h₀.val (t.1.symm y))) ∧
      elliptic Gstar ∧ rational_no_poles Gstar ∧ Gstar 0 = 0 ∧
      ∀ p : X, ∀ Z ∈ W, Gstar (H h p + Z) = 0 := by
  have hx := finite_zero_dimensional X
  have hj (p : X) : F (H h₀ p) = 0 := by
    simpa only [add_zero] using hz p 0 W.zero_mem
  obtain ⟨G,hel,hr,ho,ht⟩ := rational_finite_interpolation W hw hf he hg h0 (H h₀) hj
  refine ⟨h₀,G,hh,?_,hel,hr,ho,ht⟩
  intro t _
  simp only [sub_self]
  exact holder_patch_zero α hδ t.2

end FourDimensions.Internal
end
end

