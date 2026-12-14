module

public import FourDimensions.Internal.Stage.SymbolOpen

/-! # Simultaneous perturbations of the operator and the matrix field -/

public section
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff Manifold

namespace FourDimensions.Internal

/-- Separate tolerances for the derivative on all matrices and the
matrix field on the compact manifold can be replaced by one margin.
Uniform continuity of the base derivative is needed only on a ball. -/
theorem exists_ellipticity_margin {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
    [ChartedSpace (Rn n) X] [IsManifold 𝓘(ℝ, Rn n) ∞ X]
    {H : Field2 n X → X → Sym} {h₀ : Field2 n X} {F : Sym → ℝ}
    (hc : ellipticCharts F H h₀) (hf : ContDiff ℝ ∞ F) (hh : Continuous (H h₀)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : Sym → ℝ) (u : Field2 n X),
      (∀ M, ‖fderiv ℝ G M - fderiv ℝ F M‖ ≤ δ) →
      (∀ x, ‖H u x - H h₀ x‖ ≤ δ) → pointwiseElliptic G H u := by
  obtain ⟨ε,hε,h⟩ := exists_symbol_margin hc
  obtain ⟨R,hR⟩ := (isCompact_range hh).isBounded.exists_norm_le
  let K := closedBall (0 : Sym) (R + 1)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hd := (hf.continuous_fderiv (by simp)).continuousOn (s := K)
  obtain ⟨r,hr,hu⟩ := (Metric.uniformContinuousOn_iff (f := fderiv ℝ F) (s := K)).mp
    (hk.uniformContinuousOn_of_continuous hd) (ε/2) (half_pos hε)
  refine ⟨min (ε/2) (min 1 (r/2)),by positivity,?_⟩
  intro G u hg hm
  apply h
  intro x
  let A := H h₀ x
  let B := H u x
  have ha : ‖A‖ ≤ R := hR _ (mem_range_self x)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ((hm x).trans (min_le_right _ _))
  have hB : B ∈ K := by
    apply mem_closedBall_zero_iff.mpr
    have ht : ‖B - A‖ ≤ 1 := h₁
    exact (show ‖B‖ ≤ ‖A‖ + ‖B - A‖ by
      simpa only [add_sub_cancel] using norm_add_le A (B - A)).trans (add_le_add ha ht)
  have hA : A ∈ K := mem_closedBall_zero_iff.mpr (ha.trans (lt_add_one _).le)
  have hl : dist B A < r := (dist_eq_norm B A).le.trans_lt (h₂.trans_lt (half_lt_self hr))
  have hdB := hu B hB A hA hl
  have hgB : dist (fderiv ℝ G B) (fderiv ℝ F B) ≤ ε/2 :=
    (dist_eq_norm (fderiv ℝ G B) (fderiv ℝ F B)).le.trans ((hg B).trans (min_le_left _ _))
  exact (dist_eq_norm (fderiv ℝ G B) (fderiv ℝ F A)).symm.le.trans
    ((dist_triangle _ (fderiv ℝ F B) _).trans
      ((add_le_add hgB hdB.le).trans_eq (add_halves ε)))

end FourDimensions.Internal
end
end
