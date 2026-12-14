module

public import FourDimensions.Internal.Rational.Jets
public import FourDimensions.Statements.HolderPatch

/-! # From the two-jet norm to the prescribed Hölder tolerance

Within each coordinate patch the disjoint union metric is exactly the
Euclidean distance. Currying is isometric, so neither step enlarges
the tolerance.
-/

public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Manifold

namespace FourDimensions.Internal

private theorem norm_two_jet_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x y : E) :
    ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ =
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ := by
  rw [← dist_eq_norm]
  simp only [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_zero_eq_comp,
    Function.comp_apply, LinearIsometryEquiv.dist_map]
  exact dist_eq_norm _ _

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
    {S S₀ : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))}

attribute [local instance] Metric.Sigma.metricSpace arrayModule holderModule

/-- A closed ball in the two-jet norm controls each open chart with the
same constant for all three orders and the Hessian Hölder quotient. -/
theorem matchesJets.patch {z : JetArray α S} {u : Field2 n X}
    (hs : openChartCover S) (hu : matchesJets z u) {δ : ℝ} (h : ‖z‖ ≤ δ) (t : ↥S) :
    holder_patch α δ t.val.2 (u.val ∘ t.val.1.symm) := by
  let f := u.val ∘ t.val.1.symm
  rw [Prod.norm_def, max_le_iff] at h
  have hj (x) (hx : x ∈ t.val.2) :
      ‖fderiv ℝ f x‖ ≤ δ ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ δ := by
    have hb := (holderEval_bound z.2 (⟨t,⟨x,hx⟩⟩ : ChartSites S)).trans h.2
    rw [hu.2, Prod.norm_def, max_le_iff] at hb
    exact hb
  refine ⟨fun x hx => ?_, fun j hj' x hx => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨he, _, _, hsub⟩ := hs.1 _ t.property
    exact (u.property.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he))).contDiffOn
        |>.contDiffAt (t.val.1.open_target.mem_nhds (hsub (subset_closure hx)))
  · interval_cases j
    · rw [norm_iteratedFDeriv_zero, Function.comp_apply, ← hu.1]
      exact (holderEval_bound z.1 _).trans h.1
    · rw [norm_iteratedFDeriv_one]
      exact (hj x hx).1
    · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
      exact (hj x hx).2
  · have hb := holderEval_sub z.2 (⟨t,⟨x,hx⟩⟩ : ChartSites S) (⟨t,⟨y,hy⟩⟩ : ChartSites S)
    rw [hu.2, hu.2, Prod.norm_def, max_le_iff, Metric.Sigma.dist_same,
      Subtype.dist_eq, dist_eq_norm] at hb
    rw [norm_two_jet_sub]
    exact hb.2.trans (mul_le_mul_of_nonneg_right h.2 (by positivity))

/-- Restrict the chart bounds to every prescribed set contained in
a patch with the same coordinate map. -/
theorem matchesJets.patches {z : JetArray α S} {u : Field2 n X}
    (hs : openChartCover S) (hu : matchesJets z u) {δ : ℝ} (h : ‖z‖ ≤ δ)
    (hc : ∀ t ∈ S₀, ∃ t' ∈ S, t'.1 = t.1 ∧ t.2 ⊆ t'.2) :
    ∀ t ∈ S₀, holder_patch α δ t.2 (u.val ∘ t.1.symm) := by
  intro t ht
  obtain ⟨t', ht', he, hsub⟩ := hc t ht
  rw [← he]
  obtain ⟨hd, hm, hh⟩ := hu.patch hs h ⟨t',ht'⟩
  exact ⟨fun x hx => hd x (hsub hx), fun j hj x hx => hm j hj x (hsub hx),
    fun x hx y hy => hh x (hsub hx) y (hsub hy)⟩

end FourDimensions.Internal
end
end
