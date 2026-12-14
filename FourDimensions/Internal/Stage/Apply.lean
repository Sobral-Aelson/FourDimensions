module

public import FourDimensions.Internal.Stage.Relative
public import FourDimensions.Statements.ExistsOperator
public import FourDimensions.Internal.Rational.Cover

/-! # From the operator to uniform approximation on a compact quotient -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

namespace FourDimensions.Internal


/-- Use a finite cover for a prescribed uniform tolerance. -/
theorem perturb_on_quotient (analysis : ClassicalAnalysis.{0}) {n : ℕ} {X : Type}
    [MetricSpace X] [CompactSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] (W : Submodule ℝ Sym)
    (hw : ∀ Z ∈ W, tr Z = 0) (hm : chart_metric (n := n) (X := X))
    (H : Field2 n X → X → Sym) (h₀ : Field2 n X)
    (hh : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ h₀.val)
    (hH : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ (H h₀))
    (hcrit : criterion W (H h₀))
    (hc : ∀ F : Sym → ℝ, ContDiff ℝ ∞ F → elliptic F → ellipticCharts F H h₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (h : Field2 n X) (G : Sym → ℝ),
      ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ h.val ∧ (∀ x, |h.val x - h₀.val x| ≤ δ) ∧
      elliptic G ∧ rational_no_poles G ∧ G 0 = 0 ∧ ∀ p, ∀ Z ∈ W, G (H h p + Z) = 0 := by
  obtain ⟨_,_,_,_,F,g,hf,he,hrep,hconst,h0,hz⟩ :=
    FourDimensions.exists_operator n X W (H h₀) hw hm hH hcrit
  obtain ⟨S,hS,hs,cover⟩ := finite_patch_cover n X
  obtain ⟨h,G,hsmooth,hp,hG⟩ := exists_rational_perturbation_of_classical analysis
    n X W H h₀ F hw hm hh hH hcrit hf he ⟨g,hrep,hconst⟩ h0 hz (hc F hf he)
    ⟨1/2,by constructor <;> norm_num⟩ S hS hs δ hδ
  exact ⟨h,G,hsmooth,patch_sup_bound (u := h.val) (v := h₀.val) cover hp,hG⟩

end FourDimensions.Internal
end
end

