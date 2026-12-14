module

public import FourDimensions.Internal.Operator.Embedding
public import FourDimensions.Internal.Operator.Secants
public import FourDimensions.Internal.Operator.Ellipticity

/-! # Four-dimensional singular solutions -/
public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
namespace FourDimensions.Internal

/-- Proposition 2.1. The projected embedding and an operator with the prescribed zeros. -/
theorem exists_operator :
    ∀ (n : ℕ) (X : Type*) [MetricSpace X] [CompactSpace X] [ChartedSpace (Rn n) X]
      [IsManifold 𝓘(ℝ, Rn n) ∞ X] (W : Submodule ℝ Sym) (H : X → Sym),
    (∀ Z ∈ W, tr Z = 0) → chart_metric (n := n) (X := X) →
    ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ H → criterion W H →
    let j := (project W) ∘ H
    ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ↥(normalSpace W)) ∞ j ∧
    Topology.IsEmbedding j ∧
    (∀ p : X, Function.Injective (mfderiv 𝓘(ℝ, Rn n) 𝓘(ℝ, ↥(normalSpace W)) j p)) ∧
    (0 : ↥(normalSpace W)) ∉ range j ∧
    ∃ (F : Sym → ℝ) (g : ↥(normalSpace W) → ℝ),
      ContDiff ℝ ∞ F ∧ elliptic F ∧ (∀ M, F M = tr M / 4 + g (project W M)) ∧
      (∃ R k : ℝ, 0 < R ∧ ∀ y, R ≤ ‖y‖ → g y = k) ∧
      F 0 = 0 ∧ ∀ p : X, ∀ Z ∈ W, F (H p + Z) = 0 := by
  intro n X _ _ _ _ W H hw hc hH hcrit j
  have projSmooth : ContDiff ℝ ∞ (project W) :=
    @ContinuousLinearMap.contDiff ℝ Sym ↥(normalSpace W) _ inferInstance inferInstance
      inferInstance inferInstance ∞ (project W)
  have hj : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ↥(normalSpace W)) ∞ j :=
    projSmooth.contMDiff.comp hH
  obtain ⟨⟨b, hb, hl⟩, hz, f, κ, hk, h1, hf0, he, hsec⟩ :=
    secant_data W hw H hH.continuous hcrit (manifold_lip hc hH)
  let L : ↥(normalSpace W) → ℝ := fun x => supportMax W x
  have hL : SlopeControl L :=
    ⟨support_lower W hw, fun v => support_upper W hw v,
      fun x y => support_add_le W hw x y, fun t ht v => support_smul W hw t ht.le v⟩
  let K : Set ↥(normalSpace W) := insert 0 (range j)
  have hjK (x) : j x ∈ K := Or.inr (mem_range_self _)
  have h0 : (0 : ↥(normalSpace W)) ∈ K := mem_insert _ _
  have hs : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ (f ∘ j) := by
    have ha : f ∘ j = (fun M => -(trCLM M / 4)) ∘ H := funext he
    rw [ha]
    exact (show ContDiff ℝ ∞ (fun M => -(trCLM M / 4)) from
      (trCLM.contDiff.div_const 4).neg).contMDiff.comp hH
  obtain ⟨hemb, hi, g, k, hk0, hk1, hg, hd, hcst, hmatch⟩ :=
    @extend_embedding ↥(normalSpace W) inferInstance inferInstance inferInstance
      n X _ _ _ _ hc j hj _ hb hl hz f hs L hL κ hk h1 hsec
  refine ⟨hj, hemb, hi, hz, fun M => tr M / 4 + g (project W M), g,
    (trCLM.contDiff.div_const 4).add (hg.comp projSmooth),
    elliptic_of_slope W hw g hk0 hk1 hd, fun _ => rfl, hcst, ?_, ?_⟩
  · change tr 0 / 4 + g (project W 0) = 0
    rw [tr_zero, map_zero, hmatch _ h0, hf0]
    norm_num
  · intro x Z hZ
    change tr (H x + Z) / 4 + g (project W (H x + Z)) = 0
    rw [tr_add, hw Z hZ, add_zero, map_add, project_kill W Z hZ, add_zero]
    change tr (H x) / 4 + g (j x) = 0
    rw [hmatch _ (hjK x)]
    exact (congrArg (tr (H x) / 4 + ·) (he x)).trans (add_neg_cancel _)

end FourDimensions.Internal
end
end
