module

public import FourDimensions.Internal.Periodic.Local
public import FourDimensions.Internal.Operator.Secants
public import FourDimensions.Internal.Operator.Ellipticity

/-! # Operator construction from compact image data -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

/-- The compact set of actual matrices carries the induced distance. Its
projection is parametrized by smooth local lifts from the open spatial domain. -/
theorem operator_of_image (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0)
    {U : Set (Rn 4)} (hu : IsOpen U) (H : Rn 4 → Sym) (hH : ContDiffOn ℝ ∞ H U)
    (hs : IsCompact (Set.image H U)) (hc : criterion W (fun x : ↥(Set.image H U) => x.val))
    (hi : ∀ x ∈ U, Function.Injective (fderiv ℝ ((project W) ∘ H) x))
    (ho : ∀ x ∈ U, ∀ V ∈ 𝓝 x, ∀ᶠ z in 𝓝 ((project W) (H x)),
      z ∈ Set.image ((project W) ∘ H) U → z ∈ Set.image ((project W) ∘ H) V) :
    ∃ F : Sym → ℝ, elliptic F ∧ ContDiff ℝ ∞ F ∧ F 0 = 0 ∧ ∀ x ∈ U, F (H x) = 0 := by
  let S := Set.image H U
  let _ : CompactSpace ↥S := isCompact_iff_compactSpace.mp hs
  let J : ↥S → Sym := fun x => x.val
  have hJL : ∃ L : ℝ, 0 < L ∧ ∀ x y, ‖J x - J y‖ ≤ L * dist x y := by
    refine ⟨1,zero_lt_one,fun x y => ?_⟩
    rw [one_mul, Subtype.dist_eq, dist_eq_norm]
  obtain ⟨_, hz, f, κ, hk, h1, hf0, he, hsec⟩ :=
    secant_data W hw J continuous_subtype_val hc hJL
  let j := (project W) ∘ H
  have hr : range ((project W) ∘ J) = Set.image j U := by
    ext z
    constructor
    · rintro ⟨⟨M,⟨x,hx,rfl⟩⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨H x,mem_image_of_mem H hx⟩,rfl⟩
  rw [hr] at hz hsec
  have projSmooth : ContDiff ℝ ∞ (project W) :=
    @ContinuousLinearMap.contDiff ℝ Sym ↥(normalSpace W) _ inferInstance inferInstance
      inferInstance inferInstance ∞ (project W)
  have hj : ContDiffOn ℝ ∞ j U := projSmooth.comp_contDiffOn hH
  have heq (x) (hx : x ∈ U) : f (j x) = -(tr (H x) / 4) := he ⟨_,mem_image_of_mem H hx⟩
  have hg' : ContDiffOn ℝ ∞ (f ∘ j) U := by
    have hg : ContDiff ℝ ∞ (fun M => -(trCLM M / 4)) :=
      (trCLM.contDiff.div_const 4).neg
    exact (hg.comp_contDiffOn hH).congr (fun x hx => heq x hx)
  have hK : IsCompact (Set.image j U) := by
    rw [← hr]
    exact isCompact_range (projSmooth.continuous.comp continuous_subtype_val)
  let L : ↥(normalSpace W) → ℝ := fun x => supportMax W x
  have hL : SlopeControl L :=
    ⟨support_lower W hw, fun v => support_upper W hw v,
      fun x y => support_add_le W hw x y, fun t ht v => support_smul W hw t ht.le v⟩
  obtain ⟨g,k,hk0,hk1,hg,hd,_,hmatch⟩ :=
    @extend_image ↥(normalSpace W) inferInstance inferInstance inferInstance L hL
      U hu j hj hi ho hK hz f hg' κ hk h1 hsec
  refine ⟨fun M => tr M / 4 + g (project W M), elliptic_of_slope W hw g hk0 hk1 hd,
    (trCLM.contDiff.div_const 4).add (hg.comp projSmooth), ?_, ?_⟩
  · change tr 0 / 4 + g (project W 0) = 0
    rw [tr_zero, map_zero, hmatch _ (mem_insert _ _), hf0]
    norm_num
  · intro x hx
    change tr (H x) / 4 + g (j x) = 0
    rw [hmatch _ (Or.inr (mem_image_of_mem j hx)), heq x hx, add_neg_cancel]

end FourDimensions.Internal
end
end

