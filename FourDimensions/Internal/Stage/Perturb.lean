module

public import FourDimensions.Internal.Stage.Pair
public import FourDimensions.Internal.Stage.Space
public import FourDimensions.Internal.Stage.SymbolStable

/-! # Ellipticity and exact zeros at one common index -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

namespace FourDimensions.Internal

universe u

variable {n : ℕ} {X : Type u} [MetricSpace X] [CompactSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
  {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {H : Field2 n X → X → Sym} {h₀ : Field2 n X} {F : Sym → ℝ}

open Metric

attribute [local instance] normalPartInner normalProductInner normalProductFinite

/-- Realize the corrected equation using the stereographic map into
the orthogonal sum. The order of the tolerances keeps both derivative
and field errors below the ellipticity margin. -/
theorem corrected_field [CompleteSpace U] (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0)
    (path : SchauderPath n X) (u : U → Field2 n X) (i : U →L[ℝ] HolderSpace α X ℝ)
    (hu : JetDomain u i) (hc : ellipticCharts F H h₀) (hf : ContDiff ℝ ∞ F) (he : elliptic F)
    (hh : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ (H h₀)) (hz : ∀ x, F (H h₀ x) = 0)
    (M : HolderSpace α X Sym) (A : U →L[ℝ] HolderSpace α X Sym)
    (hM : ∀ x, holderEval α Sym x M = H h₀ x)
    (hA : ∀ v x, holderEval α Sym x (A v) = H (u v) x - H (fieldConst n X 0) x)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    (s : SphereModel (WithLp 2 (↥(normalSpace W) × ℝ)) Q)
    {f : WithLp 2 (↥(normalSpace W) × ℝ) → ℝ}
    (hsm : ContDiff ℝ ∞ f) (ho : f (stereo 0) = 0)
    (hrep : ∀ M, F M = tr M / 4 + f (stereo (project W M)))
    {L : ℝ} (hlip : ∀ x y, ‖stereo (project W (H h₀ x)) - stereo (project W (H h₀ y))‖ ≤
      L * dist x y)
    (hd : @ExtensionBound (WithLp 2 (↥(normalSpace W) × ℝ)) _ (normalProductInner W) X U _ _ _ α i (stereo ∘ project W ∘ H h₀)
      ⟨stereo 0,mem_sphere_zero_iff_norm.mpr (stereo_norm (0 : ↥(normalSpace W)))⟩)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (v : U) (G : Sym → ℝ), ‖v‖ ≤ δ ∧ ContDiff ℝ ∞ G ∧ elliptic G ∧
      rational_no_poles G ∧ G 0 = 0 ∧ pointwiseElliptic G H (fieldLine h₀ (u v) 1) ∧
      ∀ x, ∀ Z ∈ W, G (H (fieldLine h₀ (u v) 1) x + Z) = 0 := by
  let V := WithLp 2 (↥(normalSpace W) × ℝ)
  let o : ↥(sphere (0 : V) 1) :=
    ⟨stereo 0,mem_sphere_zero_iff_norm.mpr (stereo_norm (0 : ↥(normalSpace W)))⟩
  let b := stdOrthonormalBasis ℝ V
  obtain ⟨q₀,hev⟩ := s.smooth f hsm
  obtain ⟨ρ,hρ,hmargin⟩ := exists_ellipticity_margin hc hf hh.continuous
  obtain ⟨η,hη,hrec⟩ := recover_near W hw hf he s b q₀ f hsm hrep hev hρ
  have hseq := marked_sequence s b o q₀ f hsm ho hev
  let z := fun m => stereo (project W m)
  have hπ : ContDiff ℝ ∞ (project W) :=
    @ContinuousLinearMap.contDiff ℝ Sym ↥(normalSpace W) _ inferInstance inferInstance
      inferInstance inferInstance ∞ (project W)
  have hs : ContDiff ℝ ∞ z := stereo_smooth.comp hπ
  have hn (m) : ‖z m‖ = 1 := stereo_norm _
  have hF (m) : F m = tr m / 4 + s.ev (z m) q₀ := by
    rw [hev _ (hn m)]
    exact hrep m
  obtain ⟨v,q,hv,hv',hpol,hq,hze⟩ := corrected_pair path u i hu hc hf hh hz
    M A hM hA s b o z hs hn hlip hd q₀ hF hseq hη hδ hρ
  obtain ⟨hG,hge,hgr,hg0,hgt,hg'⟩ := hrec q hpol hq
  refine ⟨v,_,hv,hG,hge,hgr,hg0,hmargin _ _ hg'
    (fun x => (perturbation_field_bound hc u A hA v x).trans hv'),?_⟩
  intro x Z hZ
  exact (hgt _ Z hZ).trans (hze x)

end FourDimensions.Internal
end
end

