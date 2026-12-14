module

public import FourDimensions.Internal.Stage.Perturb
public import FourDimensions.Internal.Rational.Discrete

/-! # Rational perturbation from the five analytic results -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

namespace FourDimensions.Internal

universe u

open Metric

attribute [local instance] normalPartInner normalProductInner normalProductFinite

/-- Proposition 6.1 with the classical background as an explicit
premise. The conclusion retains the quantifiers of Proposition 6.1. -/
theorem exists_rational_perturbation_of_classical (background : ClassicalAnalysis.{u}) :
    ∀ (n : ℕ) (X : Type u) [MetricSpace X] [CompactSpace X] [ChartedSpace (Rn n) X]
      [IsManifold 𝓘(ℝ, Rn n) ∞ X] (W : Submodule ℝ Sym)
      (H : Field2 n X → X → Sym) (h₀ : Field2 n X) (F : Sym → ℝ),
    (∀ Z ∈ W, tr Z = 0) → chart_metric (n := n) (X := X) →
    ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ h₀.val →
    ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ (H h₀) → criterion W (H h₀) →
    ContDiff ℝ ∞ F → elliptic F →
    (∃ g : ↥(normalSpace W) → ℝ, (∀ M, F M = tr M / 4 + g (project W M)) ∧
      ∃ R k : ℝ, 0 < R ∧ ∀ y, R ≤ ‖y‖ → g y = k) →
    F 0 = 0 → (∀ p : X, ∀ Z ∈ W, F (H h₀ p + Z) = 0) →
    (∀ e, ∀ he : e ∈ atlas (Rn n) X,
      ∃ b c d a, coefficients H e he b c d a ∧ symbol_bounds F (H h₀) e a) →
    ∀ (α : Ioo (0 : ℝ) 1) (S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))),
    S.Finite → (∀ t ∈ S, t.1 ∈ atlas (Rn n) X ∧ IsCompact t.2 ∧ t.2 ⊆ t.1.target) →
    ∀ δ : ℝ, 0 < δ →
      ∃ (h : Field2 n X) (Gstar : Sym → ℝ),
        ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ h.val ∧
        (∀ t ∈ S, holder_patch α δ t.2 (fun y => h.val (t.1.symm y) - h₀.val (t.1.symm y))) ∧
        elliptic Gstar ∧ rational_no_poles Gstar ∧ Gstar 0 = 0 ∧
        ∀ p : X, ∀ Z ∈ W, Gstar (H h p + Z) = 0 := by
  intro n X _ _ _ _ W H h₀ F hw hm hh hH hcrit hf he hg h0 hz hc α S hS hs δ hδ
  cases isEmpty_or_nonempty X with
  | inl hX =>
    exact perturbation_trace_free W H h₀ hw hh (fun p => isEmptyElim p) α S δ hδ
  | inr hX =>
    by_cases hn : n = 0
    · subst n
      exact perturbation_zero_dimensional X W H h₀ F hw hh hf he hg h0 hz α S δ hδ
    obtain ⟨act,ext,path,boot⟩ := background.manifold n X (Nat.pos_of_ne_zero hn) hm
    obtain ⟨U,_,_,_,u,i,hu,hpatch⟩ := realize_domain α S hS hs
    have hc' : ellipticCharts F H h₀ := hc
    have hcoeff : ∀ e, ∀ he : e ∈ atlas (Rn n) X, ∃ b c d a, coefficients H e he b c d a := by
      intro e he
      obtain ⟨b,c,d,a,h,_⟩ := hc e he
      exact ⟨b,c,d,a,h⟩
    obtain ⟨M,A,hM,hA⟩ := act u i hu H h₀ hcoeff hH
    let V := WithLp 2 (↥(normalSpace W) × ℝ)
    let o : ↥(sphere (0 : V) 1) :=
      ⟨stereo 0,mem_sphere_zero_iff_norm.mpr (stereo_norm (0 : ↥(normalSpace W)))⟩
    let j : X → V := stereo ∘ project W ∘ H h₀
    obtain ⟨hj,htop,hinj,hunit,hout⟩ := stereo_base_embedding W (H h₀) hw hm hH hcrit
    have hd := @ext α U _ _ u i hu V _ (normalProductInner W) (normalProductFinite W)
      j o hj htop hinj hunit hout
    obtain ⟨L,_,hl⟩ := @manifold_lip n X _ _ _ V _ (normalProductInner W) _ hm j hj
    obtain ⟨Q,_,_,_,⟨s⟩⟩ := @ClassicalAnalysis.sphere background V _ (normalProductInner W) (normalProductFinite W)
    obtain ⟨f,hsm,ho,hrep⟩ := stereo_representation W hf hg h0
    have hz₀ (p) : F (H h₀ p) = 0 := by simpa only [add_zero] using hz p 0 W.zero_mem
    obtain ⟨v,G,hv,hG,hge,hgr,hg0,hpos,hzero⟩ := corrected_field W hw path u i hu
      hc' hf he hH hz₀ M A hM hA s hsm ho hrep hl hd hδ
    have hgz (x) : G (H (fieldLine h₀ (u v) 1) x) = 0 := by
      simpa only [add_zero] using hzero x 0 W.zero_mem
    refine ⟨fieldLine h₀ (u v) 1,G,boot u i hu G H h₀ v hG hh hpos hgz,?_,hge,hgr,hg0,hzero⟩
    intro t ht
    simpa only [fieldLine,one_smul,Pi.add_apply,add_sub_cancel_left,Function.comp_def]
      using hpatch v δ hv t ht

end FourDimensions.Internal
end
end

