module

public import FourDimensions.Internal.Stage.Shift
public import FourDimensions.Internal.Stage.Correction
public import FourDimensions.Internal.Rational.HolderPartials
public import FourDimensions.Internal.Rational.Implicit

/-! # Exact corrected pairs for the nonlinear equation -/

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

variable {E Q ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]

/-- One correction degree and arbitrarily close marked pairs with an
exact equation. The same index controls the field and its matrix image. -/
theorem corrected_pair [CompleteSpace U]
    (path : SchauderPath n X) (u : U → Field2 n X) (i : U →L[ℝ] HolderSpace α X ℝ)
    (hu : JetDomain u i) (hc : ellipticCharts F H h₀) (hf : ContDiff ℝ ∞ F)
    (hh : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ (H h₀)) (hz : ∀ x, F (H h₀ x) = 0)
    (M : HolderSpace α X Sym) (A : U →L[ℝ] HolderSpace α X Sym)
    (hM : ∀ x, holderEval α Sym x M = H h₀ x)
    (hA : ∀ v x, holderEval α Sym x (A v) = H (u v) x - H (fieldConst n X 0) x)
    (s : SphereModel E Q) (b : OrthonormalBasis ι ℝ E) (o : ↥(sphere (0 : E) 1))
    (z : Sym → E) (hs : ContDiff ℝ ∞ z) (hn : ∀ y, ‖z y‖ = 1)
    {L : ℝ} (hlip : ∀ x y, ‖z (H h₀ x) - z (H h₀ y)‖ ≤ L * dist x y)
    (hd : ExtensionBound i (z ∘ H h₀) o) (q₀ : Q)
    (hF : ∀ y, F y = tr y / 4 + s.ev (z y) q₀)
    (hseq : ∃ q : ℕ → Q, Tendsto q atTop (𝓝 q₀) ∧ ∀ j, q j ∈ markedSpace s b o)
    {η δ ρ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ (v : U) (q : Q), ‖v‖ ≤ δ ∧ ‖A v‖ ≤ ρ ∧ q ∈ markedSpace s b o ∧ ‖q - q₀‖ ≤ η ∧
      ∀ x, let y := H (fieldLine h₀ (u v) 1) x
           tr y / 4 + s.ev (z y) q = 0 := by
  have hb : ContDiff ℝ 2 (fun y => s.ev (z y)) := s.regular.comp (hs.of_le (by simp))
  obtain ⟨P,R,B,hP,hzero,hD,hval,hr,hB⟩ := holder_partials hc hz u M A hM hA hb q₀ hF
  obtain ⟨μ,_,hμ⟩ := shift_from_path path u i hu hc hf hh B hB
  obtain ⟨T,hT,hpoly⟩ := polynomial_correction s b o (z ∘ H h₀)
    (fun x => hn _) hlip i R hr hd μ
  obtain ⟨q,hq,hq'⟩ := hseq
  obtain ⟨N,_,k,hk,hconv,hmem,heq⟩ := banach_correction q₀ μ i R B P hzero
    hP.contDiffAt hD hμ T hT q hq (markedSpace s b o) hq' hpoly
  have hA' : Tendsto (fun j => A (k j)) atTop (𝓝 0) := by
    have h := (A.continuous.tendsto 0).comp hk
    rw [map_zero] at h
    exact h
  have hv := hk.eventually (ball_mem_nhds _ hδ)
  have hw := hA'.eventually (ball_mem_nhds _ hρ)
  have ht := hconv.eventually (ball_mem_nhds _ hη)
  obtain ⟨j,⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := (((hv.and hw).and ht).and heq).exists
  refine ⟨k j,q j - T N (k j),(mem_ball_zero_iff.mp h₁).le,
    (mem_ball_zero_iff.mp h₂).le,hmem j,?_,?_⟩
  · exact (dist_eq_norm _ _).symm.le.trans (mem_ball.mp h₃).le
  intro x
  exact (hval _ _ x).symm.trans ((congrArg (holderEval α ℝ x) h₄).trans (map_zero _))

end FourDimensions.Internal
end
end

