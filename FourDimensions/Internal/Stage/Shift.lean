module

public import FourDimensions.Internal.Stage.Background

/-! # The common shift and the matrix variation -/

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

/-- Invert the shifted linearization using the classical reference inverse
and the path estimate. The common negative margin is chosen here. -/
theorem shift_from_path [CompleteSpace U] (path : SchauderPath n X)
    (u : U → Field2 n X) (i : U →L[ℝ] HolderSpace α X ℝ) (hu : JetDomain u i)
    (hc : ellipticCharts F H h₀) (hf : ContDiff ℝ ∞ F)
    (hh : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ (H h₀))
    (L : U →L[ℝ] HolderSpace α X ℝ)
    (hL : ∀ v x, holderEval α ℝ x (L v) = linearized F H h₀ (u v) x) :
    ∃ μ : ℝ, 0 < μ ∧ (L - μ • i).IsInvertible := by
  obtain ⟨μ,hμ,h₁,h₂⟩ := exists_linearized_shift hc hf hh.continuous one_pos
  obtain ⟨D,C,hC,hD,hstart,hS⟩ := path u i hu F H h₀ hf hh hc L hL μ hμ
  exact ⟨μ,hμ,linearized_shift_invertible hc u (holderEval α ℝ)
    (fun x y => holderEval_bound y x) D L i hu.1 hL hD one_pos h₁ h₂ hstart hC hS⟩

omit [CompactSpace X] in
/-- The perturbed matrix field is uniformly close as soon as the variation
is small in the norm of its bounded linear image. -/
theorem perturbation_field_bound (hc : ellipticCharts F H h₀)
    (u : U → Field2 n X) (A : U →L[ℝ] HolderSpace α X Sym)
    (hA : ∀ v x, holderEval α Sym x (A v) = H (u v) x - H (fieldConst n X 0) x)
    (v : U) (x : X) :
    ‖H (fieldLine h₀ (u v) 1) x - H h₀ x‖ ≤ ‖A v‖ := by
  rw [hc.fieldLine_eq,one_smul,add_sub_cancel_left,← hA]
  exact holderEval_bound _ _

end FourDimensions.Internal
end
end

