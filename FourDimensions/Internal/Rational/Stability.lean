module

public import FourDimensions.Internal.Operator.Matrix

/-! # Stability of ellipticity under a uniform derivative perturbation

The Frobenius norm of a positive semidefinite increment is bounded by
its trace. Thus an operator norm error of at most half the ellipticity
constant costs at most half that constant in each trace inequality.
-/

public section
noncomputable section
set_option autoImplicit false
open Set
namespace FourDimensions.Internal

variable {F G : Sym → ℝ}

/-- Explicit constants for the perturbation step in Proposition 6.1. -/
theorem elliptic_stable_bounds {l L : ℝ} (hl : 0 < l)
    (h : ∀ M N : Sym, psd N → l * tr N ≤ F (M + N) - F M ∧ F (M + N) - F M ≤ L * tr N)
    (hf : Differentiable ℝ F) (hg : Differentiable ℝ G)
    (he : ∀ M, ‖fderiv ℝ G M - fderiv ℝ F M‖ ≤ l / 2) (M N : Sym) (hn : psd N) :
    l / 2 * tr N ≤ G (M + N) - G M ∧ G (M + N) - G M ≤ (L + l / 2) * tr N := by
  have hd (X : Sym) (_ : X ∈ univ) : DifferentiableAt ℝ (G - F) X := (hg X).sub (hf X)
  have hb (X : Sym) (_ : X ∈ univ) : ‖fderiv ℝ (G - F) X‖ ≤ l / 2 := by
    rw [fderiv_sub (hg X) (hf X)]
    exact he X
  have hm := (convex_univ : Convex ℝ (univ : Set Sym)).norm_image_sub_le_of_norm_fderiv_le
    hd hb (mem_univ M) (mem_univ (M + N))
  rw [add_sub_cancel_left, Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply] at hm
  have hu := hm.trans (mul_le_mul_of_nonneg_left (psd_norm_le_trace N hn) (half_pos hl).le)
  obtain ⟨h₁, h₂⟩ := abs_le.mp hu
  obtain ⟨h₃, h₄⟩ := h M N hn
  constructor
  · linarith only [h₁, h₃]
  · linarith only [h₂, h₄]

/-- A sufficiently small global first-derivative error preserves the full
ellipticity inequalities, with a common pair of constants on all of Sym. -/
theorem elliptic_stable (hF : elliptic F) (hd : Differentiable ℝ F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : Sym → ℝ, Differentiable ℝ G →
      (∀ M, ‖fderiv ℝ G M - fderiv ℝ F M‖ ≤ δ) → elliptic G := by
  obtain ⟨l, L, hl, hL, h⟩ := hF
  exact ⟨l / 2, half_pos hl, fun _ hg he => ⟨l / 2, L + l / 2, half_pos hl,
    le_add_of_nonneg_left (hl.le.trans hL), elliptic_stable_bounds hl h hd hg he⟩⟩

end FourDimensions.Internal
end
end
