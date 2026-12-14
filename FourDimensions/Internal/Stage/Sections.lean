module

public import FourDimensions.Internal.Stage.Quotient

/-! # Differentiating the quotient coordinates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

namespace FourDimensions.Internal

/-- The section supplies a genuine right inverse to the derivative. -/
theorem section_surjective {n : ℕ} {σ : Rn n → Rn 4} {φ : Rn 4 → Rn n} {y : Rn n}
    (hs : ContDiffAt ℝ ∞ σ y) (hf : ContDiffAt ℝ ∞ φ (σ y))
    (he : ∀ᶠ z in 𝓝 y, φ (σ z) = z) : Function.Surjective (fderiv ℝ φ (σ y)) := by
  have h : (φ ∘ σ) =ᶠ[𝓝 y] id := he
  have hh := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y (hf.differentiableAt (by simp)) (hs.differentiableAt (by simp)),
    fderiv_id] at hh
  intro w
  exact ⟨fderiv ℝ σ y w, DFunLike.congr_fun hh w⟩

/-- A projective coordinate is locally constant on the positive ray. -/
theorem angular_kernel {n : ℕ} {X : Type} {p : Punctured → X} (hp : angularFibers p)
    {φ : Rn 4 → Rn n} (e : X → Rn n) {x : Rn 4} (hx : x ≠ 0)
    (hf : ContDiffAt ℝ ∞ φ x)
    (he : ∀ᶠ z in 𝓝 x, ∃ hz : z ≠ 0, φ z = e (p ⟨z,hz⟩)) :
    fderiv ℝ φ x x = 0 := by
  have ht : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    1 ht (by simp)
  apply hd.unique
  apply (hasDerivAt_const (1 : ℝ) (e (p ⟨x,hx⟩))).congr_of_eventuallyEq
  have hc : Tendsto (fun t : ℝ => t • x) (𝓝 1) (𝓝 x) := by
    have h := ht.continuousAt.tendsto
    rw [one_smul] at h
    exact h
  filter_upwards [hc.eventually he,lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with t h ht'
  obtain ⟨hz,hz'⟩ := h
  apply hz'.trans
  apply congrArg e
  apply (hp _ _).mpr
  exact Or.inl (congrArg Subtype.val (direction_pos_smul hx ht'))

/-- Equality on a neighborhood determines the second derivative matrix. -/
theorem hess_congr {f g : Rn 4 → ℝ} {x : Rn 4} (h : f =ᶠ[𝓝 x] g) :
    hessMatrix f x = hessMatrix g x := by
  have hd : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.fderiv
  exact congrArg symmSecond hd.fderiv_eq

end FourDimensions.Internal
end
end

