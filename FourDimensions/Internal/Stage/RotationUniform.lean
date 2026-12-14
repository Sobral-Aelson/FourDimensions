module

public import FourDimensions.Internal.Rational.KernelApprox
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # Uniform bounds for rotation derivatives of a linear family

Pointwise continuous linear dependence on a Banach parameter passes to each
rotation derivative by the uniform boundedness principle. Applying it again
gives one constant for all admissible words and all points of the sphere.
-/

public section
set_option autoImplicit false
open Filter Topology
open scoped RealInnerProductSpace

namespace FourDimensions.Internal

private theorem rotationWord_clm {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {k : ℕ} (f : E → U →L[ℝ] ℝ) (hf : ∀ v, ContDiff ℝ k (fun x => f x v))
    (l : List (E →L[ℝ] E)) (hl : l.length ≤ k) (x : E) :
    ∃ g : U →L[ℝ] ℝ, ∀ v, g v = rotationWord l (fun y => f y v) x := by
  induction l generalizing x with
  | nil => exact ⟨f x, fun _ => rfl⟩
  | cons A l ih =>
    rw [List.length_cons] at hl
    choose g hg using ih (by omega)
    let q (t : ℝ) := t⁻¹ • (g (x + t • A x) - g x)
    have hq : Tendsto (fun t v => q t v) (𝓝[≠] (0 : ℝ))
        (𝓝 (fun v => rotationWord (A :: l) (fun y => f y v) x)) := by
      apply tendsto_pi_nhds.mpr
      intro v
      have hd := (rotationWord_contDiff (hf v) l (m := 1) (by omega)).differentiable (by simp) x
      simp only [q, smul_apply, sub_apply, hg]
      exact (hd.hasFDerivAt.hasLineDerivAt (A x)).tendsto_slope_zero
    exact ⟨continuousLinearMapOfTendsto q hq, fun _ => rfl⟩

/-- A pointwise linear family of ambient C² functions admits a single spherical
rotation bound through order two, proportional to the norm of the parameter. -/
theorem rotationBound_uniform {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (f : E → U →L[ℝ] ℝ) (hf : ∀ v, ContDiff ℝ 2 (fun x => f x v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, RotationBound 2 (fun x => f x v) (C * ‖v‖) := by
  let I := {i : List (E →L[ℝ] E) × E // i.1.length ≤ 2 ∧
    (∀ A ∈ i.1, (∀ z, ⟪z, A z⟫ = 0) ∧ ‖A‖ ≤ 1) ∧ ‖i.2‖ = 1}
  choose g hg using fun i : I => rotationWord_clm (k := 2) f hf i.1.1 i.2.1 i.1.2
  have hb (v : U) : ∃ C : ℝ, ∀ i : I, ‖g i v‖ ≤ C := by
    obtain ⟨C, _, hC⟩ := rotationBound_exists 2 (hf v)
    refine ⟨C, fun i => ?_⟩
    rw [Real.norm_eq_abs, hg]
    rcases i with ⟨⟨l, x⟩, hl, hA, hx⟩
    exact hC l hl hA x hx
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) hb
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro v l hl hA x hx
  let i : I := ⟨(l, x), hl, hA, hx⟩
  rw [← hg i v, ← Real.norm_eq_abs]
  exact ((g i).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hC i).trans (le_max_left _ _)) (norm_nonneg _))

end FourDimensions.Internal
end
