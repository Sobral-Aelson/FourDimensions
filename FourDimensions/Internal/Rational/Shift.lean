module

public import FourDimensions.Internal.Rational.Continuity
public import FourDimensions.Internal.Rational.Maximum

/-! # From the maximum principle to the shifted isomorphism

The global Schauder estimate retains its C⁰ term in the hypotheses. The
maximum principle controls this term uniformly along the segment, giving
the operator estimate needed by the method of continuity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Manifold

namespace FourDimensions.Internal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [ChartedSpace (Rn n) X] [IsManifold 𝓘(ℝ, Rn n) ∞ X]
  {F : Sym → ℝ} {H : Field2 n X → X → Sym} {h₀ : Field2 n X}
  {X₂ X₀ : Type*} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]

/-- Uniform norm of a C² scalar field, including on the empty manifold. -/
def fieldSup (u : Field2 n X) : ℝ :=
  ‖(⟨u.val, u.property.continuous⟩ : C(X, ℝ))‖

/-- Uniform C⁰ bound in terms of the target norm of the interpolated operator.
Both spaces are represented only by their values on the manifold. -/
theorem shifted_sup_estimate (hc : ellipticCharts F H h₀)
    (u : X₂ → Field2 n X) (ev : X → X₀ →L[ℝ] ℝ) (hEv : ∀ p y, |ev p y| ≤ ‖y‖)
    (D L i : X₂ →L[ℝ] X₀) (hi : ∀ x p, ev p (i x) = (u x).val p)
    (hL : ∀ x p, ev p (L x) = linearized F H h₀ (u x) p)
    (hD : ∀ x p, (IsLocalMax (u x).val p → ev p (D x) ≤ 0) ∧
      (IsLocalMin (u x).val p → 0 ≤ ev p (D x)))
    {δ μ : ℝ} (hd : 0 < δ) (hdμ : δ ≤ μ)
    (hμ : ∀ p, linearized F H h₀ (fieldConst n X 1) p + δ ≤ μ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : X₂) :
    fieldSup (u x) ≤ δ⁻¹ * ‖((1 - t) • D + t • L - μ • i) x‖ := by
  let y := ((1 - t) • D + t • L - μ • i) x
  have hK (p : X) :
      |(1 - t) * ev p (D x) + t * linearized F H h₀ (u x) p - μ * (u x).val p| ≤ ‖y‖ := by
    have heq : ev p y =
        (1 - t) * ev p (D x) + t * linearized F H h₀ (u x) p - μ * (u x).val p := by
      simp only [y, sub_apply, add_apply, smul_apply, map_sub, map_add, map_smul,
        smul_eq_mul, hi, hL]
    exact heq ▸ hEv p y
  unfold fieldSup
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro p
  rw [Real.norm_eq_abs, le_inv_mul_iff₀ hd]
  exact interpolated_max_estimate hc (u x) (fun q => ev q (D x)) (hD x) ht hd hdμ hμ hK p

/-- The shifted linearization is invertible given a starting isomorphism
and the global Schauder inequality along the interpolation. -/
theorem linearized_shift_invertible [CompleteSpace X₂] (hc : ellipticCharts F H h₀)
    (u : X₂ → Field2 n X) (ev : X → X₀ →L[ℝ] ℝ) (hEv : ∀ p y, |ev p y| ≤ ‖y‖)
    (D L i : X₂ →L[ℝ] X₀) (hi : ∀ x p, ev p (i x) = (u x).val p)
    (hL : ∀ x p, ev p (L x) = linearized F H h₀ (u x) p)
    (hD : ∀ x p, (IsLocalMax (u x).val p → ev p (D x) ≤ 0) ∧
      (IsLocalMin (u x).val p → 0 ≤ ev p (D x)))
    {δ μ : ℝ} (hd : 0 < δ) (hdμ : δ ≤ μ)
    (hμ : ∀ p, linearized F H h₀ (fieldConst n X 1) p + δ ≤ μ)
    (hstart : (D - μ • i).IsInvertible) {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖x‖ ≤ C * (‖((1 - t) • D + t • L - μ • i) x‖ + fieldSup (u x))) :
    (L - μ • i).IsInvertible := by
  apply shifted_invertible D L i μ hstart (C := C * (1 + δ⁻¹)) (by positivity)
  intro t ht x
  have h := shifted_sup_estimate hc u ev hEv D L i hi hL hD hd hdμ hμ ht x
  apply (hS t ht x).trans
  rw [mul_assoc, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right h _) hC

end FourDimensions.Internal
end
end
