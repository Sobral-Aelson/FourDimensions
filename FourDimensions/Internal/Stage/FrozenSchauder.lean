module

public import FourDimensions.Internal.Stage.ScaledJetBounds
public import FourDimensions.Internal.Stage.GaussianProfile
public import FourDimensions.Internal.Stage.GaussianEstimates
public import FourDimensions.Internal.Stage.FrozenMaximum
import FourDimensions.Internal.Stage.HeatSolution
import FourDimensions.Internal.Stage.EllipticFrameTransfer

/-! # Solving the constant-coefficient shifted equation in every dimension -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal


/-- The solution of the shifted Laplace equation obtained by integrating
the negative damped heat evolution. -/
def laplacePotential {n : ℕ} (κ : ℝ) (w : Rn n → ℝ) (x : Rn n) :=
  ∫ t in Ioi 0, dampedConv 0 gaussBase w κ x t

/-- Uniform full-space Laplacian estimates. The single constant K
precedes the shift, the bound on the datum and the datum itself. -/
theorem laplace_solvability (n : ℕ) (α : Ioo (0 : ℝ) 1) :
    FrozenSolvability α (laplaceTrace n) := by
  obtain ⟨P,hP,hest⟩ := gaussian_estimates n α
  let D := 4 / α.val + 2 / (1 - α.val)
  let K := max (max P (P * Real.sqrt Real.pi)) (max (P * Real.Gamma (α.val / 2)) (D * P))
  have hp : P ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hg : P * Real.sqrt Real.pi ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hs : P * Real.Gamma (α.val / 2) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hd : D * P ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hP.trans hp,fun κ hk M hM w hw hb hh => ?_⟩
  have hk' := zero_lt_one.trans_le hk
  obtain ⟨h₀,h₁,h₂,_⟩ := gaussian_profiles n
  have h₀' := gaussBase_smooth (n := n)
  have h₁' := h₀'.fderiv_right (m := ∞) (by simp)
  obtain ⟨h0,h1,h1',h2,h3⟩ := hest κ hk' M hM w hw hb hh
  obtain ⟨hf,he,hu,hv,hv',hz,hz'⟩ := heat_solution_of_estimates
    (E := Rn n) (α := α) (laplaceTrace n) hk' (mul_nonneg hP hM) w
    (dampedConv_continuousOn h₀ 0 hw hb κ)
    (dampedConv_continuousOn h₁ 1 hw hb κ)
    (dampedConv_continuousOn h₂ 2 hw hb κ)
    h0 h1 h1' h2 h3
    (fun x _ ht => dampedConv_fderiv 0 h₀ (h₀'.differentiable (by simp)) h₁ hw hM hb κ x ht)
    (fun x _ ht => dampedConv_fderiv 1 h₁ (h₁'.differentiable (by simp)) h₂ hw hM hb κ x ht)
    (dampedConv_initial w κ)
    (fun x => (dampedConv_initial_continuous hw hb κ x).continuousWithinAt)
    (fun x _ ht => dampedConv_time hw hM hb κ x ht)
  have hgrad : P * M * (Real.sqrt (1 / κ) * Real.sqrt Real.pi) ≤
      K * M * Real.sqrt (1 / κ) := by
    rw [show P * M * (Real.sqrt (1 / κ) * Real.sqrt Real.pi) =
      P * Real.sqrt Real.pi * M * Real.sqrt (1 / κ) by ring]
    gcongr
  refine ⟨laplacePotential κ w,hf,he,fun x => (hu x).trans ?_,fun x => (hv x).trans hgrad,
    fun x y => (hv' x y).trans (mul_le_mul_of_nonneg_right hgrad (by positivity)),
    fun x => (hz x).trans ?_,fun x y => (hz' x y).trans ?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp hM) hk'.le
  · have ha := half_pos α.property.1
    have hk₁ := Real.rpow_le_one (by positivity : 0 ≤ 1 / κ) ((div_le_iff₀ hk').mpr (by simpa only [one_mul] using hk)) ha.le
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (Real.Gamma_pos_of_pos ha).le hk₁) (mul_nonneg hP hM)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hs hM
  · rw [← mul_assoc D P M]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hM) (by positivity)

/-- Uniform shifted Schauder solvability for every positive principal
form. An antisymmetric part is allowed in its coefficient array. -/
theorem frozen_solvability {n : ℕ} (α : Ioo (0 : ℝ) 1) (a : Fin n → Fin n → ℝ)
    (ha : ∀ ζ : Rn n, ζ ≠ 0 → 0 < ∑ i, ∑ j, (ζ i * ζ j) * a i j) :
    FrozenSolvability α (fun B => ∑ i, ∑ j, a i j * B (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))) :=
  frozenSolvability_of_frame a ha (laplace_solvability n α)

/-- The a priori estimate for arbitrary bounded classical trial fields,
with a common constant for every κ ≥ 1. -/
theorem frozen_schauder {n : ℕ} (α : Ioo (0 : ℝ) 1) (a : Fin n → Fin n → ℝ)
    (ha : ∀ ζ : Rn n, ζ ≠ 0 → 0 < ∑ i, ∑ j, (ζ i * ζ j) * a i j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ κ : ℝ, 1 ≤ κ → ∀ M : ℝ, 0 ≤ M →
    ∀ f : Rn n → ℝ, ContDiff ℝ 2 f → (∃ B, ∀ x, ‖f x‖ ≤ B) →
      let w := fun x => frozenTrace a (fderiv ℝ (fderiv ℝ f) x) - κ * f x
      (∀ x, ‖w x‖ ≤ M) → (∀ x y, ‖w x - w y‖ ≤ M * dist x y ^ α.val) →
      ScaledJetBounds α κ (K * M) f :=
  frozen_estimate ha (frozen_solvability α a ha)

end FourDimensions.Internal
end
end
