module

public import FourDimensions.Internal.Stage.DampedConvolution

/-! # Bounds for one heat evolution uniform in the shift and datum -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {n j : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {t M : ℝ} {q : Rn n → V} {w : Rn n → ℝ}

variable {α : Ioo (0 : ℝ) 1} {κ : ℝ}
attribute [local instance] thirdGroup

private theorem heat_norm_smul (a : ℝ) (v : V) : ‖a • v‖ = ‖a‖ * ‖v‖ := norm_smul a v

private theorem sqrt_inv_power (ht : 0 < t) :
    (Real.sqrt t)⁻¹ ^ 1 = t ^ (1 / 2 - 1 : ℝ) := by
  rw [pow_one, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]
  norm_num

/-- All five estimates hold with one common constant independent of κ and w. -/
theorem gaussian_estimates (n : ℕ) (α : Ioo (0 : ℝ) 1) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ κ : ℝ, 0 < κ → ∀ M : ℝ, 0 ≤ M →
    ∀ w : Rn n → ℝ, Continuous w → (∀ x, ‖w x‖ ≤ M) →
      (∀ x y, ‖w x - w y‖ ≤ M * dist x y ^ α.val) →
    let H := dampedConv 0 gaussBase w κ
    let A := dampedConv 1 (fderiv ℝ gaussBase) w κ
    let B := dampedConv 2 (fderiv ℝ (fderiv ℝ gaussBase)) w κ
    (∀ x t, 0 < t → ‖H x t‖ ≤ P * M * Real.exp (-(κ * t))) ∧
    (∀ x t, 0 < t → ‖A x t‖ ≤ P * M * (t ^ (1 / 2 - 1 : ℝ) * Real.exp (-(κ * t)))) ∧
    (∀ x y t, 0 < t → ‖A x t - A y t‖ ≤ P * M * dist x y ^ α.val *
      (t ^ (1 / 2 - 1 : ℝ) * Real.exp (-(κ * t)))) ∧
    (∀ x t, 0 < t → ‖B x t‖ ≤ P * M * (t ^ (α.val / 2 - 1) * Real.exp (-(κ * t)))) ∧
    ∀ x y t, 0 < t → ‖B x t - B y t‖ ≤ P * M * dist x y * t ^ ((α.val - 3) / 2) := by
  let p := gaussBase (n := n)
  let p₁ := fderiv ℝ p
  let p₂ := fderiv ℝ p₁
  let p₃ := fderiv ℝ p₂
  let P := max (max (heatMass p) (heatMass p₁)) (max (heatMoment α p₂) (heatMoment α p₃))
  have m₀ : heatMass p ≤ P := (le_max_left _ _).trans (le_max_left _ _)
  have m₁ : heatMass p₁ ≤ P := (le_max_right _ _).trans (le_max_left _ _)
  have m₂ : heatMoment α p₂ ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have m₃ : heatMoment α p₃ ≤ P := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := gaussian_profiles n
  have h₀' := gaussBase_smooth (n := n)
  have h₁' := h₀'.fderiv_right (m := ∞) (by simp)
  have h₂' := h₁'.fderiv_right (m := ∞) (by simp)
  refine ⟨P,(heatMass_nonneg p).trans m₀,?_⟩
  intro κ hk M hM w hw hb hh
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x t ht
    rw [dampedConv_eq _ _ _ _ _ ht,heat_norm_smul,norm_neg,Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm]
    have h := heatConv_norm h₀ 0 hb x ht
    rw [pow_zero,mul_one] at h
    exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right m₀ hM))
      (Real.exp_pos _).le
  · intro x t ht
    rw [dampedConv_eq _ _ _ _ _ ht,heat_norm_smul,norm_neg,Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm,← mul_assoc,← sqrt_inv_power ht]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact (heatConv_norm h₁ 1 hb x ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m₁ hM) (by positivity))
  · intro x y t ht
    rw [dampedConv_eq _ _ _ _ _ ht,dampedConv_eq _ _ _ _ _ ht,← smul_sub,heat_norm_smul,
      norm_neg,Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm,← mul_assoc,← sqrt_inv_power ht]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact (heatConv_holder h₁ 1 hw hb hh x y ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m₁ hM) (by positivity))
      (by positivity))
  · intro x t ht
    have hc := heatConv_cancel 1 h₁ (h₁'.differentiable (by simp)) h₂ x ht
    have h := heatConv_gain h₂ 2 hw hb hh x ht hc
    rw [Nat.cast_ofNat,show (α.val - 2) / 2 = α.val / 2 - 1 by ring] at h
    rw [dampedConv_eq _ _ _ _ _ ht,heat_norm_smul,norm_neg,Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right m₂ hM) (by positivity))) (Real.exp_pos _).le
  · intro x y t ht
    have h := heatConv_difference_gain h₂ (h₂'.differentiable (by simp)) h₃ 2 hw hM hb hh x y ht
    norm_num only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h
    rw [dampedConv_eq _ _ _ _ _ ht,dampedConv_eq _ _ _ _ _ ht,← smul_sub,
      heat_norm_smul (V := Rn n →L[ℝ] Rn n →L[ℝ] ℝ),
      norm_neg,Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_of_le_one_left (b := ‖heatConv 2 p₂ w x t - heatConv 2 p₂ w y t‖)
      (norm_nonneg (heatConv 2 p₂ w x t - heatConv 2 p₂ w y t)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hk ht).le))).trans ?_
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right m₃ hM) dist_nonneg) (by positivity))

end FourDimensions.Internal
end
end
