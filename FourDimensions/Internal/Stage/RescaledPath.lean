module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Tactic.Positivity

/-! # Rescaling one inverse and absorbing a lower-order term -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace FourDimensions.Internal

variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem lower_order_absorption (i : U →L[ℝ] Y) (p : U → ℝ)
    (hp : ∀ v, 0 ≤ p v)
    (hi : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖i v‖ ≤ η * ‖v‖ + C * p v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v r, 0 ≤ r →
      ‖v‖ ≤ a * r + b * ‖i v‖ → ‖v‖ ≤ K * (r + p v) := by
  let η := (2 * (b + 1))⁻¹
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC,h⟩ := hi η hη
  refine ⟨2 * max a (b * C),by positivity,fun v r hr hv => ?_⟩
  have he : b * η ≤ 1 / 2 := by
    unfold η
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have h₁ := hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h v) hb))
  rw [mul_add b, ← mul_assoc, ← mul_assoc b C] at h₁
  have h₂ := mul_le_mul_of_nonneg_right he (norm_nonneg v)
  have h₃ := add_le_add (mul_le_mul_of_nonneg_right (le_max_left a (b * C)) hr)
    (mul_le_mul_of_nonneg_right (le_max_right a (b * C)) (hp v))
  rw [mul_assoc, mul_add]
  linarith only [h₁,h₂,h₃]

/-- A single inverse controls the whole path if its leading scalar stays
positive and the remaining term factors through the interpolated norm. -/
theorem rescaled_path_bound (i : U →L[ℝ] Y) (p : U → ℝ)
    (hp : ∀ v, 0 ≤ p v)
    (hi : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖i v‖ ≤ η * ‖v‖ + C * p v)
    (A : U →L[ℝ] Y) (hA : A.IsInvertible) (N : Y →L[ℝ] Y) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ v,
      ‖v‖ ≤ C * (‖((1-t) * d + t) • A v + t • N (i v)‖ + p v) := by
  let m := min d 1
  have hm : 0 < m := lt_min hd one_pos
  let K := m⁻¹ * ‖A.inverse‖
  have hK : 0 ≤ K := mul_nonneg (inv_pos.mpr hm).le (norm_nonneg _)
  obtain ⟨C,hC,h⟩ := lower_order_absorption i p hp hi hK (mul_nonneg hK (norm_nonneg N))
  refine ⟨C,hC,fun t ht v => h v _ (norm_nonneg _) ?_⟩
  let s := (1-t) * d + t
  have hms : m ≤ s := by
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left d 1) (sub_nonneg.mpr ht.2)
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right d 1) ht.1
    unfold s m
    linarith only [h₁,h₂]
  have hu : ‖t • N (i v)‖ ≤ ‖N‖ * ‖i v‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (N.le_opNorm _)
  have hv : ‖v‖ ≤ ‖A.inverse‖ * ‖A v‖ :=
    (congrArg norm (hA.inverse_apply_eq.mpr (rfl : A v = A v))).symm.le.trans
      (A.inverse.le_opNorm _)
  have ht' := (norm_sub_le (s • A v + t • N (i v)) (t • N (i v)))
  rw [add_sub_cancel_right] at ht'
  calc
    ‖v‖ ≤ m⁻¹ * (m * ‖v‖) := (inv_mul_cancel_left₀ hm.ne' _).symm.le
    _ ≤ m⁻¹ * (s * (‖A.inverse‖ * ‖A v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hms hv (norm_nonneg _) (hm.le.trans hms))
        (inv_pos.mpr hm).le
    _ = K * ‖s • A v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hm.le.trans hms)]
      unfold K
      ring
    _ ≤ K * (‖s • A v + t • N (i v)‖ + ‖N‖ * ‖i v‖) :=
      mul_le_mul_of_nonneg_left (ht'.trans (add_le_add le_rfl hu)) hK
    _ = _ := by rw [mul_add, ← mul_assoc K ‖N‖]

/-- Recover the full affine interpolation by scaling the second- and
first-order part and factoring the zeroth-order terms through the inclusion. -/
theorem path_of_one_inverse [CompleteSpace U] [CompleteSpace Y] (i L : U →L[ℝ] Y)
    (M : Y →L[ℝ] Y) (p : U → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hi : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖i v‖ ≤ η * ‖v‖ + C * p v)
    {κ μ : ℝ} (hk : 0 < κ) (hμ : 0 < μ)
    (hA : (L - M.comp i - κ • i).IsInvertible) :
    let D := (μ / κ) • (L - M.comp i)
    (D - μ • i).IsInvertible ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ v,
      ‖v‖ ≤ C * (‖((1 - t) • D + t • L - μ • i) v‖ + p v) := by
  let A := L - M.comp i - κ • i
  let d := μ / κ
  have hd : 0 < d := div_pos hμ hk
  have hdk : d * κ = μ := div_mul_cancel₀ μ hk.ne'
  let N := (κ - μ) • ContinuousLinearMap.id ℝ Y + M
  constructor
  · have heq : (μ / κ) • (L - M.comp i) - μ • i = d • A := by
      unfold A
      rw [smul_sub d _ (κ • i), smul_smul, hdk]
    rw [heq]
    have hinj : Function.Injective (d • A) := by
      intro v w hv
      apply hA.bijective.1
      exact smul_right_injective Y hd.ne' hv
    have hsurj : Function.Surjective (d • A) := by
      intro y
      obtain ⟨v,hv⟩ := hA.bijective.2 (d⁻¹ • y)
      exact ⟨v, (congrArg (d • ·) hv).trans (smul_inv_smul₀ hd.ne' y)⟩
    exact ⟨ContinuousLinearEquiv.ofBijective (d • A) (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurj),rfl⟩
  · obtain ⟨C,hC,hb⟩ := rescaled_path_bound i p hp hi A hA N hd
    refine ⟨C,hC,fun t ht v => ?_⟩
    have eq : ((1-t) • (d • (L - M.comp i)) + t • L - μ • i) v =
        ((1-t) * d + t) • A v + t • N (i v) := by
      simp only [A,N,sub_apply,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply]
      rw [← hdk]
      module
    rw [eq]
    exact hb t ht v

end FourDimensions.Internal
end
end
