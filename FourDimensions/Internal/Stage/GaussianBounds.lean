module

public import FourDimensions.Internal.Stage.GaussianDerivatives

/-! # A common Gaussian majorant for derivatives through order three -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ContDiff

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Select the ordinary operator norm directly at the third nested level.
local instance thirdDerivativeNorm : Norm (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.hasOpNorm (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)

private theorem norm_second_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 u x‖ = ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

private theorem gaussian_norm_recurrences {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (T : E →L[ℝ] E →L[ℝ] ℝ) (hd : ∀ x, fderiv ℝ g x = g x • T x) (x : E) :
    ‖fderiv ℝ g x‖ = ‖g x‖ * ‖T x‖ ∧
    ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ‖g x‖ * ‖T‖ + ‖fderiv ℝ g x‖ * ‖T x‖ ∧
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x‖ ≤ 2 * ‖fderiv ℝ g x‖ * ‖T‖ +
      ‖fderiv ℝ (fderiv ℝ g) x‖ * ‖T x‖ := by
  have ht : fderiv ℝ (fderiv ℝ T) x = 0 := by
    have he : fderiv ℝ T = Function.const E T := funext (fun _ => T.fderiv)
    rw [he, fderiv_const]
    rfl
  have hz : ‖(0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)‖ = 0 := by
    let : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
      ContinuousLinearMap.toSeminormedAddCommGroup (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
        (σ₁₂ := RingHom.id ℝ)
    exact norm_zero
  have h₁ := norm_iteratedFDeriv_smul_le hg T.contDiff x (n := 1) (by simp)
  have h₂ := norm_iteratedFDeriv_smul_le hg T.contDiff x (n := 2) (by simp)
  have he : (fun y => g y • T y) = fderiv ℝ g := funext (fun y => (hd y).symm)
  rw [he] at h₁ h₂
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one,
    norm_second_derivative, T.fderiv, ht, hz, mul_zero, Nat.choose_self, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_ofNat, Nat.cast_one, one_mul] at h₁ h₂
  exact ⟨by rw [hd, norm_smul], h₁, h₂⟩

private theorem gaussian_polynomial {K t f f₁ f₂ f₃ M : ℝ}
    (hK : 0 ≤ K) (ht : 0 ≤ t) (hf : 0 ≤ f) (hM : 1 ≤ M)
    (hK' : K ≤ M) (ht' : t ≤ M) (h₁ : f₁ = f * t)
    (h₂ : f₂ ≤ f * K + f₁ * t) (h₃ : f₃ ≤ 2 * f₁ * K + f₂ * t) :
    f ≤ 4 * M ^ 3 * f ∧ f₁ ≤ 4 * M ^ 3 * f ∧
      f₂ ≤ 4 * M ^ 3 * f ∧ f₃ ≤ 4 * M ^ 3 * f := by
  have hM₀ := zero_le_one.trans hM
  have h₀ : f ≤ f * M := le_mul_of_one_le_right hf hM
  have h₁' : f₁ ≤ f * M := h₁.trans_le (mul_le_mul_of_nonneg_left ht' hf)
  have hb : f * M ≤ f * M ^ 2 := by
    rw [sq, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hM
  have h₂' : f₂ ≤ 2 * f * M ^ 2 := by
    apply h₂.trans
    calc
      _ ≤ f * M ^ 2 + (f * M) * M := add_le_add
        ((mul_le_mul_of_nonneg_left hK' hf).trans hb) (mul_le_mul h₁' ht' ht (by positivity))
      _ = _ := by ring
  have h₂'' : 2 * f * M ^ 2 ≤ 4 * M ^ 3 * f := by
    calc
      _ ≤ 2 * f * M ^ 2 * M := le_mul_of_one_le_right (by positivity) hM
      _ ≤ 2 * f * M ^ 2 * M + 2 * f * M ^ 2 * M := le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  have hbase : f * M ≤ 4 * M ^ 3 * f := hb.trans <| le_trans (by
    rw [mul_assoc, two_mul]
    exact le_add_of_nonneg_right (by positivity)) h₂''
  refine ⟨h₀.trans hbase,h₁'.trans hbase,h₂'.trans h₂'',h₃.trans ?_⟩
  calc
    _ ≤ 2 * (f * M ^ 2) * M + 2 * f * M ^ 2 * M :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (h₁'.trans hb) (by norm_num)) hK' hK
        (by positivity)) (mul_le_mul h₂' ht' ht (by positivity))
    _ = _ := by ring

private theorem gaussian_envelope (r : ℝ) :
    1 ≤ 24 * Real.exp (r ^ 2 / 24) ∧ r ≤ 24 * Real.exp (r ^ 2 / 24) := by
  have he := Real.add_one_le_exp (r ^ 2 / 24)
  constructor
  · linarith only [he,sq_nonneg r]
  · linarith only [he,sq_nonneg (r - 1 / 2)]

private theorem gaussian_product (c k r : ℝ) :
    4 * ((1 + k) * (24 * Real.exp (r ^ 2 / 24))) ^ 3 *
        (c * Real.exp (-(1 / 4) * r ^ 2)) =
      4 * ((1 + k) * 24) ^ 3 * c * Real.exp (-(1 / 8) * r ^ 2) := by
  rw [← mul_assoc (1 + k), mul_pow, ← Real.exp_nat_mul]
  have h : Real.exp (↑(3 : ℕ) * (r ^ 2 / 24)) * Real.exp (-(1 / 4) * r ^ 2) =
      Real.exp (-(1 / 8) * r ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [← h]
  ring

/-- A single integrable Gaussian controls the profile and its first
three Fréchet derivatives in their full operator norms. -/
theorem gaussBase_bounds (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Rn n,
      ‖gaussBase z‖ ≤ C * Real.exp (-(1 / 8) * ‖z‖ ^ 2) ∧
      ‖fderiv ℝ gaussBase z‖ ≤ C * Real.exp (-(1 / 8) * ‖z‖ ^ 2) ∧
      ‖fderiv ℝ (fderiv ℝ gaussBase) z‖ ≤ C * Real.exp (-(1 / 8) * ‖z‖ ^ 2) ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ gaussBase)) z‖ ≤ C * Real.exp (-(1 / 8) * ‖z‖ ^ 2) := by
  let T : Rn n →L[ℝ] Rn n →L[ℝ] ℝ := (-1 / 2 : ℝ) • (innerSL ℝ (E := Rn n))
  let c : ℝ := (Real.sqrt (Real.pi / (1 / 4)))⁻¹ ^ n
  have hc : 0 < c := by unfold c; positivity
  refine ⟨4 * ((1 + ‖T‖) * 24) ^ 3 * c, by positivity, fun z => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := gaussian_norm_recurrences gaussBase_smooth T gaussBase_fderiv z
  let M := (1 + ‖T‖) * (24 * Real.exp (‖z‖ ^ 2 / 24))
  obtain ⟨he,he'⟩ := gaussian_envelope ‖z‖
  have hm : 1 + ‖T‖ ≤ M := le_mul_of_one_le_right (by positivity) he
  have hb := gaussian_polynomial (norm_nonneg T) (norm_nonneg (T z)) (norm_nonneg (gaussBase z))
    ((le_add_of_nonneg_right (norm_nonneg T)).trans hm)
    ((le_add_of_nonneg_left zero_le_one).trans hm)
    ((T.le_opNorm z).trans (mul_le_mul (le_add_of_nonneg_left zero_le_one) he'
      (norm_nonneg _) (by positivity))) h₁ h₂ h₃
  have heq : 4 * M ^ 3 * ‖gaussBase z‖ =
      4 * ((1 + ‖T‖) * 24) ^ 3 * c * Real.exp (-(1 / 8) * ‖z‖ ^ 2) := by
    rw [Real.norm_of_nonneg (gaussBase_pos z).le]
    exact gaussian_product c ‖T‖ ‖z‖
  rw [← heq]
  exact hb

end FourDimensions.Internal
end
end
