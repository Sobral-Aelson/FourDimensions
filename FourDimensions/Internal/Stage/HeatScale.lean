module

public import FourDimensions.Statements.Rn

/-! # Scaled profiles for the heat evolution -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {n j : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {t : ℝ} {q : Rn n → V} {w : Rn n → ℝ}

/-- A profile at unit scale with Gaussian decay. -/
def HeatProfile (q : Rn n → V) : Prop :=
  Continuous q ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖q z‖ ≤ C * Real.exp (-(1 / 8) * ‖z‖ ^ 2)

/-- Spatial kernel of order j in dimension n. -/
def heatScale (j : ℕ) (q : Rn n → V) (t : ℝ) (z : Rn n) :=
  (Real.sqrt t)⁻¹ ^ (n + j) • q ((Real.sqrt t)⁻¹ • z)

/-- Convolution against the original, generally nonsmooth datum. -/
def heatConv (j : ℕ) (q : Rn n → V) (w : Rn n → ℝ) (x : Rn n) (t : ℝ) :=
  ∫ y, w y • heatScale j q t (x - y)

/-- After the spatial change of variables only the derivative order
contributes a scale factor. -/
theorem heatConv_eq (j : ℕ) (q : Rn n → V) (w : Rn n → ℝ) (x : Rn n) (ht : 0 < t) :
    heatConv j q w x t = (Real.sqrt t)⁻¹ ^ j •
      ∫ z, w (x - Real.sqrt t • z) • q z := by
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  let f := fun z => w (x - r • z) • q z
  have he (y : Rn n) : w y • heatScale j q t (x - y) =
      r⁻¹ ^ (n + j) • f (r⁻¹ • (x - y)) := by
    unfold heatScale f
    rw [smul_inv_smul₀ hr.ne',sub_sub_cancel,smul_comm]
  unfold heatConv
  simp_rw [he]
  rw [integral_smul,integral_sub_left_eq_self (fun z => f (r⁻¹ • z)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume f hr.le,
    finrank_euclideanSpace_fin,smul_smul,pow_add,mul_right_comm,← mul_pow,
    inv_mul_cancel₀ hr.ne',one_pow,one_mul]

theorem heatScale_fderiv (j : ℕ) (h : Differentiable ℝ q) (t : ℝ) (x y : Rn n) :
    HasFDerivAt (fun z => heatScale j q t (z - y))
      (heatScale (j+1) (fderiv ℝ q) t (x - y)) x := by
  let a := (Real.sqrt t)⁻¹
  have hd := ((h (a • (x - y))).hasFDerivAt.comp x
    (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul a)).const_smul (a ^ (n + j))
  rw [ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id,smul_smul,← pow_succ] at hd
  unfold heatScale
  rw [← Nat.add_assoc]
  exact hd

theorem heat_gaussian_integrable (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : Rn n => Real.exp (-b * ‖z‖ ^ 2)) := by
  by_contra h
  have he := integral_undef h
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb] at he
  exact (by positivity : (0 : ℝ) < (Real.pi / b) ^ (↑(Module.finrank ℝ (Rn n)) / (2 : ℝ))).ne' he

omit [NormedSpace ℝ V] in
theorem HeatProfile.integrable (h : HeatProfile q) : Integrable q := by
  obtain ⟨hc,C,_,hb⟩ := h
  exact ((heat_gaussian_integrable n (b := 1 / 8) (by norm_num)).const_mul C).mono'
    hc.aestronglyMeasurable (Eventually.of_forall hb)

omit [NormedSpace ℝ V] in
theorem HeatProfile.moment (h : HeatProfile q) (α : Ioo (0 : ℝ) 1) :
    Integrable (fun z => ‖z‖ ^ α.val * ‖q z‖) := by
  obtain ⟨hc,C,hC,hb⟩ := h
  apply ((heat_gaussian_integrable n (b := 1 / 16) (by norm_num)).const_mul (16 * C)).mono'
  · have hα := α.property.1
    exact (show Continuous (fun z => ‖z‖ ^ α.val * ‖q z‖) by fun_prop).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  have h₁ : ‖z‖ ^ α.val ≤ ‖z‖ ^ 2 + 1 := by
    rcases le_total ‖z‖ 1 with hz | hz
    · exact (Real.rpow_le_one (norm_nonneg _) hz α.property.1.le).trans
        (le_add_of_nonneg_left (sq_nonneg _))
    · apply le_add_of_le_of_nonneg _ zero_le_one
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hz (α.property.2.le.trans (by norm_num))
  have h₂ : ‖z‖ ^ α.val ≤ 16 * Real.exp (‖z‖ ^ 2 / 16) := by
    linarith only [h₁,Real.add_one_le_exp (‖z‖ ^ 2 / 16)]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ α.val * ‖q z‖)]
  refine (mul_le_mul h₂ (hb z) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.exp_add,show ‖z‖ ^ 2 / 16 + -(1 / 8) * ‖z‖ ^ 2 =
    -(1 / 16) * ‖z‖ ^ 2 by ring]

end FourDimensions.Internal
end
end
