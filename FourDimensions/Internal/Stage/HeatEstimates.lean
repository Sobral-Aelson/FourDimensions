module

public import FourDimensions.Internal.Stage.HeatTime

/-! # Quantitative bounds for the spatial convolutions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {n j : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {t M : ℝ} {q : Rn n → V} {w : Rn n → ℝ}

variable {α : Ioo (0 : ℝ) 1}

theorem heatConv_cancel (j : ℕ) (hq : HeatProfile q) (hd : Differentiable ℝ q)
    (hdq : HeatProfile (fderiv ℝ q)) (x : Rn n) (ht : 0 < t) :
    heatConv (j+1) (fderiv ℝ q) (fun _ => 1) x t = 0 := by
  have h := heatConv_fderiv j hq hd hdq (w := fun _ => 1) continuous_const
    zero_le_one (fun _ => norm_one.le) x ht
  have he : (fun y => heatConv j q (fun _ => 1) y t) =
      (fun _ => (Real.sqrt t)⁻¹ ^ j • ∫ z, q z) := by
    funext y
    rw [heatConv_eq j q _ _ ht]
    simp only [one_smul]
  rw [he] at h
  exact h.unique (hasFDerivAt_const _ _)

/-- Constants depend only on the profile and the exponent. -/
def heatMass (q : Rn n → V) := ∫ z, ‖q z‖

def heatMoment (α : Ioo (0 : ℝ) 1) (q : Rn n → V) := ∫ z, ‖z‖ ^ α.val * ‖q z‖

omit [NormedSpace ℝ V] in
theorem heatMass_nonneg (q : Rn n → V) : 0 ≤ heatMass q :=
  integral_nonneg fun _ => norm_nonneg _

private theorem fixed_integrable (hq : HeatProfile q) (hw : Continuous w)
    (hb : ∀ x, ‖w x‖ ≤ M) (x : Rn n) (t : ℝ) :
    Integrable (fun z => w (x - Real.sqrt t • z) • q z) := by
  have hc := hq.1
  refine (hq.integrable.norm.const_mul M).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

theorem heatConv_norm (hq : HeatProfile q) (j : ℕ) (hb : ∀ x, ‖w x‖ ≤ M)
    (x : Rn n) (ht : 0 < t) :
    ‖heatConv j q w x t‖ ≤ heatMass q * M * (Real.sqrt t)⁻¹ ^ j := by
  rw [heatConv_eq _ _ _ _ ht,norm_smul, Real.norm_of_nonneg (by positivity),
    mul_comm (heatMass q * M),mul_comm (heatMass q)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold heatMass
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hq.integrable.norm.const_mul M)
    (Eventually.of_forall fun z => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

theorem heatConv_holder (hq : HeatProfile q) (j : ℕ) (hw : Continuous w)
    (hb : ∀ x, ‖w x‖ ≤ M) (hh : ∀ x y, ‖w x - w y‖ ≤ M * dist x y ^ α.val)
    (x y : Rn n) (ht : 0 < t) :
    ‖heatConv j q w x t - heatConv j q w y t‖ ≤
      heatMass q * M * dist x y ^ α.val * (Real.sqrt t)⁻¹ ^ j := by
  rw [heatConv_eq _ _ _ _ ht, heatConv_eq _ _ _ y ht, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity),mul_comm (_ * dist x y ^ α.val),
    ← integral_sub (fixed_integrable hq hw hb x t) (fixed_integrable hq hw hb y t)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_assoc, mul_comm (heatMass q)]
  unfold heatMass
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hq.integrable.norm.const_mul (M * dist x y ^ α.val))
    (Eventually.of_forall fun z => ?_)
  rw [← sub_smul, norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [dist_sub_right] using hh (x - Real.sqrt t • z) (y - Real.sqrt t • z)

theorem heatConv_gain (hq : HeatProfile q) (j : ℕ) (hw : Continuous w)
    (hb : ∀ x, ‖w x‖ ≤ M) (hh : ∀ x y, ‖w x - w y‖ ≤ M * dist x y ^ α.val)
    (x : Rn n) (ht : 0 < t) (hc : heatConv j q (fun _ => 1) x t = 0) :
    ‖heatConv j q w x t‖ ≤ heatMoment α q * M * t ^ ((α.val - j) / 2) := by
  have hr := Real.sqrt_pos.mpr ht
  rw [heatConv_eq _ _ _ _ ht] at hc
  simp only [one_smul, smul_eq_zero,
    (show (Real.sqrt t)⁻¹ ^ j ≠ 0 by positivity),false_or] at hc
  have hz : ∫ z, w x • q z = 0 := by rw [integral_smul,hc,smul_zero]
  rw [heatConv_eq _ _ _ _ ht,norm_smul, Real.norm_of_nonneg (by positivity)]
  have h (z : Rn n) : ‖w (x - Real.sqrt t • z) - w x‖ ≤
      M * (Real.sqrt t ^ α.val * ‖z‖ ^ α.val) := by
    simpa only [dist_eq_norm, sub_right_comm x _ x, sub_self, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg hr.le,Real.mul_rpow hr.le (norm_nonneg z)] using
      hh (x - Real.sqrt t • z) x
  have he : (Real.sqrt t)⁻¹ ^ j * Real.sqrt t ^ α.val = t ^ ((α.val - j) / 2) := by
    rw [inv_pow,← Real.rpow_natCast,← Real.rpow_neg hr.le,← Real.rpow_add hr,Real.sqrt_eq_rpow,
      ← Real.rpow_mul ht.le]
    ring_nf
  rw [← he,show heatMoment α q * M * ((Real.sqrt t)⁻¹ ^ j * Real.sqrt t ^ α.val) =
    (Real.sqrt t)⁻¹ ^ j * (M * Real.sqrt t ^ α.val * heatMoment α q) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nth_rw 1 [← sub_zero (∫ z, w (x - Real.sqrt t • z) • q z), ← hz]
  have hci : Integrable (fun z => w x • q z) := hq.integrable.smul (w x)
  rw [← integral_sub (fixed_integrable hq hw hb x t) hci]
  unfold heatMoment
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hq.moment α).const_mul (M * Real.sqrt t ^ α.val))
    (Eventually.of_forall fun z => ?_)
  rw [← sub_smul,norm_smul]
  exact (mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)).trans_eq (by ring)

end FourDimensions.Internal
end
end
