module

public import FourDimensions.Internal.Stage.HeatScale

/-! # Local domination of translated heat kernels -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {n j : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {t M : ℝ} {q : Rn n → V} {w : Rn n → ℝ}

/-- A single spatial majorant for all nearby points and positive times.
Only the datum bound is used, and the time interval stays away from zero. -/
theorem HeatProfile.majorant (hq : HeatProfile q) (j : ℕ)
    (ht : 0 < t) (x : Rn n) (hM : 0 ≤ M) :
    ∃ D : Rn n → ℝ, Integrable D ∧ ∃ U ∈ 𝓝 x, ∃ T ∈ 𝓝 t, T ⊆ Ioi (0 : ℝ) ∧
      ∀ a ∈ U, ∀ s ∈ T, ∀ y, M * ‖heatScale j q s (a - y)‖ ≤ D y := by
  obtain ⟨_,C,hC,h⟩ := hq
  let r := fun s : ℝ => (Real.sqrt s)⁻¹
  have hr : 0 < r t := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have hc : ContinuousAt r t :=
    (Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr ht).ne')
  let l := r t / 2
  let b := r t + 1
  have hl : 0 < l := half_pos hr
  have hb : 0 < b := by unfold b; positivity
  let R := ‖x‖ + 1
  let B := M * (b ^ (n+j) * (C * Real.exp (l ^ 2 / 8 * R ^ 2)))
  refine ⟨fun y => B * Real.exp (-(l ^ 2 / 16) * ‖y‖ ^ 2),
    (heat_gaussian_integrable n (b := l ^ 2 / 16) (by positivity)).const_mul B,
    {a | ‖a‖ < R},continuous_norm.continuousAt.preimage_mem_nhds (gt_mem_nhds (lt_add_one _)),
    Ioi 0 ∩ r ⁻¹' Ioo l b, inter_mem (Ioi_mem_nhds ht)
      (hc.preimage_mem_nhds (Ioo_mem_nhds (half_lt_self hr) (lt_add_one _))),
    inter_subset_left,?_⟩
  intro a ha s hs y
  have ha' : ‖a‖ < R := ha
  have hs' : l < r s ∧ r s < b := hs.2
  have hp := hl.trans hs'.1
  have he : ‖y‖ ≤ ‖a - y‖ + R := by
    rw [norm_sub_rev]
    exact (norm_le_norm_sub_add y a).trans (by gcongr)
  have hsq : ‖y‖ ^ 2 ≤ 2 * ‖a-y‖ ^ 2 + 2 * R ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg y) he 2, sq_nonneg (‖a-y‖ - R)]
  have hc' : -(1 / 8) * ‖r s • (a-y)‖ ^ 2 ≤
      l ^ 2 / 8 * R ^ 2 + -(l ^ 2 / 16) * ‖y‖ ^ 2 := by
    rw [norm_smul,Real.norm_of_nonneg hp.le,mul_pow]
    have h₁ := mul_le_mul_of_nonneg_left hsq (sq_nonneg l)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hs'.1.le 2)
      (sq_nonneg ‖a-y‖)
    linarith only [h₁,h₂]
  have h₃ := (h (r s • (a-y))).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc') hC)
  rw [Real.exp_add,← mul_assoc] at h₃
  change M * ‖r s ^ (n+j) • q (r s • (a-y))‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r s ^ (n+j))]
  dsimp only [B]
  rw [mul_assoc M, mul_assoc (b ^ (n+j))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ hp.le hs'.2.le _) h₃ (norm_nonneg _) (by positivity)) hM

theorem HeatProfile.convolution_integrable (hq : HeatProfile q) (j : ℕ)
    (hw : Continuous w) (hM : 0 ≤ M) (hb : ∀ x, ‖w x‖ ≤ M) (x : Rn n) (ht : 0 < t) :
    Integrable (fun y => w y • heatScale j q t (x-y)) := by
  obtain ⟨D,hD,U,hU,T,hT,_,h⟩ := hq.majorant j ht x hM
  have hc : Continuous (fun y => w y • heatScale j q t (x-y)) := by
    have := hq.1
    unfold heatScale
    fun_prop
  apply hD.mono' hc.aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)).trans
    (h x (mem_of_mem_nhds hU) t (mem_of_mem_nhds hT) y)

/-- Spatial derivatives fall on the scaled kernel even if the datum
has no derivatives. -/
theorem heatConv_fderiv (j : ℕ) (hq : HeatProfile q) (hd : Differentiable ℝ q)
    (hdq : HeatProfile (fderiv ℝ q)) (hw : Continuous w)
    (hM : 0 ≤ M) (hb : ∀ x, ‖w x‖ ≤ M) (x : Rn n) (ht : 0 < t) :
    HasFDerivAt (fun y => heatConv j q w y t)
      (heatConv (j+1) (fderiv ℝ q) w x t) x := by
  obtain ⟨D,hD,U,hU,T,hT,_,h⟩ := hdq.majorant (j+1) ht x hM
  have hi (a) := hq.convolution_integrable j hw hM hb a ht
  have hi' := hdq.convolution_integrable (j+1) hw hM hb x ht
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun a y => w y • heatScale j q t (a-y))
    (F' := fun a y => w y • heatScale (j+1) (fderiv ℝ q) t (a-y))
    hU (Eventually.of_forall (fun a => (hi a).aestronglyMeasurable)) (hi x)
    hi'.aestronglyMeasurable ?_ hD ?_
  · refine Eventually.of_forall fun y a ha => ?_
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)).trans
      (h a ha t (mem_of_mem_nhds hT) y)
  · exact Eventually.of_forall (fun y a _ => (heatScale_fderiv j hd t a y).const_smul (w y))

end FourDimensions.Internal
end
end
