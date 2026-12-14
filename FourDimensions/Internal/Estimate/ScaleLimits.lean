module

public import FourDimensions.Internal.Estimate.Secant
public import FourDimensions.Internal.Limits.Convergence

/-! # Limiting parameters of the transverse blow-up in Proposition 3.1

Both scale ratios lie in the closed unit interval. If the first has a
nonzero limit, the logarithm of that ratio remains bounded, forcing the
second limit to be one.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace FourDimensions.Internal

/-- The scale is at least the square root of the profile parameter. -/
theorem rpow_scale (a : Param) (ρ : Scale a) : a.val ^ (3 / 2 : ℝ) ≤ ρ.val ^ 3 := by
  calc
    _ = Real.sqrt a.val ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast a.property.1.le]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) ρ.property.1 3

/-- Bounds on the logarithmic quotient, including both scale endpoints. -/
theorem scale_log_bounds (a : Param) (ρ : Scale a) :
    Real.log (ρ.val ^ 2) / Real.log a.val ∈ Icc (0 : ℝ) 1 := by
  have ha := Real.log_neg a.property.1 a.property.2
  have hs := Real.sqrt_le_iff.mp ρ.property.1
  have hρ := Real.log_nonpos (sq_nonneg ρ.val) (pow_le_one₀ hs.1 ρ.property.2)
  exact ⟨div_nonneg_of_nonpos hρ ha.le, (div_le_one_of_neg ha).mpr
    (Real.log_le_log a.property.1 hs.2)⟩

private lemma scale_log_relation (a : Param) (ρ : Scale a) :
    Real.log (a.val / ρ.val ^ 2) * (1 / Real.log a.val) =
      1 - Real.log (ρ.val ^ 2) / Real.log a.val := by
  have hρ : 0 < ρ.val := (Real.sqrt_pos.mpr a.property.1).trans_le ρ.property.1
  rw [Real.log_div a.property.1.ne' (pow_ne_zero 2 hρ.ne'), ← mul_div_assoc, mul_one, sub_div,
    div_self (Real.log_neg a.property.1 a.property.2).ne]

/-- Compactness of the rescaled parameters on a common ultrafilter, with
the compatibility relation required by the model when A is positive. -/
theorem scale_limits (U : Ultrafilter ℕ) (a : ℕ → Param) (ρ : (i : ℕ) → Scale (a i))
    (ha : Tendsto (fun i => (a i).val) (U : Filter ℕ) (𝓝 0))
    (hr : Tendsto (fun i => (ρ i).val) (U : Filter ℕ) (𝓝 0)) :
    ∃ A l : ℝ, A ∈ Icc (0 : ℝ) 1 ∧ l ∈ Icc (0 : ℝ) 1 ∧ (0 < A → l = 1) ∧
      Tendsto (fun i => scaleParams (a i) (ρ i)) (U : Filter ℕ) (𝓝 (0, Real.sqrt A, l, 0)) := by
  have hp : Tendsto (fun i => (a i).val) (U : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall fun i => (a i).property.1⟩
  have hi : Tendsto (fun i => 1 / Real.log (a i).val) (U : Filter ℕ) (𝓝 0) := by
    simp only [one_div]
    exact (Real.tendsto_log_nhdsGT_zero.comp hp).inv_tendsto_atBot
  have hq (i : ℕ) : (a i).val / (ρ i).val ^ 2 ∈ Icc (0 : ℝ) 1 :=
    Ioc_subset_Icc_self (scale_quotient_bounds _ _)
  obtain ⟨A, haA, hA⟩ := compact_limit U isCompact_Icc (Eventually.of_forall hq)
  obtain ⟨l, hll, hl⟩ := compact_limit U isCompact_Icc
    (Eventually.of_forall fun i => scale_log_bounds (a i) (ρ i))
  refine ⟨A, l, haA, hll, ?_, hr.prodMk_nhds (hA.sqrt.prodMk_nhds (hl.prodMk_nhds hi))⟩
  intro hpos
  have h := ((hA.log hpos.ne').mul hi).congr'
    (Eventually.of_forall fun i => scale_log_relation (a i) (ρ i))
  have he := tendsto_nhds_unique h (tendsto_const_nhds.sub hl)
  exact (sub_eq_zero.mp (he.symm.trans (mul_zero _))).symm

end FourDimensions.Internal
end
end
