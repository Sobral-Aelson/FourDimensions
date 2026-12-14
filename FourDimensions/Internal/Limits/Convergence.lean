module

public import FourDimensions.Internal.Limits.Data

/-! # Parameters and angular identities for Lemma 4.1 -/

public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
namespace FourDimensions.Internal

/-- The regularizing parameter and inverse logarithm both tend to zero. -/
theorem original_params_tendsto (a : ℕ → Param)
    (ha : Tendsto (fun n => (a n).val) atTop (𝓝 0)) :
    Tendsto (fun n => (Real.sqrt (a n).val, 1 / Real.log (a n).val))
      atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
  have hp : Tendsto (fun n => (a n).val) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall fun n => (a n).property.1⟩
  have hi := Real.tendsto_log_nhdsGT_zero.comp hp
  simpa [one_div, Function.comp_def] using ha.sqrt.prodMk_nhds hi.inv_tendsto_atBot

/-- Convergence of the four parameters of the rescaled family. -/
theorem scaled_params_tendsto (a : ℕ → Param) (ρ : (n : ℕ) → Scale (a n)) (A l : ℝ)
    (ha : Tendsto (fun n => (a n).val) atTop (𝓝 0))
    (hr : Tendsto (fun n => (ρ n).val) atTop (𝓝 0))
    (hA : Tendsto (fun n => (a n).val / (ρ n).val ^ 2) atTop (𝓝 A))
    (hl : Tendsto (fun n => Real.log ((ρ n).val ^ 2) / Real.log (a n).val) atTop (𝓝 l)) :
    Tendsto (fun n => scaleParams (a n) (ρ n)) atTop (𝓝 (0, Real.sqrt A, l, 0)) := by
  exact hr.prodMk_nhds (hA.sqrt.prodMk_nhds (hl.prodMk_nhds (original_params_tendsto a ha).snd_nhds))

/-- The quotient parameter lies in the same interval throughout the limiting process. -/
theorem scale_quotient_bounds (a : Param) (ρ : Scale a) :
    a.val / ρ.val ^ 2 ∈ Ioc (0 : ℝ) 1 := by
  have ha := a.property.1
  have hr : 0 < ρ.val := lt_of_lt_of_le (Real.sqrt_pos.mpr ha) ρ.property.1
  refine ⟨div_pos ha (by positivity), (div_le_one (by positivity)).mpr ?_⟩
  exact (Real.sqrt_le_iff.mp ρ.property.1).2

/-- On the punctured domain the two-variable angular expression is G. -/
theorem original_G (x : Punctured) : pOrig x.val ^ 2 + tOrig x.val ^ 2 = G x := by
  rw [G]
  change P (hopf x) ^ 2 + (2 * z x) ^ 2 = _
  ring

/-- The original logarithmic profile is a member of the joint parameter family. -/
theorem original_family_eq (a : Param) (x : Rn 4) (hx : x ≠ 0) :
    originalFamily (Real.sqrt a.val, 1 / Real.log a.val) x = logProfile a x := by
  let y : Punctured := ⟨x, hx⟩
  have e : pOrig x ^ 2 + tOrig x ^ 2 = G y := original_G y
  rw [logProfile, dite_eq_right hx]
  unfold originalFamily cubicLog cubicTerm
  dsimp only
  rw [Real.sq_sqrt a.property.1.le, e]
  change ‖x‖ ^ 2 * (P (hopf y) / 4 + 1 / Real.log a.val *
    ((P (hopf y) - 2 * z y) * G y * Real.log (a.val + G y)) / 32) +
    a.val * B x * Real.log ‖x‖ = phi a y + a.val * B x * Real.log ‖x‖
  rw [phi]
  dsimp only [y]
  ring

/-- At zero parameters the joint family recovers the base profile. -/
theorem original_family_base (x : Punctured) : originalFamily (0, 0) x.val = base x := by
  simp only [originalFamily, zero_mul, zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  change ‖x.val‖ ^ 2 * (P (hopf x) / 4) = ‖x.val‖ ^ 2 * P (hopf x) / 4
  ring

end FourDimensions.Internal
end
end
