module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The Hölder estimate from a parabolic time split -/

public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : Ioo (0 : ℝ) 1} {C d : ℝ} {f : ℝ → E}

private theorem heat_short_time (hd : 0 < d)
    (h : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ C * t ^ ((α.val - 2) / 2)) :
    ‖∫ t in Ioc 0 (d ^ 2), f t‖ ≤ (2 / α.val) * C * d ^ α.val := by
  have hp := α.property.1
  have ha : -1 < (α.val - 2) / 2 := by linarith
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (sq_nonneg d)).mp
    (intervalIntegral.intervalIntegrable_rpow' ha)
  refine (norm_integral_le_of_norm_le (Integrable.const_mul hi C)
    ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => h t ht.1))).trans_eq ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (sq_nonneg d),
    integral_rpow (Or.inl ha), show (α.val - 2) / 2 + 1 = α.val / 2 by ring,
    Real.zero_rpow (by positivity : α.val / 2 ≠ 0), sub_zero, ← Real.rpow_natCast_mul hd.le]
  rw [show (↑(2 : ℕ) : ℝ) * (α.val / 2) = α.val by push_cast; ring]
  ring

private theorem heat_long_time (hd : 0 < d)
    (h : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ C * d * t ^ ((α.val - 3) / 2)) :
    ‖∫ t in Ioi (d ^ 2), f t‖ ≤ (2 / (1 - α.val)) * C * d ^ α.val := by
  have hp := α.property.2
  have ha : (α.val - 3) / 2 < -1 := by linarith
  have hs := sq_pos_of_pos hd
  have hi := integrableOn_Ioi_rpow_of_lt ha hs
  refine (norm_integral_le_of_norm_le (Integrable.const_mul hi (C * d))
    ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => h t (hs.trans ht)))).trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hs, ← Real.rpow_natCast_mul hd.le,
    show (↑(2 : ℕ) : ℝ) * ((α.val - 3) / 2 + 1) = α.val - 1 by push_cast; ring,
    Real.rpow_sub_one hd.ne',
    show (α.val - 3) / 2 + 1 = -(1 - α.val) / 2 by ring]
  have hu := sub_pos.mpr hp
  field_simp

/-- A Hessian estimate at short times and a third-derivative difference bound
at long times yield the original Hölder exponent after time integration.
The split is at the square of the separation, with no restriction on its size. -/
theorem heat_integral_holder {X : Type*} [MetricSpace X] (K : X → ℝ → E)
    (hi : ∀ x, IntegrableOn (K x) (Ioi 0))
    (h₂ : ∀ x t, 0 < t → ‖K x t‖ ≤ C * t ^ ((α.val - 2) / 2))
    (h₃ : ∀ x y t, 0 < t → ‖K x t - K y t‖ ≤ C * dist x y * t ^ ((α.val - 3) / 2))
    (x y : X) :
    ‖(∫ t in Ioi 0, K x t) - ∫ t in Ioi 0, K y t‖ ≤
      (4 / α.val + 2 / (1 - α.val)) * C * dist x y ^ α.val := by
  by_cases hxy : x = y
  · subst y
    rw [sub_self, norm_zero, dist_self, Real.zero_rpow α.property.1.ne', mul_zero]
  have hd := dist_pos.mpr hxy
  have hd' := sq_nonneg (dist x y)
  let f := K x - K y
  have hfi : IntegrableOn f (Ioi 0) := (hi x).sub (hi y)
  have hs : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ 2 * C * t ^ ((α.val - 2) / 2) := by
    intro t ht
    refine (norm_sub_le _ _).trans ((add_le_add (h₂ x t ht) (h₂ y t ht)).trans_eq ?_)
    ring
  rw [← integral_sub (hi x) (hi y)]
  change ‖∫ t in Ioi 0, f t‖ ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi hd', setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hfi.mono_set Ioc_subset_Ioi_self) (hfi.mono_set (Ioi_subset_Ioi hd'))]
  refine (norm_add_le _ _).trans ((add_le_add (heat_short_time hd hs)
    (heat_long_time (f := f) hd (h₃ x y))).trans_eq ?_)
  ring

end FourDimensions.Internal
end
end
