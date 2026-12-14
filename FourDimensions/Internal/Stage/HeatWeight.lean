module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Time weights for the shifted heat equation -/

public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : Ioo (0 : ℝ) 1} {a κ C : ℝ}

/-- The majorants at orders zero, one and two have respectively a = 1,
a = 1/2 and a = α/2. All three exponents are strictly positive. -/
theorem heat_weight_integrable (ha : 0 < a) (hk : 0 < κ) (C : ℝ) :
    IntegrableOn (fun t : ℝ => C * (t ^ (a - 1) * Real.exp (-(κ * t)))) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := a - 1) (by linarith)
    (p := 1) zero_lt_one hk
  simp only [Real.rpow_one,neg_mul] at hi
  exact Integrable.const_mul hi C

/-- The integral bound keeps the shift dependence even as κ tends to infinity. -/
theorem heat_weight_bound (ha : 0 < a) (hk : 0 < κ) {f : ℝ → E}
    (hm : ContinuousOn f (Ioi 0))
    (hb : ∀ t, 0 < t → ‖f t‖ ≤ C * (t ^ (a - 1) * Real.exp (-(κ * t)))) :
    IntegrableOn f (Ioi 0) ∧
      ‖∫ t in Ioi 0, f t‖ ≤ C * ((1 / κ) ^ a * Real.Gamma a) := by
  have h := heat_weight_integrable ha hk C
  have he := (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))).mono
    (fun t ht => hb t ht)
  refine ⟨Integrable.mono' h (hm.aestronglyMeasurable measurableSet_Ioi) he,
    (norm_integral_le_of_norm_le h he).trans_eq ?_⟩
  rw [integral_const_mul,Real.integral_rpow_mul_exp_neg_mul_Ioi ha hk]

/-- If the differentiated convolution is estimated after translating the
datum, both its value and its α seminorm gain a factor proportional to
κ^(-1/2). This is the decay used in the first-order cutoff errors. -/
theorem heat_gradient_bound {X : Type*} [MetricSpace X] (hk : 0 < κ) {K : X → ℝ → E}
    (hm : ∀ x, ContinuousOn (K x) (Ioi 0))
    (hb : ∀ x t, 0 < t → ‖K x t‖ ≤ C * (t ^ (1 / 2 - 1 : ℝ) * Real.exp (-(κ * t))))
    (hd : ∀ x y t, 0 < t → ‖K x t - K y t‖ ≤ C * dist x y ^ α.val *
      (t ^ (1 / 2 - 1 : ℝ) * Real.exp (-(κ * t)))) :
    let B := C * (Real.sqrt (1 / κ) * Real.sqrt Real.pi)
    (∀ x, IntegrableOn (K x) (Ioi 0) ∧ ‖∫ t in Ioi 0, K x t‖ ≤ B) ∧
    ∀ x y, ‖(∫ t in Ioi 0, K x t) - ∫ t in Ioi 0, K y t‖ ≤ B * dist x y ^ α.val := by
  have hi (x : X) := heat_weight_bound (a := 1 / 2) (by norm_num) hk (hm x) (hb x)
  simp only [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow] at hi
  refine ⟨hi,fun x y => ?_⟩
  rw [← integral_sub (hi x).1 (hi y).1]
  have h := (heat_weight_bound (a := 1 / 2) (by norm_num) hk
    ((hm x).sub (hm y)) (hd x y)).2
  rw [Real.Gamma_one_half_eq,← Real.sqrt_eq_rpow,mul_right_comm C] at h
  exact h

end FourDimensions.Internal
end
end
