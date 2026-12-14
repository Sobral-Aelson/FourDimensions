module

public import FourDimensions.Internal.Rational.Kernel

/-! # Uniform concentration of the normalized kernel in §6

At distance at least r the unnormalized kernel is at most (1 − r²/4)^n.
At distance at most r/2 the larger base 1 − r²/16 gives the lower bound
for the mass. Their power ratio controls the contribution from large chords.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma moment_pointwise {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (n : ℕ) (x y : ↥(sphere (0 : E) 1)) :
    dist x y * sphereKernel n x y ≤
      r * sphereKernel n x y + 2 * (1 - r ^ 2 / 4) ^ n := by
  have hk := sphereKernel_nonneg n x y
  have hp : 0 ≤ 1 - r ^ 2 / 4 := by
    linarith only [pow_le_pow_left₀ hr.le hr' 2]
  rcases le_total (dist x y) r with h | h
  · exact (mul_le_mul_of_nonneg_right h hk).trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le (mul_nonneg hr.le hk)
  apply mul_le_mul (sphere_dist_le_two x y) _ hk (by norm_num)
  rw [sphereKernel, sphereKernel_base]
  apply pow_le_pow_left₀
  · linarith only [pow_le_pow_left₀ dist_nonneg (sphere_dist_le_two x y) 2]
  · linarith only [pow_le_pow_left₀ hr.le h 2]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure ↥(sphere (0 : E) 1)) [IsFiniteMeasure μ]

private lemma moment_integrable (n : ℕ) (x : ↥(sphere (0 : E) 1)) :
    Integrable (fun y => dist x y * sphereKernel n x y) μ :=
  sphere_integrable μ ((continuous_const.dist continuous_id).mul (sphereKernel_continuous n x))

private lemma moment_integral_le {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (n : ℕ) (x : ↥(sphere (0 : E) 1)) :
    (∫ y, dist x y * sphereKernel n x y ∂μ) ≤ r * kernelMass μ n x +
      μ.real univ * (2 * (1 - r ^ 2 / 4) ^ n) := by
  have hi := (sphereKernel_integrable μ n x).const_mul r
  have hj : Integrable (fun _ => 2 * (1 - r ^ 2 / 4) ^ n) μ := integrable_const _
  apply (integral_mono (moment_integrable μ n x) (hi.add hj) (moment_pointwise hr hr' n x)).trans
  simp only [Pi.add_apply]
  rw [integral_add hi hj, integral_const_mul, integral_const, smul_eq_mul]
  exact le_rfl

variable [μ.IsOpenPosMeasure]

/-- Each normalized first moment is nonnegative and bounded by the diameter. -/
theorem kernelMoment_bounds (n : ℕ) (x : ↥(sphere (0 : E) 1)) :
    0 ≤ kernelMoment μ n x ∧ kernelMoment μ n x ≤ 2 := by
  have hp := kernelMass_pos μ n x
  rw [kernelMoment, div_le_iff₀ hp]
  refine ⟨div_nonneg (integral_nonneg (fun y =>
    mul_nonneg dist_nonneg (sphereKernel_nonneg n x y))) hp.le, ?_⟩
  rw [kernelMass, ← integral_const_mul]
  apply integral_mono (moment_integrable μ n x) ((sphereKernel_integrable μ n x).const_mul _)
  exact fun y => mul_le_mul_of_nonneg_right (sphere_dist_le_two x y) (sphereKernel_nonneg n x y)

/-- The uniform error coefficient is nonnegative, also for an empty sphere. -/
theorem kernelDelta_nonneg (n : ℕ) : 0 ≤ kernelDelta μ n := by
  apply Real.sSup_nonneg
  rintro _ ⟨x, rfl⟩
  exact (kernelMoment_bounds μ n x).1

/-- Every center is covered by the common moment bound. -/
theorem kernelMoment_le (n : ℕ) (x : ↥(sphere (0 : E) 1)) :
    kernelMoment μ n x ≤ kernelDelta μ n := by
  apply le_csSup _ (mem_range_self x)
  refine ⟨2, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (kernelMoment_bounds μ n y).2

private lemma kernelDelta_eventual {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∀ᶠ n in atTop, kernelDelta μ n ≤ 2 * r := by
  let u := 1 - r ^ 2 / 4
  let v := 1 - (r / 2) ^ 2 / 4
  have hu : 0 < u := by
    unfold u
    linarith only [pow_le_pow_left₀ hr.le hr' 2]
  have huv : u < v := by
    unfold u v
    linarith only [sq_pos_of_pos hr]
  have hv := hu.trans huv
  obtain ⟨b, hb, hmass⟩ := kernelMass_lower μ (half_pos hr) ((half_lt_self hr).le.trans hr')
  have ht : Tendsto (fun n : ℕ => μ.real univ * 2 * (u / v) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hu hv).le
      ((div_lt_one hv).mpr huv)).const_mul (μ.real univ * 2)
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hr hb))] with n hn
  have htail : μ.real univ * (2 * u ^ n) ≤ r * (b * v ^ n) := by
    change μ.real univ * 2 * (u / v) ^ n < r * b at hn
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hv n)] at hn
    simpa only [mul_assoc] using hn.le
  apply Real.sSup_le _ (by positivity)
  rintro _ ⟨x, rfl⟩
  rw [kernelMoment, div_le_iff₀ (kernelMass_pos μ n x)]
  apply (moment_integral_le μ hr hr' n x).trans
  have h := htail.trans (mul_le_mul_of_nonneg_left (hmass n x) hr.le)
  rw [show 2 * r * kernelMass μ n x = r * kernelMass μ n x + r * kernelMass μ n x by ring]
  exact add_le_add_right h _

/-- Uniform concentration for any finite measure with full support. -/
theorem kernelDelta_tendsto : Tendsto (kernelDelta μ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ ha => Eventually.of_forall fun n => ha.trans_le (kernelDelta_nonneg μ n), ?_⟩
  intro ε he
  let r := min (ε / 3) 1
  have hr : 0 < r := lt_min (by positivity) one_pos
  have hsmall : 2 * r < ε := by
    have h : r ≤ ε / 3 := min_le_left _ _
    linarith only [h, he]
  exact (kernelDelta_eventual μ hr (min_le_right _ _)).mono fun _ h => h.trans_lt hsmall

end FourDimensions.Internal
end
end
