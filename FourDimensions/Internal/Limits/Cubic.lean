module

public import FourDimensions.Statements.Rn

/-! # Logarithmic scaling and the cubic correction in Lemma 4.1

For a logarithmically corrected homogeneous function of degree n+1,
differentiation in a fixed direction reduces the degree by one.
Bounds on the unit sphere and continuity of r log r then give regularity
up to order n at the origin.
-/

public section
noncomputable section
set_option autoImplicit false
open Filter Topology

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def weight (n : ℕ) (C D r : ℝ) : ℝ :=
  r ^ n * (r * C + |r * Real.log r| * D)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma weight_zero (n : ℕ) (C D : ℝ) :
    Tendsto (fun x : E => weight n C D ‖x‖) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (weight n C D) :=
    (continuous_id.pow n).mul ((continuous_id.mul continuous_const).add
      (Real.continuous_mul_log.abs.mul continuous_const))
  have h := (hc.comp continuous_norm).continuousAt (x := (0 : E))
  simpa [ContinuousAt, Function.comp_def, weight] using h

private lemma bound_on_sphere {f : E → ℝ} (hf : ∀ x ≠ 0, ContinuousAt f x) :
    ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → ‖f x‖ ≤ C := by
  have hc : ContinuousOn f (Metric.sphere (0 : E) 1) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply hf x
    rintro rfl
    simp at hx
  simpa only [Metric.mem_sphere, dist_zero_right] using
    (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hc

private lemma radial_bound {n : ℕ} {f g : E → ℝ}
    (hf : ∀ x ≠ 0, ContinuousAt f x) (hg : ∀ x ≠ 0, ContinuousAt g x)
    (h0 : f 0 = 0)
    (hs : ∀ r : ℝ, 0 < r → ∀ x ≠ 0, f (r • x) = r ^ (n + 1) * (f x + Real.log r * g x)) :
    ∃ C D : ℝ, ∀ x : E, ‖f x‖ ≤ weight n C D ‖x‖ := by
  obtain ⟨C, hC⟩ := bound_on_sphere hf
  obtain ⟨D, hD⟩ := bound_on_sphere hg
  refine ⟨C, D, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, h0, weight]
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  have hy' : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
  have hr := norm_pos_iff.mpr hx
  have he := hs ‖x‖ hr y hy'
  rw [show ‖x‖ • y = x from smul_inv_smul₀ hr.ne' x] at he
  rw [he, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ (n + 1))]
  calc
    _ ≤ ‖x‖ ^ (n + 1) * (‖f y‖ + ‖Real.log ‖x‖ * g y‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ ‖x‖ ^ (n + 1) * (C + |Real.log ‖x‖| * D) := by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (add_le_add (hC y hy)
        (mul_le_mul_of_nonneg_left (hD y hy) (abs_nonneg _))) (by positivity)
    _ = weight n C D ‖x‖ := by
      rw [weight, abs_mul, abs_of_pos hr, pow_succ]
      ring

private lemma scaled_deriv_zero {n : ℕ} {f g : E → ℝ}
    (hf : ∀ x ≠ 0, ContinuousAt f x) (hg : ∀ x ≠ 0, ContinuousAt g x)
    (h0 : f 0 = 0)
    (hs : ∀ r : ℝ, 0 < r → ∀ x ≠ 0, f (r • x) = r ^ (n + 2) * (f x + Real.log r * g x)) :
    HasFDerivAt f (0 : E →L[ℝ] ℝ) 0 := by
  obtain ⟨C, D, h⟩ := radial_bound (n := n + 1) hf hg h0 hs
  rw [hasFDerivAt_iff_tendsto]
  simp only [sub_zero, h0, zero_apply]
  refine squeeze_zero (fun x => by positivity) ?_ (weight_zero n C D)
  intro x
  by_cases hx : x = 0
  · simp [hx, weight]
  have hn := norm_pos_iff.mpr hx
  refine (mul_le_mul_of_nonneg_left (h x) (inv_nonneg.mpr hn.le)).trans_eq ?_
  rw [weight, weight, pow_succ', ← mul_assoc, inv_mul_cancel_left₀ hn.ne']

omit [FiniteDimensional ℝ E] in
private lemma scaled_deriv {n : ℕ} {f g : E → ℝ}
    (hf : ∀ x ≠ 0, DifferentiableAt ℝ f x) (hg : ∀ x ≠ 0, DifferentiableAt ℝ g x)
    (hs : ∀ r : ℝ, 0 < r → ∀ x ≠ 0, f (r • x) = r ^ (n + 1) * (f x + Real.log r * g x))
    (v : E) (r : ℝ) (hr : 0 < r) (x : E) (hx : x ≠ 0) :
    fderiv ℝ f (r • x) v = r ^ n * (fderiv ℝ f x v + Real.log r * fderiv ℝ g x v) := by
  have dh := (hf (r • x) (smul_ne_zero hr.ne' hx)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
  have dk := ((hf x hx).hasFDerivAt.add ((hg x hx).hasFDerivAt.const_mul
    (Real.log r))).const_mul (r ^ (n + 1))
  have hfg : (fun y => f (r • y)) =ᶠ[𝓝 x]
      fun y => r ^ (n + 1) * (f y + Real.log r * g y) := by
    filter_upwards [continuousAt_id.eventually_ne hx] with y hy
    exact hs r hr y hy
  have e := DFunLike.congr_fun (dh.unique (dk.congr_of_eventuallyEq hfg)) v
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, add_apply,
    smul_eq_mul, pow_succ'] at e
  exact mul_left_cancel₀ hr.ne' (by rw [e, mul_assoc])

/-- A degree n+1 scaling law with one logarithmic correction gives regularity
through order n at zero, provided both factors are that regular off zero. -/
theorem contDiff_log_scale (n : ℕ) {f g : E → ℝ}
    (hf : ∀ x ≠ 0, ContDiffAt ℝ n f x) (hg : ∀ x ≠ 0, ContDiffAt ℝ n g x)
    (h0 : f 0 = 0)
    (hs : ∀ r : ℝ, 0 < r → ∀ x ≠ 0, f (r • x) = r ^ (n + 1) * (f x + Real.log r * g x)) :
    ContDiff ℝ n f := by
  induction n generalizing f g with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst x
      obtain ⟨C, D, hb⟩ := radial_bound (fun y hy => (hf y hy).continuousAt)
        (fun y hy => (hg y hy).continuousAt) h0 hs
      rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun y => norm_nonneg _) hb (weight_zero 0 C D)
    · exact (hf x hx).continuousAt
  | succ n ih =>
    have hd : HasFDerivAt f (0 : E →L[ℝ] ℝ) 0 :=
      scaled_deriv_zero (n := n) (fun y hy => (hf y hy).continuousAt)
        (fun y hy => (hg y hy).continuousAt) h0 hs
    have df (x : E) (hx : x ≠ 0) := (hf x hx).differentiableAt (by simp)
    have dg (x : E) (hx : x ≠ 0) := (hg x hx).differentiableAt (by simp)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨?_, by simp, fun v => ?_⟩
    · intro x
      by_cases hx : x = 0
      · subst x
        exact hd.differentiableAt
      · exact df x hx
    · apply ih (g := fun x => fderiv ℝ g x v)
      · exact fun x hx => ((hf x hx).fderiv_right (by simp)).clm_apply contDiffAt_const
      · exact fun x hx => ((hg x hx).fderiv_right (by simp)).clm_apply contDiffAt_const
      · rw [hd.fderiv]
        rfl
      · exact scaled_deriv df dg hs v

/-- The cubic log correction is jointly C² when the first coordinate is
the square root of the regularization parameter, including its zero value. -/
theorem cubic_log_smooth :
    ContDiff ℝ 2 (fun z : Rn 3 =>
      (z 1 - z 2) * (z 1 ^ 2 + z 2 ^ 2) * Real.log (‖z‖ ^ 2)) := by
  let P := fun z : Rn 3 => (z 1 - z 2) * (z 1 ^ 2 + z 2 ^ 2)
  have hp : ContDiff ℝ 2 P := by
    have pr (i : Fin 3) : ContDiff ℝ 2 (fun z : Rn 3 => z i) :=
      contDiff_euclidean.mp (contDiff_id (E := Rn 3)) i
    exact ((pr 1).sub (pr 2)).mul (((pr 1).pow 2).add ((pr 2).pow 2))
  refine contDiff_log_scale 2 (g := fun z => 2 * P z) ?_ ?_ ?_ ?_
  · intro x hx
    exact hp.contDiffAt.mul ((contDiffAt_id.norm_sq ℝ).log
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))
  · exact fun x _ => contDiffAt_const.mul hp.contDiffAt
  · simp
  · intro r hr x hx
    have hn := norm_ne_zero_iff.mpr hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow,
      Real.log_mul (pow_ne_zero _ hr.ne') (pow_ne_zero _ hn), Real.log_pow]
    simp [P]
    ring

end FourDimensions.Internal
end
end
