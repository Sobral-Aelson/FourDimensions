module

public import FourDimensions.Internal.Geometry.Split

/-! # Two signs from an average and a complex phase

Orthogonal phases isolate the average. The discriminant bound includes
the case of a zero diagonal entry, needed again for the limiting profiles.
-/

public section
set_option autoImplicit false
namespace FourDimensions.Internal

/-- A nonnegative binary quadratic form has nonnegative determinant. -/
theorem mixed_sq_le_of_nonneg (a b d : ℝ)
    (h : ∀ s t : ℝ, 0 ≤ a * s ^ 2 + b * (2 * s * t) + d * t ^ 2) :
    b ^ 2 ≤ a * d := by
  have hd : discrim a (2 * b) d ≤ 0 := by
    apply discrim_le_zero
    intro s
    linarith only [h s 1]
  rw [discrim] at hd
  linarith only [hd]

/-- The constant part of a nonnegative phase-dependent entry is nonnegative. -/
theorem phase_mean_nonneg (a : ℝ) (z : ℂ)
    (h : ∀ w : ℂ, 0 ≤ ‖w‖ ^ 2 * a + (w ^ 2 * z).re) : 0 ≤ a := by
  have h₁ := h 1
  have h₂ := h Complex.I
  rw [norm_one, one_pow, one_mul, one_pow, one_mul] at h₁
  rw [Complex.norm_I, one_pow, one_mul, Complex.I_sq, neg_one_mul, Complex.neg_re] at h₂
  linarith only [h₁, h₂]

/-- A pure second harmonic that is nonnegative for all phases vanishes. -/
theorem phase_eq_zero_of_nonneg (z : ℂ)
    (h : ∀ w : ℂ, 0 ≤ (w ^ 2 * z).re) : z = 0 := by
  have h₁ := h 1
  have h₂ := h Complex.I
  rw [one_pow, one_mul] at h₁
  rw [Complex.I_sq, neg_one_mul, Complex.neg_re] at h₂
  apply Complex.ext
  · rw [Complex.zero_re]
    exact le_antisymm (neg_nonneg.mp h₂) h₁
  · have hp := h (1 + Complex.I)
    have hm := h (1 - Complex.I)
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im] at hp hm
    rw [Complex.zero_im]
    linarith only [hp, hm]

private lemma phase_nonneg_contra (p : ℝ) (b : Rn 2) (S : ℝ → ℝ → ℂ)
    (hd : |p| < ‖b‖ ∨ (p = 0 ∧ b = 0 ∧ ¬ ∀ s t, S s t = 0))
    (h : ∀ (w : ℂ) (s t : ℝ),
      0 ≤ ‖w‖ ^ 2 * (-p * (s ^ 2 + t ^ 2) + b 0 * (s ^ 2 - t ^ 2) + b 1 * (2 * s * t)) +
        (w ^ 2 * S s t).re) : False := by
  rcases hd with hp | ⟨rfl, rfl, hn⟩
  · have havg (s t : ℝ) := phase_mean_nonneg _ (S s t) (fun w => h w s t)
    have hdet := mixed_sq_le_of_nonneg (-p + b 0) (b 1) (-p - b 0) (by
      intro s t
      linarith only [havg s t])
    apply hp.not_ge
    rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, sq_abs]
    linarith only [hdet]
  · apply hn
    intro s t
    apply phase_eq_zero_of_nonneg
    intro w
    simpa only [neg_zero, PiLp.zero_apply, zero_mul, add_zero, mul_zero, zero_add] using h w s t

/-- The secant and tangent sign test for Proposition 3.3. A strict gap in the average
or a nonzero pure oscillation forces both strict signs on the cone. -/
theorem signs_of_phase (Q : Rn 4 → ℝ) (p : ℝ) (b : Rn 2) (S : ℝ → ℝ → ℂ)
    (hs : ∀ (w : ℂ) (s t : ℝ), Q (planeVec w s t) =
      ‖w‖ ^ 2 * (-p * (s ^ 2 + t ^ 2) + b 0 * (s ^ 2 - t ^ 2) + b 1 * (2 * s * t)) +
        (w ^ 2 * S s t).re)
    (hd : |p| < ‖b‖ ∨ (p = 0 ∧ b = 0 ∧ ¬ ∀ s t, S s t = 0)) : both_signs Q := by
  constructor
  · by_contra! h
    apply phase_nonneg_contra (-p) (-b) (fun s t => -S s t)
    · simpa only [abs_neg, norm_neg, neg_eq_zero] using hd
    · intro w s t
      have hv := h _ (planeVec_mem w s t)
      rw [hs] at hv
      rw [PiLp.neg_apply, PiLp.neg_apply, mul_neg, Complex.neg_re]
      linarith only [hv]
  · by_contra! h
    apply phase_nonneg_contra p b S hd
    intro w s t
    rw [← hs]
    exact h _ (planeVec_mem w s t)

end FourDimensions.Internal
end
