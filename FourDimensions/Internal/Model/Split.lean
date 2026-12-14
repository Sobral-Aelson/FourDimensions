module

public import FourDimensions.Internal.Model.Data
public import FourDimensions.Internal.Geometry.Signs

/-! # The limiting forms on the phase planes

The weighted trace identity controls the first diagonal entry even when A
vanishes. The determinant then forces the mixed entry to vanish as well.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate
namespace FourDimensions.Internal

/-- Three real averages and three complex second harmonics on a phase plane. -/
def modelForm (a b c : ℝ) (k l m w : ℂ) (s t : ℝ) : ℝ :=
  (2 * (‖w‖ ^ 2 * a + (w ^ 2 * k).re)) * s ^ 2 +
  (2 * (‖w‖ ^ 2 * b + (w ^ 2 * l).re)) * s * t +
  (2 * (‖w‖ ^ 2 * c + (w ^ 2 * m).re)) * t ^ 2

/-- Constant part of the mixed coefficient of the limiting Hessian. -/
def meanMixed (l : ℝ) (p : ℝ × ℂ) : ℝ := -(beta l * p.2 ^ 2).re

/-- Half the constant part of the second diagonal entry. -/
def meanLast (l : ℝ) (p : ℝ × ℂ) : ℝ := 2 * (beta l * p.2).re

/-- The final holomorphic Hessian entry in the limiting split. -/
def entryTwo (l : ℝ) (p : ℝ × ℂ) : ℂ := conj (wave p.1) ^ 2 * conj p.2 * beta l

private lemma local_modes (A l : ℝ) (a r : ℂ) (s t : ℝ) :
    modelQuad A l a r s t =
      modelForm (A * a.im) (-(beta l * a ^ 2).re) (2 * (beta l * a).re)
        (beta l * (‖a‖ ^ 2 : ℝ) * a + Complex.I * A * a.re)
        (-(2 * beta l * (‖a‖ ^ 2 : ℝ) + Complex.I * A)) (conj a * beta l) r s t := by
  rw [modelQuad, modelForm, two_mul (beta l)]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp only [pow_two, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.conj_re, Complex.conj_im, zero_mul, mul_zero, add_zero,
    zero_add, sub_zero, one_mul]
  ring

private lemma rotate_modes (a b c : ℝ) (k l m u w : ℂ) (s t : ℝ) (hu : ‖u‖ = 1) :
    modelForm a b c k l m (u * w) s t =
      modelForm a b c (u ^ 2 * k) (u ^ 2 * l) (u ^ 2 * m) w s t := by
  have rot (z : ℂ) : (u * w) ^ 2 * z = w ^ 2 * (u ^ 2 * z) := by ring
  simp only [modelForm, norm_mul, hu, one_mul, rot]

/-- Restriction of the model Hessian to a phase plane at the normalized lift. -/
theorem model_split (A l : ℝ) (p : ℝ × ℂ) (w : ℂ) (s t : ℝ) :
    modelQuad A l p.2 (conj (wave p.1) * w) s t =
      modelForm (A * p.2.im) (meanMixed l p) (meanLast l p) (entryZero A l p)
        (entryOne A l p) (entryTwo l p) w s t := by
  have h : ‖conj (wave p.1)‖ = 1 := by
    rw [Complex.norm_conj, wave, mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [local_modes, rotate_modes _ _ _ _ _ _ _ _ _ _ h, meanMixed, meanLast,
    entryZero, entryOne, entryTwo, mul_neg, neg_mul, ← mul_assoc _ (conj p.2)]

/-- The averaged form obeys the weighted trace identity, including the case A = 0. -/
theorem model_relation (A l : ℝ) (hA : 0 ≤ A) (hal : 0 < A → l = 1) (p : ℝ × ℂ) :
    4 * (A * p.2.im) + A * meanLast l p = 0 := by
  rcases hA.eq_or_lt with rfl | hp
  · rw [zero_mul, zero_mul, mul_zero, add_zero]
  · rw [hal hp, meanLast, beta]
    simp only [Complex.ofReal_one, sub_self, mul_zero, zero_add, mul_one, two_mul,
      add_mul, Complex.add_re, Complex.I_mul_re]
    ring

private lemma zero_modes (b : ℝ) (l : ℂ)
    (h : ∀ w : ℂ, ‖w‖ ^ 2 * b + (w ^ 2 * l).re = 0) : b = 0 ∧ l = 0 := by
  have h₁ := h 1
  have h₂ := h Complex.I
  rw [norm_one, one_pow, one_mul, one_pow, one_mul] at h₁
  rw [Complex.norm_I, one_pow, one_mul, Complex.I_sq, neg_one_mul, Complex.neg_re] at h₂
  have hb : b = 0 := by linarith only [h₁, h₂]
  refine ⟨hb, phase_eq_zero_of_nonneg _ (fun w => ?_)⟩
  simpa only [hb, mul_zero, zero_add] using (h w).ge

private lemma first_row_zero (A a b c : ℝ) (k l m : ℂ) (hA : 0 ≤ A)
    (rel : 4 * a + A * c = 0) (h : ∀ w s t, 0 ≤ modelForm a b c k l m w s t) :
    a = 0 ∧ k = 0 ∧ l = 0 := by
  unfold modelForm at h
  have hf (w : ℂ) : 0 ≤ ‖w‖ ^ 2 * a + (w ^ 2 * k).re := by
    linarith only [h w 1 0]
  have hg (w : ℂ) : 0 ≤ ‖w‖ ^ 2 * c + (w ^ 2 * m).re := by
    linarith only [h w 0 1]
  have ha : a = 0 := by
    linarith only [rel, phase_mean_nonneg a k hf, mul_nonneg hA (phase_mean_nonneg c m hg)]
  have hk : k = 0 := by
    apply phase_eq_zero_of_nonneg
    intro w
    simpa only [ha, mul_zero, zero_add] using hf w
  refine ⟨ha, hk, (zero_modes b l (fun w => ?_)).2⟩
  have hdet := mixed_sq_le_of_nonneg (2 * (‖w‖ ^ 2 * a + (w ^ 2 * k).re))
    (‖w‖ ^ 2 * b + (w ^ 2 * l).re) (2 * (‖w‖ ^ 2 * c + (w ^ 2 * m).re)) (by
      intro s t
      linarith only [h w s t])
  rw [ha, hk, mul_zero, mul_zero, Complex.zero_re, add_zero, mul_zero, zero_mul] at hdet
  exact sq_eq_zero_iff.mp (le_antisymm hdet (sq_nonneg _))

/-- A nonzero first row in the extracted modes forces both strict signs on the cone. -/
theorem model_both (Q : Rn 4 → ℝ) (A a b c : ℝ) (k l m : ℂ) (hA : 0 ≤ A)
    (rel : 4 * a + A * c = 0)
    (hs : ∀ w s t, Q (planeVec w s t) = modelForm a b c k l m w s t)
    (hn : ¬(a = 0 ∧ k = 0 ∧ l = 0)) : both_signs Q := by
  constructor
  · by_contra! h
    have hneg (w : ℂ) (s t : ℝ) : 0 ≤ modelForm (-a) (-b) (-c) (-k) (-l) (-m) w s t := by
      have hv := h _ (planeVec_mem w s t)
      rw [hs, modelForm] at hv
      simp only [modelForm, mul_neg, Complex.neg_re]
      linarith only [hv]
    have hr : 4 * -a + A * -c = 0 := by linarith only [rel]
    apply hn
    simpa only [neg_eq_zero] using first_row_zero A (-a) (-b) (-c) (-k) (-l) (-m) hA hr hneg
  · by_contra! h
    apply hn
    apply first_row_zero A a b c k l m hA rel
    intro w s t
    rw [← hs]
    exact h _ (planeVec_mem w s t)

end FourDimensions.Internal
end
end
