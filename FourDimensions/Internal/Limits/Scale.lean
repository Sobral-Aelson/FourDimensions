module

public import FourDimensions.Internal.Limits.Data

/-! # Exact rescaling on the chart in Lemma 4.1

The common denominator is the squared norm after transverse scaling.
Splitting the logarithm isolates the two logarithmic parameters.
-/

public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate
namespace FourDimensions.Internal

private lemma ratio_pair (x : Rn 4) (hx : xi x ≠ 0) :
    Y2 x = 2 * (‖xi x‖ ^ 2 * (eta x / xi x).re) ∧
    B x = 2 * (‖xi x‖ ^ 2 * (eta x / xi x).im) := by
  have e : conj (xi x) * eta x = ↑(‖xi x‖ ^ 2 : ℝ) * (eta x / xi x) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_assoc,
      mul_div_cancel₀ _ hx]
  rw [Y2, B, e, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact ⟨rfl, rfl⟩

private lemma ratio_norm (x : Rn 4) (hx : xi x ≠ 0) :
    ‖eta x‖ ^ 2 = ‖xi x‖ ^ 2 * ((eta x / xi x).re ^ 2 + (eta x / xi x).im ^ 2) := by
  rw [sq (eta x / xi x).re, sq (eta x / xi x).im, ← Complex.normSq_apply,
    Complex.normSq_eq_norm_sq, norm_div, ← mul_pow, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

private lemma scale_norm_zero (x : Rn 4) : scaleNorm 0 x = ‖xi x‖ ^ 2 := by
  rw [scaleNorm, sq (0 : ℝ), zero_mul, zero_mul, add_zero]

/-- At scale zero the two divided coordinates recover four times the complex ratio. -/
theorem scale_zero (x : Rn 4) (hx : xi x ≠ 0) :
    scaleP 0 x = 4 * (eta x / xi x).re ∧ scaleT 0 x = 4 * (eta x / xi x).im := by
  obtain ⟨hy, hb⟩ := ratio_pair x hx
  have hξ := norm_ne_zero_iff.mpr hx
  rw [scaleP, scaleT, scale_norm_zero, hy, hb]
  constructor <;> field_simp <;> ring

private lemma beta_real (l : ℝ) (z : ℂ) :
    (beta l * z).re = -2 * (1 - l) * z.re - 2 * l * z.im := by
  simp only [beta, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma half_log_sq (d : ℝ) : Real.log (d ^ 2) / 2 = Real.log d := by
  rw [Real.log_pow]
  norm_num

/-- The parameter value at the limit yields the exact model on the chart. -/
theorem chart_family_eq (A l : ℝ) (hA : 0 ≤ A) (x : Rn 4) (hx : xi x ≠ 0) :
    chartFamily (0, Real.sqrt A, l, 0) x = modelFn A l x := by
  have hξ := norm_ne_zero_iff.mpr hx
  obtain ⟨hp, ht⟩ := scale_zero x hx
  dsimp only [chartFamily]
  rw [hp, ht, scale_norm_zero, zero_mul, add_zero, Real.sq_sqrt hA,
    half_log_sq, modelFn, beta_real, (ratio_pair x hx).1, ratio_norm x hx, cubicTerm]
  field_simp
  ring

private def shrink (r : ℝ) (x : Rn 4) : Rn 4 := coords (xi x) (r • eta x)

private lemma shrink_data (r : ℝ) (x : Rn 4) :
    ‖shrink r x‖ ^ 2 = scaleNorm r x ∧
    Y1 (shrink r x) = ‖xi x‖ ^ 2 - r ^ 2 * ‖eta x‖ ^ 2 ∧
    Y2 (shrink r x) = r * Y2 x ∧ B (shrink r x) = r * B x := by
  have hξ : xi (shrink r x) = xi x := rfl
  have hη : eta (shrink r x) = r • eta x := rfl
  rw [← pair_norm_sq, scaleNorm, Y1, Y2, Y2, B, B, hξ, hη, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, Complex.real_smul,
    mul_left_comm (conj (xi x)), Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact ⟨rfl, rfl, mul_left_comm _ _ _, mul_left_comm _ _ _⟩

private lemma scale_norm_pos (r : ℝ) (x : Rn 4) (hx : xi x ≠ 0) : 0 < scaleNorm r x :=
  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma rotated_eq (a : Param) (r : ℝ) (x : Rn 4) (hx : xi x ≠ 0) :
    let s := scaleP r x
    let t := scaleT r x
    rotatedLog a (shrink r x) = scaleNorm r x * (r * s / 4 +
      cubicTerm (r * s) (r * t) / 32 *
        (Real.log (a.val + ((r * s) ^ 2 + (r * t) ^ 2)) / Real.log a.val)) +
      a.val * (r * B x) * (Real.log (scaleNorm r x) / 2) := by
  obtain ⟨hn, h₁, h₂, hb⟩ := shrink_data r x
  have hd := scale_norm_pos r x hx
  have hv : shrink r x ≠ 0 := by
    intro he
    rw [he, norm_zero, sq, zero_mul] at hn
    exact hd.ne hn
  let y : Punctured := ⟨shrink r x, hv⟩
  have hp : rotatedP y = r * scaleP r x := by
    change 2 * (Y1 (shrink r x) / ‖shrink r x‖ ^ 2) *
      (Y2 (shrink r x) / ‖shrink r x‖ ^ 2) = _
    rw [hn, h₁, h₂, scaleP]
    ring
  have ht : z y = r * scaleT r x / 2 := by
    change B (shrink r x) / ‖shrink r x‖ ^ 2 = _
    rw [hn, hb, scaleT]
    ring
  have hlog : Real.log ‖shrink r x‖ = Real.log (scaleNorm r x) / 2 := by
    rw [← hn, half_log_sq]
  rw [rotatedLog, dite_eq_right hv]
  dsimp only
  rw [hp, ht, hn, hb, hlog, cubicTerm, show 4 * (r * scaleT r x / 2) ^ 2 =
    (r * scaleT r x) ^ 2 by ring, show 2 * (r * scaleT r x / 2) = r * scaleT r x by ring]

/-- The exact cubic rescaling identity with the two normalized logarithmic terms. -/
theorem cubic_scale (a r s t : ℝ) (ha : 0 < a) (hr : 0 < r) :
    cubicTerm (r * s) (r * t) / 32 *
      (Real.log (a + ((r * s) ^ 2 + (r * t) ^ 2)) / Real.log a) =
    r ^ 3 / 32 * (Real.log (r ^ 2) / Real.log a * cubicTerm s t +
      1 / Real.log a * cubicLog (Real.sqrt (a / r ^ 2)) s t) := by
  have hb := div_pos ha (sq_pos_of_pos hr)
  have hg := add_pos_of_pos_of_nonneg hb (add_nonneg (sq_nonneg s) (sq_nonneg t))
  have hsplit : a + ((r * s) ^ 2 + (r * t) ^ 2) =
      r ^ 2 * (a / r ^ 2 + (s ^ 2 + t ^ 2)) := by
    rw [mul_add, mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
    ring
  have hc : cubicTerm (r * s) (r * t) = r ^ 3 * cubicTerm s t := by
    unfold cubicTerm
    ring
  rw [hsplit, Real.log_mul (sq_pos_of_pos hr).ne' hg.ne', hc, cubicLog, Real.sq_sqrt hb.le]
  ring

private lemma homogeneous_scale (r : ℝ) (x : Rn 4) (hx : xi x ≠ 0) :
    r ^ 3 * ((-Y2 x) * ‖eta x‖ ^ 2 / scaleNorm r x) =
      scaleNorm r x * (r * scaleP r x / 4) - r * (conj (xi x) * eta x).re := by
  have hd := (scale_norm_pos r x hx).ne'
  rw [scaleP, Y2]
  field_simp
  rw [scaleNorm]
  ring

/-- The parameter family reproduces the transverse blow-up on the entire chart. -/
theorem scale_family_eq (a : Param) (ρ : Scale a) (x : Rn 4) (h : xi x ≠ 0) :
    chartFamily (scaleParams a ρ) x = rescaled a ρ x := by
  have ha : 0 < a.val := a.property.1
  have hr : 0 < ρ.val := (Real.sqrt_pos.mpr ha).trans_le ρ.property.1
  have hlog : ρ.val ^ 3 * ((Real.sqrt (a.val / ρ.val ^ 2)) ^ 2 * B x *
      (Real.log (scaleNorm ρ.val x) / 2)) =
      a.val * (ρ.val * B x) * (Real.log (scaleNorm ρ.val x) / 2) := by
    rw [Real.sq_sqrt (div_pos ha (sq_pos_of_pos hr)).le]
    field_simp
  dsimp only [chartFamily, scaleParams, rescaled]
  apply (eq_div_iff (pow_ne_zero 3 hr.ne')).mpr
  rw [← show shrink ρ.val x = coords (xi x) (ρ.val • eta x) from rfl,
    rotated_eq a ρ.val x h, cubic_scale _ _ _ _ ha hr]
  linear_combination homogeneous_scale ρ.val x h + hlog

end FourDimensions.Internal
end
end
