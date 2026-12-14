module

public import FourDimensions.Internal.Model.Data
public import FourDimensions.Internal.Geometry.Hopf
public import FourDimensions.Statements.ProjectiveDist

/-! # A common chart for pairs near the exceptional fiber

Take the argument of the first coordinate of the first point, then choose the
sign of the relative phase of the second point in the closed right half-plane.
The resulting phase gap is at most π/2 even across the argument branch cut.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace FourDimensions.Internal

/-- Affine coordinate on the chart ξ ≠ 0. -/
def wCoord (x : Rn 4) := eta x / xi x

private lemma wave_norm (t : ℝ) : ‖wave t‖ = 1 := by
  rw [wave, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma wave_add (s t : ℝ) : wave (s + t) = wave s * wave t := by
  rw [wave, wave, wave, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma wave_arg (z : ℂ) (hz : z ≠ 0) : wave z.arg = (‖z‖⁻¹ : ℝ) • z := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [wave, mul_comm, Complex.real_smul, Complex.ofReal_inv,
    eq_inv_mul_iff_mul_eq₀ hn, Complex.norm_mul_exp_arg_mul_I]

private lemma relative_phase (z : ℂ) (hz : z ≠ 0) :
    ∃ δ d : ℝ, |δ| ≤ Real.pi / 2 ∧ d ≠ 0 ∧ wave δ = d • z := by
  rcases le_total 0 z.re with h | h
  · exact ⟨z.arg, ‖z‖⁻¹, Complex.abs_arg_le_pi_div_two_iff.mpr h,
      inv_ne_zero (norm_ne_zero_iff.mpr hz), wave_arg z hz⟩
  · refine ⟨(-z).arg, -‖-z‖⁻¹, Complex.abs_arg_le_pi_div_two_iff.mpr ?_,
      neg_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (neg_ne_zero.mpr hz))), ?_⟩
    · simpa using h
    · rw [wave_arg _ (neg_ne_zero.mpr hz), smul_neg, neg_smul]

private lemma choose_phases (x y : Sphere) (hx : xi x.val ≠ 0) (hy : xi y.val ≠ 0) :
    ∃ s t c d : ℝ, |s| ≤ 2 * Real.pi ∧ |t| ≤ 2 * Real.pi ∧ |s - t| ≤ Real.pi / 2 ∧
      1 ≤ c ∧ d ≠ 0 ∧ wave s = c • xi x.val ∧ wave t = d • xi y.val := by
  obtain ⟨δ, e, hδ, he, h⟩ := relative_phase _ (div_ne_zero hy hx)
  let s := (xi x.val).arg
  let c := ‖xi x.val‖⁻¹
  have hs : |s| ≤ Real.pi := Complex.abs_arg_le_pi _
  have hc : 1 ≤ c := by
    apply (one_le_inv₀ (norm_pos_iff.mpr hx)).mpr
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one]
    have hn := pair_norm_sq x.val
    rw [x.property] at hn
    linarith only [hn, sq_nonneg ‖eta x.val‖]
  have hu : wave s = c • xi x.val := wave_arg _ hx
  refine ⟨s, s + δ, c, c * e, ?_, ?_, ?_, hc, mul_ne_zero (by linarith only [hc]) he, hu, ?_⟩
  · linarith only [hs, Real.pi_pos]
  · exact (abs_add_le s δ).trans (by linarith only [hs, hδ, Real.pi_pos])
  · simpa using hδ
  · rw [wave_add, hu, h, Complex.real_smul, Complex.real_smul, Complex.real_smul,
      Complex.ofReal_mul, mul_mul_mul_comm, mul_div_cancel₀ _ hx]

private lemma scaled_lift (x : Sphere) (hx : xi x.val ≠ 0) (s c r : ℝ) (hr : 0 < r)
    (hs : wave s = c • xi x.val) (hw : ‖wCoord x.val‖ ≤ r) :
    ∃ p : ℝ × ℂ, p.1 = s ∧ ‖p.2‖ ≤ 1 ∧ r * ‖p.2‖ = ‖wCoord x.val‖ ∧
      coords (xi (chartLift p)) (r • eta (chartLift p)) = c • x.val := by
  let z := r⁻¹ • wCoord x.val
  have hz : r • z = wCoord x.val := smul_inv_smul₀ hr.ne' _
  have hn := (norm_smul_of_nonneg hr.le z).symm.trans (congrArg norm hz)
  refine ⟨(s, z), rfl, ?_, hn, ?_⟩
  · exact le_of_mul_le_mul_left (hn.le.trans (hw.trans_eq (mul_one r).symm)) hr
  · change coords (wave s) (r • (wave s * z)) = _
    rw [← mul_smul_comm, hz, hs, smul_mul_assoc, wCoord, mul_div_cancel₀ _ hx]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [coords, xi, eta]

private lemma wave_difference (s t : ℝ) : ‖wave s - wave t‖ ≤ ‖s - t‖ := by
  have he : wave s - wave t = (wave (s - t) - 1) * wave t := by
    rw [sub_mul, one_mul, ← wave_add, sub_add_cancel]
  rw [he, norm_mul, wave_norm, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma coords_difference (a b c d : ℂ) :
    ‖coords a b - coords c d‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← pair_norm_sq]
  change ‖a - c‖ ^ 2 + ‖b - d‖ ^ 2 ≤ _
  linarith only [mul_nonneg (norm_nonneg (a - c)) (norm_nonneg (b - d))]

private lemma lift_difference (p q : ℝ × ℂ) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (hp : ‖p.2‖ ≤ 1) :
    ‖coords (xi (chartLift p)) (r • eta (chartLift p)) -
        coords (xi (chartLift q)) (r • eta (chartLift q))‖ ≤ 3 * ‖p - q‖ := by
  have hf : ‖wave p.1 - wave q.1‖ ≤ ‖p - q‖ :=
    (wave_difference _ _).trans (norm_fst_le (p - q))
  have hs : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
  apply (coords_difference _ _ _ _).trans
  change ‖wave p.1 - wave q.1‖ +
    ‖r • (wave p.1 * p.2) - r • (wave q.1 * q.2)‖ ≤ _
  rw [← smul_sub, norm_smul_of_nonneg hr.le]
  have h := norm_sub_le_norm_sub_add_norm_sub (wave p.1 * p.2) (wave q.1 * p.2)
    (wave q.1 * q.2)
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, wave_norm, one_mul] at h
  have ht := mul_le_of_le_one_right (norm_nonneg (wave p.1 - wave q.1)) hp
  have hu := mul_le_of_le_one_left (norm_nonneg (wave p.1 * p.2 - wave q.1 * q.2)) hr'
  linarith only [hf, hs, h, ht, hu]

private lemma normalize_difference (u v : Rn 4) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b : ℝ) (ha : 1 ≤ a) (hb : 0 ≤ b) :
    ‖u - v‖ ≤ 2 * ‖a • u - b • v‖ := by
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have h := abs_norm_sub_norm_le (a • u) (b • v)
  rw [norm_smul_of_nonneg ha', norm_smul_of_nonneg hb, hu, hv, mul_one, mul_one,
    abs_sub_comm] at h
  calc
    ‖u - v‖ ≤ a * ‖u - v‖ := le_mul_of_one_le_left (norm_nonneg _) ha
    _ = ‖a • u - a • v‖ := by rw [← smul_sub, norm_smul_of_nonneg ha']
    _ ≤ ‖a • u - b • v‖ + ‖b • v - a • v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [← sub_smul, norm_smul, Real.norm_eq_abs, hv, mul_one]; linarith only [h]

private lemma projective_difference (x y : Sphere) (c d : ℝ) (hc : 1 ≤ c) :
    projectiveDist x y ≤ 2 * ‖c • x.val - d • y.val‖ := by
  rcases le_total 0 d with h | h
  · exact (min_le_left _ _).trans (normalize_difference _ _ x.property y.property c d hc h)
  · apply (min_le_right _ _).trans
    have hv : ‖-y.val‖ = 1 := (norm_neg _).trans y.property
    simpa using normalize_difference _ _ x.property hv c (-d) hc (neg_nonneg.mpr h)

/-- Uniformly bounded phase lifts with projective separation controlled by
the product distance. Both chart lifts give the original projective points
after the same transverse rescaling. -/
theorem rescaled_pair (x y : Sphere) (hx : xi x.val ≠ 0) (hy : xi y.val ≠ 0)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (h1 : ‖wCoord x.val‖ ≤ r) (h2 : ‖wCoord y.val‖ ≤ r) :
    ∃ p q : ℝ × ℂ, |p.1| ≤ 2 * Real.pi ∧ |q.1| ≤ 2 * Real.pi ∧
      |p.1 - q.1| ≤ Real.pi / 2 ∧ r * ‖p.2‖ = ‖wCoord x.val‖ ∧
      r * ‖q.2‖ = ‖wCoord y.val‖ ∧
      (∃ c : ℝ, c ≠ 0 ∧ coords (xi (chartLift p)) (r • eta (chartLift p)) = c • x.val) ∧
      (∃ c : ℝ, c ≠ 0 ∧ coords (xi (chartLift q)) (r • eta (chartLift q)) = c • y.val) ∧
      projectiveDist x y ≤ 10 * ‖p - q‖ := by
  obtain ⟨s, t, c, d, hs, ht, hst, hc, hd, hu, hv⟩ := choose_phases x y hx hy
  obtain ⟨p, hps, hb, hp, hp'⟩ := scaled_lift x hx s c r hr hu h1
  obtain ⟨q, hqt, _, hq, hq'⟩ := scaled_lift y hy t d r hr hv h2
  refine ⟨p, q, hps.symm ▸ hs, hqt.symm ▸ ht, by rwa [hps, hqt], hp, hq,
    ⟨c, by linarith only [hc], hp'⟩, ⟨d, hd, hq'⟩, ?_⟩
  have h := lift_difference p q r hr hr' hb
  rw [hp', hq'] at h
  linarith only [projective_difference x y c d hc, h, norm_nonneg (p - q)]

end FourDimensions.Internal
end
end
