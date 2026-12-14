module

public import FourDimensions.Internal.Model.Data

/-! # Recovery from the first row of the model Hessian

In the two regimes of §4 the coefficient obeys iA = βA/2. After division
by −2β the mixed entry is a nonnegative real radius times the doubled phase.
Its differential distinguishes variations of the radius and the phase.
-/

public section
noncomputable section
set_option autoImplicit false

open scoped ComplexConjugate
namespace FourDimensions.Internal

private def phase (p : ℝ × ℂ) : ℂ := Complex.exp ((-2 * Complex.I) * p.1)

private def radiusTerm (A : ℝ) (p : ℝ × ℂ) : ℝ := ‖p.2‖ ^ 2 + A / 4

private lemma phase_ne (p : ℝ × ℂ) : phase p ≠ 0 := Complex.exp_ne_zero _

private lemma phase_norm (p : ℝ × ℂ) : ‖phase p‖ = 1 := by
  rw [phase, Complex.norm_exp]
  norm_num

private lemma phase_wave (p : ℝ × ℂ) : conj (wave p.1) ^ 2 = phase p := by
  rw [wave, ← Complex.exp_conj, sq, ← Complex.exp_add, phase, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  congr 1
  ring

private lemma phase_injective (p q : ℝ × ℂ) (h : phase p = phase q) :
    (p.1 : AddCircle Real.pi) = (q.1 : AddCircle Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hi := congrArg Complex.im hn
  norm_num [Complex.mul_im, Complex.mul_re] at hi
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-n, ?_⟩
  rw [zsmul_eq_mul, Int.cast_neg]
  linarith only [hi]

private lemma beta_ne (l : ℝ) : beta l ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  norm_num [beta, Complex.mul_re, Complex.mul_im] at hr hi
  linarith only [hr, hi]

private lemma beta_mul_A (A l : ℝ) (hA : 0 ≤ A) (hal : 0 < A → l = 1) :
    beta l * A = 2 * Complex.I * A := by
  rcases hA.eq_or_lt with he | h
  · rw [← he, Complex.ofReal_zero, mul_zero, mul_zero]
  · rw [hal h]
    norm_num [beta]

private lemma radius_nonneg (A : ℝ) (hA : 0 ≤ A) (p : ℝ × ℂ) :
    0 ≤ radiusTerm A p := by
  unfold radiusTerm
  positivity

private lemma radius_zero (A : ℝ) (hA : 0 ≤ A) (p : ℝ × ℂ) (hz : radiusTerm A p = 0) :
    A = 0 ∧ p.2 = 0 := by
  unfold radiusTerm at hz
  have he : A = 0 := by linarith only [hA, hz, sq_nonneg ‖p.2‖]
  refine ⟨he, norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩
  linarith only [he, hz]

private lemma zero_factor_ne (A l : ℝ) (hA : 0 ≤ A) (p : ℝ × ℂ) (hr : radiusTerm A p ≠ 0) :
    beta l * ((radiusTerm A p : ℂ) + A / 4) ≠ 0 := by
  apply mul_ne_zero (beta_ne l)
  have hp := lt_of_le_of_ne (radius_nonneg A hA p) (Ne.symm hr)
  have hh : (0 : ℝ) < radiusTerm A p + A / 4 := by positivity
  exact_mod_cast (Complex.ofReal_ne_zero.mpr hh.ne')

private lemma one_identity (A l : ℝ) (hA : 0 ≤ A) (hal : 0 < A → l = 1) (p : ℝ × ℂ) :
    entryOne A l p = (-2 * beta l) * (phase p * (radiusTerm A p : ℂ)) := by
  rw [entryOne, phase_wave, radiusTerm]
  push_cast
  linear_combination phase p / 2 * beta_mul_A A l hA hal

private lemma zero_identity (A l : ℝ) (hA : 0 ≤ A) (hal : 0 < A → l = 1) (p : ℝ × ℂ) :
    entryZero A l p = phase p *
      (beta l * ((radiusTerm A p : ℂ) + A / 4) * p.2 + ((A * p.2.im : ℝ) : ℂ)) := by
  rw [entryZero, phase_wave, radiusTerm]
  push_cast
  have he : Complex.I * A * p.2.re = Complex.I * A * p.2 + A * (p.2.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [he]
  linear_combination -phase p * p.2 / 2 * beta_mul_A A l hA hal

/-- Recovery of the cylinder parameter from the real and two complex entries. -/
theorem recover_pair (A l : ℝ) (hA : 0 ≤ A) (hal : 0 < A → l = 1) (p q : ℝ × ℂ)
    (hne : ¬ (A = 0 ∧ p.2 = 0 ∧ q.2 = 0)) (ha : A * p.2.im = A * q.2.im)
    (h0 : entryZero A l p = entryZero A l q) (h1 : entryOne A l p = entryOne A l q) :
    (p.1 : AddCircle Real.pi) = (q.1 : AddCircle Real.pi) ∧ p.2 = q.2 := by
  rw [one_identity A l hA hal p, one_identity A l hA hal q] at h1
  have hβ : -2 * beta l ≠ 0 := mul_ne_zero (by norm_num) (beta_ne l)
  have he := mul_left_cancel₀ hβ h1
  have hr := congrArg norm he
  rw [norm_mul, norm_mul, phase_norm, phase_norm, one_mul, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (radius_nonneg A hA p),
    abs_of_nonneg (radius_nonneg A hA q)] at hr
  have hn : radiusTerm A p ≠ 0 := by
    intro hz
    obtain ⟨e, hp⟩ := radius_zero A hA p hz
    exact hne ⟨e, hp, (radius_zero A hA q (hr.symm.trans hz)).2⟩
  rw [← hr] at he
  have hph := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hn) he
  refine ⟨phase_injective p q hph, ?_⟩
  rw [zero_identity A l hA hal p, zero_identity A l hA hal q, ← hph, ← hr, ← ha] at h0
  exact mul_left_cancel₀ (zero_factor_ne A l hA p hn)
    (add_right_cancel (mul_left_cancel₀ (phase_ne p) h0))

/-- Each entry is real differentiable on the whole parameter cover. -/
theorem entry_diff (A l : ℝ) (p : ℝ × ℂ) :
    DifferentiableAt ℝ (entryZero A l) p ∧ DifferentiableAt ℝ (entryOne A l) p ∧
      DifferentiableAt ℝ (fun q : ℝ × ℂ => A * q.2.im) p := by
  have hr : DifferentiableAt ℝ (fun q : ℝ × ℂ => ((‖q.2‖ ^ 2 : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.differentiableAt.comp p (differentiableAt_snd.norm_sq ℝ)
  have hθ : DifferentiableAt ℝ phase p :=
    ((Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst).const_mul
      (-2 * Complex.I)).cexp.differentiableAt
  have hs : DifferentiableAt ℝ (fun q : ℝ × ℂ => (q.2.re : ℂ)) p :=
    Complex.ofRealCLM.differentiableAt.comp p
      (Complex.reCLM.differentiableAt.comp p differentiableAt_snd)
  unfold entryZero entryOne
  simp_rw [phase_wave]
  refine ⟨?_, ?_, ?_⟩ <;> fun_prop

private lemma radius_diff (A : ℝ) (p : ℝ × ℂ) : DifferentiableAt ℝ (radiusTerm A) p :=
  (differentiableAt_snd.norm_sq ℝ).add_const _

private lemma recover_phase_deriv (A l : ℝ) (hA : 0 ≤ A) (hal : 0 < A → l = 1)
    (p d : ℝ × ℂ) (hn : radiusTerm A p ≠ 0)
    (h1 : fderiv ℝ (entryOne A l) p d = 0) :
    d.1 = 0 ∧ fderiv ℝ (radiusTerm A) p d = 0 := by
  have hθ := ((Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst).const_mul
    (-2 * Complex.I)).cexp
  have hr := Complex.ofRealCLM.hasFDerivAt.comp p (radius_diff A p).hasFDerivAt
  have h := (hθ.mul hr).const_mul (-2 * beta l)
  rw [funext (one_identity A l hA hal)] at h1
  have hz := (DFunLike.congr_fun h.fderiv d).symm.trans h1
  norm_num at hz
  have he : (-2 * beta l) * (phase p *
      ((fderiv ℝ (radiusTerm A) p d : ℂ) - 2 * Complex.I * d.1 * radiusTerm A p)) = 0 := by
    simp only [phase, neg_mul]
    linear_combination hz
  have hh := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (beta_ne l))
  have hc := (mul_eq_zero.mp hh).resolve_left (phase_ne p)
  have hi := congrArg Complex.im hc
  have hreal := congrArg Complex.re hc
  norm_num [Complex.mul_re, Complex.mul_im] at hi hreal
  exact ⟨hi.resolve_right hn, hreal⟩

/-- Vanishing first-row differential forces both real components of the
complex parameter variation and the lifted angle variation to vanish. -/
theorem recover_tangent (A l : ℝ) (hA : 0 ≤ A) (hal : 0 < A → l = 1) (p d : ℝ × ℂ)
    (hne : ¬ (A = 0 ∧ p.2 = 0))
    (ha : fderiv ℝ (fun q : ℝ × ℂ => A * q.2.im) p d = 0)
    (h0 : fderiv ℝ (entryZero A l) p d = 0)
    (h1 : fderiv ℝ (entryOne A l) p d = 0) : d = 0 := by
  have hn : radiusTerm A p ≠ 0 := fun hz => hne (radius_zero A hA p hz)
  obtain ⟨hθd, hrd⟩ := recover_phase_deriv A l hA hal p d hn h1
  have hθ := ((Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst).const_mul
    (-2 * Complex.I)).cexp
  have hr := Complex.ofRealCLM.hasFDerivAt.comp p (radius_diff A p).hasFDerivAt
  have hq := Complex.ofRealCLM.hasFDerivAt.comp p (entry_diff A l p).2.2.hasFDerivAt
  have h := hθ.mul
    ((((hr.add_const ((A : ℂ) / 4)).const_mul (beta l)).mul hasFDerivAt_snd).add hq)
  rw [funext (zero_identity A l hA hal)] at h0
  have hz := (DFunLike.congr_fun h.fderiv d).symm.trans h0
  norm_num [hθd, hrd, ha] at hz
  have hden := zero_factor_ne A l hA p hn
  exact Prod.ext hθd (hz.resolve_left (fun he => hden (mul_eq_zero.mpr he)))

end FourDimensions.Internal
end
end
