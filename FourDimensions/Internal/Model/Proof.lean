module

public import FourDimensions.Internal.Model.Split
public import FourDimensions.Internal.Model.Hessian
public import FourDimensions.Internal.Model.Recovery

/-! # Parameter secants and tangents for the model Hessian -/

public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate
namespace FourDimensions.Internal

/-- The model Hessian evaluated at the lifted parameter. -/
@[expose] def modelH (A l : ℝ) (p : ℝ × ℂ) (v : Rn 4) :=
  fderiv ℝ (fderiv ℝ (modelFn A l)) (chartLift p) v v

private lemma modelH_value (A l : ℝ) (p : ℝ × ℂ) (w : ℂ) (s t : ℝ) :
    modelH A l p (planeVec w s t) = modelForm (A * p.2.im) (meanMixed l p)
      (meanLast l p) (entryZero A l p) (entryOne A l p) (entryTwo l p) w s t :=
  (model_hessian A l p w s t).trans (model_split A l p w s t)

/-- The lifted phase is compared modulo π and the complex coordinate is compared exactly. -/
theorem modelH_pair (A l : ℝ) (hA : 0 ≤ A) (hal : 0 < A → l = 1) (p q : ℝ × ℂ)
    (hne : (p.1 : AddCircle Real.pi) ≠ (q.1 : AddCircle Real.pi) ∨ p.2 ≠ q.2)
    (hex : ¬ (A = 0 ∧ p.2 = 0 ∧ q.2 = 0)) :
    both_signs (fun v => modelH A l p v - modelH A l q v) := by
  refine model_both _ A (A * p.2.im - A * q.2.im) (meanMixed l p - meanMixed l q)
    (meanLast l p - meanLast l q) (entryZero A l p - entryZero A l q)
    (entryOne A l p - entryOne A l q) (entryTwo l p - entryTwo l q) hA ?_ ?_ ?_
  · linarith only [model_relation A l hA hal p, model_relation A l hA hal q]
  · intro w s t
    rw [modelH_value, modelH_value]
    simp only [modelForm, mul_sub, Complex.sub_re]
    ring
  · rintro ⟨ha, hk, hl⟩
    have hpq := recover_pair A l hA hal p q hex (sub_eq_zero.mp ha) (sub_eq_zero.mp hk)
      (sub_eq_zero.mp hl)
    exact hne.elim (fun h => h hpq.1) (fun h => h hpq.2)

private lemma remaining_diff (l : ℝ) (p : ℝ × ℂ) :
    DifferentiableAt ℝ (meanMixed l) p ∧ DifferentiableAt ℝ (meanLast l) p ∧
    DifferentiableAt ℝ (entryTwo l) p := by
  have hw : DifferentiableAt ℝ (fun q : ℝ × ℂ => wave q.1) p :=
    ((Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst).const_mul
      Complex.I).cexp.differentiableAt
  unfold meanMixed meanLast entryTwo
  refine ⟨?_, ?_, ?_⟩ <;> fun_prop

private lemma phase_deriv (a : ℝ × ℂ → ℝ) (k : ℝ × ℂ → ℂ) (p d : ℝ × ℂ) (w : ℂ)
    (ha : DifferentiableAt ℝ a p) (hk : DifferentiableAt ℝ k p) :
    let f := fun q => 2 * (‖w‖ ^ 2 * a q + (w ^ 2 * k q).re)
    DifferentiableAt ℝ f p ∧ fderiv ℝ f p d =
      2 * (‖w‖ ^ 2 * fderiv ℝ a p d + (w ^ 2 * fderiv ℝ k p d).re) := by
  have h := ((ha.hasFDerivAt.const_mul (‖w‖ ^ 2)).add
    (Complex.reCLM.hasFDerivAt.comp p (hk.hasFDerivAt.const_mul (w ^ 2)))).const_mul 2
  exact ⟨h.differentiableAt, DFunLike.congr_fun h.fderiv d⟩

private lemma modelH_deriv (A l : ℝ) (p d : ℝ × ℂ) (w : ℂ) (s t : ℝ) :
    fderiv ℝ (fun q => modelH A l q (planeVec w s t)) p d =
      modelForm (fderiv ℝ (fun q : ℝ × ℂ => A * q.2.im) p d)
        (fderiv ℝ (meanMixed l) p d) (fderiv ℝ (meanLast l) p d)
        (fderiv ℝ (entryZero A l) p d) (fderiv ℝ (entryOne A l) p d)
        (fderiv ℝ (entryTwo l) p d) w s t := by
  obtain ⟨hk, hl, ha⟩ := entry_diff A l p
  obtain ⟨hb, hc, hm⟩ := remaining_diff l p
  obtain ⟨h₁, e₁⟩ := phase_deriv _ _ p d w ha hk
  obtain ⟨h₂, e₂⟩ := phase_deriv _ _ p d w hb hl
  obtain ⟨h₃, e₃⟩ := phase_deriv _ _ p d w hc hm
  have h := ((h₁.hasFDerivAt.mul_const (s ^ 2)).add
    ((h₂.hasFDerivAt.mul_const s).mul_const t)).add (h₃.hasFDerivAt.mul_const (t ^ 2))
  simp_rw [modelH_value]
  refine (DFunLike.congr_fun h.fderiv d).trans ?_
  unfold modelForm
  rw [← e₁, ← e₂, ← e₃]
  simp [mul_comm]

private lemma deriv_relation (A l : ℝ) (hA : 0 ≤ A) (hal : 0 < A → l = 1) (p d : ℝ × ℂ) :
    4 * fderiv ℝ (fun q : ℝ × ℂ => A * q.2.im) p d + A * fderiv ℝ (meanLast l) p d = 0 := by
  have ha := (entry_diff A l p).2.2
  have hc := (remaining_diff l p).2.1
  have hh := (ha.hasFDerivAt.const_mul 4).add (hc.hasFDerivAt.const_mul A)
  have eq : (fun q : ℝ × ℂ => 4 * (A * q.2.im)) + (fun q => A * meanLast l q) =
      fun _ => 0 := funext (model_relation A l hA hal)
  rw [eq] at hh
  exact DFunLike.congr_fun (hh.unique (hasFDerivAt_const _ _)) d

/-- Strict signs for all nonzero real tangent directions at a nonexceptional parameter. -/
theorem modelH_tangent (A l : ℝ) (hA : 0 ≤ A) (hal : 0 < A → l = 1)
    (p : ℝ × ℂ) (hex : ¬ (A = 0 ∧ p.2 = 0)) (d : ℝ × ℂ) (hd : d ≠ 0) :
    both_signs (fun v => fderiv ℝ (fun q => modelH A l q v) p d) := by
  refine model_both _ A _ _ _ _ _ _ hA (deriv_relation A l hA hal p d)
    (modelH_deriv A l p d) ?_
  rintro ⟨ha, hk, hl⟩
  exact hd (recover_tangent A l hA hal p d hex ha hk hl)

end FourDimensions.Internal
end
end
