module

public import FourDimensions.Internal.Rational.KernelWord

/-! # The spherical polynomial approximation used in Proposition 6.1

Uniform bounds on mixed rotation derivatives follow from joint smoothness
and compactness, by adjoining the innermost generator to a parameter space.
The degree-`n` approximants vanish at the marked point and their derivative
errors tend to zero, with one extra derivative required on the input.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace FourDimensions.Internal

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adjoining a last generator differentiates the original function first. -/
theorem rotationWord_append_singleton (l : List (E →L[ℝ] E)) (A : E →L[ℝ] E)
    (f : E → ℝ) : rotationWord (l ++ [A]) f = rotationWord l (rotationDerivative A f) := by
  induction l with
  | nil => rfl
  | cons B l ih => simp only [List.cons_append, rotationWord_cons, ih]

variable [FiniteDimensional ℝ E]

/-- Mixed derivatives of a jointly smooth family have a common spherical
bound when the parameter ranges over a compact set. -/
theorem rotationBound_family {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (j : ℕ) {f : P → E → ℝ} (hf : ContDiff ℝ j (Function.uncurry f))
    {K : Set P} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, RotationBound j (f p) C := by
  induction j generalizing P with
  | zero =>
    obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, ?_⟩
    intro p hp l hl _ x hx
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    rw [rotationWord_nil, ← Real.norm_eq_abs]
    exact (hC (p, x) ⟨hp, by simp [hx]⟩).trans (le_max_left _ _)
  | succ j ih =>
    obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    let Q := P × (E →L[ℝ] E)
    let g (a : Q) := rotationDerivative a.2 (f a.1)
    have hg : ContDiff ℝ j (Function.uncurry g) := by
      let F (z : Q × E) := f z.1.1
      have hF : ContDiff ℝ (↑(j + 1) : ℕ∞ω) (Function.uncurry F) :=
        hf.comp ((contDiff_fst.fst.fst).prodMk contDiff_snd)
      exact hF.fderiv_apply contDiff_snd (contDiff_fst.snd.clm_apply contDiff_snd)
        (by simp)
    obtain ⟨D, hD, hb⟩ := ih hg (hK.prod (isCompact_closedBall (0 : E →L[ℝ] E) 1))
    refine ⟨max C D, lt_max_of_lt_right hD, ?_⟩
    intro p hp l hl hA x hx
    cases l using List.reverseRecOn with
    | nil =>
      rw [rotationWord_nil, ← Real.norm_eq_abs]
      exact (hC (p, x) ⟨hp, by simp [hx]⟩).trans (le_max_left _ _)
    | append_singleton l A =>
      have hn := (hA A (by simp)).2
      have hu : (p, A) ∈ K ×ˢ closedBall (0 : E →L[ℝ] E) 1 := ⟨hp, by simpa using hn⟩
      rw [rotationWord_append_singleton]
      exact (hb _ hu l (by simpa using hl)
        (fun B h => hA B (List.mem_append_left _ h)) x hx).trans (le_max_right _ _)

/-- Every ambient `C^j` function admits a finite common rotation bound on the sphere. -/
theorem rotationBound_exists (j : ℕ) {f : E → ℝ} (hf : ContDiff ℝ j f) :
    ∃ C : ℝ, 0 < C ∧ RotationBound j f C := by
  obtain ⟨C, hC, hb⟩ := rotationBound_family (f := fun _ : E => f) j
    (hf.comp contDiff_snd) (isCompact_singleton (x := (0 : E)))
  exact ⟨C, hC, hb 0 rfl⟩

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)

omit [FiniteDimensional ℝ E] in
/-- Coordinate polynomials are smooth on the whole ambient space. -/
theorem basis_polynomial_contDiff (p : MvPolynomial ι ℝ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun x : E => MvPolynomial.eval (fun i => ⟪b i, x⟫) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hi : ContDiff ℝ k (fun x : E => ⟪b i, x⟫) := (innerSL ℝ (b i)).contDiff
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hi

variable [MeasurableSpace E] [BorelSpace E]

/-- For each degree, the marked polynomial representative achieves the
uniform rotation estimate through order `j`. -/
theorem kernel_polynomial_estimate {j : ℕ} {f : E → ℝ}
    (hf : ContDiff ℝ (↑(j + 1) : ℕ∞ω) f)
    (o : ↥(sphere (0 : E) 1)) (ho : f o.val = 0)
    {C : ℝ} (hC : 0 ≤ C) (hb : RotationBound (j + 1) f C) (n : ℕ) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ n ∧
      MvPolynomial.eval (fun i => ⟪b i, o.val⟫) p = 0 ∧
      (∀ x : ↥(sphere (0 : E) 1), MvPolynomial.eval (fun i => ⟪b i, x.val⟫) p =
        markedAverage (volume : Measure E).toSphere n o (fun y => f y.val) x) ∧
      RotationBound j ((fun x => MvPolynomial.eval (fun i => ⟪b i, x⟫) p) - f)
        (8 * C * kernelDelta (volume : Measure E).toSphere n) := by
  obtain ⟨p, hp, hz, he⟩ := markedAverage_polynomial b n o
    (hf.continuous.comp continuous_subtype_val)
  exact ⟨p, hp, hz, fun x => (he x).symm, markedAverage_rotationBound hf
    (basis_polynomial_contDiff b p j) hC hb o ho (fun x => (he x).symm)⟩

/-- Arbitrarily accurate marked polynomial approximation, uniformly in
all words through any prescribed finite order, in particular one and three. -/
theorem rotation_polynomial_approximation {j : ℕ} {f : E → ℝ}
    (hf : ContDiff ℝ (↑(j + 1) : ℕ∞ω) f)
    (o : ↥(sphere (0 : E) 1)) (ho : f o.val = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial ι ℝ, MvPolynomial.eval (fun i => ⟪b i, o.val⟫) p = 0 ∧
      RotationBound j ((fun x => MvPolynomial.eval (fun i => ⟪b i, x⟫) p) - f) ε := by
  obtain ⟨C, hC, hb⟩ := rotationBound_exists (j + 1) hf
  let μ := (volume : Measure E).toSphere
  have ht : Tendsto (fun n => 8 * C * kernelDelta μ n) atTop (𝓝 0) := by
    simpa using (kernelDelta_tendsto μ).const_mul (8 * C)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨p, _, hz, _, he⟩ := kernel_polynomial_estimate b hf o ho hC.le hb n
  exact ⟨p, hz, fun l hl hA x hx => (he l hl hA x hx).trans hn.le⟩

end FourDimensions.Internal
end
end
