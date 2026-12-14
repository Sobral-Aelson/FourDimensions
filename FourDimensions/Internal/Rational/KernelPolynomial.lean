module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import FourDimensions.Internal.Rational.KernelRotation
public import FourDimensions.Internal.Rational.KernelAverage

/-! # Polynomial range of the spherical averaging operators

The degree step multiplies by a constant plus an inner product. Expanding
the latter in an orthonormal basis reduces the integral at the next degree
to finitely many integrals at the current degree. Hence even the marked
average has a polynomial representative of degree at most n.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace FourDimensions.Internal

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  (b : OrthonormalBasis ι ℝ E)

private lemma kernel_factor (n : ℕ) (f : ↥(sphere (0 : E) 1) → ℝ) (x y : ↥(sphere (0 : E) 1)) :
    sphereKernel (n + 1) x y * f y = (1 / 2) * (sphereKernel n x y * f y +
      ∑ i, ⟪b i, x.val⟫ * (sphereKernel n x y * (⟪b i, y.val⟫ * f y))) := by
  have h (i : ι) : ⟪b i, x.val⟫ * (sphereKernel n x y * (⟪b i, y.val⟫ * f y)) =
      ⟪x.val, b i⟫ * ⟪b i, y.val⟫ * (sphereKernel n x y * f y) := by
    rw [real_inner_comm x.val (b i)]
    ring
  simp_rw [h, ← Finset.sum_mul, b.sum_inner_mul_inner]
  rw [sphereKernel, sphereKernel, pow_succ]
  ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure ↥(sphere (0 : E) 1)) [IsFiniteMeasure μ]

private lemma kernel_integral_step (n : ℕ) {f : ↥(sphere (0 : E) 1) → ℝ}
    (hf : Continuous f) (x : ↥(sphere (0 : E) 1)) :
    (∫ y, sphereKernel (n + 1) x y * f y ∂μ) =
      (1 / 2) * ((∫ y, sphereKernel n x y * f y ∂μ) +
        ∑ i, ⟪b i, x.val⟫ * ∫ y, sphereKernel n x y * (⟪b i, y.val⟫ * f y) ∂μ) := by
  have hi : Integrable (fun y => sphereKernel n x y * f y) μ :=
    sphere_integrable μ ((sphereKernel_continuous n x).mul hf)
  let g (i : ι) (y : ↥(sphere (0 : E) 1)) :=
    ⟪b i, x.val⟫ * (sphereKernel n x y * (⟪b i, y.val⟫ * f y))
  have hg (i : ι) (_ : i ∈ Finset.univ) : Integrable (g i) μ :=
    sphere_integrable μ (continuous_const.mul ((sphereKernel_continuous n x).mul
      ((continuous_const.inner continuous_subtype_val).mul hf)))
  simp_rw [kernel_factor b n f x]
  rw [integral_const_mul, integral_add hi (integrable_finsetSum _ hg), integral_finsetSum _ hg]
  simp only [g, integral_const_mul]

/-- Even without rotational invariance, each unnormalized integral is a
polynomial of the indicated degree in the ambient real coordinates. -/
theorem kernel_integral_polynomial (n : ℕ) {f : ↥(sphere (0 : E) 1) → ℝ}
    (hf : Continuous f) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ n ∧ ∀ x : ↥(sphere (0 : E) 1),
      (∫ y, sphereKernel n x y * f y ∂μ) = MvPolynomial.eval (fun i => ⟪b i, x.val⟫) p := by
  induction n generalizing f with
  | zero =>
    exact ⟨MvPolynomial.C (∫ y, f y ∂μ), by simp, fun x => by simp [sphereKernel]⟩
  | succ n ih =>
    obtain ⟨p, hp, he⟩ := ih hf
    have h (i : ι) : Continuous (fun y : ↥(sphere (0 : E) 1) => ⟪b i, y.val⟫ * f y) :=
      (continuous_const.inner continuous_subtype_val).mul hf
    choose q hq hq' using fun i => ih (h i)
    let P := p + ∑ i, MvPolynomial.X i * q i
    have hdeg : P.totalDegree ≤ n + 1 := by
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le (hp.trans (Nat.le_succ n))
      apply MvPolynomial.totalDegree_finsetSum_le
      intro i _
      apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [MvPolynomial.totalDegree_X, add_comm]
      exact Nat.add_le_add_right (hq i) _
    refine ⟨MvPolynomial.C (1 / 2) * P, ?_, ?_⟩
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      rwa [MvPolynomial.totalDegree_C, zero_add]
    · intro x
      rw [kernel_integral_step b μ n hf x, he x]
      simp only [P, map_mul, map_add, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]
      simp_rw [← hq']

omit [IsFiniteMeasure μ] in
/-- With a constant normalizing mass, the normalized averages retain the same
degree bound. The mass may be evaluated at any chosen reference point. -/
theorem sphereAverage_polynomial (n : ℕ) {f : ↥(sphere (0 : E) 1) → ℝ}
    (hf : Continuous f) (o : ↥(sphere (0 : E) 1)) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ n ∧ ∀ x : ↥(sphere (0 : E) 1),
      sphereAverage (volume : Measure E).toSphere n f x =
        MvPolynomial.eval (fun i => ⟪b i, x.val⟫) p := by
  obtain ⟨p, hp, h⟩ := kernel_integral_polynomial b (volume : Measure E).toSphere n hf
  let c := kernelMass (volume : Measure E).toSphere n o
  refine ⟨p * MvPolynomial.C c⁻¹, ?_, ?_⟩
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    rwa [MvPolynomial.totalDegree_C, add_zero]
  · intro x
    rw [sphereAverage, kernelMass_constant n x o, h x, map_mul, MvPolynomial.eval_C,
      div_eq_mul_inv]

omit [IsFiniteMeasure μ] in
/-- A polynomial representative of the normalized, marked operator with
the exact value zero at the marked point. -/
theorem markedAverage_polynomial (n : ℕ) (o : ↥(sphere (0 : E) 1))
    {f : ↥(sphere (0 : E) 1) → ℝ} (hf : Continuous f) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ n ∧
      MvPolynomial.eval (fun i => ⟪b i, o.val⟫) p = 0 ∧ ∀ x : ↥(sphere (0 : E) 1),
      markedAverage (volume : Measure E).toSphere n o f x =
        MvPolynomial.eval (fun i => ⟪b i, x.val⟫) p := by
  obtain ⟨p, hp, h⟩ := sphereAverage_polynomial b n hf o
  let c := MvPolynomial.eval (fun i => ⟪b i, o.val⟫) p
  refine ⟨p - MvPolynomial.C c, ?_, ?_, ?_⟩
  · apply (MvPolynomial.totalDegree_sub _ _).trans
    rw [MvPolynomial.totalDegree_C, max_eq_left (Nat.zero_le _)]
    exact hp
  · rw [map_sub, MvPolynomial.eval_C]
    exact sub_self _
  · intro x
    rw [markedAverage, h x, h o, map_sub, MvPolynomial.eval_C]

end FourDimensions.Internal
end
end
