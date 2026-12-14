module

public import FourDimensions.Internal.Rational.KernelApprox

/-! # Polynomial approximation preserving finitely many spherical values

A polynomial vanishing at all previous nodes and equal to one at a new
node corrects the residual there. Choosing the tolerance before applying
the induction hypothesis keeps all mixed derivatives under control.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped RealInnerProductSpace ContDiff
namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A constant factor passes through any mixed derivative of admissible order. -/
theorem rotationWord_smul {f : E → ℝ} {k : ℕ} (hf : ContDiff ℝ k f) (c : ℝ)
    (l : List (E →L[ℝ] E)) (hl : l.length ≤ k) :
    rotationWord l (c • f) = c • rotationWord l f := by
  induction l with
  | nil => rfl
  | cons A l ih =>
    simp only [List.length_cons] at hl
    have hd := (rotationWord_contDiff hf l (m := 1) (by omega)).differentiable (by simp)
    rw [rotationWord_cons, rotationWord_cons, ih (by omega)]
    funext x
    rw [rotationDerivative, fderiv_const_smul (hd x)]
    rfl

/-- Correct a small error by subtracting a fixed function times the error
at one point of the sphere. -/
theorem RotationBound.correct {f q : E → ℝ} {k : ℕ} (hf : ContDiff ℝ k f)
    (hq : ContDiff ℝ k q) {δ C : ℝ}
    (hf' : RotationBound k f δ) (hq' : RotationBound k q C)
    {x : E} (hx : ‖x‖ = 1) :
    RotationBound k (f - f x • q) (δ * (1 + C)) := by
  have hx' : |f x| ≤ δ := hf' [] (by simp) (by simp) x hx
  have hu : ContDiff ℝ k (f x • q) := contDiff_const.smul hq
  intro l hl ha y hy
  rw [rotationWord_sub hu hf l hl, rotationWord_smul hq _ l hl, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, mul_add, mul_one]
  refine (abs_sub _ _).trans (add_le_add (hf' l hl ha y hy) ?_)
  rw [abs_mul]
  exact mul_le_mul hx' (hq' l hl ha y hy) (abs_nonneg _) ((abs_nonneg _).trans hx')

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)

/-- Coordinate polynomial with unit value at the selected point and
zero value on the prescribed finite set. -/
theorem basis_polynomial_separator (s : Finset E) (x : E) (hx : x ∉ s) :
    ∃ p : MvPolynomial ι ℝ, MvPolynomial.eval (fun i => ⟪b i, x⟫) p = 1 ∧
      ∀ y ∈ s, MvPolynomial.eval (fun i => ⟪b i, y⟫) p = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, map_one _, by simp⟩
  | @insert y s hy ih =>
    rw [Finset.mem_insert, not_or] at hx
    obtain ⟨p, hp, hz⟩ := ih hx.2
    have h : ∃ i, ⟪b i, x⟫ ≠ ⟪b i, y⟫ := by
      by_contra! he
      apply hx.1
      apply b.repr.injective
      ext i
      simp only [OrthonormalBasis.repr_apply_apply, he]
    obtain ⟨i, hi⟩ := h
    let r := (⟪b i, x⟫ - ⟪b i, y⟫)⁻¹
    refine ⟨p * ((MvPolynomial.X i - MvPolynomial.C ⟪b i, y⟫) * MvPolynomial.C r), ?_, ?_⟩
    · simp only [map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, hp, one_mul]
      exact mul_inv_cancel₀ (sub_ne_zero.mpr hi)
    · intro z hzt
      rcases Finset.mem_insert.mp hzt with rfl | hz'
      · simp only [map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self,
          zero_mul, mul_zero]
      · rw [map_mul, hz _ hz', zero_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Polynomial approximation in mixed rotations subject to any finite set
of exact value constraints on the sphere. Include the marked point among
the nodes to preserve its zero. -/
theorem rotation_finite_interpolation {j : ℕ} {f : E → ℝ}
    (hf : ContDiff ℝ (↑(j + 1) : ℕ∞ω) f)
    (o : ↥(sphere (0 : E) 1)) (ho : f o.val = 0)
    (s : Finset E) (hs : ∀ x ∈ s, ‖x‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial ι ℝ, (∀ x ∈ s, MvPolynomial.eval (fun i => ⟪b i, x⟫) p = f x) ∧
      RotationBound j ((fun x => MvPolynomial.eval (fun i => ⟪b i, x⟫) p) - f) ε := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    obtain ⟨p, _, h⟩ := rotation_polynomial_approximation b hf o ho hε
    exact ⟨p, by simp, h⟩
  | @insert x s hx ih =>
    obtain ⟨r, hr, hz⟩ := basis_polynomial_separator b s x hx
    have hd := basis_polynomial_contDiff b r j
    obtain ⟨C, hC, hb⟩ := rotationBound_exists j hd
    have hC' : 0 < 1 + C := by positivity
    obtain ⟨p, hp, ha⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
      (div_pos hε hC')
    let g := fun y => MvPolynomial.eval (fun i => ⟪b i, y⟫) p
    let d := g x - f x
    refine ⟨p - MvPolynomial.C d * r, ?_, ?_⟩
    · intro z hzt
      rw [map_sub, map_mul, MvPolynomial.eval_C]
      rcases Finset.mem_insert.mp hzt with rfl | hz'
      · rw [hr, mul_one]
        exact sub_sub_cancel _ _
      · rw [hz _ hz', mul_zero, sub_zero, hp _ hz']
    · have hg : ContDiff ℝ j (g - f) :=
        (basis_polynomial_contDiff b p j).sub (hf.of_le (Nat.cast_le.mpr (Nat.le_succ j)))
      have he := RotationBound.correct hg hd ha hb (hs _ (Finset.mem_insert_self x s))
      rw [div_mul_cancel₀ _ hC'.ne'] at he
      simp only [map_sub, map_mul, MvPolynomial.eval_C]
      change RotationBound j (g - d • (fun y => MvPolynomial.eval (fun i => ⟪b i, y⟫) r) - f) ε
      rw [sub_right_comm]
      exact he

end FourDimensions.Internal
end
end
