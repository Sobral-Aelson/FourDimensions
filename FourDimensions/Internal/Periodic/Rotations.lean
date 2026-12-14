module

public import FourDimensions.Statements.PeriodicFormula

/-! # The one-parameter group of orthogonal maps in §5

The half-angle rotation of the two complex coordinates induces a full-angle
rotation of the pair of quadratic forms Y₁ and B.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ContDiff

namespace FourDimensions.Internal

private lemma rotate_real (t : ℝ) (x : Rn 4) :
    rotate t x = !₂[x 0 * Real.cos (t / 2) + Real.sin (t / 2) * x 3,
      x 1 * Real.cos (t / 2) - Real.sin (t / 2) * x 2,
      x 2 * Real.cos (t / 2) + Real.sin (t / 2) * x 1,
      x 3 * Real.cos (t / 2) - Real.sin (t / 2) * x 0] := by
  simp [rotate, coords, xi, eta, -Complex.ofReal_cos, -Complex.ofReal_sin]

private lemma rotate_add (t s : ℝ) (x : Rn 4) :
    rotate (t + s) x = rotate t (rotate s x) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [rotate_real, add_div, Real.cos_add, Real.sin_add] <;> ring

private lemma rotate_zero (x : Rn 4) : rotate 0 x = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [rotate_real]

/-- The coordinate formula preserves the Euclidean norm. -/
theorem rotate_norm (t : ℝ) (x : Rn 4) : ‖rotate t x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [rotate_real, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * Real.sin_sq_add_cos_sq (t / 2)

/-- The manuscript rotation as an orthogonal linear equivalence. -/
def turn (t : ℝ) : Rn 4 ≃ₗᵢ[ℝ] Rn 4 where
  toFun := rotate t
  invFun := rotate (-t)
  left_inv x := by rw [← rotate_add, neg_add_cancel, rotate_zero]
  right_inv x := by rw [← rotate_add, add_neg_cancel, rotate_zero]
  map_add' := by
    intro x y
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [rotate_real] <;> ring
  map_smul' := by
    intro c x
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [rotate_real] <;> ring
  norm_map' := rotate_norm t

/-- The orthogonal map has exactly the coordinate formula. -/
theorem turn_apply (t : ℝ) (x : Rn 4) : turn t x = rotate t x := rfl

/-- Composition adds the two rotation parameters. -/
theorem turn_add (t s : ℝ) (x : Rn 4) : turn (t + s) x = turn t (turn s x) :=
  rotate_add t s x

/-- The rotation at zero is the identity. -/
theorem turn_zero (x : Rn 4) : turn 0 x = x := rotate_zero x

/-- Shifting by one period of the quadratic forms negates the vector. -/
theorem turn_two_pi_neg (t : ℝ) (x : Rn 4) :
    turn (t + 2 * Real.pi) x = -turn t x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [turn_apply, rotate_real, add_div, Real.cos_add_pi, Real.sin_add_pi] <;>
    ring

/-- Smooth dependence on both the phase and the vector. -/
theorem turn_smooth : ContDiff ℝ ∞ (Function.uncurry fun t x => turn t x) := by
  have pr (i : Fin 4) : ContDiff ℝ ∞ (fun y : ℝ × Rn 4 => y.2 i) :=
    (contDiff_euclidean.mp (contDiff_id (E := Rn 4)) i).comp contDiff_snd
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i <;> simp [Function.uncurry, turn_apply, rotate_real] <;> fun_prop

private lemma double_angle (t : ℝ) :
    Real.cos t = Real.cos (t / 2) * Real.cos (t / 2) - Real.sin (t / 2) * Real.sin (t / 2) ∧
    Real.sin t = Real.sin (t / 2) * Real.cos (t / 2) + Real.cos (t / 2) * Real.sin (t / 2) := by
  rw [← Real.cos_add, ← Real.sin_add, add_halves]
  exact ⟨rfl, rfl⟩

/-- The first Hopf form after rotation, with the sign convention of §5. -/
theorem Y1_turn (t : ℝ) (x : Rn 4) :
    Y1 (turn t x) = Y1 x * Real.cos t + B x * Real.sin t := by
  rw [(double_angle t).1, (double_angle t).2]
  simp [turn_apply, rotate_real, Y1, B, xi, eta, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The indefinite form after rotation. -/
theorem B_turn (t : ℝ) (x : Rn 4) :
    B (turn t x) = B x * Real.cos t - Y1 x * Real.sin t := by
  rw [(double_angle t).1, (double_angle t).2]
  simp [turn_apply, rotate_real, Y1, B, xi, eta, Complex.sq_norm, Complex.normSq_apply]
  ring

end FourDimensions.Internal
end
end
