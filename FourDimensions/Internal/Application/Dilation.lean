module

public import FourDimensions.Internal.Periodic.Oscillation

/-! # Quadratic dilation identities and global growth bounds -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open Metric

/-- A scale may depend on the point being moved, but the dilation
identity holds simultaneously at all points. -/
@[expose] def repeatsQuadratically (f : Rn 4 → ℝ) (r : ℝ) : Prop :=
  ∀ y, f (r • y) = r ^ 2 * f y

/-- Every nonzero point can be moved into one fixed compact annulus. -/
@[expose] def annularScales (f : Rn 4 → ℝ) (a b : ℝ) : Prop :=
  0 < a ∧ ∀ x : Rn 4, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ repeatsQuadratically f r ∧ a ≤ ‖r • x‖ ∧ ‖r • x‖ ≤ b

variable {f : Rn 4 → ℝ} {a b : ℝ}

private theorem compact_bound {Z : Type*} [NormedAddCommGroup Z] (g : Rn 4 → Z)
    (hg : ∀ x ≠ 0, ContinuousAt g x) (ha : 0 < a) (b : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, a ≤ ‖x‖ → ‖x‖ ≤ b → ‖g x‖ ≤ C * ‖x‖ ^ n := by
  let A := closedBall (0 : Rn 4) b ∩ {x | a ≤ ‖x‖}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hc : ContinuousOn (fun x => ‖g x‖ / ‖x‖ ^ n) A := by
    intro x hx
    have hp : 0 < ‖x‖ := ha.trans_le hx.2
    exact ((hg x (norm_pos_iff.mp hp)).norm.div (continuousAt_id.norm.pow n)
      (pow_ne_zero n hp.ne')).continuousWithinAt
  obtain ⟨C,hC⟩ := hA.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx hy
  have ht := hC x ⟨by simpa using hy, hx⟩
  apply (div_le_iff₀ (pow_pos (ha.trans_le hx) n)).mp
  exact (le_abs_self _).trans (ht.trans (le_max_left _ _))

/-- The homogeneous growth bound gives the actual derivative at the origin. -/
theorem annular_zero_deriv (h : annularScales f a b) (h0 : f 0 = 0)
    (hs : ∀ x ≠ 0, ContinuousAt f x) : HasFDerivAt f (0 : Rn 4 →L[ℝ] ℝ) 0 := by
  obtain ⟨C,_,hc⟩ := compact_bound f hs h.1 b 2
  have hb : f =O[𝓝 (0 : Rn 4)] (fun x => ‖x - 0‖ ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, Eventually.of_forall fun x => ?_⟩
    rw [sub_zero, Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x = 0
    · simp [hx,h0]
    obtain ⟨r, hr, he, hx', hy'⟩ := h.2 x hx
    have hh := hc (r • x) hx' hy'
    rw [he, norm_mul, Real.norm_of_nonneg (sq_nonneg _), norm_smul,
      Real.norm_of_nonneg hr.le, mul_pow, mul_left_comm C] at hh
    exact le_of_mul_le_mul_left hh (by positivity)
  exact hb.hasFDerivAt one_lt_two

theorem dilation_deriv (hd : Differentiable ℝ f) {r : ℝ} (hr : 0 < r)
    (he : repeatsQuadratically f r) (x : Rn 4) :
    fderiv ℝ f (r • x) = r • fderiv ℝ f x := by
  have hu : (fun y => f (r • y)) = r ^ 2 • f := funext he
  have hd' := congrArg (fun g : Rn 4 → ℝ => fderiv ℝ g x) hu
  rw [fderiv_comp_smul, fderiv_const_smul (hd x), sq, mul_smul] at hd'
  exact smul_right_injective _ hr.ne' hd'

theorem annular_gradient_bound (h : annularScales f a b) (h0 : f 0 = 0)
    (hs : ∀ x ≠ 0, ContDiffAt ℝ ∞ f x) (hd : Differentiable ℝ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ C * ‖x‖ := by
  obtain ⟨C,hC,hc⟩ := compact_bound (fderiv ℝ f)
    (fun x hx => ((hs x hx).fderiv_right (m := 1) (by simp)).continuousAt) h.1 b 1
  refine ⟨C,hC,fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx,(annular_zero_deriv h h0 (fun y hy => (hs y hy).continuousAt)).fderiv]
    simp
  obtain ⟨r, hr, he, hx', hy'⟩ := h.2 x hx
  have hh := hc (r • x) hx' hy'
  rw [dilation_deriv hd hr he, norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
    pow_one, mul_left_comm C] at hh
  exact le_of_mul_le_mul_left hh hr

end FourDimensions.Internal
end
end

