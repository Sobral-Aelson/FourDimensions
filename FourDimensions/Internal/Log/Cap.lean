module

public import FourDimensions.Statements.Sphere

/-! # Local charts of the unit sphere for the logarithmic profile -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open scoped RealInnerProductSpace

/-- The orthogonal hyperplane through the origin. -/
@[expose] def capSpace (x : Sphere) := LinearMap.ker (innerSL ℝ x.val).toLinearMap

/-- A local graph of the unit sphere over its tangent space. -/
@[expose] def cap (x : Sphere) (v : ↥(capSpace x)) : Rn 4 :=
  Real.sqrt (1 - ‖v‖ ^ 2) • x.val + v.val

private lemma cap_orth (x : Sphere) (v : ↥(capSpace x)) : ⟪x.val,v.val⟫ = 0 :=
  v.property

theorem cap_zero (x : Sphere) : cap x 0 = x.val := by simp [cap]

theorem cap_smooth (x : Sphere) :
    ContDiffOn ℝ ∞ (cap x) (Metric.ball 0 1) := by
  intro v hv
  have hp : ‖v‖ < 1 := by simpa using hv
  have hn : 1 - ‖v‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg v]
  have hs : ContDiffAt ℝ ∞ (fun w : ↥(capSpace x) => Real.sqrt (1 - ‖w‖ ^ 2)) v :=
    (contDiffAt_const.sub (ContDiffAt.norm_sq (𝕜 := ℝ) contDiffAt_id)).sqrt hn
  exact (hs.smul contDiffAt_const |>.add (capSpace x).subtypeL.contDiff.contDiffAt).contDiffWithinAt

private lemma cap_pythagoras (x : Sphere) (v : ↥(capSpace x)) (r : ℝ) :
    ‖r • x.val + v.val‖ ^ 2 = r ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, cap_orth, norm_smul, x.property,
    Real.norm_eq_abs, mul_one, sq_abs, Submodule.norm_coe]
  ring

theorem cap_unit (x : Sphere) (v : ↥(capSpace x)) (hv : v ∈ Metric.ball 0 1) :
    ‖cap x v‖ = 1 := by
  have hp : ‖v‖ < 1 := by simpa using hv
  have hn : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have he : ‖cap x v‖ ^ 2 = 1 := by
    rw [cap, cap_pythagoras, Real.sq_sqrt hn]
    ring
  nlinarith [norm_nonneg (cap x v)]

theorem cap_bound (x : Sphere) (v : ↥(capSpace x)) :
    ‖v‖ ≤ ‖cap x v - x.val‖ := by
  have he : cap x v - x.val = (Real.sqrt (1 - ‖v‖^2)-1) • x.val + v.val := by
    rw [cap, sub_smul, one_smul]
    abel
  rw [he, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), cap_pythagoras]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Every sufficiently close unit representative belongs to this cap. -/
theorem cap_covers (x y : Sphere) (h : ‖y.val-x.val‖ < 1) :
    ∃ v : ↥(capSpace x), v ∈ Metric.ball 0 1 ∧ cap x v = y.val := by
  let r := ⟪x.val,y.val⟫
  have hr : 0 < r := by
    have hd := norm_sub_sq_real y.val x.val
    rw [x.property, y.property, real_inner_comm] at hd
    dsimp only [r]
    nlinarith [norm_nonneg (y.val-x.val)]
  have ho : ⟪x.val,y.val - r • x.val⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, x.property]
    unfold r
    ring
  let v : ↥(capSpace x) := ⟨y.val-r • x.val,ho⟩
  have he : r • x.val + v.val = y.val := add_sub_cancel _ _
  have hsq := cap_pythagoras x v r
  rw [he, y.property] at hsq
  refine ⟨v, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg v]
  · rw [cap, show 1 - ‖v‖ ^ 2 = r ^ 2 by linarith, Real.sqrt_sq hr.le, he]

end FourDimensions.Internal
end
end

