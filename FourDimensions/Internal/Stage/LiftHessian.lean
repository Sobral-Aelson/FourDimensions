module

public import FourDimensions.Internal.Stage.LiftPeriodic

/-! # Descent of both Hessian fields for C² test functions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {Q : Type*} {p : Punctured → Q} {ε : ℝ}

/-- A signed rescaling that preserves the quadratic homogeneity
of the function also identifies the corresponding Hessians. -/
private theorem hessian_of_signed_scale (f : Rn 4 → ℝ)
    (hs : ∀ x ≠ 0, ContDiffAt ℝ 2 f x) {x y : Rn 4} (hy : y ≠ 0)
    {r : ℝ} (hr : r ≠ 0) (he : x = r • y) (hf : ∀ z, f (r • z) = r ^ 2 * f z) :
    hessMatrix f x = hessMatrix f y := by
  subst x
  have h₁ := hs y hy
  have h₂ := hs (r • y) (smul_ne_zero hr hy)
  have hg (z : Rn 4) : f (r • z) = r ^ 2 * (f z + B z * 0) := by
    rw [hf,mul_zero,add_zero]
  apply sym_eq_of_form
  intro v
  rw [← (hessMatrix_spec h₂).2.2, ← (hessMatrix_spec h₁).2.2]
  exact (diagH_smul_corrected hr h₁ h₂ hg v).trans (by rw [mul_zero,add_zero]; rfl)

private theorem angularLift_neg (a : Param) (hp : angularFibers p) (h : Q → ℝ)
    (z : Rn 4) : angular a (angularLift p h) (-z) = angular a (angularLift p h) z := by
  by_cases hz : z = 0
  · rw [hz, neg_zero]
  let x : Punctured := ⟨z,hz⟩
  let y : Punctured := ⟨-z,neg_ne_zero.mpr hz⟩
  have hq : p y = p x := by
    apply (hp y x).mpr
    right
    change ‖-z‖⁻¹ • (-z) = -(‖z‖⁻¹ • z)
    rw [norm_neg, smul_neg]
  have hb : B (-z) = B z := by simpa using B_smul (-1) z
  rw [angularLift_value a hp h y,angularLift_value a hp h x,hq]
  simp only [x,y,norm_neg,hb]

/-- The logarithmic Hessian at a unit representative is independent
of its sign, including for nonsmooth C² variations of the base. -/
theorem angularLift_hessian (a : Param) (hp : angularFibers p) (h : Q → ℝ)
    (hs : ∀ x ≠ 0, ContDiffAt ℝ 2 (angular a (angularLift p h)) x)
    (x y : Sphere) (heq : p (unitPoint x) = p (unitPoint y)) :
    hessMatrix (angular a (angularLift p h)) x.val =
      hessMatrix (angular a (angularLift p h)) y.val := by
  have hd := (hp _ _).mp heq
  rw [periodicDir_unit, periodicDir_unit] at hd
  rcases hd with hd | hd
  · rw [hd]
  refine hessian_of_signed_scale _ hs (unitPoint y).property
    (show (-1 : ℝ) ≠ 0 by norm_num) (by rw [hd,neg_one_smul]) ?_
  intro z
  rw [neg_one_smul,angularLift_neg a hp h z]
  norm_num

private theorem periodicLiftField_neg (he : 0 < ε) (hp : periodicFibers ε p) (h : Q → ℝ)
    (z : Rn 4) : phaseWave ε (periodicLiftField ε p h) 0 (-z) =
      phaseWave ε (periodicLiftField ε p h) 0 z := by
  by_cases hz : z = 0
  · rw [hz, neg_zero]
  let x : Punctured := ⟨z,hz⟩
  let y : Punctured := ⟨-z,neg_ne_zero.mpr hz⟩
  have hq : p y = p x := by
    apply (hp y x).mpr
    constructor
    · simp only [periodicArg,x,y,norm_neg]
    right
    change ‖-z‖⁻¹ • (-z) = -(‖z‖⁻¹ • z)
    rw [norm_neg, smul_neg]
  rw [periodicLiftField_value he hp h y,periodicLiftField_value he hp h x,hq]
  simp only [x,y,norm_neg]

/-- Two representatives of the same phase differ by an integer number
of full periods in logarithmic radius. -/
private theorem period_of_ratio {x y : Punctured}
    (ht : (↑(periodicArg ε x) : Real.Angle) = ↑(periodicArg ε y)) :
    (↑(ε * Real.log (‖x.val‖ / ‖y.val‖)) : Real.Angle) = 0 := by
  rw [Real.log_div (norm_ne_zero_iff.mpr x.property) (norm_ne_zero_iff.mpr y.property),
    mul_sub, Real.Angle.coe_sub]
  exact sub_eq_zero.mpr ht

/-- The physical Hessian descends to the phase circle times the projective
quotient. The signed ratio of the two radii acts on the entire function. -/
theorem periodicLiftField_hessian (he : 0 < ε) (hp : periodicFibers ε p) (h : Q → ℝ)
    (hs : ∀ x ≠ 0, ContDiffAt ℝ 2 (phaseWave ε (periodicLiftField ε p h) 0) x)
    (x y : Punctured) (heq : p x = p y) :
    hessMatrix (phaseWave ε (periodicLiftField ε p h) 0) x.val =
      hessMatrix (phaseWave ε (periodicLiftField ε p h) 0) y.val := by
  obtain ⟨ht,hd⟩ := (hp x y).mp heq
  let r := ‖x.val‖ / ‖y.val‖
  have hr : 0 < r := div_pos (norm_pos_iff.mpr x.property) (norm_pos_iff.mpr y.property)
  let f := phaseWave ε (periodicLiftField ε p h) 0
  have hdil (z : Rn 4) : f (r • z) = r ^ 2 * f z := by
    unfold f
    rw [wave_dilate _ ε hr,period_of_ratio ht]
  have hx : ‖x.val‖ • (periodicDir x).val = x.val :=
    smul_inv_smul₀ (norm_ne_zero_iff.mpr x.property) _
  have hy : ‖x.val‖ • (periodicDir y).val = r • y.val := by
    change ‖x.val‖ • ‖y.val‖⁻¹ • y.val = (‖x.val‖ / ‖y.val‖) • y.val
    rw [smul_smul,div_eq_mul_inv]
  rcases hd with hd | hd
  · rw [hd,hy] at hx
    exact hessian_of_signed_scale f hs y.property hr.ne' hx.symm hdil
  · rw [hd,smul_neg,hy,← neg_smul] at hx
    apply hessian_of_signed_scale f hs y.property (neg_ne_zero.mpr hr.ne') hx.symm
    intro z
    rw [neg_smul,neg_sq]
    exact (periodicLiftField_neg he hp h _).trans (hdil z)

end FourDimensions.Internal
end
end
