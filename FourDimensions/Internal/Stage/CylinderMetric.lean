module

public import FourDimensions.Internal.Stage.ProjectiveMetric

/-! # The phase circle and projective space with the sum distance

The circle coordinate stores the logarithmic radius. With period 2π / ε
its distance is exactly the phase distance divided by ε in §5.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace FourDimensions.Internal.Cylinder

/-- The cylinder of logarithmic period `p`, with the ℓ¹ product metric. -/
abbrev Space (p : ℝ) [Fact (0 < p)] := WithLp 1 (AddCircle p × Projective.Space)

instance compact_space (p : ℝ) [Fact (0 < p)] : CompactSpace (Space p) :=
  (WithLp.homeomorphProd 1 (AddCircle p) Projective.Space).symm.compactSpace

/-- The logarithmic radius modulo the period and the unoriented line. -/
def project (p : ℝ) [Fact (0 < p)] (z : Punctured) : Space p :=
  WithLp.toLp 1 ((Real.log ‖z.val‖ : AddCircle p), Projective.project z)

theorem project_surjective (p : ℝ) [Fact (0 < p)] : Function.Surjective (project p) := by
  intro z
  obtain ⟨⟨t, q⟩, rfl⟩ := WithLp.toLp_surjective 1 z
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨x, rfl⟩ := Projective.line_surjective q
  refine ⟨phaseSample 1 s x, ?_⟩
  have hs := phaseSample_arg zero_lt_one s x
  rw [periodicArg, one_mul] at hs
  rw [project, hs, Projective.project, phaseSample_dir]

private theorem dist_log {ε p : ℝ} (he : 0 < ε) (hp : p = ε⁻¹ * (2 * Real.pi))
    (x y : Punctured) :
    dist (Real.log ‖x.val‖ : AddCircle p) (Real.log ‖y.val‖ : AddCircle p) =
      phaseDist (periodicArg ε x) (periodicArg ε y) / ε := by
  rw [hp, dist_eq_norm, ← AddCircle.coe_sub, phaseDist, dist_eq_norm, ← Real.Angle.coe_sub]
  have h := AddCircle.norm_coe_mul (2 * Real.pi) (periodicArg ε x - periodicArg ε y) ε⁻¹
  rw [mul_sub, periodicArg, periodicArg, inv_mul_cancel_left₀ he.ne',
    inv_mul_cancel_left₀ he.ne', abs_of_pos (inv_pos.mpr he)] at h
  rw [← inv_mul_eq_div]
  exact h

theorem project_fibers {ε p : ℝ} [Fact (0 < p)] (he : 0 < ε)
    (hp : p = ε⁻¹ * (2 * Real.pi)) : periodicFibers ε (project p) := by
  intro x y
  rw [project, project, (WithLp.toLp_injective 1).eq_iff, Prod.mk.injEq,
    Projective.project_fibers x y, ← dist_eq_zero, dist_log he hp,
    div_eq_zero_iff, or_iff_left he.ne', phaseDist, dist_eq_zero]

theorem dist_project {ε p : ℝ} [Fact (0 < p)] (he : 0 < ε)
    (hp : p = ε⁻¹ * (2 * Real.pi)) (x y : Punctured) :
    dist (project p x) (project p y) = periodicDist ε x y := by
  rw [WithLp.prod_dist_eq_add (by simp)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one, project, WithLp.toLp_fst,
    WithLp.toLp_snd, dist_log he hp, Projective.project, Projective.dist_line, periodicDist]

end FourDimensions.Internal.Cylinder
end
end
