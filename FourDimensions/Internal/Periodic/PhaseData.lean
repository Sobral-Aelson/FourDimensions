module

public import FourDimensions.Statements.PhaseDist
public import FourDimensions.Statements.ProjectiveDist
public import FourDimensions.Statements.Punctured

/-! # Phase and projective coordinates of a punctured vector in §5 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace FourDimensions.Internal

/-- Vector with the given real phase lift and oriented unit direction. -/
def periodicPoint (ε t : ℝ) (x : Sphere) : Rn 4 := Real.exp (t / ε) • x.val

/-- A real lift of the phase determined by the logarithmic radius. -/
def periodicArg (ε : ℝ) (x : Punctured) : ℝ := ε * Real.log ‖x.val‖

/-- Oriented unit representative of the projective coordinate. -/
def periodicDir (x : Punctured) : Sphere :=
  ⟨‖x.val‖⁻¹ • x.val, by
    have h := norm_pos_iff.mpr x.property
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']⟩

/-- Pullback of the weighted product distance in Lemma 5.1. -/
def periodicDist (ε : ℝ) (x y : Punctured) : ℝ :=
  phaseDist (periodicArg ε x) (periodicArg ε y) / ε +
    projectiveDist (periodicDir x) (periodicDir y)

/-- The canonical representatives recover the original vector. -/
theorem periodic_rep {ε : ℝ} (he : 0 < ε) (x : Punctured) :
    periodicPoint ε (periodicArg ε x) (periodicDir x) = x.val := by
  have hx := norm_pos_iff.mpr x.property
  change Real.exp (ε * Real.log ‖x.val‖ / ε) • ‖x.val‖⁻¹ • x.val = x.val
  rw [mul_div_cancel_left₀ _ he.ne', Real.exp_log hx, smul_inv_smul₀ hx.ne']

end FourDimensions.Internal
end
end
