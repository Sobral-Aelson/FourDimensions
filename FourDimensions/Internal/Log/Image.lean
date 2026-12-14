module

public import FourDimensions.Internal.Periodic.Image
public import FourDimensions.Internal.Estimate.Transport

/-! # The logarithmic Hessian image and its translation direction

The radial correction is a scalar multiple of the matrix of the second
derivative of B. Its diagonal quadratic evaluation has the factor two.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace FourDimensions.Internal

/-- The matrix denoted by ℬ in the manuscript. -/
def Bmatrix : Sym := hessMatrix B 0

/-- The space of translations of the logarithmic Hessians. -/
def Bspace : Submodule ℝ Sym := Submodule.span ℝ ({Bmatrix} : Set Sym)

/-- The Hessian of the logarithmic solution on unit representatives. -/
def logImage (a : Param) (x : Sphere) : Sym := hessMatrix (logProfile a) x.val

/-- A quadratic form has twice its value as diagonal Hessian evaluation. -/
theorem form_Bmatrix (v : Rn 4) : form Bmatrix v v = 2 * B v := by
  have h : has_hessian B 0 Bmatrix := hessMatrix_spec cross_terms_smooth.1.contDiffAt
  exact (h.2.2 v v).symm.trans (diagH_B 0 v)

/-- Every diagonal entry vanishes in the standard real basis. -/
theorem tr_Bmatrix : tr Bmatrix = 0 := by
  unfold tr
  apply Finset.sum_eq_zero
  intro i _
  rw [← form_basis, form_Bmatrix]
  fin_cases i <;> simp [B, xi, eta, EuclideanSpace.basisFun_apply]

/-- All translations in the logarithmic direction are trace free. -/
theorem Bspace_trace : ∀ Z ∈ Bspace, tr Z = 0 := by
  intro Z hZ
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
  rw [tr_smul, tr_Bmatrix, mul_zero]

/-- A cone vector is null for every translation direction. -/
theorem form_Bspace (v : Rn 4) (hv : v ∈ cone) : ∀ Z ∈ Bspace, form Z v v = 0 := by
  intro Z hZ
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
  change B v = 0 at hv
  rw [form_smul, form_Bmatrix, hv, mul_zero, mul_zero]

/-- The logarithmic Hessian representative satisfies the matrix convention. -/
theorem logImage_spec (a : Param) (x : Sphere) :
    has_hessian (logProfile a) x.val (logImage a x) :=
  hessMatrix_spec (logProfile_C2 a x.val (unitPoint x).property)

/-- Directional evaluation of the logarithmic Hessian. -/
theorem logImage_form (a : Param) (x : Sphere) (v : Rn 4) :
    form (logImage a x) v v = diagH (logProfile a) x.val v :=
  ((logImage_spec a x).2.2 v v).symm

/-- The matrix descends to the projective quotient. -/
theorem logImage_neg (a : Param) (x y : Sphere) (he : x.val = -y.val) :
    logImage a x = logImage a y := by
  apply sym_eq_of_form
  intro v
  rw [logImage_form, logImage_form, he, diagH_neg a y.val v (unitPoint y).property]

/-- At arbitrary nonzero radius the matrix differs from the unit representative
by exactly the logarithmic translation in ℬ. -/
theorem logImage_radial (a : Param) (x : Punctured) :
    hessMatrix (logProfile a) x.val =
      logImage a (periodicDir x) + (a.val * Real.log ‖x.val‖) • Bmatrix := by
  have hn := norm_pos_iff.mpr x.property
  have he : ‖x.val‖ • (periodicDir x).val = x.val := smul_inv_smul₀ hn.ne' _
  have hm := hessMatrix_spec (logProfile_C2 a x.val x.property)
  apply sym_eq_of_form
  intro v
  have h := logProfile_diagH_radial a (periodicDir x).val
    (unitPoint (periodicDir x)).property hn.ne' v
  rw [he, abs_of_pos hn] at h
  rw [← hm.2.2, form_add, form_smul, form_Bmatrix, logImage_form, mul_comm (a.val * _)]
  exact h

end FourDimensions.Internal
end
end
