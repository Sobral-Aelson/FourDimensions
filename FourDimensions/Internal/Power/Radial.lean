module

public import FourDimensions.Internal.Power.Expansion
public import FourDimensions.Internal.Power.Operator

/-! # Radial transfer of the power equation in the open unit ball -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped RealInnerProductSpace

namespace FourDimensions.Internal

/-- The linear functional in Remark 4.3 with its factor δ removed. -/
def powerLinear (a : Param) : Sym →L[ℝ] ℝ :=
  (-1 / (a.val * ‖Bmatrix‖ ^ 2)) • innerSL ℝ Bmatrix

theorem powerLinear_apply (a : Param) (M : Sym) :
    powerLinear a M = -⟪Bmatrix, M⟫ / (a.val * ‖Bmatrix‖ ^ 2) := by
  change -1 / (a.val * ‖Bmatrix‖ ^ 2) * ⟪Bmatrix, M⟫ = _
  rw [div_mul_eq_mul_div, neg_one_mul]

private lemma powerLinear_Bmatrix (a : Param) : powerLinear a Bmatrix = -1 / a.val := by
  have hB : Bmatrix ≠ 0 := by
    intro hz
    have hh := form_Bmatrix (logRay 1)
    rw [hz, form_zero, B_logRay] at hh
    norm_num at hh
  rw [powerLinear_apply, real_inner_self_eq_norm_sq]
  have ha := a.property.1
  have hn := norm_pos_iff.mpr hB
  field_simp

private lemma power_scale_at_matrix (a : Param) (δ : Ioo (0 : ℝ) 1) (t : ℝ) (K : Sym) :
    δ.val * powerLinear a (t • (K + (-(a.val / δ.val)) • Bmatrix)) =
      t * (1 + δ.val * powerLinear a K) := by
  rw [map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul, powerLinear_Bmatrix]
  have ha := a.property.1
  have hd := δ.property.1
  field_simp
  ring

/-- The prescription at the regularized unit Hessians gives the equation
on every nonzero ray of the ball. There the radial factor is at least one,
so the cutoff is the identity. -/
theorem power_radial_zero (a : Param) (δ : Ioo (0 : ℝ) 1) (F : Sym → ℝ)
    (g : ↥(normalSpace Bspace) → ℝ) (e : ℝ × ↥(normalSpace Bspace) → ℝ)
    (hz : ∀ M : Sym, 1 / 2 ≤ δ.val * powerLinear a M →
      (let Y := (δ.val * powerLinear a M)⁻¹ • project Bspace M
       g Y + δ.val * e (δ.val,Y) = -(tr M / (4 * (δ.val * powerLinear a M)))) → F M = 0)
    (hs : ∀ x : Sphere, 1 / 2 ≤ 1 + δ.val * powerLinear a (powerK a (δ.val,x.val)))
    (hq : ∀ x : Sphere,
      let K := powerK a (δ.val,x.val)
      let s := 1 + δ.val * powerLinear a K
      let Y := s⁻¹ • project Bspace K
      g Y + δ.val * e (δ.val,Y) = -(tr K / (4 * s))) :
    ∀ x : Rn 4, x ≠ 0 → ‖x‖ < 1 → F (hessMatrix (powerProfile a δ) x) = 0 := by
  intro x hx hx'
  have hr := norm_pos_iff.mpr hx
  let w := periodicDir ⟨x,hx⟩
  have hw : ‖x‖ • w.val = x := smul_inv_smul₀ hr.ne' _
  have he := power_radial a δ w hr
  rw [hw, power_expansion] at he
  rw [he]
  let t := ‖x‖ ^ (-δ.val)
  have ht : 1 ≤ t := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hx'.le
    (neg_nonpos.mpr δ.property.1.le)
  have ht' := zero_lt_one.trans_le ht
  let K := powerK a (δ.val,w.val)
  let s := 1 + δ.val * powerLinear a K
  have hs' : 1 / 2 ≤ s := hs w
  have hB : Bmatrix ∈ Bspace := Submodule.subset_span (mem_singleton Bmatrix)
  apply hz
  · rw [power_scale_at_matrix]
    exact hs'.trans (le_mul_of_one_le_left ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs') ht)
  · dsimp only
    rw [power_scale_at_matrix, map_smul, map_add, map_smul, project_kill Bspace _ hB,
      smul_zero, add_zero, tr_smul, tr_add, tr_smul, tr_Bmatrix, mul_zero, add_zero]
    change g ((t * s)⁻¹ • t • project Bspace K) +
        δ.val * e (δ.val,(t * s)⁻¹ • t • project Bspace K) =
      -(t * tr K / (4 * (t * s)))
    rw [mul_inv_rev, mul_smul, inv_smul_smul₀ ht'.ne', mul_left_comm (4 : ℝ) t,
      mul_div_mul_left _ _ ht'.ne']
    exact hq w

end FourDimensions.Internal
end
end
