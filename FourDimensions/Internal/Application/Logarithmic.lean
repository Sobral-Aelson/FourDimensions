module

public import FourDimensions.Internal.Application.Angular
public import FourDimensions.Internal.Application.Contact
public import FourDimensions.Internal.Viscosity.Comparison
public import FourDimensions.Statements.Viscosity

/-! # The radial equation and the two infinite limits after perturbation -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

/-- Transfer of the equation from the unit sphere to every nonzero point. -/
theorem angular_radial (a : Param) {h : Sphere → ℝ} (hh : smooth_sphere h)
    (x : Rn 4) (hx : x ≠ 0) :
    hessMatrix (angular a h) x =
      hessMatrix (angular a h) (direction x hx).val + (a.val * Real.log ‖x‖) • Bmatrix := by
  have hp := norm_pos_iff.mpr hx
  let y := direction x hx
  have he : ‖x‖ • y.val = x := smul_inv_smul₀ hp.ne' _
  have h₂ (z : Rn 4) (hz : z ≠ 0) : ContDiffAt ℝ 2 (angular a h) z :=
    (angular_smooth a hh z hz).of_le (by simp)
  have hy := h₂ y.val (unitPoint y).property
  have hr : ContDiffAt ℝ 2 (angular a h) (‖x‖ • y.val) := he.symm ▸ h₂ x hx
  apply sym_eq_of_form
  intro v
  have hs := diagH_smul_corrected hp.ne' hy hr (angular_smul a h hp) v
  rw [he] at hs
  rw [← (hessMatrix_spec (h₂ x hx)).2.2, form_add, form_smul, form_Bmatrix,
    ← (hessMatrix_spec hy).2.2, mul_comm (a.val * _)]
  exact hs

/-- Perturbing the angular data changes only the bounded term on each ray. -/
theorem angular_ray_limits (a : Param) (h : Sphere → ℝ) :
    Tendsto (fun r : ℝ => angular a h (r • logRay 1) / r ^ 2) (𝓝[>] 0) atBot ∧
    Tendsto (fun r : ℝ => angular a h (r • logRay (-1)) / r ^ 2) (𝓝[>] 0) atTop := by
  have e (s : ℝ) : (fun r : ℝ => angular a h (r • logRay s) / r ^ 2) =ᶠ[𝓝[>] 0]
      fun r => angular a h (logRay s) + (s * a.val) * Real.log r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hp : 0 < r := hr
    rw [angular_smul a h hp, B_logRay, mul_div_cancel_left₀ _ (pow_ne_zero 2 hp.ne'), mul_assoc]
  constructor
  · exact (tendsto_const_nhds.add_atBot (Real.tendsto_log_nhdsGT_zero.const_mul_atBot
      (by simpa using a.property.1 : 0 < 1 * a.val))).congr' (e 1).symm
  · exact (tendsto_const_nhds.add_atTop (Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg
      (by simpa using a.property.1 : -1 * a.val < 0))).congr' (e (-1)).symm

theorem angular_zero_deriv (a : Param) {h : Sphere → ℝ} (hh : smooth_sphere h)
    (he : ∀ x : Sphere, h ⟨-x.val, by rw [norm_neg, x.property]⟩ = h x) :
    HasFDerivAt (angular a h) (0 : Rn 4 →L[ℝ] ℝ) 0 := by
  have hs : (fun x => angular a h ((-1 : ℝ) • x)) = angular a h := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    have hy : direction (-x) (neg_ne_zero.mpr hx) =
        ⟨-(direction x hx).val, by rw [norm_neg, (direction x hx).property]⟩ := by
      apply Subtype.ext
      change ‖-x‖⁻¹ • (-x) = -(‖x‖⁻¹ • x)
      rw [norm_neg, smul_neg]
    have hb : B (-x) = B x := by simpa using B_smul (-1) x
    rw [neg_one_smul, angular_value a h (neg_ne_zero.mpr hx), angular_value a h hx,
      hy, he, norm_neg, hb]
  have hd := fderiv_comp_smul (f := angular a h) (x := 0) (-1 : ℝ)
  rw [hs, smul_zero, neg_one_smul] at hd
  have hzero : fderiv ℝ (angular a h) 0 = 0 := by
    ext v
    have hv := DFunLike.congr_fun hd v
    rw [neg_apply] at hv
    exact neg_eq_self.mp hv.symm
  exact hzero ▸ ((angular_C1 a hh).differentiable one_ne_zero 0).hasFDerivAt

/-- The logarithmic part of Theorem 1.3 after the perturbed equation has
been solved on the angular image. At zero both contact implications are vacuous. -/
theorem angular_viscosity (a : Param) {h : Sphere → ℝ} (hh : smooth_sphere h)
    (he : ∀ x : Sphere, h ⟨-x.val, by rw [norm_neg, x.property]⟩ = h x)
    {F : Sym → ℝ} (hf : elliptic F)
    (hz : ∀ p : Sphere, ∀ Z ∈ Bspace, F (hessMatrix (angular a h) p.val + Z) = 0) :
    viscosity F (angular a h) := by
  refine ⟨(angular_C1 a hh).continuous, ?_⟩
  intro x f hc ht
  refine ⟨_, hessMatrix_spec hc, ?_⟩
  by_cases hx : x = 0
  · subst x
    obtain ⟨ha,hb⟩ := angular_ray_limits a h
    obtain ⟨hl,hr⟩ := no_test_of_log_rays (angular_zero a h) (angular_zero_deriv a hh he)
      ha hb f hc ht
    exact ⟨fun H => (hl H).elim, fun H => (hr H).elim⟩
  have hs : ContDiffAt ℝ 2 (angular a h) x := (angular_smooth a hh x hx).of_le (by simp)
  have hp : F (hessMatrix (angular a h) x) = 0 := by
    rw [angular_radial a hh x hx]
    exact hz _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton Bmatrix)))
  constructor
  · intro hu
    rw [← hp]
    apply elliptic_contact hf hc hs
    filter_upwards [hu] with y hy
    simp only [Pi.sub_apply, ht, sub_self]
    exact sub_nonneg.mpr hy
  · intro hu
    rw [← hp]
    apply elliptic_contact hf hs hc
    filter_upwards [hu] with y hy
    simp only [Pi.sub_apply, ht, sub_self]
    exact sub_nonneg.mpr hy

end FourDimensions.Internal
end
end

