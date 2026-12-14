module

public import FourDimensions.Internal.Application.Annulus
public import FourDimensions.Internal.Application.Angular

/-! # Logarithmically periodic perturbations on the phase circle -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

/-- Lift the perturbed angular profile at a given phase. The physical
function uses initial phase zero. -/
@[expose] def phaseWave (ε : ℝ) (h : Real.Angle → Sphere → ℝ) (t : Real.Angle)
    (x : Rn 4) : ℝ := by
  classical
  exact if hx : x = 0 then 0 else
    ‖x‖ ^ 2 * h (t + (↑(ε * Real.log ‖x‖) : Real.Angle)) (direction x hx)

variable {ε : ℝ} (h : Real.Angle → Sphere → ℝ)

theorem wave_zero (ε : ℝ) (t : Real.Angle) : phaseWave ε h t 0 = 0 := by simp [phaseWave]

theorem wave_dilate (ε : ℝ) {r : ℝ} (hr : 0 < r) (x : Rn 4) :
    phaseWave ε h 0 (r • x) = r ^ 2 * phaseWave ε h ↑(ε * Real.log r) x := by
  by_cases hx : x = 0
  · simp [hx,wave_zero]
  simp only [phaseWave, dite_eq_right hx, dite_eq_right (smul_ne_zero hr.ne' hx),
    direction_pos_smul hx hr, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hx), mul_add,
    Real.Angle.coe_add, zero_add, mul_pow, mul_assoc]

theorem wave_on_sphere (ε : ℝ) (t : Real.Angle) (x : Sphere) :
    phaseWave ε h t x.val = h t x := by
  have he : direction x.val (unitPoint x).property = x := by
    apply Subtype.ext
    change ‖x.val‖⁻¹ • x.val = x.val
    rw [x.property, inv_one, one_smul]
  have hx : x.val ≠ 0 := (unitPoint x).property
  simp [phaseWave, hx, he, x.property]

/-- Every point has a rescaling with phase in the principal interval. -/
theorem wave_scales (he : 0 < ε) :
    annularScales (phaseWave ε h 0) (Real.exp (-Real.pi / ε)) (Real.exp (Real.pi / ε)) := by
  refine ⟨Real.exp_pos _,fun x hx => ?_⟩
  let t : Real.Angle := ↑(ε * Real.log ‖x‖)
  let r := Real.exp (t.toReal / ε - Real.log ‖x‖)
  have hr : 0 < r := Real.exp_pos _
  have hp : (↑(ε * Real.log r) : Real.Angle) = 0 := by
    unfold r
    rw [Real.log_exp, mul_sub, mul_div_cancel₀ _ he.ne', Real.Angle.coe_sub,
      Real.Angle.coe_toReal]
    exact sub_self t
  have hn : ‖r • x‖ = Real.exp (t.toReal / ε) := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    unfold r
    rw [Real.exp_sub, Real.exp_log (norm_pos_iff.mpr hx), div_mul_cancel₀ _
      (norm_ne_zero_iff.mpr hx)]
  obtain ⟨hl,hu⟩ := abs_le.mp (Real.Angle.abs_toReal_le_pi t)
  refine ⟨r,hr,fun y => ?_, ?_, ?_⟩
  · rw [wave_dilate h ε hr, hp]
  · rw [hn]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hl he.le)
  · rw [hn]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hu he.le)

/-- The exact Hessian equation after converting the radius to a phase. -/
theorem wave_hessian (ε : ℝ)
    (hs : ∀ t, ∀ x ≠ 0, ContDiffAt ℝ ∞ (phaseWave ε h t) x)
    (x : Rn 4) (hx : x ≠ 0) :
    hessMatrix (phaseWave ε h 0) x =
      hessMatrix (phaseWave ε h ↑(ε * Real.log ‖x‖)) (direction x hx).val := by
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let y := direction x hx
  have he : r • y.val = x := smul_inv_smul₀ hr.ne' _
  let f := phaseWave ε h 0
  let g := phaseWave ε h ↑(ε * Real.log r)
  let T := r • ContinuousLinearMap.id ℝ (Rn 4)
  have hf : ContDiffAt ℝ 2 f x := (hs _ x hx).of_le (by simp)
  have hg : ContDiffAt ℝ 2 g y.val := (hs _ _ (unitPoint y).property).of_le (by simp)
  have hu : f ∘ T = (fun w => r ^ 2 * g w + 0 * B w) := by
    funext w
    exact (wave_dilate h ε hr w).trans (by rw [zero_mul, add_zero])
  apply sym_eq_of_form
  intro v
  rw [← (hessMatrix_spec hf).2.2, ← (hessMatrix_spec hg).2.2]
  have hf' : ContDiffAt ℝ 2 f (T y.val) := by
    change ContDiffAt ℝ 2 f (r • y.val)
    rwa [he]
  have hd := diagH_comp (f := f) T y.val v hf'
  rw [hu, diagH_linear hg cross_terms_smooth.1.contDiffAt, zero_mul, add_zero] at hd
  change _ = fderiv ℝ (fderiv ℝ f) (r • y.val) (r • v) (r • v) at hd
  rw [he] at hd
  simp only [map_smul, smul_apply, smul_eq_mul, diagH] at hd
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  rw [sq,mul_assoc, mul_assoc]
  rw [sq, mul_assoc] at hd
  exact hd.symm

end FourDimensions.Internal
end
end

