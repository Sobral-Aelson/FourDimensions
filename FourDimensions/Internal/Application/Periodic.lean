module

public import FourDimensions.Internal.Application.Wave
public import FourDimensions.Internal.Rational.Algebra
public import FourDimensions.Internal.Viscosity.Punctured

/-! # Two persistent subsequential limits after the rational perturbation -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {ε : ℝ} {h : Real.Angle → Sphere → ℝ}

/-- At a fixed phase the radii differing by one full logarithmic period
yield the very same second-order quotient. -/
theorem wave_ray_limit (he : 0 < ε) (w : Sphere) (t : ℝ) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧
      ∀ n, phaseWave ε h 0 (r n • w.val) / r n ^ 2 = h ↑t w := by
  let c := Real.exp (-(2 * Real.pi) / ε)
  have hc : 0 < c := Real.exp_pos _
  have hc' : c < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (by positivity : 0 < 2 * Real.pi)) he)
  have hp : (↑(ε * Real.log c) : Real.Angle) = 0 := by
    unfold c
    rw [Real.log_exp, mul_div_cancel₀ _ he.ne', Real.Angle.coe_neg,
      Real.Angle.coe_two_pi, neg_zero]
  let s := Real.exp (t / ε)
  have hs : 0 < s := Real.exp_pos _
  have hper (n : ℕ) (x : Rn 4) :
      phaseWave ε h 0 ((c ^ n) • x) = (c ^ n) ^ 2 * phaseWave ε h 0 x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, wave_dilate h ε hc, hp, ih, mul_pow, mul_assoc]
  refine ⟨fun n => c ^ n * s, tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩, ?_⟩
  · simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').mul_const s
  · exact Eventually.of_forall fun n => mul_pos (pow_pos hc _) hs
  · intro n
    have ht : ε * Real.log s = t := by
      unfold s
      rw [Real.log_exp,mul_div_cancel₀ _ he.ne']
    rw [mul_smul, hper, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero n hc.ne')),
      wave_dilate h ε hs, ht, wave_on_sphere, mul_div_cancel_left₀ _ (pow_ne_zero _ hs.ne')]

/-- The strict tolerance is what keeps the two phase values distinct. -/
theorem separated_phases {a : ℝ} {h₀ : Real.Angle → Sphere → ℝ} (w : Sphere)
    (hd : h₀ 0 w - h₀ ↑Real.pi w = 2 * a / ε)
    (ht : ∀ t x, |h t x - h₀ t x| < a / ε) : h ↑Real.pi w < h 0 w := by
  have ha := (abs_lt.mp (ht 0 w)).1
  have hb := (abs_lt.mp (ht ↑Real.pi w)).2
  rw [mul_div_assoc] at hd
  linarith only [ha,hb,hd]

/-- The periodic conclusion of Theorem 1.3 once a smooth angular
solution with two distinct phases has been obtained. -/
theorem wave_solution (he : 0 < ε)
    (hs : ∀ t, ∀ x ≠ 0, ContDiffAt ℝ ∞ (phaseWave ε h t) x)
    (w : Sphere) (hw : h ↑Real.pi w < h 0 w)
    {F : Sym → ℝ} (hel : elliptic F) (hr : rational_no_poles F) (h0 : F 0 = 0)
    (hz : ∀ t, ∀ x : Sphere, F (hessMatrix (phaseWave ε h t) x.val) = 0) :
    ∃ (G : Sym → ℝ) (v : Rn 4 → ℝ), elliptic G ∧ ContDiff ℝ ∞ G ∧
      rational_no_poles G ∧ G 0 = 0 ∧ viscosity G v ∧
      ContDiffOn ℝ ∞ v {x | x ≠ 0} ∧ lip_gradient v univ ∧
      ¬ DifferentiableAt ℝ (fderiv ℝ v) 0 := by
  have hf := rational_smooth hr
  have hl := annular_lip (wave_scales h he) (wave_zero h ε 0) (hs 0)
  have hd : Differentiable ℝ (phaseWave ε h 0) := fun x => hl.1 _ (mem_univ x)
  have hd0 := annular_zero_deriv (wave_scales h he) (wave_zero h ε 0)
    (fun x hx => (hs 0 x hx).continuousAt)
  refine ⟨F,phaseWave ε h 0,hel,hf,hr,h0,?_,fun x hx => (hs 0 x hx).contDiffWithinAt,hl,?_⟩
  · refine viscosity_of_punctured hf.continuous hel hd
      (fun x hx => (hs 0 x hx).of_le (by simp)) ?_
    intro x hx
    refine ⟨_,hessMatrix_spec ((hs 0 x hx).of_le (by simp)),?_⟩
    rw [wave_hessian h ε hs x hx]
    exact hz _ _
  · intro h2
    have hu := second_ray_limit hd (wave_zero h ε 0) hd0.fderiv h2 w.val
    have hh (t : ℝ) : h ↑t w = diagH (phaseWave ε h 0) 0 w.val / 2 := by
      obtain ⟨r,ht,heq⟩ := wave_ray_limit (h := h) he w t
      exact tendsto_nhds_unique tendsto_const_nhds
        ((hu.comp ht).congr (fun n => heq n))
    have hzero := hh 0
    rw [Real.Angle.coe_zero] at hzero
    exact hw.ne ((hh Real.pi).trans hzero.symm)

end FourDimensions.Internal
end
end

