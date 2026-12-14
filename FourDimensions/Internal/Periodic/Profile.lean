module

public import FourDimensions.Internal.Periodic.Rotations
public import FourDimensions.Internal.Estimate.Failure

/-! # The periodic solution and its regular part in §5

Removing the radial logarithm from the original profile gives a total
representative of Φ. Divided differences of sine and cosine then express
the periodic profile after removal of its singular quadratic term. The
resulting family is smooth even at zero frequency off the spatial origin.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

private lemma Y1_as_B (x : Rn 4) : Y1 x = B (turn (-(Real.pi / 2)) x) := by
  simp [B_turn]

/-- Regularity of the first Hopf coordinate at all orders. -/
theorem Y1_smooth {n : WithTop ℕ∞} : ContDiff ℝ n Y1 := by
  let T := (turn (-(Real.pi / 2))).toContinuousLinearEquiv.toContinuousLinearMap
  have h : Y1 = B ∘ T := funext Y1_as_B
  rw [h]
  exact cross_terms_smooth.1.comp T.contDiff

/-- The first Hopf coordinate is homogeneous of degree two. -/
theorem Y1_smul (c : ℝ) (x : Rn 4) : Y1 (c • x) = c ^ 2 * Y1 x := by
  rw [Y1_as_B, map_smul, B_smul, ← Y1_as_B]

/-- The diagonal Hessian of the first Hopf coordinate is twice that coordinate. -/
theorem diagH_Y1 (x v : Rn 4) : diagH Y1 x v = 2 * Y1 v := by
  let T := (turn (-(Real.pi / 2))).toContinuousLinearEquiv.toContinuousLinearMap
  have h : Y1 = B ∘ T := funext Y1_as_B
  rw [h, diagH_comp _ _ _ cross_terms_smooth.1.contDiffAt, diagH_B]
  rfl

/-- Total representative of the degree-two angular term, set to zero at the origin. -/
def phiTotal (a : Param) (x : Rn 4) := logProfile a x - a.val * B x * Real.log ‖x‖

/-- Agreement with the original angular term on its domain. -/
theorem phiTotal_eq (a : Param) (x : Punctured) : phiTotal a x.val = phi a x := by
  rw [phiTotal, logProfile, dite_eq_right x.property, add_sub_cancel_right]

/-- The chosen value for the degree-two angular term at zero. -/
theorem phiTotal_zero (a : Param) : phiTotal a 0 = 0 := by
  simp [phiTotal, logProfile]

/-- Exact degree-two homogeneity, also for negative and zero scalars. -/
theorem phiTotal_smul (a : Param) (r : ℝ) (x : Rn 4) :
    phiTotal a (r • x) = r ^ 2 * phiTotal a x := by
  by_cases hr : r = 0
  · simp [hr, phiTotal_zero]
  by_cases hx : x = 0
  · simp [hx, phiTotal_zero]
  rw [phiTotal, phiTotal, logProfile_smul a hr, B_smul, norm_smul, Real.norm_eq_abs,
    Real.log_mul (abs_ne_zero.mpr hr) (norm_ne_zero_iff.mpr hx)]
  ring

/-- Regularity of the homogeneous part away from the origin. -/
theorem phiTotal_smooth (a : Param) (x : Rn 4) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (phiTotal a) x := by
  have hl : ContDiffAt ℝ ∞ (fun y : Rn 4 => Real.log ‖y‖) x :=
    (contDiffAt_id.norm ℝ hx).log (norm_ne_zero_iff.mpr hx)
  exact (logProfile_smooth a x hx).sub
    ((contDiffAt_const.mul cross_terms_smooth.1.contDiffAt).mul hl)

/-- The periodic profile of §5, with rotation frequency ε. -/
def periodicV (a : Param) (ε : ℝ) (x : Rn 4) :=
  let y := turn (ε * Real.log ‖x‖) x
  a.val / ε * Y1 y + phiTotal a y

/-- The origin has the prescribed value at every frequency. -/
theorem periodicV_zero (a : Param) (ε : ℝ) : periodicV a ε 0 = 0 := by
  simp [periodicV, phiTotal_zero, Y1, xi, eta]

/-- The total representative satisfies the periodic formula exactly. -/
theorem periodicV_formula (a : Param) (ε : Ioi (0 : ℝ)) :
    periodic_formula a ε (periodicV a ε.val) := by
  refine ⟨periodicV_zero a ε.val, fun x => ?_⟩
  let t := ε.val * Real.log ‖x.val‖
  let y : Punctured := ⟨turn t x.val, mt (turn t).map_eq_zero_iff.mp x.property⟩
  refine ⟨y, rfl, ?_⟩
  rw [← phiTotal_eq]
  rfl

/-- Dilation rotates the argument of the profile by the logarithmic phase. -/
theorem periodicV_smul (a : Param) (ε : ℝ) {r : ℝ} (hr : 0 < r) (y : Rn 4) :
    periodicV a ε (r • y) = r ^ 2 * periodicV a ε (turn (ε * Real.log r) y) := by
  by_cases hy : y = 0
  · simp [hy, periodicV_zero]
  dsimp only [periodicV]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hy),
    mul_add, add_comm (ε * Real.log r), turn_add, map_smul, map_smul, Y1_smul,
    phiTotal_smul, LinearIsometryEquiv.norm_map]
  ring

/-- The periodic profile is even in the spatial argument. -/
theorem periodicV_even (a : Param) (ε : ℝ) (x : Rn 4) :
    periodicV a ε (-x) = periodicV a ε x := by
  dsimp only [periodicV]
  rw [norm_neg, map_neg, ← neg_one_smul ℝ (turn _ x), Y1_smul, phiTotal_smul]
  norm_num

private lemma twisted_smooth (ε : ℝ) (x : Rn 4) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Rn 4 => turn (p.1 * Real.log ‖p.2‖) p.2) (ε, x) := by
  have hl : ContDiffAt ℝ ∞ (fun p : ℝ × Rn 4 => Real.log ‖p.2‖) (ε, x) :=
    (contDiffAt_snd.norm ℝ hx).log (norm_ne_zero_iff.mpr hx)
  let g := fun p : ℝ × Rn 4 => (p.1 * Real.log ‖p.2‖, p.2)
  have hg : ContDiffAt ℝ ∞ g (ε,x) := (contDiffAt_fst.mul hl).prodMk contDiffAt_snd
  exact turn_smooth.contDiffAt.comp (f := g) (ε,x) hg

/-- Smoothness of the periodic profile off the origin for each fixed frequency. -/
theorem periodicV_smooth (a : Param) (ε : ℝ) (x : Rn 4) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (periodicV a ε) x := by
  have ht : ContDiffAt ℝ ∞ (fun y : Rn 4 => turn (ε * Real.log ‖y‖) y) x :=
    (twisted_smooth ε x hx).comp (f := fun y => (ε,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  have hy : turn (ε * Real.log ‖x‖) x ≠ 0 := mt (turn _).map_eq_zero_iff.mp hx
  exact (contDiffAt_const.mul (Y1_smooth.contDiffAt.comp x ht)).add
    ((phiTotal_smooth a _ hy).comp (f := fun y => turn (ε * Real.log ‖y‖) y) x ht)

/-- The smooth remainder after subtracting the order 1/ε quadratic term. -/
def vRegular (a : Param) (ε : ℝ) (x : Rn 4) :=
  let L := Real.log ‖x‖
  let t := ε * L
  a.val * L * (Y1 x * dslope Real.cos 0 t + B x * dslope Real.sin 0 t) +
    phiTotal a (turn t x)

/-- The zero-frequency remainder is exactly the logarithmic profile. -/
theorem vRegular_zero (a : Param) (x : Rn 4) : vRegular a 0 x = logProfile a x := by
  simp [vRegular, turn_zero, dslope_same, Real.deriv_sin, Real.deriv_cos, phiTotal]
  ring

/-- Exact decomposition of the periodic solution at every nonzero frequency. -/
theorem periodicV_eq_regular (a : Param) {ε : ℝ} (hε : ε ≠ 0) (x : Rn 4) :
    periodicV a ε x = a.val / ε * Y1 x + vRegular a ε x := by
  let t := ε * Real.log ‖x‖
  have hc := sub_smul_dslope Real.cos 0 t
  have hs := sub_smul_dslope Real.sin 0 t
  simp only [t, sub_zero, smul_eq_mul, Real.cos_zero, Real.sin_zero] at hc hs
  dsimp only [periodicV, vRegular]
  rw [Y1_turn, ← add_assoc, add_left_inj]
  field_simp
  linear_combination -a.val * Y1 x * hc - a.val * B x * hs

lemma smooth_dslope {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dslope f 0) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    obtain ⟨p, hp⟩ := ha
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  have h : ContDiffAt ℝ ∞ (fun s => (f s - f 0) / s) t :=
    (hf.contDiffAt.sub contDiffAt_const).div contDiffAt_id ht
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds ht] with s hs
  rw [dslope_of_ne f hs, slope_def_field, sub_zero]

/-- Joint smoothness of the remainder, including ε = 0, away from the spatial origin. -/
theorem vRegular_smooth (a : Param) (ε : ℝ) (x : Rn 4) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (vRegular a)) (ε, x) := by
  have hl : ContDiffAt ℝ ∞ (fun p : ℝ × Rn 4 => Real.log ‖p.2‖) (ε, x) :=
    (contDiffAt_snd.norm ℝ hx).log (norm_ne_zero_iff.mpr hx)
  have ht := contDiffAt_fst.mul hl
  have hc := (smooth_dslope Real.analyticAt_cos Real.contDiff_cos).contDiffAt.comp (ε,x) ht
  have hs := (smooth_dslope Real.analyticAt_sin Real.contDiff_sin).contDiffAt.comp (ε,x) ht
  have hY := (Y1_smooth (n := ∞)).contDiffAt.comp (ε,x) contDiffAt_snd
  have hB := (cross_terms_smooth (n := ∞)).1.contDiffAt.comp (ε,x) contDiffAt_snd
  have hy : turn (ε * Real.log ‖x‖) x ≠ 0 := mt (turn _).map_eq_zero_iff.mp hx
  have hφ := (phiTotal_smooth a _ hy).comp
    (f := fun p : ℝ × Rn 4 => turn (p.1 * Real.log ‖p.2‖) p.2) (ε,x) (twisted_smooth ε x hx)
  exact ((contDiffAt_const.mul hl).mul ((hY.mul hc).add (hB.mul hs))).add hφ

end FourDimensions.Internal
end
end
