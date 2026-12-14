module

public import FourDimensions.Internal.Stage.LiftAngular

/-! # Phase lifts and descent in the periodic application -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {Q : Type*} {p : Punctured → Q} {ε : ℝ}

/-- The radial phase and projective direction identify the quotient
fibers, independently of the choice of a real phase representative. -/
def periodicFibers (ε : ℝ) (p : Punctured → Q) : Prop :=
  ∀ x y, p x = p y ↔ (↑(periodicArg ε x) : Real.Angle) = ↑(periodicArg ε y) ∧
    ((periodicDir x).val = (periodicDir y).val ∨
      (periodicDir x).val = -(periodicDir y).val)

/-- A point of the punctured space with the prescribed phase and direction. -/
def phaseSample (ε t : ℝ) (x : Sphere) : Punctured :=
  ⟨periodicPoint ε t x, periodicPoint_ne_zero ε t x⟩

theorem phaseSample_arg (he : 0 < ε) (t : ℝ) (x : Sphere) :
    periodicArg ε (phaseSample ε t x) = t := by
  change ε * Real.log ‖Real.exp (t / ε) • x.val‖ = t
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,x.property,mul_one,
    Real.log_exp,mul_div_cancel₀ _ he.ne']

theorem phaseSample_dir (ε t : ℝ) (x : Sphere) :
    periodicDir (phaseSample ε t x) = x :=
  (direction_pos_smul (unitPoint x).property (Real.exp_pos (t / ε))).trans
    (periodicDir_unit x)

/-- Pull a field on the quotient back to the product of the phase
circle and the sphere. The formula at any lift is independent of toReal. -/
def periodicLiftField (ε : ℝ) (p : Punctured → Q) (h : Q → ℝ)
    (t : Real.Angle) (x : Sphere) : ℝ :=
  h (p (phaseSample ε t.toReal x))

theorem periodicLiftField_coe (he : 0 < ε) (hp : periodicFibers ε p)
    (h : Q → ℝ) (t : ℝ) (x : Sphere) :
    periodicLiftField ε p h ↑t x = h (p (phaseSample ε t x)) := by
  apply congrArg h
  apply (hp _ _).mpr
  rw [phaseSample_arg he,phaseSample_arg he,Real.Angle.coe_toReal,
    phaseSample_dir,phaseSample_dir]
  exact ⟨rfl,Or.inl rfl⟩

theorem periodicLiftField_value (he : 0 < ε) (hp : periodicFibers ε p)
    (h : Q → ℝ) (x : Punctured) :
    phaseWave ε (periodicLiftField ε p h) 0 x.val = ‖x.val‖ ^ 2 * h (p x) := by
  have hs : phaseSample ε (periodicArg ε x) (periodicDir x) = x :=
    Subtype.ext (periodic_rep he x)
  rw [phaseWave, dite_eq_right x.property, zero_add]
  change ‖x.val‖ ^ 2 * periodicLiftField ε p h ↑(periodicArg ε x) (periodicDir x) = _
  rw [periodicLiftField_coe he hp,hs]

/-- An arbitrary initial phase corresponds to a fixed rescaling of the
spatial variable. Smoothness is required only off the origin. -/
theorem periodicLiftField_smooth (he : 0 < ε) (hp : periodicFibers ε p) {h : Q → ℝ}
    (hs : ∀ x ≠ 0, ContDiffAt ℝ ∞ (liftScalar p h) x) :
    ∀ t, ∀ x ≠ 0, ContDiffAt ℝ ∞ (phaseWave ε (periodicLiftField ε p h) t) x := by
  let v := periodicLiftField ε p h
  have hzero (x : Rn 4) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (phaseWave ε v 0) x := by
    have hn : ContDiffAt ℝ ∞ (fun y : Rn 4 => ‖y‖) x := contDiffAt_id.norm ℝ hx
    apply ((hn.pow 2).mul (hs x hx)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx] with y hy
    let z : Punctured := ⟨y,hy⟩
    change phaseWave ε (periodicLiftField ε p h) 0 z.val = ‖z.val‖ ^ 2 * liftScalar p h z.val
    rw [periodicLiftField_value he hp, liftScalar_value]
  intro t x hx
  let r := Real.exp (t.toReal / ε)
  have hr : 0 < r := Real.exp_pos _
  have ht : (↑(ε * Real.log r) : Real.Angle) = t := by
    unfold r
    rw [Real.log_exp,mul_div_cancel₀ _ he.ne',Real.Angle.coe_toReal]
  let T := r • ContinuousLinearMap.id ℝ (Rn 4)
  have hcomp := (hzero (T x) (smul_ne_zero hr.ne' hx)).comp x
    (T.contDiff.contDiffAt (n := ∞))
  have hv : phaseWave ε v t = (fun y => phaseWave ε v 0 (T y) / r ^ 2) := by
    funext y
    change phaseWave ε v t y = phaseWave ε v 0 (r • y) / r ^ 2
    rw [wave_dilate v ε hr,ht,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
  change ContDiffAt ℝ ∞ (phaseWave ε v t) x
  rw [hv]
  exact hcomp.div_const _

/-- Transfer between the physical Hessian and an arbitrary unit-phase
Hessian at the same point of the quotient. -/
theorem phaseSample_hessian (he : 0 < ε) {h : Real.Angle → Sphere → ℝ}
    (hs : ∀ t, ∀ x ≠ 0, ContDiffAt ℝ ∞ (phaseWave ε h t) x) (t : ℝ) (x : Sphere) :
    hessMatrix (phaseWave ε h 0) (phaseSample ε t x).val =
      hessMatrix (phaseWave ε h ↑t) x.val := by
  let y := phaseSample ε t x
  rw [wave_hessian h ε hs y.val y.property]
  change hessMatrix (phaseWave ε h ↑(periodicArg ε y)) (periodicDir y).val = _
  rw [phaseSample_arg he, phaseSample_dir]

/-- Descent of the unperturbed periodic profile. The entire angular base
on the phase circle is recovered at the same time as the physical function. -/
theorem exists_periodic_base (a : Param) (he : 0 < ε) (hp : periodicFibers ε p) :
    ∃ h₀ : Q → ℝ, (∀ x ≠ 0, ContDiffAt ℝ ∞ (liftScalar p h₀) x) ∧
      periodicLiftField ε p h₀ = waveBase a ε ∧
      phaseWave ε (periodicLiftField ε p h₀) 0 = periodicV a ε := by
  let g := fun x : Punctured => waveBase a ε ↑(periodicArg ε x) (periodicDir x)
  have hf : Function.FactorsThrough g p := by
    intro x y hxy
    obtain ⟨ht,hd⟩ := (hp _ _).mp hxy
    unfold g
    rw [ht]
    rcases hd with hd | hd
    · exact congrArg (waveBase a ε _) (Subtype.ext hd)
    · exact waveBase_even a ε _ _ _ hd
  obtain ⟨h₀,heq⟩ := (Function.factorsThrough_iff g).mp hf
  have hval (x : Punctured) : h₀ (p x) = waveBase a ε ↑(periodicArg ε x) (periodicDir x) :=
    (congrFun heq x).symm
  have hl : periodicLiftField ε p h₀ = waveBase a ε := by
    funext t x
    rw [periodicLiftField, hval, phaseSample_arg he, phaseSample_dir, Real.Angle.coe_toReal]
  have hv : phaseWave ε (periodicLiftField ε p h₀) 0 = periodicV a ε := by
    rw [hl, phaseWave_base_zero]
  refine ⟨h₀,liftScalar_smooth_of_weight (periodicV_smooth a ε) ?_, hl, hv⟩
  intro x
  rw [← hv, periodicLiftField_value he hp]

end FourDimensions.Internal
end
end
