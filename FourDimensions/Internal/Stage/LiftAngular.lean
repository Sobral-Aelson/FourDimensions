module

public import FourDimensions.Internal.Application.Base

/-! # Directional lifts and descent in the logarithmic application -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {Q : Type*} {p : Punctured → Q}

/-- The scalar pullback on nonzero vectors. Its value at the origin
only gives a total domain for the ambient differential operators. -/
def liftScalar (p : Punctured → Q) (h : Q → ℝ) (x : Rn 4) : ℝ := by
  classical
  exact if hx : x = 0 then 0 else h (p ⟨x,hx⟩)

theorem liftScalar_value (p : Punctured → Q) (h : Q → ℝ) (x : Punctured) :
    liftScalar p h x.val = h (p x) := by
  simp only [liftScalar, dite_eq_right x.property]

/-- Dividing out the radial weight is smooth on the punctured space. -/
theorem liftScalar_smooth_of_weight {h : Q → ℝ} {f : Rn 4 → ℝ}
    (hf : ∀ x ≠ 0, ContDiffAt ℝ ∞ f x)
    (he : ∀ x : Punctured, f x.val = ‖x.val‖ ^ 2 * h (p x)) :
    ∀ x ≠ 0, ContDiffAt ℝ ∞ (liftScalar p h) x := by
  intro x hx
  have hn : ContDiffAt ℝ ∞ (fun y : Rn 4 => ‖y‖) x := contDiffAt_id.norm ℝ hx
  apply ((hf x hx).div (hn.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  let z : Punctured := ⟨y,hy⟩
  change liftScalar p h z.val = f z.val / ‖z.val‖ ^ 2
  rw [liftScalar_value, he, mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))]

/-- The quotient identifies precisely the two directions on a real line. -/
def angularFibers (p : Punctured → Q) : Prop :=
  ∀ x y, p x = p y ↔ (periodicDir x).val = (periodicDir y).val ∨
    (periodicDir x).val = -(periodicDir y).val

/-- Pull back a function on the projective quotient to the unit sphere. -/
def angularLift (p : Punctured → Q) (h : Q → ℝ) (x : Sphere) : ℝ :=
  h (p (unitPoint x))

theorem periodicDir_unit (x : Sphere) : periodicDir (unitPoint x) = x := by
  apply Subtype.ext
  change ‖x.val‖⁻¹ • x.val = x.val
  rw [x.property, inv_one, one_smul]

theorem angularLift_even (hp : angularFibers p) (h : Q → ℝ) (x : Sphere) :
    angularLift p h ⟨-x.val, by rw [norm_neg, x.property]⟩ = angularLift p h x := by
  apply congrArg h
  apply (hp _ _).mpr
  rw [periodicDir_unit, periodicDir_unit]
  exact Or.inr rfl

theorem angularLift_smooth {h : Q → ℝ}
    (hs : ∀ x ≠ 0, ContDiffAt ℝ ∞ (liftScalar p h) x) : smooth_sphere (angularLift p h) := by
  intro w
  exact ⟨{x | x ≠ 0}, liftScalar p h, isOpen_ne, (unitPoint w).property,
    fun x hx => (hs x hx).contDiffWithinAt, fun z _ => (liftScalar_value p h (unitPoint z)).symm⟩

theorem angularLift_value (a : Param) (hp : angularFibers p) (h : Q → ℝ) (x : Punctured) :
    angular a (angularLift p h) x.val = ‖x.val‖ ^ 2 * h (p x) +
      a.val * B x.val * Real.log ‖x.val‖ := by
  have he : p (unitPoint (direction x.val x.property)) = p x := by
    apply (hp _ _).mpr
    rw [periodicDir_unit]
    exact Or.inl rfl
  rw [angular_value a _ x.property, angularLift, he]

/-- Descent of Φₐ to the projective quotient. Its pullback recovers
the exact logarithmic profile at all points, including zero. -/
theorem exists_angular_base (a : Param) (hp : angularFibers p) :
    ∃ h₀ : Q → ℝ, (∀ x ≠ 0, ContDiffAt ℝ ∞ (liftScalar p h₀) x) ∧
      angular a (angularLift p h₀) = logProfile a := by
  let g := fun x : Punctured => phiTotal a (periodicDir x).val
  have hf : Function.FactorsThrough g p := by
    intro x y hxy
    rcases (hp _ _).mp hxy with he | he
    · exact congrArg (phiTotal a) he
    · unfold g
      rw [he, ← neg_one_smul ℝ (periodicDir y).val, phiTotal_smul]
      norm_num
  obtain ⟨h₀,he⟩ := (Function.factorsThrough_iff g).mp hf
  have hval (x : Punctured) : h₀ (p x) = phiTotal a (periodicDir x).val :=
    (congrFun he x).symm
  have hl : angularLift p h₀ = fun x => phi a (unitPoint x) := by
    funext x
    rw [angularLift,hval,periodicDir_unit]
    exact phiTotal_eq a (unitPoint x)
  refine ⟨h₀, liftScalar_smooth_of_weight (phiTotal_smooth a) ?_, hl ▸ angular_base a⟩
  intro x
  have hs : ‖x.val‖ • (periodicDir x).val = x.val :=
    smul_inv_smul₀ (norm_ne_zero_iff.mpr x.property) _
  rw [hval, ← phiTotal_smul, hs]

end FourDimensions.Internal
end
end
