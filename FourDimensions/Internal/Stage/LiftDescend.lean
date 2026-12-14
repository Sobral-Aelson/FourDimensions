module

public import FourDimensions.Internal.Stage.LiftHessian
public import FourDimensions.Statements.Field2

/-! # The two quotient operators on the full spaces of C² fields -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

section
variable {Q : Type*} {p : Punctured → Q} {ε : ℝ}
variable {h : Q → ℝ} {k : WithTop ℕ∞}

/-- Regularity of the angular profile on nonzero spatial vectors. -/
theorem angularLift_regular (a : Param) (hp : angularFibers p)
    (hs : ∀ x ≠ 0, ContDiffAt ℝ k (liftScalar p h) x) :
    ∀ x ≠ 0, ContDiffAt ℝ k (angular a (angularLift p h)) x := by
  intro x hx
  have hn : ContDiffAt ℝ k (fun y : Rn 4 => ‖y‖) x := contDiffAt_id.norm ℝ hx
  have hb : ContDiffAt ℝ k (fun y => a.val * B y * Real.log ‖y‖) x :=
    (contDiffAt_const.mul cross_terms_smooth.1.contDiffAt).mul (hn.log (norm_ne_zero_iff.mpr hx))
  apply (((hn.pow 2).mul (hs x hx)).add hb).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  let z : Punctured := ⟨y,hy⟩
  change angular a (angularLift p h) z.val = ‖z.val‖ ^ 2 * liftScalar p h z.val +
    a.val * B z.val * Real.log ‖z.val‖
  rw [angularLift_value a hp h z, liftScalar_value]

/-- Regularity of the physical wave on nonzero spatial vectors. -/
theorem periodicLiftField_regular (he : 0 < ε) (hp : periodicFibers ε p)
    (hs : ∀ x ≠ 0, ContDiffAt ℝ k (liftScalar p h) x) :
    ∀ x ≠ 0, ContDiffAt ℝ k (phaseWave ε (periodicLiftField ε p h) 0) x := by
  intro x hx
  have hn : ContDiffAt ℝ k (fun y : Rn 4 => ‖y‖) x := contDiffAt_id.norm ℝ hx
  apply ((hn.pow 2).mul (hs x hx)).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  let z : Punctured := ⟨y,hy⟩
  change phaseWave ε (periodicLiftField ε p h) 0 z.val = ‖z.val‖ ^ 2 * liftScalar p h z.val
  rw [periodicLiftField_value he hp h z, liftScalar_value]

end

variable {Q : Type} [MetricSpace Q] {p : Punctured → Q} {ε : ℝ}

/-- One operator on all C² fields on the projective quotient, with its
values fixed simultaneously at all unit representatives. -/
theorem angular_descend [ChartedSpace (Rn 3) Q] [IsManifold 𝓘(ℝ, Rn 3) ∞ Q]
    (a : Param) (hp : angularFibers p)
    (hs : ∀ h : Field2 3 Q, ∀ x ≠ 0, ContDiffAt ℝ 2 (liftScalar p h.val) x) :
    ∃ H : Field2 3 Q → Q → Sym, ∀ h (x : Sphere),
      H h (p (unitPoint x)) = hessMatrix (angular a (angularLift p h.val)) x.val := by
  let j := fun x : Sphere => p (unitPoint x)
  let g := fun (h : Field2 3 Q) (x : Sphere) =>
    hessMatrix (angular a (angularLift p h.val)) x.val
  have hf (h : Field2 3 Q) : Function.FactorsThrough (g h) j :=
    fun x y => angularLift_hessian a hp h.val (angularLift_regular a hp (hs h)) x y
  choose H hH using fun h => (Function.factorsThrough_iff (g h)).mp (hf h)
  exact ⟨H, fun h x => (congrFun (hH h) x).symm⟩

/-- One operator on all C² fields on the product quotient. Every spatial
representative gives the same matrix at the corresponding phase and line. -/
theorem periodic_descend [ChartedSpace (Rn 4) Q] [IsManifold 𝓘(ℝ, Rn 4) ∞ Q]
    (he : 0 < ε) (hp : periodicFibers ε p)
    (hs : ∀ h : Field2 4 Q, ∀ x ≠ 0, ContDiffAt ℝ 2 (liftScalar p h.val) x) :
    ∃ H : Field2 4 Q → Q → Sym, ∀ h (x : Punctured),
      H h (p x) = hessMatrix (phaseWave ε (periodicLiftField ε p h.val) 0) x.val := by
  let g := fun (h : Field2 4 Q) (x : Punctured) =>
    hessMatrix (phaseWave ε (periodicLiftField ε p h.val) 0) x.val
  have hf (h : Field2 4 Q) : Function.FactorsThrough (g h) p :=
    fun x y => periodicLiftField_hessian he hp h.val (periodicLiftField_regular he hp (hs h)) x y
  choose H hH using fun h => (Function.factorsThrough_iff (g h)).mp (hf h)
  exact ⟨H, fun h x => (congrFun (hH h) x).symm⟩

end FourDimensions.Internal
end
end
