module

public import FourDimensions.Internal.Rational.KernelWord

/-! # Spherical parameter space and marked polynomials -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

open MeasureTheory Metric

variable {E Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The standard C³ Banach space on the sphere, with its rotation norm.
The evaluation map can be extended off the sphere by radial projection
and a cutoff. Only its first two derivatives in operator norm are used. -/
structure SphereModel (E Q : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  ev : E → Q →L[ℝ] ℝ
  regular : ContDiff ℝ 2 ev
  ext : ∀ q r, (∀ x, ‖x‖ = 1 → ev x q = ev x r) → q = r
  smooth : ∀ f : E → ℝ, ContDiff ℝ ∞ f → ∃ q, ∀ x, ‖x‖ = 1 → ev x q = f x
  norm : ∀ (q : Q) (f : E → ℝ), ContDiff ℝ ∞ f →
    (∀ x, ‖x‖ = 1 → ev x q = f x) → ∀ C : ℝ, 0 ≤ C → (‖q‖ ≤ C ↔ RotationBound 3 f C)

/-- A function space realization, with no polynomial or PDE assumptions. -/
def SphereCalculus (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∃ (Q : Type) (_ : NormedAddCommGroup Q) (_ : NormedSpace ℝ Q) (_ : CompleteSpace Q),
    Nonempty (SphereModel E Q)

variable {ι : Type*} [Fintype ι]

/-- The linear subspace of restrictions of polynomials vanishing at o. -/
def markedSpace (s : SphereModel E Q) (b : OrthonormalBasis ι ℝ E)
    (o : ↥(sphere (0 : E) 1)) : Submodule ℝ Q where
  carrier := {q | s.ev o.val q = 0 ∧ ∃ p : MvPolynomial ι ℝ, ∀ x : E, ‖x‖ = 1 →
    s.ev x q = MvPolynomial.eval (fun i => ⟪b i,x⟫) p}
  zero_mem' := ⟨map_zero _,0,fun _ _ => by simp⟩
  add_mem' := by
    rintro q r ⟨hq,p,hp⟩ ⟨hr,t,ht⟩
    exact ⟨by rw [map_add,hq,hr,add_zero],p+t,fun x hx => by rw [map_add,hp x hx,ht x hx,map_add]⟩
  smul_mem' := by
    rintro c q ⟨hq,p,hp⟩
    exact ⟨by rw [map_smul,hq,smul_zero],MvPolynomial.C c * p,fun x hx => by
      rw [map_smul,hp x hx,map_mul,MvPolynomial.eval_C,smul_eq_mul]⟩

end FourDimensions.Internal
end
end

