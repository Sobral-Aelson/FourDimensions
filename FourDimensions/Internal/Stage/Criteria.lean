module

public import FourDimensions.Internal.Stage.LiftAngular
public import FourDimensions.Internal.Log.Separation

/-! # Separation on the two quotients in Theorem 1.3

Pullback of the quotient distance to representatives preserves the
separation constant and both strict comparisons with the zero matrix.
-/

public section
noncomputable section
set_option autoImplicit false
namespace FourDimensions.Internal

private theorem criterion_of_pullback {X Y : Type*} [MetricSpace X]
    {W : Submodule ℝ Sym} {J : X → Sym} {p : Y → X} {H : Y → Sym} {d : Y → Y → ℝ}
    (hw : ∀ Z ∈ W, tr Z = 0) (hs : Function.Surjective p)
    (hd : ∀ x y, dist (p x) (p y) = d x y) (hj : ∀ x, J (p x) = H x)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ x y, C * d x y ≤ supportMax W (H x - H y))
    (hz : ∀ x, 0 < supportMax W (H x) ∧ 0 < supportMax W (-H x)) :
    criterion W J := by
  obtain ⟨C,hC,hl⟩ := hb
  refine ⟨C,hC,?_,?_⟩
  · intro u v
    obtain ⟨x,rfl⟩ := hs u
    obtain ⟨y,rfl⟩ := hs v
    rw [hd,hj,hj]
    exact ⟨_,support_attained W hw _,hl x y⟩
  · intro u
    obtain ⟨x,rfl⟩ := hs u
    rw [hj]
    exact ⟨_,_,support_attained W hw _,(hz x).1,support_attained W hw _,(hz x).2⟩

/-- The logarithmic criterion on the projective quotient. Each class
has a representative on the unit sphere by radial normalization. -/
theorem angular_criterion {X : Type*} [MetricSpace X] {p : Punctured → X} {J : X → Sym}
    (a : Param) {c : ℝ} (hc : 0 < c) (h : HessianEstimate a c)
    (hp : angularFibers p) (hs : Function.Surjective p)
    (hd : ∀ x y : Sphere, dist (p (unitPoint x)) (p (unitPoint y)) = projectiveDist x y)
    (hj : ∀ x : Sphere, J (p (unitPoint x)) = logImage a x) : criterion Bspace J := by
  have hr : Function.Surjective (fun x : Sphere => p (unitPoint x)) := by
    intro u
    obtain ⟨z,rfl⟩ := hs u
    refine ⟨periodicDir z,(hp _ _).mpr (Or.inl ?_)⟩
    rw [periodicDir_unit]
  obtain ⟨hb,hz⟩ := log_separated a hc h
  exact criterion_of_pullback Bspace_trace hr hd hj hb hz

/-- Fix one positive frequency before choosing the quotient realization.
The entire phase and projective distance enters the pairwise estimate. -/
theorem periodic_criterion (a : Param) {c : ℝ} (hc : 0 < c) (h : HessianEstimate a c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (X : Type) [MetricSpace X] (p : Punctured → X),
      Function.Surjective p → (∀ x y, dist (p x) (p y) = periodicDist ε x y) →
      ∀ J : X → Sym, (∀ x, J (p x) = periodicImage a ε x) → criterion ⊥ J := by
  obtain ⟨ε₀,h₀,hsep⟩ := periodic_separated a hc h
  obtain ⟨hb,hz⟩ := hsep (ε₀ / 2) (half_pos h₀) (half_lt_self h₀)
  refine ⟨ε₀ / 2,half_pos h₀,?_⟩
  intro X _ p hs hd J hj
  apply criterion_of_pullback _ hs hd hj hb hz
  intro Z hZ
  rw [Submodule.mem_bot] at hZ
  rw [hZ,tr_zero]

end FourDimensions.Internal
end
end
