module

public import FourDimensions.Internal.Periodic.Data

/-! # Smooth dependence of the regular Hessian -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

theorem derivative_parameter {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → Rn 4 → F} {p : P} {x : Rn 4}
    {n : WithTop ℕ∞} (hf : ContDiffAt ℝ (n+1) (Function.uncurry f) (p,x)) :
    ContDiffAt ℝ n (Function.uncurry (fun y => fderiv ℝ (f y))) (p,x) := by
  have h : ContDiffAt ℝ (n+1) (Function.uncurry
      (fun y : P × Rn 4 => f y.1)) ((p,x),x) :=
    hf.comp (g := Function.uncurry f) ((p,x),x)
      (show ContDiffAt ℝ (n+1) (fun y : (P × Rn 4) × Rn 4 => (y.1.1,y.2))
        ((p,x),x) by fun_prop)
  exact h.fderiv (g := Prod.snd) contDiffAt_snd le_rfl

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

private theorem apply_pair {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {F : A → B → C} {p : D} {a : D → A} {b : D → B}
    (hf : ContDiffAt ℝ 1 (Function.uncurry F) (a p, b p))
    (ha : ContDiffAt ℝ 1 a p) (hb : ContDiffAt ℝ 1 b p) :
    ContDiffAt ℝ 1 (fun x => F (a x) (b x)) p :=
  hf.comp (g := Function.uncurry F) p (ha.prodMk hb)

private theorem diag_eval {f : ℝ → Rn 4 → ℝ} {ε : D → ℝ} {x v : D → Rn 4} {p : D}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (ε p,x p))
    (he : ContDiffAt ℝ 1 ε p) (h₁ : ContDiffAt ℝ 1 x p) (h₂ : ContDiffAt ℝ 1 v p) :
    ContDiffAt ℝ 1 (fun z => diagH (f (ε z)) (x z) (v z)) p := by
  have hd := derivative_parameter (f := fun r => fderiv ℝ (f r)) (n := 1)
    (derivative_parameter (f := f) (hf.of_le (by norm_num)))
  have hs := apply_pair (F := fun r => fderiv ℝ (fderiv ℝ (f r))) hd he h₁
  exact (hs.clm_apply h₂).clm_apply h₂

/-- Smooth dependence of the regular part including the rotated test vector. -/
theorem regularH_smooth (a : Param) {ε t : D → ℝ} {x v : D → Rn 4} {p : D}
    (hx : x p ≠ 0) (he : ContDiffAt ℝ 1 ε p) (ht : ContDiffAt ℝ 1 t p)
    (h₁ : ContDiffAt ℝ 1 x p) (h₂ : ContDiffAt ℝ 1 v p) :
    ContDiffAt ℝ 1 (fun z => regularH a (ε z) (t z) (x z) (v z)) p := by
  have ht' : ∀ y : ℝ × Rn 4, ContDiffAt ℝ 1
      (Function.uncurry fun t x => turn t x) y :=
    fun _ => (turn_smooth.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffAt
  have hr := apply_pair (F := fun t x => turn t x) (ht' _) ht h₁
  have hv := apply_pair (F := fun t x => turn t x) (ht' _) ht h₂
  exact diag_eval (f := vRegular a)
    (vRegular_smooth a _ _ ((map_ne_zero_iff _ (turn (t p)).injective).mpr hx)) he hr hv

end FourDimensions.Internal
end
end

