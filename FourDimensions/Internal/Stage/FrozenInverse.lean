module

public import FourDimensions.Internal.Stage.FrozenSchauder
public import FourDimensions.Internal.Stage.ApproximateShift

/-! # Simultaneous choice of the bounded inverses for a principal form -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff NNReal

namespace FourDimensions.Internal

variable {n : ℕ} {α : Ioo (0 : ℝ) 1}
attribute [local instance] arrayModule holderModule


abbrev HessOp (n : ℕ) := (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) →L[ℝ] ℝ

/-- A family of solution operators that commute with subtraction,
with quantitative bounds for all data. -/
def ShiftFamily (α : Ioo (0 : ℝ) 1) (L : Rn n → HessOp n) (K : ℝ) : Prop :=
  ∀ κ : ℝ, 1 ≤ κ → ∃ R : HolderSpace α (Rn n) ℝ → Rn n → ℝ,
    (∀ w z, R (w-z) = R w - R z) ∧
    ∀ w, ContDiff ℝ 2 (R w) ∧ ScaledJetBounds α κ (K * ‖w‖) (R w) ∧
      ∀ x, L x (fderiv ℝ (fderiv ℝ (R w)) x) - κ * R w x = holderEval α ℝ x w

theorem holderEval_field_continuous (w : HolderSpace α (Rn n) ℝ) :
    Continuous (fun x => holderEval α ℝ x w) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine LocalPower.continuousAt (α := α) (f := fun x => holderEval α ℝ x w) (x := x)
    ⟨univ,univ_mem,‖w‖,norm_nonneg _,fun a _ b _ => ?_⟩
  rw [← dist_eq_norm a b]
  exact holderEval_sub w a b

theorem diff_hessian {u v : Rn n → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x : Rn n) :
    fderiv ℝ (fderiv ℝ (u-v)) x =
      fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x := by
  have he : fderiv ℝ (u-v) = fderiv ℝ u - fderiv ℝ v :=
    funext (fun z => fderiv_sub (hu.differentiable (by simp) z) (hv.differentiable (by simp) z))
  rw [he]
  exact fderiv_sub ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x)
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x)

/-- Uniqueness on bounded fields makes the chosen inverse additive. -/
theorem frozen_inverse (α : Ioo (0 : ℝ) 1) (a : Fin n → Fin n → ℝ)
    (ha : ∀ ζ : Rn n, ζ ≠ 0 → 0 < ∑ i, ∑ j, (ζ i * ζ j) * a i j) :
    ∃ K : ℝ, 0 ≤ K ∧ ShiftFamily α (fun _ => frozenTrace a) K := by
  have hs : FrozenSolvability α (frozenTrace a) := by
    rw [show ⇑(frozenTrace a) = _ from funext (frozenTrace_apply a)]
    exact frozen_solvability α a ha
  obtain ⟨K,hK,hsolve⟩ := hs
  refine ⟨K,hK,fun κ hk => ?_⟩
  have h (w : HolderSpace α (Rn n) ℝ) :=
    hsolve κ hk ‖w‖ (norm_nonneg _) _ (holderEval_field_continuous w)
      (holderEval_bound w) (holderEval_sub w)
  choose R hR using h
  refine ⟨R,?_,fun w => ⟨(hR w).1,(hR w).2.2,(hR w).2.1⟩⟩
  intro w z
  have hb (x) := (norm_sub_le (R w x) (R z x)).trans
    (add_le_add ((hR w).2.2.1 x) ((hR z).2.2.1 x))
  apply constant_shift_unique (v := R w - R z) (frozenTrace_nonpos ha) (hR (w-z)).1
    ((hR w).1.sub (hR z).1) (hR (w-z)).2.2.1 hb (zero_lt_one.trans_le hk)
  intro x
  rw [(hR (w-z)).2.1, map_sub, diff_hessian (hR w).1 (hR z).1, map_sub (frozenTrace a) _ _,Pi.sub_apply,
    ← (hR w).2.1 x, ← (hR z).2.1 x]
  ring

theorem ScaledJetBounds.mono {κ C D : ℝ} {f : Rn n → ℝ}
    (hb : ScaledJetBounds α κ C f) (hk : 0 ≤ κ) (h : C ≤ D) :
    ScaledJetBounds α κ D f := by
  obtain ⟨h₀,h₁,h₁',h₂,h₂'⟩ := hb
  have hm := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (1 / κ))
  exact ⟨fun x => (h₀ x).trans (div_le_div_of_nonneg_right h hk),
    fun x => (h₁ x).trans hm,fun x y => (h₁' x y).trans
      (mul_le_mul_of_nonneg_right hm (by positivity)),
    fun x => (h₂ x).trans h,fun x y => (h₂' x y).trans
      (mul_le_mul_of_nonneg_right h (by positivity))⟩

end FourDimensions.Internal
end
end
