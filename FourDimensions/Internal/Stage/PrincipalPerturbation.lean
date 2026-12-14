module

public import FourDimensions.Internal.Stage.FrozenInverse
public import FourDimensions.Internal.Stage.HolderCorrection

/-! # Perturbing the principal form in the full Hölder norm -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff NNReal

namespace FourDimensions.Internal

variable {n : ℕ} {α : Ioo (0 : ℝ) 1}
attribute [local instance] arrayModule holderModule


local instance hessGroup (n : ℕ) : NormedAddCommGroup (HessOp n) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := Rn n →L[ℝ] Rn n →L[ℝ] ℝ) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ)
local instance hessSpace (n : ℕ) : NormedSpace ℝ (HessOp n) :=
  ContinuousLinearMap.toNormedSpace (E := Rn n →L[ℝ] Rn n →L[ℝ] ℝ) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

theorem hess_bound (A : HessOp n) (B : Rn n →L[ℝ] Rn n →L[ℝ] ℝ) :
    ‖A B‖ ≤ ‖A‖ * ‖B‖ :=
  ContinuousLinearMap.le_opNorm (E := Rn n →L[ℝ] Rn n →L[ℝ] ℝ)
    (F := ℝ) (σ₁₂ := RingHom.id ℝ) A B

/-- The two terms in the variation of a contraction are kept separate. -/
theorem op_difference_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B : V →L[ℝ] ℝ) (u v : V) :
    ‖A u - B v‖ ≤ ‖A‖ * ‖u - v‖ + ‖A - B‖ * ‖v‖ := by
  have h : A u - B v = A (u-v) + (A-B) v := by rw [map_sub,sub_apply]; abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) ((A-B).le_opNorm _))

/-- The solution operator for a principal field can be reused under
a sufficiently small perturbation. The threshold does not depend on κ. -/
theorem ShiftFamily.perturb {L : Rn n → HessOp n} {K : ℝ}
    (hK : 0 ≤ K) (hs : ShiftFamily α L K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Rn n → HessOp n, (∀ x, ‖B x‖ ≤ δ) →
      (∀ x y, ‖B x - B y‖ ≤ δ * dist x y ^ α.val) →
      ShiftFamily α (fun x => L x - B x) (2 * K) := by
  let δ := 1 / (4 * (K + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hm : 2 * (δ * K) ≤ ((1/2 : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    unfold δ
    field_simp
    linarith
  refine ⟨δ,hδ,fun B hB hB' κ hk => ?_⟩
  obtain ⟨R,hsub,hR⟩ := hs κ hk
  let J (w : HolderSpace α (Rn n) ℝ) := fderiv ℝ (fderiv ℝ (R w))
  let e := fun w x => B x (J w x)
  have he (w z x) : e (w-z) x = e w x - e z x := by
    unfold e J
    rw [hsub,diff_hessian (hR w).1 (hR z).1,map_sub (B x)]
  have herr : HolderError (1/2) e := by
    apply HolderError.of_sub he
    · intro w x
      refine (hess_bound (B x) (J w x)).trans ?_
      refine (mul_le_mul (hB x) ((hR w).2.1.2.2.2.1 x)
        (norm_nonneg (J w x)) hδ.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hδ.le hK]) (norm_nonneg _)
    · intro w x y
      have hjet := (hR w).2.1.2.2.2
      refine (op_difference_bound (V := Rn n →L[ℝ] Rn n →L[ℝ] ℝ) (B x) (B y) (J w x) (J w y)).trans ?_
      refine (add_le_add (mul_le_mul (hB x) (hjet.2 x y)
        (norm_nonneg (J w x - J w y)) hδ.le)
        (mul_le_mul (hB' x y) (hjet.1 y) (norm_nonneg (J w y)) (by positivity))).trans ?_
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm (norm_nonneg w)) (by positivity))
      exact le_of_eq (by ring)
  obtain ⟨S,hS,hbound,hfix⟩ := correct_holder_error he herr
  refine ⟨R ∘ S,fun w z => ?_,fun w => ⟨(hR (S w)).1,?_,fun x => ?_⟩⟩
  · simp only [Function.comp_apply,hS,hsub]
  · apply (hR (S w)).2.1.mono (zero_le_one.trans hk)
    rw [mul_comm 2 K,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound w) hK
  · change L x (J (S w) x) - B x (J (S w) x) - κ * R (S w) x = _
    rw [sub_right_comm,← hfix]
    exact congrArg (· - e (S w) x) ((hR (S w)).2.2 x)

end FourDimensions.Internal
end
end
