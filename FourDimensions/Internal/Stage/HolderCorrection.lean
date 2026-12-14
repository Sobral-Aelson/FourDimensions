module

public import FourDimensions.Internal.Stage.ApproximateShift

/-! # Quantitative correction of an additive residual -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff NNReal

namespace FourDimensions.Internal

variable {X : Type*} [MetricSpace X] {α : Ioo (0 : ℝ) 1}
attribute [local instance] arrayModule holderModule


/-- Correcting a half-contraction costs at most a factor two and
preserves subtraction. The estimates concern both Hölder coordinates. -/
theorem correct_holder_error {e : HolderSpace α X ℝ → X → ℝ}
    (hsub : ∀ w z x, e (w-z) x = e w x - e z x)
    (he : HolderError (1/2) e) :
    ∃ S : HolderSpace α X ℝ → HolderSpace α X ℝ,
      (∀ w z, S (w-z) = S w - S z) ∧ (∀ w, ‖S w‖ ≤ 2 * ‖w‖) ∧
      ∀ w x, holderEval α ℝ x (S w) - e (S w) x = holderEval α ℝ x w := by
  obtain ⟨E,hE,hEv⟩ := he.contracting (by norm_num)
  have hEsub (w z) : E (w-z) = E w - E z := by
    apply holderEval_ext
    intro x
    rw [map_sub,hEv,hsub,hEv,hEv]
  have hE₀ : E 0 = 0 := holderEval_ext fun x => by rw [hEv,he.1,map_zero]
  have hb (w) : ‖E w‖ ≤ 1 / 2 * ‖w‖ := by
    have h := hE.dist_le_mul w 0
    simpa only [hE₀,dist_zero_right,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using h
  have hsol (v) : ∃ w, w - E w = v := holder_sub_surjective hE v
  choose S hS using hsol
  refine ⟨S,?_,?_,fun w x => ?_⟩
  · intro w z
    apply sub_eq_zero.mp
    have h : E (S (w-z) - (S w - S z)) = S (w-z) - (S w - S z) := by
      have h : S (w-z) - (S w - S z) - E (S (w-z) - (S w - S z)) = 0 := by
        rw [hEsub,hEsub,sub_sub_sub_comm,sub_sub_sub_comm (S w) _ _ _,hS,hS,hS,sub_self]
      exact (sub_eq_zero.mp h).symm
    have hh := hb (S (w-z) - (S w - S z))
    rw [h] at hh
    exact norm_le_zero_iff.mp (by linarith)
  · intro w
    have h := norm_sub_norm_le (S w) (E (S w))
    rw [hS] at h
    linarith [hb (S w)]
  · rw [← hEv,← map_sub,hS]

end FourDimensions.Internal
end
end
