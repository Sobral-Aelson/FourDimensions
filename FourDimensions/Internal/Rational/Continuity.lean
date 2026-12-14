module

public import FourDimensions.Internal.Rational.Implicit

/-! # The method of continuity for a shifted elliptic operator -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A uniform a priori estimate controls the radius of the Neumann argument
even at a limit of invertible operators. -/
theorem invertible_near_estimate {A B : X →L[ℝ] Y} (hA : A.IsInvertible)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖x‖ ≤ C * ‖A x‖) (hB : C * ‖A - B‖ < 1) :
    B.IsInvertible := by
  obtain ⟨e,rfl⟩ := hA
  let D := (e.symm : Y →L[ℝ] X)
  have hd : ‖D‖ ≤ C := by
    apply D.opNorm_le_bound hC
    intro y
    simpa only [D, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
      using h (e.symm y)
  let U := D.comp ((e : X →L[ℝ] Y) - B)
  have hu : ‖U‖ < 1 := lt_of_le_of_lt
    ((D.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) hB
  obtain ⟨w,hw⟩ := isUnit_one_sub_of_norm_lt_one hu
  refine ⟨(ContinuousLinearEquiv.unitsEquiv ℝ X w).trans e, ?_⟩
  ext x
  change e ((w : X →L[ℝ] X) x) = B x
  rw [hw]
  change e (x - e.symm (e x - B x)) = B x
  rw [map_sub, ContinuousLinearEquiv.apply_symm_apply, sub_sub_cancel]

/-- The method of continuity in operator norm, with the starting
isomorphism and the pathwise a priori bound as separate inputs. -/
theorem invertible_path {J : Type*} [TopologicalSpace J] [PreconnectedSpace J]
    (A : J → X →L[ℝ] Y) (ha : Continuous A) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ t x, ‖x‖ ≤ C * ‖A t x‖) (s : J) (hs : (A s).IsInvertible) (t : J) :
    (A t).IsInvertible := by
  let S := {u | (A u).IsInvertible}
  have ho : IsOpen S := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage ha
  have hcl : IsClosed S := by
    apply isClosed_of_closure_subset
    intro u hu
    have hl : Continuous (fun v => C * ‖A v - A u‖) :=
      continuous_const.mul (ha.sub continuous_const).norm
    have hn : {v | C * ‖A v - A u‖ < 1} ∈ 𝓝 u :=
      (isOpen_lt hl continuous_const).mem_nhds (by simp)
    obtain ⟨v, hv, hi⟩ := mem_closure_iff_nhds.mp hu _ hn
    exact invertible_near_estimate hi hc (hb v) hv
  have hh : IsClopen S := ⟨hcl,ho⟩
  show t ∈ S
  rw [hh.eq_univ ⟨s,hs⟩]
  exact mem_univ t

/-- The shifted affine path used to pass from Δ − μI to L − μI.
The norms on X and Y may differ, so the inclusion is explicit. -/
theorem shifted_invertible (D L i : X →L[ℝ] Y) (μ : ℝ) (hd : (D - μ • i).IsInvertible)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖x‖ ≤ C * ‖((1 - t) • D + t • L - μ • i) x‖) :
    (L - μ • i).IsInvertible := by
  let A := fun t : unitInterval => (1 - t.val) • D + t.val • L - μ • i
  have ha : Continuous A := by unfold A; fun_prop
  have hs : (A 0).IsInvertible := by simpa [A] using hd
  have ht := invertible_path A ha hc (fun t => hb t t.property) 0 hs 1
  simpa [A] using ht

end FourDimensions.Internal
end
end

