module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The Banach space of bounded Hölder functions -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open scoped ENNReal

/-- One bounded array stores values and normalized pairwise differences.
Both sorts of entries use the same norm on the target. -/
abbrev HolderArray (X E : Type*) [NormedAddCommGroup E] :=
  ↥(lp (fun _ : X ⊕ X × X => E) ∞)

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compatibility of the two arrays is a closed system of linear equations.
In particular the difference array vanishes on the diagonal. -/
@[expose] def holderGraph (α : Ioo (0 : ℝ) 1) (X E : Type*) [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (HolderArray X E) where
  carrier := {u | ∀ x y, u (.inr (x,y)) =
    (dist x y ^ α.val)⁻¹ • (u (.inl x) - u (.inl y))}
  add_mem' := by
    intro u v hu hv x y
    change u _ + v _ = _ • (u _ + v _ - (u _ + v _))
    rw [hu, hv, ← smul_add, add_sub_add_comm]
  zero_mem' := by
    intro x y
    change (0 : E) = _ • (0 - 0 : E)
    simp
  smul_mem' := by
    intro c u hu x y
    change c • u _ = _ • (c • u _ - c • u _)
    rw [hu, ← smul_sub, smul_comm]

/-- The Hölder norm is the maximum of the two suprema. -/
abbrev HolderSpace (α : Ioo (0 : ℝ) 1) (X E : Type*) [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] := ↥(holderGraph α X E)

variable {α : Ioo (0 : ℝ) 1}

theorem holderGraph_closed (α : Ioo (0 : ℝ) 1) (X E : Type*) [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsClosed (holderGraph α X E : Set (HolderArray X E)) := by
  let ev := lp.evalCLM ℝ (fun _ : X ⊕ X × X => E) ∞
  change IsClosed {u : HolderArray X E | ∀ x y, ev (.inr (x,y)) u =
    (dist x y ^ α.val)⁻¹ • (ev (.inl x) u - ev (.inl y) u)}
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (ev (.inr (x,y))).continuous
      (continuous_const.smul ((ev (.inl x)).continuous.sub (ev (.inl y)).continuous))

instance holderGraph_complete [CompleteSpace E] : CompleteSpace (HolderSpace α X E) :=
  (holderGraph_closed α X E).completeSpace_coe

/-- Evaluations are bounded linear maps with norm at most one. -/
@[expose] def holderEval (α : Ioo (0 : ℝ) 1) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : X) : HolderSpace α X E →L[ℝ] E :=
  (lp.evalCLM ℝ (fun _ : X ⊕ X × X => E) ∞ (.inl x)).comp (holderGraph α X E).subtypeL

theorem holderEval_bound (u : HolderSpace α X E) (x : X) :
    ‖holderEval α E x u‖ ≤ ‖u‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero u.val (.inl x)

theorem holderEval_sub (u : HolderSpace α X E) (x y : X) :
    ‖holderEval α E x u - holderEval α E y u‖ ≤ ‖u‖ * dist x y ^ α.val := by
  by_cases he : x = y
  · rw [he, sub_self, norm_zero]
    positivity
  have hp := Real.rpow_pos_of_pos (dist_pos.mpr he) α.val
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero u.val (.inr (x,y))
  rw [u.property x y, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_eq_div] at h
  exact (div_le_iff₀ hp).mp h

theorem holderEval_ext {u v : HolderSpace α X E}
    (he : ∀ x, holderEval α E x u = holderEval α E x v) : u = v := by
  apply Subtype.ext
  apply lp.ext
  funext i
  cases i with
  | inl x => exact he x
  | inr p =>
    obtain ⟨x,y⟩ := p
    change u.val (.inr (x,y)) = v.val (.inr (x,y))
    rw [u.property, v.property]
    exact congrArg ((dist x y ^ α.val)⁻¹ • ·) (congrArg₂ (· - ·) (he x) (he y))

/-- Membership and the closed norm ball are characterized by the two
ordinary Hölder inequalities, with no chart or smoothness restrictions. -/
theorem holderSpace_ball (f : X → E) {C : ℝ} (hc : 0 ≤ C) :
    (∃ u : HolderSpace α X E, ‖u‖ ≤ C ∧ ∀ x, holderEval α E x u = f x) ↔
      (∀ x, ‖f x‖ ≤ C) ∧ (∀ x y, ‖f x - f y‖ ≤ C * dist x y ^ α.val) := by
  constructor
  · rintro ⟨u,hu,he⟩
    refine ⟨fun x => ?_, fun x y => ?_⟩
    · rw [← he]
      exact (holderEval_bound u x).trans hu
    · rw [← he, ← he]
      exact (holderEval_sub u x y).trans (mul_le_mul_of_nonneg_right hu (by positivity))
  rintro ⟨hb,hd⟩
  let g : X ⊕ X × X → E := Sum.elim f
    (fun p => (dist p.1 p.2 ^ α.val)⁻¹ • (f p.1 - f p.2))
  have hg : ∀ i, ‖g i‖ ≤ C := by
    rintro (x | ⟨x,y⟩)
    · exact hb x
    change ‖(dist x y ^ α.val)⁻¹ • (f x - f y)‖ ≤ _
    by_cases h : x = y
    · simpa [h] using hc
    have hp := Real.rpow_pos_of_pos (dist_pos.mpr h) α.val
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_eq_div]
    exact (div_le_iff₀ hp).mpr (hd x y)
  have hm : Memℓp g ∞ := memℓp_infty ⟨C, forall_mem_range.mpr hg⟩
  let a : HolderArray X E := ⟨g,hm⟩
  exact ⟨⟨a,fun _ _ => rfl⟩, lp.norm_le_of_forall_le (f := a) hc hg, fun _ => rfl⟩

end FourDimensions.Internal
end
end

