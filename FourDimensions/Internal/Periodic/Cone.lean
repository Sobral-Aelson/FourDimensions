module

public import FourDimensions.Internal.Periodic.Bounds
public import FourDimensions.Internal.Periodic.Leading
public import FourDimensions.Internal.Periodic.Expansion

/-! # A transported cone test at the midpoint of two phases -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

/-- One constant works for moving the angle or the point of evaluation. -/
@[expose] def PhaseBound (a : Param) (L : ℝ) : Prop :=
  ∀ ε ∈ Icc (0:ℝ) 1, ∀ t s : ℝ, |t| ≤ 2 * Real.pi → |s| ≤ 2 * Real.pi →
    ∀ x y v : Rn 4, ‖x‖ = 1 → ‖y‖ = 1 → ‖v‖ = 1 →
    |regularH a ε t x v - regularH a ε s y v| ≤ L * (|t-s| + ‖x-y‖)

/-- Joint C¹ regularity gives this bound uniformly for all sufficiently small ε. -/
@[expose] def ErrorBound (a : Param) (ε δ : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ 2 * Real.pi → ∀ x y v : Rn 4, ‖x‖ = 1 → ‖y‖ = 1 → ‖v‖ = 1 →
    |(regularH a ε t x v - regularH a 0 t x v) -
      (regularH a ε t y v - regularH a 0 t y v)| ≤ δ * ‖x-y‖

private def act (t : ℝ) (x : Sphere) : Sphere :=
  ⟨turn t x.val, ((turn t).norm_map _).trans x.property⟩

private lemma act_dist (t : ℝ) (x y : Sphere)
    (hd : ‖x.val-y.val‖ ≤ ‖x.val+y.val‖) :
    projectiveDist (act t x) (act t y) = ‖x.val-y.val‖ := by
  dsimp only [projectiveDist, act]
  rw [← map_sub, ← map_add, (turn t).norm_map, (turn t).norm_map, min_eq_left hd]

private lemma test_at_phase {a : Param} {c : ℝ} (h : HessianEstimate a c)
    (m : ℝ) (x y : Sphere) (hd : ‖x.val-y.val‖ ≤ ‖x.val+y.val‖) :
    ∃ v : Rn 4, ‖v‖ = 1 ∧ B (turn m v) = 0 ∧
      c * a.val ^ (3/2:ℝ) * ‖x.val-y.val‖ ≤
        regularH a 0 m x.val v - regularH a 0 m y.val v := by
  obtain ⟨w, hw, hw', hg⟩ := (hessianEstimate_iff a c).mp h (act m x) (act m y)
  rw [act_dist m x y hd] at hg
  have he : vRegular a 0 = logProfile a := funext (vRegular_zero a)
  refine ⟨(turn m).symm w, ((turn m).symm.norm_map _).trans hw', ?_, ?_⟩
  · rw [(turn m).apply_symm_apply]
    exact hw
  · rw [regularH, regularH, he, (turn m).apply_symm_apply]
    exact hg

private lemma midpoint_le {t s R : ℝ} (ht : |t| ≤ R) (hs : |s| ≤ R) :
    |(t+s)/2| ≤ R ∧ |t-(t+s)/2| + |s-(t+s)/2| = |t-s| := by
  constructor
  · rw [abs_le] at *
    constructor <;> linarith
  · rw [show t-(t+s)/2 = (t-s)/2 by ring, show s-(t+s)/2 = -((t-s)/2) by ring,
      abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring

/-- On a cone test transported by the midpoint the entire singular quadratic
cancels. The angle error is Lipschitz and the spatial error uses the small slice. -/
theorem midpoint_test {a : Param} {c L ε δ : ℝ} (h : HessianEstimate a c)
    (hb : PhaseBound a L) (he : ErrorBound a ε δ) (hε : ε ∈ Ioc (0:ℝ) 1)
    (t s : ℝ) (ht : |t| ≤ 2 * Real.pi) (hs : |s| ≤ 2 * Real.pi)
    (x y : Sphere) (hd : ‖x.val-y.val‖ ≤ ‖x.val+y.val‖) :
    ∃ v : Rn 4, ‖v‖ = 1 ∧
      (c * a.val ^ (3/2:ℝ) - δ) * ‖x.val-y.val‖ - L * |t-s| ≤
        phaseH a ε t x.val v - phaseH a ε s y.val v := by
  obtain ⟨hm, hm'⟩ := midpoint_le ht hs
  let m := (t+s)/2
  obtain ⟨v, hv, hz, h₀⟩ := test_at_phase h m x y hd
  obtain ⟨ha, _⟩ := abs_le.mp (he m hm x.val y.val v x.property y.property hv)
  have hb' := hb ε ⟨hε.1.le,hε.2⟩
  have h₁ := (abs_le.mp (hb' t m ht hm x.val x.val v x.property x.property hv)).1
  have h₂ := (abs_le.mp (hb' s m hs hm y.val y.val v y.property y.property hv)).2
  rw [sub_self, norm_zero, add_zero] at h₁ h₂
  have hp : Y1 (turn t v) = Y1 (turn s v) :=
    sub_eq_zero.mp ((Y1_midpoint t s v).trans (by rw [show (t+s)/2 = m from rfl, hz, mul_zero]))
  refine ⟨v, hv, ?_⟩
  rw [phaseH_expansion a hε.1.ne' t x.val v (unitPoint x).property,
    phaseH_expansion a hε.1.ne' s y.val v (unitPoint y).property, hp, add_sub_add_left_eq_sub]
  change |t-m| + |s-m| = |t-s| at hm'
  rw [← hm']
  linarith only [h₀, ha, h₁, h₂]

end FourDimensions.Internal
end
end

