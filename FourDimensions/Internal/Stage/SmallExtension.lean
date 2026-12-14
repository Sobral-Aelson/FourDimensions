module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small Hölder extension of a centered coefficient -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace FourDimensions.Internal

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]


/-- Radial truncation around the center has a scale-independent
Lipschitz bound. This argument uses only the real normed space laws. -/
theorem small_ball_retraction (x : E) {r : ℝ} (hr : 0 < r) :
    ∃ P : E → E, (∀ y ∈ ball x r, P y = y) ∧ (∀ y, dist (P y) x ≤ r) ∧
      ∀ y z, dist (P y) (P z) ≤ 2 * dist y z := by
  let m (y : E) := max (dist y x) r
  let Q (y : E) := (r / m y) • (y - x)
  have hm (y : E) : 0 < m y := hr.trans_le (le_max_right _ _)
  have hQ (y : E) : m y • Q y = r • (y - x) := by
    unfold Q
    rw [smul_smul,mul_div_cancel₀ _ (hm y).ne']
  have hb (y : E) : ‖Q y‖ ≤ r := by
    apply le_of_mul_le_mul_left _ (hm y)
    rw [← Real.norm_of_nonneg (hm y).le, ← norm_smul,hQ,norm_smul,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (hm y).le, ← dist_eq_norm,mul_comm (m y)]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hr.le
  refine ⟨fun y => Q y + x,fun y hy => ?_,fun y => ?_,fun y z => ?_⟩
  · have he : m y = r := max_eq_right (mem_ball.mp hy).le
    dsimp only
    rw [show Q y = (r / m y) • (y - x) from rfl,he,div_self hr.ne',one_smul,sub_add_cancel]
  · rw [dist_eq_norm,add_sub_cancel_right]
    exact hb y
  rw [dist_add_right,dist_eq_norm]
  have hd : ‖m z - m y‖ ≤ dist y z := by
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_dist_sub_le y z x)
  have he : m y • (Q y - Q z) = r • (y - z) + (m z - m y) • Q z := by
    rw [smul_sub,sub_smul,hQ,hQ,smul_sub,smul_sub,smul_sub]
    abel
  apply le_of_mul_le_mul_left _ (hm y)
  rw [← Real.norm_of_nonneg (hm y).le, ← norm_smul,he,Real.norm_of_nonneg (hm y).le]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hr.le,← dist_eq_norm]
  refine (add_le_add_right (mul_le_mul hd (hb z) (norm_nonneg _) dist_nonneg) _).trans ?_
  rw [show r * dist y z + dist y z * r = r * (2 * dist y z) by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Balance the two elementary bounds using the common scale. -/
private theorem small_oscillation {r K d q : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hd : 0 ≤ d) (α : Ioo (0 : ℝ) 1)
    (hb : q ≤ K * r) (hl : q ≤ K * d) :
    q ≤ K * r ^ (1 - α.val) * d ^ α.val := by
  have hβ := sub_pos.mpr α.property.2
  have he {u : ℝ} (hu : 0 ≤ u) : K * u = K * u ^ (1 - α.val) * u ^ α.val := by
    rw [mul_assoc,← Real.rpow_add_of_nonneg hu hβ.le α.property.1.le,
      sub_add_cancel,Real.rpow_one]
  rcases le_total r d with h | h
  · refine (hb.trans_eq (he hr)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr h α.property.1.le) (by positivity)
  · refine (hl.trans_eq (he hd)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hd h hβ.le) hK) (by positivity)

/-- A local C¹ coefficient can be frozen at a point. After subtracting
the frozen value, an extension to the entire space has both its sup norm
and its original Hölder seminorm as small as desired. -/
theorem small_holder_extension {A : E → V} {x : E} (hA : ContDiffAt ℝ 1 A x)
    (α : Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : E → V, (∀ᶠ y in 𝓝 x, B y = A y - A x) ∧ (∀ y, ‖B y‖ ≤ ε) ∧
      (∀ y z, ‖B y - B z‖ ≤ ε * dist y z ^ α.val) := by
  obtain ⟨K,U,hU,hK⟩ := hA.exists_lipschitzOnWith
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp hU
  have hβ := sub_pos.mpr α.property.2
  have hs : Tendsto (fun r : ℝ => K * r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (a := (0 : ℝ)) (s := Ioi 0)
        tendsto_id).const_mul (K : ℝ)
  have hs' : Tendsto (fun r : ℝ => 2 * K * r ^ (1 - α.val)) (𝓝[>] 0) (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const 0 _ (Or.inr hβ.le)).tendsto
    simpa only [Real.zero_rpow hβ.ne',mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) ht).const_mul (2 * (K : ℝ))
  obtain ⟨r,hr,hlt,hsup,hholder⟩ := (show ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < r ∧ r < ρ ∧ K * r < ε ∧ 2 * K * r ^ (1 - α.val) < ε from by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hρ),
      hs.eventually (gt_mem_nhds hε),hs'.eventually (gt_mem_nhds hε)]
      with r hr hlt h₀ h₁ using ⟨hr,hlt,h₀,h₁⟩).exists
  obtain ⟨P,hP,hR,hL⟩ := small_ball_retraction x hr
  let B := fun y => A (P y) - A x
  have hmem (y) : P y ∈ U := hball (mem_ball.mpr ((hR y).trans_lt hlt))
  have hb (y) : ‖B y‖ ≤ K * r := by
    unfold B
    rw [← dist_eq_norm]
    exact (hK.dist_le_mul _ (hmem y) _ (mem_of_mem_nhds hU)).trans
      (mul_le_mul_of_nonneg_left (hR y) K.coe_nonneg)
  refine ⟨B,?_,fun y => (hb y).trans hsup.le,fun y z => ?_⟩
  · filter_upwards [ball_mem_nhds x hr] with y hy
    exact congrArg (fun t => A t - A x) (hP y hy)
  apply le_trans _ (mul_le_mul_of_nonneg_right hholder.le
    (Real.rpow_nonneg (dist_nonneg (x := y) (y := z)) α.val))
  apply small_oscillation hr.le (by positivity) dist_nonneg α
  · exact (norm_sub_le _ _).trans ((add_le_add (hb y) (hb z)).trans_eq (by ring))
  · unfold B
    rw [← dist_eq_norm,dist_sub_right,mul_comm 2,mul_assoc]
    exact (hK.dist_le_mul _ (hmem y) _ (hmem z)).trans
      (mul_le_mul_of_nonneg_left (hL y z) K.coe_nonneg)

end FourDimensions.Internal
end
end
