module

public import FourDimensions.Internal.Periodic.Cone

/-! # Two lower bounds for the largest periodic Hessian difference -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

/-- Choose the lower bound once, before the frequency. Multiplying the
spatial estimate by 2L/A allows the angular estimate to absorb the mixed error. -/
private lemma two_bounds (A R L : ℝ) (hA : 0 < A) (hR : 0 < R) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝 (0:ℝ), ∀ d s m : ℝ, 0 ≤ d → 0 ≤ s →
      A*d - L*(ε*s) ≤ m → R*s - L*(ε*s+d) ≤ m → C*(s+d) ≤ m := by
  let w := 2*L/A
  have hw : 0 < w := by unfold w; positivity
  have he : w * A = 2*L := div_mul_cancel₀ _ hA.ne'
  let c := min L (R/2)
  refine ⟨c/(w+1), div_pos (lt_min hL (by positivity)) (by positivity), ?_⟩
  have ht : ContinuousAt (fun ε : ℝ => (w+1)*L*ε) 0 := by fun_prop
  filter_upwards [ht.eventually (gt_mem_nhds
    (show (w+1)*L*0 < R/2 by linarith))] with ε hε
  intro d s m hd hs h₁ h₂
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < w+1)]
  have hh := mul_le_mul_of_nonneg_left h₁ hw.le
  rw [mul_sub, ← mul_assoc w A, he] at hh
  have hc : c ≤ R - (w+1)*L*ε :=
    (min_le_right _ _).trans (by change (w+1)*L*ε < R/2 at hε; linarith)
  linarith only [hh, h₂, mul_le_mul_of_nonneg_right hc hs,
    mul_le_mul_of_nonneg_right (show c ≤ L from min_le_left _ _) hd]

private lemma angle_test {a : Param} {L ε : ℝ} (hb : PhaseBound a L)
    (hε : ε ∈ Ioc (0:ℝ) 1) (t s : ℝ) (ht : |t| ≤ 2 * Real.pi) (hs : |s| ≤ 2 * Real.pi)
    (hd : |t-s| ≤ Real.pi) (x y : Sphere) :
    ∃ v : Rn 4, ‖v‖ = 1 ∧
      2 * a.val / Real.pi * (|t-s| / ε) - L * (|t-s| + ‖x.val-y.val‖) ≤
        phaseH a ε t x.val v - phaseH a ε s y.val v := by
  obtain ⟨v,hv,hgap⟩ := Y1_phase_gap t s hd
  have hp := (abs_le.mp (hb ε ⟨hε.1.le,hε.2⟩ t s ht hs _ _ v x.property y.property hv)).1
  have h₁ : 0 ≤ 2 * (a.val / ε) :=
    mul_nonneg (by norm_num) (div_nonneg a.property.1.le hε.1.le)
  have he : 2 * a.val / Real.pi * (|t-s| / ε) = 2 * (a.val / ε) * (|t-s| / Real.pi) := by
    ring
  refine ⟨v, hv, ?_⟩
  rw [phaseH_expansion a hε.1.ne' t x.val v (unitPoint x).property,
    phaseH_expansion a hε.1.ne' s y.val v (unitPoint y).property, he]
  linarith only [hp, mul_le_mul_of_nonneg_left hgap h₁]

/-- Lemma 5.1 on oriented pairs and adjacent bounded phase lifts. -/
theorem lower_lifted (a : Param) {c : ℝ} (hc : 0 < c) (h : HessianEstimate a c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ t s : ℝ, |t| ≤ 2 * Real.pi →
      |s| ≤ 2 * Real.pi → |t-s| ≤ Real.pi → ∀ x y : Sphere,
      ‖x.val-y.val‖ ≤ ‖x.val+y.val‖ → ∃ v : Rn 4, ‖v‖ = 1 ∧
        C * (|t-s| / ε + ‖x.val-y.val‖) ≤
          phaseH a ε t x.val v - phaseH a ε s y.val v := by
  obtain ⟨L, hL, hb⟩ := regularH_lipschitz a
  have ha := a.property.1
  let δ := c * a.val ^ (3/2:ℝ) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C, hC, hC'⟩ := two_bounds δ (2*a.val/Real.pi) L hδ (by positivity) hL
  refine ⟨C,hC,?_⟩
  filter_upwards [hC'.filter_mono nhdsWithin_le_nhds, Ioc_mem_nhdsGT zero_lt_one,
    (regularH_error a hδ).filter_mono nhdsWithin_le_nhds] with ε hε' hε he
  intro t s ht hs hd x y hor
  obtain ⟨v, hv, h₁⟩ := midpoint_test h hb he hε t s ht hs x y hor
  obtain ⟨w, hw, h₂⟩ := angle_test hb hε t s ht hs hd x y
  let D (v) := phaseH a ε t x.val v - phaseH a ε s y.val v
  have h₃ : C * (|t-s| / ε + ‖x.val-y.val‖) ≤ max (D v) (D w) := by
    apply hε' _ _ _ (norm_nonneg _) (div_nonneg (abs_nonneg _) hε.1.le)
    · rw [mul_div_cancel₀ _ hε.1.ne', show δ = c * a.val ^ (3/2:ℝ) - δ by unfold δ; ring]
      exact h₁.trans (le_max_left _ _)
    · rw [mul_div_cancel₀ _ hε.1.ne']
      exact h₂.trans (le_max_right _ _)
  rcases le_max_iff.mp h₃ with h'|h'
  · exact ⟨v,hv,h'⟩
  · exact ⟨w,hw,h'⟩

end FourDimensions.Internal
end
end

