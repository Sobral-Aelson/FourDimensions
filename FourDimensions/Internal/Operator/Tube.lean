module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import FourDimensions.Internal.Operator.Slope

/-! # Preserving a one-sided slope bound near compact data -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace SlopeControl

variable {L : E → ℝ} (h : SlopeControl L)
include h

omit [FiniteDimensional ℝ E] in
private theorem slack {κ θ a b : ℝ} (hk : κ < θ) {v : E}
    (h₀ : b ≤ κ * L v) (he : a - b ≤ (θ - κ) / 4 * ‖v‖) : a ≤ θ * L v := by
  linarith only [h₀, he, mul_le_mul_of_nonneg_left (h.low v) (sub_nonneg.mpr hk.le)]

omit [FiniteDimensional ℝ E] in
theorem slope_near {κ θ : ℝ} (hk : κ < θ) {F : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ ∞ F p) (hb : ∀ v, fderiv ℝ F p v ≤ κ * L v) :
    ∀ᶠ x in 𝓝 p, ∀ v, fderiv ℝ F x v ≤ θ * L v := by
  have ht := (hf.continuousAt_fderiv (by simp)).tendsto
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ (by
    exact div_pos (sub_pos.mpr hk) (by norm_num : (0:ℝ) < 4)))] with x hx v
  have hn := Metric.mem_ball.mp hx
  rw [dist_eq_norm] at hn
  apply h.slack hk (hb v)
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs, ← sub_apply]
  exact ((fderiv ℝ F x - fderiv ℝ F p).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))

omit [FiniteDimensional ℝ E] in
private theorem slope_diagonal {κ θ : ℝ} (hk : κ < θ) {F : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ ∞ F p) (hb : ∀ v, fderiv ℝ F p v ≤ κ * L v) :
    ∀ᶠ xy : E × E in 𝓝 (p,p), F xy.1 - F xy.2 ≤ θ * L (xy.1 - xy.2) := by
  have hs := (hf.hasStrictFDerivAt (by simp)).isLittleO
  filter_upwards [hs.def (show 0 < (θ - κ) / 4 by linarith)] with xy he
  apply h.slack hk (hb (xy.1 - xy.2))
  exact (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])

/-- Strict slack gives a common compact neighbourhood with a two-point bound.
On the diagonal use strict differentiation. Away from it use continuity. -/
theorem slope_tube {κ θ : ℝ} (hk : κ < θ) {K : Set E} (hK : IsCompact K)
    {F : E → ℝ} (hf : ContDiff ℝ ∞ F)
    (hs : ∀ x ∈ K, ∀ y ∈ K, F x - F y ≤ κ * L (x - y))
    (hb : ∀ x ∈ K, ∀ v, fderiv ℝ F x v ≤ κ * L v) :
    ∃ V, IsCompact V ∧ K ⊆ interior V ∧ ∀ x ∈ V, ∀ y ∈ V, F x - F y ≤ θ * L (x - y) := by
  let S : Set (E × E) := {xy | F xy.1 - F xy.2 ≤ θ * L (xy.1 - xy.2)}
  have hint : K ×ˢ K ⊆ interior S := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_interior_iff_mem_nhds]
    by_cases e : x = y
    · subst y
      exact h.slope_diagonal hk hf.contDiffAt (hb x hx)
    have hl : 0 < L (x-y) :=
      (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr e)) (by norm_num : (0:ℝ)<4)).trans_le (h.low _)
    have ht := (hs x hx y hy).trans_lt (mul_lt_mul_of_pos_right hk hl)
    have a : Continuous (fun xy : E × E => F xy.1 - F xy.2) :=
      (hf.continuous.comp continuous_fst).sub (hf.continuous.comp continuous_snd)
    have b : Continuous (fun xy : E × E => θ * L (xy.1 - xy.2)) :=
      continuous_const.mul (h.continuous.comp (continuous_fst.sub continuous_snd))
    exact (a.continuousAt.eventually_lt b.continuousAt ht).mono fun _ h' => h'.le
  obtain ⟨U, W, hu, hw, hku, hkw, hsub⟩ :=
    generalized_tube_lemma hK hK isOpen_interior hint
  obtain ⟨V, hv, hkv, hv'⟩ := exists_compact_between hK (hu.inter hw) (subset_inter hku hkw)
  refine ⟨V, hv, hkv, fun x hx y hy => ?_⟩
  change (x,y) ∈ S
  exact interior_subset (hsub (show (x,y) ∈ U ×ˢ W from ⟨(hv' hx).1, (hv' hy).2⟩))

end SlopeControl

end FourDimensions.Internal
end
end

