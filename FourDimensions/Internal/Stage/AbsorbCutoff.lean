module

public import FourDimensions.Internal.Stage.CutoffResidual

/-! # Absorption of the Hölder error in the principal coefficients -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace FourDimensions.Internal

variable {n : ℕ} {α : Ioo (0 : ℝ) 1} {x : Rn n} {r D N L δ S : ℝ}
attribute [local instance] hessGroup hessSpace


private theorem absorb_nonneg {P : ℝ → Prop} (hn : ∃ x, 0 ≤ x ∧ P x)
    {D : ℝ} (h : ∀ x, 0 ≤ x → P x → ∃ y, 0 ≤ y ∧ P y ∧ y ≤ x / 2 + D) :
    ∃ x, P x ∧ x ≤ 2 * (D+1) := by
  let s := {x | 0 ≤ x ∧ P x}
  have hs : s.Nonempty := hn
  have hb : BddBelow s := ⟨0,fun _ hx => hx.1⟩
  obtain ⟨x,hx,hx'⟩ := exists_lt_of_csInf_lt hs (lt_add_one (sInf s))
  obtain ⟨y,hy,hy',hyx⟩ := h x hx.1 hx.2
  exact ⟨x,hx.2,by linarith only [hx',hyx,csInf_le hb (show y ∈ s from ⟨hy,hy'⟩)]⟩

private theorem absorb_arithmetic {K k ε I : ℝ}
    (hK : 1 ≤ K) (hk : 1 ≤ k) (hk' : k ≤ K)
    (hD : 0 ≤ D) (hN : 0 ≤ N) (hL : 0 ≤ L) (hI : 0 ≤ I) (hε : 0 < ε)
    (he : L * ε ≤ 1 / (4 * K)) :
    k * (D + 1 / (4 * k) * N + L * (ε * N + I)) ≤ N/2 + K * (D + L*I) := by
  have hp := zero_lt_one.trans_le hk
  have h₁ : k * (1/(4*k)) = 1/4 := by field_simp
  have h₂ : k * (L*ε) ≤ 1/4 := by
    have hK' := zero_lt_one.trans_le hK
    refine (mul_le_mul hk' he (by positivity) hK'.le).trans_eq ?_
    field_simp
  have h₃ := mul_le_mul_of_nonneg_right hk' (show 0 ≤ D + L*I by positivity)
  linarith only [h₃,mul_le_mul_of_nonneg_right h₂ hN,congrArg (· * N) h₁]

/-- The estimate is uniform even when the reference form and its
constant depend on the equation. No smallness of the coefficient
seminorm L is needed. -/
theorem absorb_cutoff {K : ℝ} (α : Ioo (0 : ℝ) 1) (x : Rn n) (hr : 0 < r)
    (hK : 1 ≤ K) (hD : 0 ≤ D) (hL : 0 ≤ L) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ (b : Fin n → Fin n → ℝ) (k : ℝ), 1 ≤ k → k ≤ K →
    FrozenSchauderBound α b k → ∀ (A : Rn n → HessOp n),
    (∀ y ∈ ball x r, ‖frozenTrace b - A y‖ ≤ 1 / (4*k)) →
    (∀ y ∈ ball x r, ∀ z ∈ ball x r, ‖A y - A z‖ ≤ L * dist y z ^ α.val) →
    ∀ f : Rn n → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
    tsupport f ⊆ closedBall x (r/2) →
    (∀ y, LocalPower α (fderiv ℝ (fderiv ℝ f)) y) →
    (∀ y, ‖fderiv ℝ f y‖ ≤ D) →
    (∀ y ∈ ball x r, ‖A y (fderiv ℝ (fderiv ℝ f) y) - f y‖ ≤ D) →
    (∀ y ∈ ball x r, ∀ z ∈ ball x r,
      ‖(A y (fderiv ℝ (fderiv ℝ f) y) - f y) - (A z (fderiv ℝ (fderiv ℝ f) z) - f z)‖ ≤
        D * dist y z ^ α.val) →
    (∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ Z) ∧
      ∀ y z, ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) z‖ ≤
        Z * dist y z ^ α.val := by
  have hK' := zero_lt_one.trans_le hK
  let ε := 1 / (4*K) / (L+1)
  have hε : 0 < ε := by unfold ε; positivity
  have he : L*ε ≤ 1 / (4*K) := by
    apply (mul_le_mul_of_nonneg_right (lt_add_one L).le hε.le).trans
    exact (mul_div_cancel₀ _ (by positivity : L+1 ≠ 0)).le
  obtain ⟨I,hI,hi⟩ := hessian_interpolation n α hε
  let Q := D + D / (r/2)^α.val
  have hQ : 0 ≤ Q := by unfold Q; positivity
  let Y := K * (Q + L * (I * D))
  have hY : 0 ≤ Y := by unfold Y; positivity
  refine ⟨2*(Y+1),by positivity,?_⟩
  intro b k hk hkk hb A hA hd f hf hc hs hh hgrad hv hv'
  let H := fderiv ℝ (fderiv ℝ f)
  let P := fun N : ℝ => (∀ y, ‖H y‖ ≤ N) ∧ ∀ y z, ‖H y - H z‖ ≤ N * dist y z ^ α.val
  have hn : ∃ N, 0 ≤ N ∧ P N := compact_hessian_holder hc hh
  have hk' := zero_lt_one.trans_le hk
  have hstep (N : ℝ) (hN : 0 ≤ N) (hP : P N) :
      ∃ W, 0 ≤ W ∧ P W ∧ W ≤ N/2 + Y := by
    have hsup := hi hD hN f hf hgrad hP.2
    obtain ⟨hw,hw'⟩ := cutoff_residual hr hD hN hL
      (by positivity : 0 ≤ 1/(4*k)) (by positivity : 0 ≤ ε * N + I * D)
      hs hP.1 hP.2 hsup A (frozenTrace b) hA hd hv hv'
    let M := Q + 1/(4*k)*N + L*(ε*N + I*D)
    have hM : 0 ≤ M := by unfold M; positivity
    have hfB : ∃ B, ∀ x, ‖f x‖ ≤ B := hc.exists_bound_of_continuous hf.continuous
    have hsa := hb 1 le_rfl M hM f hf hfB
      (by simpa only [one_mul] using hw) (by simpa only [one_mul] using hw')
    exact ⟨k*M,by positivity,hsa.2.2.2,absorb_arithmetic hK hk hkk hQ hN hL
      (mul_nonneg hI hD) hε he⟩
  obtain ⟨N,hP,hZ⟩ := absorb_nonneg hn hstep
  exact ⟨fun y => (hP.1 y).trans hZ,fun y z => (hP.2 y z).trans
    (mul_le_mul_of_nonneg_right hZ (by positivity))⟩

end FourDimensions.Internal
end
end
