module

public import FourDimensions.Internal.Limits.Original
public import FourDimensions.Internal.Limits.Scale

/-! # The rescaled limits on the chart -/

public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
namespace FourDimensions.Internal

private lemma chart_components :
    Continuous xi ∧ Continuous eta := by
  have pr (i : Fin 4) : Continuous (fun y : Rn 4 => y i) :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i (𝕜 := ℝ)).continuous
  constructor
  · exact Complex.equivRealProdCLM.symm.continuous.comp ((pr 0).prodMk (pr 1))
  · unfold eta
    exact Complex.equivRealProdCLM.symm.continuous.comp ((pr 2).prodMk (pr 3))

/-- The model chart is open. -/
theorem xi_open : IsOpen {x : Rn 4 | xi x ≠ 0} :=
  isOpen_ne_fun chart_components.1 continuous_const

/-- The C³ region on the chart is open, including when A is zero. -/
theorem positive_ratio_open (A : ℝ) :
    IsOpen {x : Rn 4 | ∃ hx : xi x ≠ 0, 0 < A + ‖ratio ⟨x, hx⟩‖ ^ 2} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨hx, hpos⟩
  have hc : ContinuousAt (fun y => A + ‖eta y / xi y‖ ^ 2) x :=
    continuousAt_const.add (((chart_components.2.continuousAt.div
      chart_components.1.continuousAt hx).norm).pow 2)
  filter_upwards [xi_open.mem_nhds hx, hc.eventually (lt_mem_nhds hpos)] with y hy hp
  exact ⟨hy, hp⟩

private lemma chart_regular (A : ℝ) (hA : 0 ≤ A) (x : Rn 4) (hx : xi x ≠ 0)
    (h : 0 < A + ‖ratio ⟨x, hx⟩‖ ^ 2) :
    0 < Real.sqrt A ^ 2 + (scaleP 0 x ^ 2 + scaleT 0 x ^ 2) := by
  rw [Real.sq_sqrt hA, (scale_zero x hx).1, (scale_zero x hx).2]
  unfold ratio at h
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  dsimp only at h
  linarith only [h, sq_nonneg (eta x / xi x).re, sq_nonneg (eta x / xi x).im]

/-- Convergence of all spatial derivatives through order k on the admissible chart domain. -/
theorem local_rescaled (a : ℕ → Param) (ρ : (n : ℕ) → Scale (a n)) (A l : ℝ)
    (ha : Tendsto (fun n => (a n).val) atTop (𝓝 0))
    (hr : Tendsto (fun n => (ρ n).val) atTop (𝓝 0))
    (hA : Tendsto (fun n => (a n).val / (ρ n).val ^ 2) atTop (𝓝 A))
    (hl : Tendsto (fun n => Real.log ((ρ n).val ^ 2) / Real.log (a n).val) atTop (𝓝 l))
    {k : ℕ} {U : Set (Rn 4)} (hu : IsOpen U) (hd : ∀ x ∈ U, xi x ≠ 0)
    (hk : ∀ x, ∀ hx : x ∈ U, k = 2 ∨ 0 < A + ‖ratio ⟨x, hd x hx⟩‖ ^ 2) :
    local_ck k U (fun n => rescaled (a n) (ρ n)) (modelFn A l) := by
  have hn (n : ℕ) := (scale_quotient_bounds (a n) (ρ n)).1
  have hnn : 0 ≤ A := ge_of_tendsto hA (Eventually.of_forall fun n => (hn n).le)
  have hseq (n : ℕ) (x : Rn 4) (hx : x ∈ U) :=
    chart_smooth (scaleParams (a n) (ρ n)) x (hd x hx) k (Or.inr (by
      dsimp only [scaleParams]
      rw [Real.sq_sqrt (hn n).le]
      exact add_pos_of_pos_of_nonneg (hn n) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have hlim (x : Rn 4) (hx : x ∈ U) :=
    chart_smooth (0, Real.sqrt A, l, 0) x (hd x hx) k
      ((hk x hx).imp_right (chart_regular A hnn x (hd x hx)))
  exact local_ck_congr (local_ck_family hu (scaled_params_tendsto a ρ A l ha hr hA hl)
    chartFamily hseq hlim) (fun n x hx => scale_family_eq _ _ _ (hd x hx))
      (fun x hx => chart_family_eq _ _ hnn x (hd x hx))

end FourDimensions.Internal
end
end
