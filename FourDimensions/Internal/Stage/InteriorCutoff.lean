module

public import FourDimensions.Internal.Stage.InteriorCutoffJet

/-! # Uniform localization of a family of linear equations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace FourDimensions.Internal

variable {n : ℕ}

private theorem uniform_smooth_bound {E P G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (α : Ioo (0 : ℝ) 1) (x : E) (r C : ℝ) (hC : 0 ≤ C)
    {H : E × P → G} (hH : ContDiff ℝ 1 H) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ J : E → P,
      (∀ y ∈ ball x r, ‖J y‖ ≤ C) →
      (∀ y ∈ ball x r, ∀ z ∈ ball x r, ‖J y - J z‖ ≤ C * ‖y - z‖ ^ α.val) →
      (∀ y ∈ ball x r, ‖H (y,J y)‖ ≤ D) ∧
      ∀ y ∈ ball x r, ∀ z ∈ ball x r,
        ‖H (y,J y) - H (z,J z)‖ ≤ D * ‖y - z‖ ^ α.val := by
  let S := closedBall x r ×ˢ closedBall (0 : P) C
  have hS : IsCompact S := (isCompact_closedBall x r).prod (isCompact_closedBall 0 C)
  have hcv : Convex ℝ S := (convex_closedBall x r).prod (convex_closedBall 0 C)
  obtain ⟨K,hK⟩ := hH.contDiffOn.exists_lipschitzOnWith one_ne_zero hcv hS
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hH.continuous.continuousOn
  let M := max B C
  let D := max (M + M) ((K : ℝ) * max 1 C)
  have hM : 0 ≤ M := hC.trans (le_max_right _ _)
  have hD : M + M ≤ D := le_max_left _ _
  refine ⟨D,(add_nonneg hM hM).trans hD,fun J hb hd => ?_⟩
  have hs (y) (hy : y ∈ ball x r) : (y,J y) ∈ S :=
    ⟨ball_subset_closedBall hy,mem_closedBall_zero_iff.mpr (hb y hy)⟩
  have hu (y) (hy : y ∈ ball x r) : ‖H (y,J y)‖ ≤ M :=
    (hB _ (hs y hy)).trans (le_max_left _ _)
  refine ⟨fun y hy => (hu y hy).trans ((le_add_of_nonneg_right hM).trans hD),?_⟩
  intro y hy z hz
  rw [← dist_eq_norm y z]
  rcases le_total 1 (dist y z) with h | h
  · apply (norm_sub_le _ _).trans
    exact ((add_le_add (hu y hy) (hu z hz)).trans hD).trans
      (le_mul_of_one_le_right ((add_nonneg hM hM).trans hD)
        (Real.one_le_rpow h α.property.1.le))
  have hyz : dist y z ≤ dist y z ^ α.val := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h α.property.1.le α.property.2.le
  have hpair : dist (y,J y) (z,J z) ≤ max 1 C * dist y z ^ α.val := by
    rw [Prod.dist_eq, max_mul_of_nonneg _ _ (by positivity),one_mul]
    refine max_le_max hyz ?_
    rw [dist_eq_norm, dist_eq_norm y z]
    exact hd y hy z hz
  rw [← dist_eq_norm]
  apply (hK.dist_le_mul _ (hs y hy) _ (hs z hz)).trans
  apply (mul_le_mul_of_nonneg_left hpair K.coe_nonneg).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- A fixed cutoff converts all trial functions in a common ball into
compactly supported fields. Both the gradient bound and the shifted
residual estimate are uniform over the coefficient and solution data. -/
theorem interior_cutoff (α : Ioo (0 : ℝ) 1) (x : Rn n) {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) :
    ∃ ρ D : ℝ, 0 < ρ ∧ ρ < r ∧ 0 ≤ D ∧
      ∀ (A : Rn n → Fin n → Fin n → ℝ) (g q : Rn n → ℝ),
        let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
        let J := fun y => ((A y,g y),q y,fderiv ℝ q y)
        ContDiffOn ℝ 2 q (ball x r) →
        (∀ y ∈ ball x r, LocalPower α (fderiv ℝ (fderiv ℝ q)) y) →
        (∀ y ∈ ball x r, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ q) y (e i) (e j) * A y i j = g y) →
        (∀ y ∈ ball x r, ‖J y‖ ≤ C) →
        (∀ y ∈ ball x r, ∀ z ∈ ball x r, ‖J y - J z‖ ≤ C * ‖y - z‖ ^ α.val) →
        ∃ f : Rn n → ℝ,
          let h := fun y => frozenTrace (A y) (fderiv ℝ (fderiv ℝ f) y) - f y
          ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ tsupport f ⊆ closedBall x (r/2) ∧
          EqOn f q (ball x ρ) ∧ (∀ y, LocalPower α (fderiv ℝ (fderiv ℝ f)) y) ∧
          (∀ y, ‖fderiv ℝ f y‖ ≤ D) ∧ (∀ y ∈ ball x r, ‖h y‖ ≤ D) ∧
          ∀ y ∈ ball x r, ∀ z ∈ ball x r, ‖h y - h z‖ ≤ D * ‖y-z‖ ^ α.val := by
  let χ : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  have hχ : ContDiff ℝ ∞ (⇑χ) := χ.contDiff
  obtain ⟨D,hD,hout⟩ := uniform_smooth_bound α x r C hC (cutoffOutput_smooth hχ)
  refine ⟨r/4,D,by positivity,by linarith,hD,?_⟩
  intro A g q e J hq hh he hb hd
  let f := ⇑χ * q
  have hs : tsupport f ⊆ closedBall x (r/2) := by
    have hf : tsupport f ⊆ tsupport χ := tsupport_mul_subset_left (f := ⇑χ) (g := q)
    rw [χ.tsupport_eq] at hf
    exact hf
  have hzero (y) (hy : y ∉ ball x r) : f =ᶠ[𝓝 y] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hy (closedBall_subset_ball (half_lt_self hr) (hs h)))
  have hq' (y) (hy : y ∈ ball x r) := hq.contDiffAt (isOpen_ball.mem_nhds hy)
  obtain ⟨h₁,h₂⟩ := hout J hb hd
  refine ⟨f,?_⟩
  intro h
  have houtput (y) (hy : y ∈ ball x r) :
      cutoffOutput χ (y,J y) = (fderiv ℝ f y,h y) :=
    cutoffOutput_eq hχ (hq' y hy) (A y) (g y) (he y hy)
  have hbound (y) (hy : y ∈ ball x r) : ‖fderiv ℝ f y‖ ≤ D ∧ ‖h y‖ ≤ D := by
    have hw := h₁ y hy
    rw [houtput y hy,Prod.norm_def,max_le_iff] at hw
    exact hw
  refine ⟨?_,χ.hasCompactSupport.mul_right,hs,?_,?_,?_,fun y hy => (hbound y hy).2,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ball x r
    · exact (χ.contDiff.contDiffAt.mul (hq' y hy))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero y hy)
  · intro y hy
    change χ y * q y = q y
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]
  · intro y
    by_cases hy : y ∈ ball x r
    · exact cutoff_hessian_holder hχ (hq' y hy) (hh y hy)
    · have hz : LocalPower α (fderiv ℝ (fderiv ℝ (0 : Rn n → ℝ))) y := by
        apply localPower_of_smooth
        have h₀ : ContDiffAt ℝ ∞ (0 : Rn n → ℝ) y := contDiffAt_const
        exact (h₀.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
      exact hz.congr (hzero y hy).fderiv.fderiv.symm
  · intro y
    by_cases hy : y ∈ ball x r
    · exact (hbound y hy).1
    · rw [(hzero y hy).fderiv_eq,
        show fderiv ℝ (0 : Rn n → ℝ) = 0 from fderiv_const 0,Pi.zero_apply,norm_zero]
      exact hD
  · intro y hy z hz
    have hw := h₂ y hy z hz
    rw [houtput y hy,houtput z hz,Prod.norm_def,max_le_iff] at hw
    exact hw.2

end FourDimensions.Internal
end
end
