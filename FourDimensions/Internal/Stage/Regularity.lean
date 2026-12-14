module

public import FourDimensions.Internal.Power.Threshold
public import FourDimensions.Internal.Stage.Angular
public import FourDimensions.Internal.Stage.Periodic
public import FourDimensions.Internal.Stage.AngularRegularity

/-! # The rational examples and the shared threshold -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

/-- Keep the power family and both angular regularity assertions with
the same admissible range as the original smooth examples. -/
theorem revised_joint_proof :
    ClassicalAnalysis.{0} → ClassicalGeometry →
    (∃ a₀ : Param, ∃ c : ℝ, 0 < c ∧ ∀ a : Param, a.val < a₀.val →
      ((∀ x y : Sphere, ∃ M N : Sym,
        has_hessian (logProfile a) x.val M ∧ has_hessian (logProfile a) y.val N ∧
        ∃ m : ℝ, IsGreatest {r : ℝ | ∃ v ∈ cone, ‖v‖ = 1 ∧ form (M - N) v v = r} m ∧
          c * a.val ^ (3 / 2 : ℝ) * projectiveDist x y ≤ m) ∧
       ((∃ F : Sym → ℝ, elliptic F ∧ ContDiff ℝ ∞ F ∧ F 0 = 0 ∧ viscosity F (logProfile a)) ∧
        AnalyticOnNhd ℝ (logProfile a) {x | x ≠ 0} ∧
        (∀ α : Ioo (0 : ℝ) 1, local_holder_gradient (logProfile a) α) ∧
        ¬ lip_gradient (logProfile a) (Metric.ball 0 1)) ∧
       (∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ ε : Ioi (0 : ℝ), ε.val < ε₀ →
        ∃ v : Rn 4 → ℝ, periodic_formula a ε v ∧
        ∀ (t s : ℝ) (x y : Sphere), ∃ M N : Sym,
          has_hessian v (Real.exp (t / ε.val) • x.val) M ∧
          has_hessian v (Real.exp (s / ε.val) • y.val) N ∧
          ∃ m : ℝ, IsGreatest {r : ℝ | ∃ w : Rn 4, ‖w‖ = 1 ∧ form (M - N) w w = r} m ∧
            C * (phaseDist t s / ε.val + projectiveDist x y) ≤ m) ∧
       (∃ δ₀ l L : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < l ∧ l ≤ L ∧
         ∀ δ : Ioo (0 : ℝ) 1, δ.val < δ₀ →
          (∃ F : Sym → ℝ, ContDiff ℝ ∞ F ∧ F 0 = 0 ∧
            (∀ M N : Sym, psd N →
              l * tr N ≤ F (M + N) - F M ∧ F (M + N) - F M ≤ L * tr N) ∧
            viscosity_ball F (powerProfile a δ)) ∧
          ContDiffOn ℝ 1 (powerProfile a δ) (Metric.ball 0 1) ∧
          (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball (0 : Rn 4) 1, ∀ y ∈ Metric.ball (0 : Rn 4) 1,
            ‖fderiv ℝ (powerProfile a δ) x - fderiv ℝ (powerProfile a δ) y‖ ≤
              C * ‖x - y‖ ^ (1 - δ.val)) ∧
          (∀ β : ℝ, 1 - δ.val < β → ∀ C : ℝ, 0 ≤ C → ∀ r : ℝ, 0 < r →
            ∃ x : Rn 4, 0 < ‖x‖ ∧ ‖x‖ < min r 1 ∧
              C * ‖x‖ ^ β < ‖fderiv ℝ (powerProfile a δ) x - fderiv ℝ (powerProfile a δ) 0‖)) ∧
       (∃ (h : Sphere → ℝ) (F : Sym → ℝ),
        (∀ x : Sphere, h ⟨-x.val, by rw [norm_neg, x.property]⟩ = h x) ∧ smooth_sphere h ∧
        elliptic F ∧ rational_no_poles F ∧ F 0 = 0 ∧ viscosity F (angular a h) ∧
        (∀ α : Ioo (0 : ℝ) 1, local_holder_gradient (angular a h) α) ∧
        (∀ ρ : ℝ, 0 < ρ → ¬ lip_gradient (angular a h) (Metric.ball 0 ρ))))) ∧
    (∃ (F : Sym → ℝ) (v : Rn 4 → ℝ), elliptic F ∧ ContDiff ℝ ∞ F ∧
      rational_no_poles F ∧ F 0 = 0 ∧ viscosity F v ∧
      ContDiffOn ℝ ∞ v {x | x ≠ 0} ∧ lip_gradient v univ ∧
      ¬ DifferentiableAt ℝ (fderiv ℝ v) 0) := by
  intro analysis geometry
  obtain ⟨a₀,c,hc,h⟩ := common_power_estimates
  constructor
  · refine ⟨a₀,c,hc,fun a ha => ?_⟩
    obtain ⟨hest,hlog,hper,hpower⟩ := h a ha
    obtain ⟨k,F,hev,hk,he,hr,h0,hv⟩ := angular_relative analysis geometry a hc hest
    exact ⟨hest,hlog,hper,hpower,k,F,hev,hk,he,hr,h0,hv,angular_regularity a hk⟩
  · have ht := half_lt_self a₀.property.1
    let a : Param := ⟨a₀.val / 2,half_pos a₀.property.1,ht.trans a₀.property.2⟩
    exact periodic_relative analysis geometry a hc (h a ht).1

end FourDimensions.Internal
end
end
