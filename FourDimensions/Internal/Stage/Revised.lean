module

public import FourDimensions.Internal.Log.Threshold
public import FourDimensions.Internal.Stage.Regularity
public import FourDimensions.Internal.Stage.Periodic

/-! # The revised joint theorem with the power family -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

namespace FourDimensions.Internal

/-- The same threshold also works in Theorem 1.3 under the classical inputs. -/
theorem common_threshold_revised_of_classical :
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
      ¬ DifferentiableAt ℝ (fderiv ℝ v) 0) :=
  by exact FourDimensions.Internal.revised_joint_proof
end FourDimensions.Internal
end
end
