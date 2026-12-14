module

public import FourDimensions.Internal.Power.Coordinates
public import FourDimensions.Internal.Power.Graph
public import FourDimensions.Internal.Power.Radial
public import FourDimensions.Internal.Power.Jets
public import FourDimensions.Internal.Log.Threshold

/-! # The power family on the open unit ball -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

/-- Remark 4.3 at each parameter covered by Proposition 3.1.
Both ellipticity constants are chosen before the exponent. -/
theorem power_solution (a : Param) {c : ℝ} (hc : 0 < c) (h : HessianEstimate a c) :
    ∃ δ₀ l L : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < l ∧ l ≤ L ∧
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
          C * ‖x‖ ^ β < ‖fderiv ℝ (powerProfile a δ) x - fderiv ℝ (powerProfile a δ) 0‖) := by
  obtain ⟨F,hF,he,⟨g,hrep,htail⟩,h0,hz⟩ := log_operator a hc h
  let ℓ := powerLinear a
  have hg := smooth_of_representation Bspace hF hrep
  have hfit (x : Sphere) : powerError a ℓ g (0,x.val) = 0 := by
    apply powerError_zero
    intro y
    have hy := hz y 0 (Submodule.zero_mem _)
    rwa [add_zero, hrep] at hy
  obtain ⟨e,he',hs,he0,hmatch⟩ := power_graph_extension a hc h (powerX a ℓ)
    (parameterSlope (powerError a ℓ g)) (powerX_near a ℓ) (power_slope_near a ℓ g hg)
    (powerX_zero a ℓ) (power_data_even a ℓ g)
  obtain ⟨l,L,hl,hL,hop⟩ := power_operator ℓ hF he h0 g hrep htail e he' hs he0
  obtain ⟨η,hη,hjets⟩ := power_jets a
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hop.and (hmatch.and (power_scale_uniform a ℓ)))
  let δ₀ := min b (min η (1/2))
  have hsmall : δ₀ < 1 := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  refine ⟨δ₀,l,L,lt_min hb (lt_min hη (by norm_num)),hsmall,hl,hL,fun δ hδ => ?_⟩
  have hd := δ.property.1
  obtain ⟨⟨G,hG,hG0,hinc,hvan⟩,hm,hscale⟩ :=
    hb' (show δ.val ∈ Ioo (0:ℝ) b from ⟨hd,hδ.trans_le (min_le_left _ _)⟩)
  obtain ⟨hvis,hreg⟩ := hjets δ (hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨⟨G,hG,hG0,hinc,hvis G ⟨l,L,hl,hL,hinc⟩
    (power_radial_zero a δ G g e hvan hscale ?_)⟩,hreg⟩
  intro x
  change g (powerX a ℓ (δ.val,x.val)) + δ.val * e (δ.val,powerX a ℓ (δ.val,x.val)) =
    -(tr (powerK a (δ.val,x.val)) / (4 * powerScale a ℓ (δ.val,x.val)))
  rw [hm]
  simp only [parameterSlope, ite_eq_right hd.ne', hfit, sub_zero, mul_div_cancel₀ _ hd.ne']
  unfold powerError
  exact add_sub_cancel _ _

/-- Add the power family without changing the threshold from the smooth triple. -/
theorem power_joint_proof :
    ∃ a₀ : Param, ∃ c : ℝ, 0 < c ∧ ∀ a : Param, a.val < a₀.val →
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
              C * ‖x‖ ^ β < ‖fderiv ℝ (powerProfile a δ) x - fderiv ℝ (powerProfile a δ) 0‖))) := by
  obtain ⟨a₀,c,hc,h⟩ := common_smooth_estimates
  exact ⟨a₀,c,hc,fun a ha =>
    ⟨(h a ha).1,(h a ha).2.1,(h a ha).2.2,power_solution a hc (h a ha).1⟩⟩

end FourDimensions.Internal
end
end
