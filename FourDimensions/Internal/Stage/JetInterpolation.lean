module

public import FourDimensions.Internal.Stage.Domain
public import FourDimensions.Internal.Rational.Shift
public import FourDimensions.Statements.ChartMetric

/-! # Interpolation of the Hölder norm in the two-jet domain

The coordinate first derivatives control the Lipschitz constant of the
field uniformly on the unit ball of the domain. At short distances the
extra power of distance makes its Hölder quotient small. At longer
distances only the uniform norm of the field is needed.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff Manifold

namespace FourDimensions.Internal

universe u

variable {n : ℕ} {X : Type u} [MetricSpace X] [CompactSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
  {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {u : U → Field2 n X} {i : U →L[ℝ] HolderSpace α X ℝ}

attribute [local instance] Metric.Sigma.metricSpace arrayModule holderModule

/-- The zeroth-order evaluation map is Lipschitz in operator norm. -/
theorem JetDomain.eval_lipschitz (hu : JetDomain u i) (hm : chart_metric (n := n) (X := X)) :
    ∃ K : ℝ, 0 < K ∧ ∀ v x y, ‖(u v).val x - (u v).val y‖ ≤ K * dist x y * ‖v‖ := by
  obtain ⟨hi,S,_,hs,E,hE⟩ := hu
  let F (x : X) := (holderEval α ℝ x).comp i
  have hl : LocallyLipschitzOn univ F := by
    intro x _
    obtain ⟨t,ht,hx,hxt⟩ := hs.2 x
    obtain ⟨he,ho,_,_⟩ := hs.1 _ ht
    obtain ⟨W,hW,hsub,_,L,_,hL,hpair⟩ := hm t.1 he x hx
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho _ hxt
    let V := W ∩ t.1 ⁻¹' ball (t.1 x) r
    have hV : V ∈ 𝓝 x :=
      inter_mem hW ((t.1.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ hr))
    refine ⟨⟨L,hL.le⟩,V,mem_nhdsWithin_of_mem_nhds hV,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro y hy z hz
    rw [dist_eq_norm]
    change ‖F y - F z‖ ≤ L * dist y z
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hn : ‖(E v).val‖ ≤ ‖v‖ := (E.norm_map v).le
    obtain ⟨hd,hb,_⟩ := (hE v).patch hs hn ⟨t,ht⟩
    let f := (u v).val ∘ t.1.symm
    have hder (p : Rn n) (hp : p ∈ ball (t.1 x) r) : ‖fderiv ℝ f p‖ ≤ ‖v‖ := by
      rw [← norm_iteratedFDeriv_one]
      exact hb 1 (by decide) p (hball hp)
    have h := (convex_ball (t.1 x) r).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => (hd p (hball hp)).differentiableAt (by norm_num)) hder hz.2 hy.2
    change ‖holderEval α ℝ y (i v) - holderEval α ℝ z (i v)‖ ≤ _
    rw [hi, hi, mul_comm _ ‖v‖]
    simp only [Function.comp_apply, t.1.left_inv (hsub hy.1), t.1.left_inv (hsub hz.1)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hpair y hy.1 z hz.1).2 (norm_nonneg _))
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact isCompact_univ
  refine ⟨(K : ℝ) + 1, by positivity, fun v x y => ?_⟩
  have h := hK.dist_le_mul x (mem_univ _) y (mem_univ _)
  rw [dist_eq_norm] at h
  rw [← hi, ← hi]
  exact ((F x - F y).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg))
    (norm_nonneg _))

/-- The inclusion into the Hölder space has arbitrarily small coefficient
on the two-jet norm at the expense of a multiple of the uniform norm. -/
theorem JetDomain.interpolate (hu : JetDomain u i) (hm : chart_metric (n := n) (X := X))
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖i v‖ ≤ η * ‖v‖ + C * fieldSup (u v) := by
  obtain ⟨K,hK,hlip⟩ := hu.eval_lipschitz hm
  let β := 1 - α.val
  have hβ : 0 < β := sub_pos.mpr α.property.2
  let r := (η / K) ^ β⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hscale : K * r ^ β = η := by
    rw [show r = (η / K) ^ β⁻¹ from rfl, Real.rpow_inv_rpow (by positivity) hβ.ne',
      mul_div_cancel₀ _ hK.ne']
  let C := max 1 (2 / r ^ α.val)
  have hC : 1 ≤ C := le_max_left _ _
  have hC' : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C,hC',fun v => ?_⟩
  let B := η * ‖v‖ + C * fieldSup (u v)
  have hs : 0 ≤ fieldSup (u v) := norm_nonneg _
  have hb : C * fieldSup (u v) ≤ B := le_add_of_nonneg_left (by positivity)
  have hb' : 0 ≤ B := (mul_nonneg hC' hs).trans hb
  have hv (x : X) : ‖(u v).val x‖ ≤ fieldSup (u v) :=
    (⟨(u v).val,(u v).property.continuous⟩ : C(X, ℝ)).norm_coe_le_norm x
  have hpair (x y : X) : ‖(u v).val x - (u v).val y‖ ≤ B * dist x y ^ α.val := by
    rcases le_total (dist x y) r with h | h
    · have hk : K * dist x y ^ β ≤ η :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg h hβ.le) hK.le).trans_eq hscale
      have he : dist x y ^ β * dist x y ^ α.val = dist x y := by
        rw [← Real.rpow_add_of_nonneg dist_nonneg hβ.le α.property.1.le,
          show β + α.val = 1 from sub_add_cancel _ _, Real.rpow_one]
      apply (hlip v x y).trans
      calc
        _ = K * dist x y ^ β * ‖v‖ * dist x y ^ α.val := by
          rw [mul_right_comm _ ‖v‖, mul_assoc K (dist x y ^ β), he]
        _ ≤ B * dist x y ^ α.val := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right hk (norm_nonneg v)).trans
            (le_add_of_nonneg_right (mul_nonneg hC' hs))) (by positivity)
    · have hc : 2 ≤ C * dist x y ^ α.val :=
        ((div_le_iff₀ (Real.rpow_pos_of_pos hr α.val)).mp (le_max_right 1 _)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le h α.property.1.le) hC')
      apply (norm_sub_le _ _).trans
      apply (add_le_add (hv x) (hv y)).trans
      rw [← two_mul]
      apply (mul_le_mul_of_nonneg_right hc hs).trans
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
  obtain ⟨w,hw,he⟩ := (holderSpace_ball (α := α) (u v).val hb').mpr
    ⟨fun x => (hv x).trans ((le_mul_of_one_le_left hs hC).trans hb),hpair⟩
  have heq : i v = w := holderEval_ext fun x => (hu.1 v x).trans (he x).symm
  rw [heq]
  exact hw

end FourDimensions.Internal
end
end
