module

public import FourDimensions.Internal.Stage.JetAction
public import FourDimensions.Internal.Stage.LocalHolder

/-! # Bounded action of affine differential operators in the Hölder norm -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

universe u
variable {n : ℕ} {X : Type u} [MetricSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
  {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]

attribute [local instance] Metric.Sigma.metricSpace arrayModule holderModule

/-- A linear action with Hölder values is bounded once its point evaluations
are continuous. Completeness here is the completeness of the actual domain. -/
private theorem bounded_holder_action [CompleteSpace U] (f : U → X → Sym)
    (hex : ∀ v, ∃ w : HolderSpace α X Sym, ∀ x, holderEval α Sym x w = f v x)
    (hcont : ∀ x, Continuous (fun v => f v x))
    (hline : ∀ v w (c : ℝ) x, f (v + c • w) x = f v x + c • f w x) :
    ∃ A : U →L[ℝ] HolderSpace α X Sym, ∀ v x, holderEval α Sym x (A v) = f v x := by
  choose F hF using hex
  have hadd (v w : U) : F (v + w) = F v + F w := by
    apply holderEval_ext
    intro x
    rw [map_add, hF, hF, hF]
    simpa only [one_smul] using hline v w 1 x
  have hz : F 0 = 0 := by
    have h := hadd 0 0
    rw [zero_add, left_eq_add] at h
    exact h
  let A : U →ₗ[ℝ] HolderSpace α X Sym :=
    { toFun := F
      map_add' := hadd
      map_smul' := by
        intro c v
        apply holderEval_ext
        intro x
        have h := hline 0 v c x
        rw [zero_add, ← hF 0, hz, map_zero, zero_add] at h
        rw [map_smul, hF, hF]
        exact h }
  have hA : Continuous A := by
    apply A.continuous_of_seq_closed_graph
    intro seq v w hv hw
    apply holderEval_ext
    intro x
    have h₁ := ((holderEval α Sym x).continuous.tendsto w).comp hw
    have h₂ := ((hcont x).tendsto v).comp hv
    change holderEval α Sym x w = holderEval α Sym x (F v)
    rw [hF]
    apply tendsto_nhds_unique h₁
    exact h₂.congr (fun k => (hF (seq k) x).symm)
  exact ⟨⟨A,hA⟩,hF⟩

private theorem holder_of_smooth [CompactSpace X]
    (hmetric : chart_metric (n := n) (X := X)) {f : X → Sym}
    (hf : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ f) (α : Ioo (0 : ℝ) 1) :
    ∃ M : HolderSpace α X Sym, ∀ x, holderEval α Sym x M = f x := by
  obtain ⟨L,hL,hl⟩ := manifold_lip hmetric hf
  apply exists_holder_of_local
  intro x
  refine ⟨Metric.ball x (1 / 2), Metric.ball_mem_nhds x (by norm_num),
    L,hL.le,fun y hy z hz => ?_⟩
  have hs : dist y z ≤ 1 :=
    (dist_triangle_right y z x).trans
      ((add_le_add (Metric.mem_ball.mp hy).le (Metric.mem_ball.mp hz).le).trans (by norm_num))
  refine (hl y z).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hs α.property.1.le α.property.2.le

/-- The chart metric transfers coordinate estimates for both derivative slots.
No symbol or ellipticity condition is needed for this boundedness assertion. -/
theorem holder_action [CompactSpace X] (hmetric : chart_metric (n := n) (X := X)) :
    HolderAction n X := by
  intro α U _ _ u i hu H h hc hh
  obtain ⟨M,hM⟩ := holder_of_smooth hmetric hh α
  have hcont := JetDomain.action_continuous hc hu
  obtain ⟨hi,S,_,hs,E,hE⟩ := hu
  let : CompleteSpace U := E.toIsometryEquiv.completeSpace_iff.mpr inferInstance
  let f (v : U) (x : X) := H (u v) x - H (fieldConst n X 0) x
  have hex (v : U) : ∃ w : HolderSpace α X Sym, ∀ x, holderEval α Sym x w = f v x :=
    exists_holder_of_local α _ (matchesJets.action_local hc hmetric hs (hE v))
  have hline (v w : U) (c : ℝ) (x : X) : f (v + c • w) x = f v x + c • f w x := by
    have heq : u (v + c • w) = fieldLine (u v) (u w) c := by
      apply Subtype.ext
      funext y
      change (u (v + c • w)).val y = (u v).val y + c • (u w).val y
      rw [← hi, ← hi, ← hi, map_add, map_smul, map_add, map_smul]
    let e := chartAt (Rn n) x
    have hx : x ∈ e.source := mem_chart_source _ _
    obtain ⟨_,_,_,_,hcoef⟩ := hc e (chart_mem_atlas _ x)
    have he := coefficients_fieldLine hcoef (e.map_source hx) (u v) (u w) c
    rw [e.left_inv hx] at he
    unfold f
    rw [heq, he]
    abel
  obtain ⟨A,hA⟩ := bounded_holder_action f hex hcont hline
  exact ⟨M,A,hM,hA⟩

end FourDimensions.Internal
end
end
