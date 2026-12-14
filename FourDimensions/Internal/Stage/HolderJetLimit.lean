module

public import FourDimensions.Internal.Stage.LocalPower
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Local uniform limits of Hölder jets -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace FourDimensions.Internal

variable {ι E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
  {α : Ioo (0 : ℝ) 1} {C : ℝ} {U : Set E}

/-- Compactness in the range supplies all pointwise limits along a
single ultrafilter. The shared two-point bound makes convergence locally
uniform and passes to the limit with no change in exponent or constant. -/
theorem holder_ultrafilter_limit [ProperSpace G] (l : Ultrafilter ι)
    (hU : IsOpen U) (f : ι → E → G)
    (hb : ∀ᶠ i in (l : Filter ι), ∀ x ∈ U, ‖f i x‖ ≤ C)
    (hd : ∀ᶠ i in (l : Filter ι), ∀ x ∈ U, ∀ y ∈ U, ‖f i x - f i y‖ ≤ C * ‖x-y‖ ^ α.val) :
    ∃ g : E → G, TendstoLocallyUniformlyOn f g (l : Filter ι) U ∧
      (∀ x ∈ U, ‖g x‖ ≤ C) ∧ ∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ C * ‖x-y‖ ^ α.val := by
  let g := fun x => (l : Filter ι).limUnder (fun i => f i x)
  have hg (x) (hx : x ∈ U) : Tendsto (fun i => f i x) (l : Filter ι) (𝓝 (g x)) := by
    have hm : closedBall (0 : G) C ∈ Ultrafilter.map (fun i => f i x) l :=
      Ultrafilter.mem_map.mpr (hb.mono (fun i hi => mem_closedBall_zero_iff.mpr (hi x hx)))
    obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0 : G) C).ultrafilter_le_nhds' _ hm
    rw [Ultrafilter.coe_map] at hy
    exact tendsto_nhds_limUnder ⟨y,hy⟩
  have hgd (x) (hx : x ∈ U) (y) (hy : y ∈ U) : ‖g x - g y‖ ≤ C * ‖x-y‖ ^ α.val :=
    le_of_tendsto ((hg x hx).sub (hg y hy)).norm (hd.mono (fun _ hi => hi x hx y hy))
  refine ⟨g,?_,fun x hx => le_of_tendsto (hg x hx).norm (hb.mono fun _ hi => hi x hx),hgd⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hc : ContinuousAt (fun y => C * ‖y-x‖ ^ α.val) x :=
    continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).norm.rpow_const
      (Or.inr α.property.1.le))
  have hε' : 0 < ε/3 := by positivity
  have hs : ∀ᶠ y in 𝓝 x, C * ‖y-x‖ ^ α.val < ε/3 :=
    hc.eventually_lt continuousAt_const (by
      simpa only [sub_self,norm_zero,Real.zero_rpow α.property.1.ne',mul_zero] using hε')
  refine ⟨U ∩ {y | C * ‖y-x‖ ^ α.val < ε/3},
    mem_nhdsWithin_of_mem_nhds (inter_mem (hU.mem_nhds hx) hs),?_⟩
  filter_upwards [hd,Metric.tendsto_nhds.mp (hg x hx) _ hε'] with i hi hi'
  intro y hy
  apply (dist_triangle4_right (g y) (f i y) (g x) (f i x)).trans_lt
  have hy' : C * ‖y-x‖ ^ α.val < ε/3 := hy.2
  rw [dist_eq_norm,dist_eq_norm,dist_comm (g x)]
  have h₀ := (hgd y hy.1 x hx).trans_lt hy'
  have h₁ := (hi y hy.1 x hx).trans_lt hy'
  linarith only [h₀,h₁,hi']

variable [NormedSpace ℝ E] [NormedSpace ℝ G]

private theorem derivative_of_local_limit {l : Filter ι} [l.NeBot] {f : ι → E → G}
    {g : E → G} {A : E → E →L[ℝ] G} (hU : IsOpen U)
    (hf : ∀ᶠ i in l, DifferentiableOn ℝ (f i) U)
    (hg : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (ha : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (f i)) A l U)
    (x : E) (hx : x ∈ U) : HasFDerivAt g (A x) x := by
  have h := tendstoLocallyUniformlyOn_iff_filter.mp ha x hx
  rw [hU.nhdsWithin_eq hx] at h
  apply hasFDerivAt_of_tendstoUniformlyOnFilter (f := f) h _ (hU.eventually_mem hx |>.mono hg)
  filter_upwards [hf.prod_mk (hU.eventually_mem hx)] with p hp
  exact (hp.1.differentiableAt (hU.mem_nhds hp.2)).hasFDerivAt

/-- A pointwise limit with uniform Hölder estimates for both derivative
slots is C² with the same Hölder estimate on its Hessian. The estimates
and differentiability may hold only eventually in the given filter. -/
theorem contDiffOn_two_of_holder_bounds [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    {l : Filter ι} [l.NeBot] {f : ι → E → G} {g : E → G} {D : ℝ} (hU : IsOpen U)
    (hg : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hf : ∀ᶠ i in l, ContDiffOn ℝ 2 (f i) U)
    (h₁ : ∀ᶠ i in l, ∀ x ∈ U, ‖fderiv ℝ (f i) x‖ ≤ C)
    (h₂ : ∀ᶠ i in l, ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ (f i) x - fderiv ℝ (f i) y‖ ≤ C * ‖x-y‖ ^ α.val)
    (h₃ : ∀ᶠ i in l, ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ (f i)) x‖ ≤ D)
    (h₄ : ∀ᶠ i in l, ∀ x ∈ U, ∀ y ∈ U,
      ‖fderiv ℝ (fderiv ℝ (f i)) x - fderiv ℝ (fderiv ℝ (f i)) y‖ ≤ D * ‖x-y‖ ^ α.val) :
    ContDiffOn ℝ 2 g U ∧
      (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ D) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖ ≤ D * ‖x-y‖ ^ α.val := by
  let p := Ultrafilter.of l
  have hp : (p : Filter ι) ≤ l := Ultrafilter.of_le l
  obtain ⟨A,hA,_,_⟩ := holder_ultrafilter_limit p hU (fun i => fderiv ℝ (f i))
    (h₁.filter_mono hp) (h₂.filter_mono hp)
  obtain ⟨B,hB,hb,hd⟩ := holder_ultrafilter_limit p hU (fun i => fderiv ℝ (fderiv ℝ (f i)))
    (h₃.filter_mono hp) (h₄.filter_mono hp)
  have hc := hf.filter_mono hp
  have hc₁ : ∀ᶠ i in (p : Filter ι), ContDiffOn ℝ 1 (fderiv ℝ (f i)) U :=
    hc.mono (fun _ h => h.fderiv_of_isOpen hU (by norm_num))
  have dg := derivative_of_local_limit (g := g) hU
    (hc.mono fun _ h => h.differentiableOn (by norm_num))
    (fun x hx => (hg x hx).mono_left hp) hA
  have dA := derivative_of_local_limit (f := fun i => fderiv ℝ (f i)) (g := A) hU
    (hc₁.mono fun _ h => h.differentiableOn one_ne_zero)
    (fun _ hx => hA.tendsto_at hx) hB
  have he (x) (hx : x ∈ U) : fderiv ℝ (fderiv ℝ g) x = B x := by
    have heq : fderiv ℝ g =ᶠ[𝓝 x] A := (hU.eventually_mem hx).mono fun y hy => (dg y hy).fderiv
    exact heq.fderiv_eq.trans (dA x hx).fderiv
  have hBc := hB.continuousOn (hc₁.mono
    (fun _ h => h.continuousOn_fderiv_of_isOpen hU le_rfl)).frequently
  refine ⟨?_,fun x hx => ?_,fun x hx y hy => ?_⟩
  · have hAc : ContDiffOn ℝ 1 A U := by
      refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).mpr
        ⟨fun x hx => (dA x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact contDiffOn_zero.mpr (hBc.congr fun x hx => (dA x hx).fderiv)
    exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hU).mpr
      ⟨fun x hx => (dg x hx).differentiableAt.differentiableWithinAt,by simp,
        hAc.congr fun x hx => (dg x hx).fderiv⟩
  · rw [he x hx]
    exact hb x hx
  · rw [he x hx,he y hy]
    exact hd x hx y hy

end FourDimensions.Internal
end
end
