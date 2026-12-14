module

public import FourDimensions.Internal.Stage.CutField
import FourDimensions.Internal.Stage.PatchCommutator
import FourDimensions.Internal.Stage.ChartTransport

/-! # A shifted solver for one manifold patch -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold NNReal

namespace FourDimensions.Internal

universe u
variable {n : ℕ} {X : Type u} [MetricSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
  {F : Sym → ℝ} {H : Field2 n X → X → Sym} {h : Field2 n X}

attribute [local instance] arrayModule holderModule


variable {e : OpenPartialHomeomorph X (Rn n)} {χ : Rn n → ℝ} {ψ : X → ℝ}
  {L : Rn n → HessOp n} {d : Rn n → (Rn n →L[ℝ] ℝ) →L[ℝ] ℝ}

attribute [local instance] hessGroup hessSpace


theorem solve_one_patch [CompactSpace X] (hm : chart_metric (n := n) (X := X))
    (hc : ellipticCharts F H h) (he : e ∈ atlas (Rn n) X)
    (hL : ContDiffOn ℝ ∞ L e.target) (hd : ContDiffOn ℝ ∞ d e.target)
    (hcoord : ∀ g : Field2 n X, ∀ y ∈ e.target, linearized F H h g (e.symm y) -
        g.val (e.symm y) * linearized F H h (fieldConst n X 1) (e.symm y) =
        L y (fderiv ℝ (fderiv ℝ (g.val ∘ e.symm)) y) + d y (fderiv ℝ (g.val ∘ e.symm) y))
    {U : Set (Rn n)} {K : ℝ} (hK : 0 ≤ K)
    (hsol : ∀ κ : ℝ, 1 ≤ κ → ∃ R : HolderSpace α (Rn n) ℝ → Rn n → ℝ,
      (∀ w z, R (w-z) = R w - R z) ∧
      ∀ w, ContDiff ℝ 2 (R w) ∧ ScaledJetBounds α κ (K * ‖w‖) (R w) ∧
        ∀ y ∈ U, L y (fderiv ℝ (fderiv ℝ (R w)) y) - κ * R w y = holderEval α ℝ y w)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hs : tsupport χ ⊆ e.target) (hsU : tsupport χ ⊆ U)
    (hψ : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ ψ) (hsub : tsupport ψ ⊆ e.source)
    (hone : ∀ x ∈ tsupport ψ, χ (e x) = 1) :
    PatchSolver α F H h ψ := by
  obtain ⟨D,hD,P,hP,hPb,hPe⟩ := chart_holder_push α hm he hψ hsub
  obtain ⟨C,hC,hres⟩ := patch_commutator α e.open_target hL hd hχ hcχ hs
  obtain ⟨B,hB,hpull⟩ := chartPull_bound α hm he hcχ.isCompact hs
  refine ⟨B * C * K * D,by positivity,fun κ hk => ?_⟩
  obtain ⟨R,hR,hRb⟩ := hsol κ hk
  let u := fun w => R (P w)
  let E := fun w => chartPull e (patchResidual L d χ (u w))
  have hjet (w) : ScaledJetBounds α κ (K * (D * ‖w‖)) (u w) :=
    ((hRb (P w)).2.1).mono (zero_le_one.trans hk) (mul_le_mul_of_nonneg_left (hPb w) hK)
  choose T ht using (fun w => cut_field he hχ hcχ hs (hRb (P w)).1 (hjet w))
  have heq (w z x) : E (w-z) x = E w x - E z x := by
    unfold E u
    by_cases hx : x ∈ e.source
    · rw [chartPull_of_mem e _ hx,chartPull_of_mem e _ hx,chartPull_of_mem e _ hx,hP,hR]
      exact patchResidual_sub L d hχ (hRb _).1 (hRb _).1 _
    · simp only [chartPull_of_notMem e _ hx,sub_zero]
  have hest (w : HolderSpace α X ℝ) :
      let Q := B*C*K*D * Real.sqrt (1/κ) * ‖w‖
      (∀ x, ‖E w x‖ ≤ Q) ∧ ∀ x y, ‖E w x - E w y‖ ≤ Q * dist x y ^ α.val := by
    obtain ⟨hsupp,hv,hv'⟩ := hres κ hk _ (by positivity : 0 ≤ K * (D * ‖w‖))
      (u w) (hRb (P w)).1 (hjet w)
    have h := hpull _ (by positivity : 0 ≤ C * (K * (D * ‖w‖)) * Real.sqrt (1 / κ))
      (patchResidual L d χ (u w)) hsupp hv hv'
    rw [show B * (C * (K * (D * ‖w‖)) * Real.sqrt (1 / κ)) =
      B*C*K*D * Real.sqrt (1/κ) * ‖w‖ by ring] at h
    exact h
  refine ⟨T,E,HolderError.of_sub heq (fun w => (hest w).1) (fun w => (hest w).2),
    fun w => (ht w).2,fun w x => ?_⟩
  apply cut_field_equation hc hcχ hs hsub hone hcoord _ (ht w).1 x
  exact fun y hy => ((hRb (P w)).2.2 y (hsU hy)).trans (hPe w y)

/-- Every point has a single neighborhood suitable for all smooth
partition functions supported there. -/
theorem patch_solver_near [CompactSpace X] (hm : chart_metric (n := n) (X := X))
    (α : Ioo (0 : ℝ) 1) (hF : ContDiff ℝ ∞ F)
    (hh : ContMDiff 𝓘(ℝ,Rn n) 𝓘(ℝ,Sym) ∞ (H h))
    (hc : ellipticCharts F H h) (p : X) :
    ∃ V ∈ 𝓝 p, ∀ ψ : X → ℝ, ContMDiff 𝓘(ℝ,Rn n) 𝓘(ℝ,ℝ) ∞ ψ →
      tsupport ψ ⊆ V → PatchSolver α F H h ψ := by
  let e := chartAt (Rn n) p
  have he : e ∈ atlas (Rn n) X := chart_mem_atlas _ _
  have hp : p ∈ e.source := mem_chart_source _ _
  obtain ⟨L,d,hL,hd,hcoord,U,hU,heU,K,hK,hsol⟩ := shift_coordinates α hc hF hh he hp
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU
  let χ : ContDiffBump (e p) := ⟨r/4,r/2,by positivity,by linarith⟩
  have hs : tsupport (⇑χ) ⊆ U := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hb := Metric.ball_mem_nhds (e p) (show 0 < χ.rIn from χ.rIn_pos)
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e p) χ.rIn,inter_mem (e.open_source.mem_nhds hp)
    ((e.continuousAt hp).preimage_mem_nhds hb),fun ψ hψ hsub => ?_⟩
  exact solve_one_patch hm hc he hL hd hcoord hK hsol χ.contDiff χ.hasCompactSupport
    (hs.trans heU) hs hψ (hsub.trans inter_subset_left)
    (fun x hx => χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hsub hx).2))

/-- The shifted equation is solvable for all scalar Hölder data, on
every admitted compact manifold in the original universe. -/
theorem shifted_solvability [CompactSpace X] (hm : chart_metric (n := n) (X := X)) :
    ShiftedSolvability n X := by
  apply shiftedSolvability_of_approximate hm
  intro α F H h hF hh hc
  exact (PatchSolver.global hc (patch_solver_near hm α hF hh hc)).correct

theorem schauder_path [CompactSpace X] (hm : chart_metric (n := n) (X := X)) :
    SchauderPath n X :=
  schauder_path_of_solvability hm (shifted_solvability hm)

end FourDimensions.Internal
end
end
