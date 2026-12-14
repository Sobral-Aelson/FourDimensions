module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Differentiation on a fixed compact parameter interval -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open Metric MeasureTheory
open scoped Interval

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set D} {f : D × ℝ → E}

private def firstDerivative (f : D × ℝ → E) (p : D × ℝ) :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ D ℝ)

omit [FiniteDimensional ℝ D] in
private theorem first_smooth {x : D} {t : ℝ} (hf : ContDiffAt ℝ ∞ f (x,t)) :
    ContDiffAt ℝ ∞ (firstDerivative f) (x,t) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

private theorem segment_deriv (hs : IsOpen s)
    (hf : ∀ x ∈ s, ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ ∞ f (x,t))
    (x : D) (hx : x ∈ s) :
    HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, f (y,t))
      (∫ t in (0:ℝ)..1, firstDerivative f (x,t)) x := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  have hc (y : D) (hy : y ∈ s) :
      ContinuousOn (fun t => f (y,t)) (uIcc (0:ℝ) 1) := fun t ht =>
    ((hf y hy t ht).continuousAt.comp
      (f := fun u => (y,u)) (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hk : ContinuousOn (firstDerivative f)
      (closedBall x r ×ˢ uIcc (0:ℝ) 1) := fun p hp =>
    (first_smooth (hf _ (hsub hp.1) _ hp.2)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x r).prod isCompact_uIcc).exists_bound_of_continuousOn hk
  have hd : ContinuousOn (fun t => firstDerivative f (x,t)) (uIcc (0 : ℝ) 1) :=
    fun t ht => ((first_smooth (hf x hx t ht)).continuousAt.comp
      (f := fun u => (x,u)) (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => f (y,t)) (F' := fun y t => firstDerivative f (y,t))
    (bound := fun _ => C) (closedBall_mem_nhds x hr) ?_ (hc x hx).intervalIntegrable
    ((hd.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (ae_of_all _ (fun t ht y hy => hC (y,t) ⟨hy,uIoc_subset_uIcc ht⟩))
    intervalIntegrable_const (ae_of_all _ ?_)
  · filter_upwards [hs.mem_nhds hx] with y hy
    exact ((hc y hy).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · intro t ht y hy
    exact ((hf y (hsub hy) t (uIoc_subset_uIcc ht)).differentiableAt
      (by simp)).hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))

/-- Joint smoothness near each integration segment implies smoothness of its integral. -/
theorem smooth_segment_integral (hs : IsOpen s)
    (hf : ∀ x ∈ s, ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ ∞ f (x,t)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0:ℝ)..1, f (x,t)) s := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (segment_deriv hs hf x hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (segment_deriv hs hf x hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih (f := firstDerivative f) (fun x hx t ht => first_smooth (hf x hx t ht))).congr
      fun x hx => (segment_deriv hs hf x hx).fderiv

end FourDimensions.Internal
end
end
