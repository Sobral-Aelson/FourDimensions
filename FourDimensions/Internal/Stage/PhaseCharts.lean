module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Linarith

/-! # Short isometric charts for a real phase circle -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal.Cylinder

/-- Each sufficiently short phase interval gives an isometric chart.
At every real lift of a point in its source, the chart composed with
the quotient map is locally a translation. -/
theorem phase_chart (p : ℝ) [Fact (0 < p)] (x : AddCircle p) :
    ∃ e : OpenPartialHomeomorph (AddCircle p) ℝ, x ∈ e.source ∧
      (∀ t ∈ e.target, e.symm t = (↑t : AddCircle p)) ∧
      (∀ t : ℝ, (↑t : AddCircle p) ∈ e.source →
        ContDiffAt ℝ ∞ (fun s : ℝ => e (↑s : AddCircle p)) t) ∧
      ∀ y ∈ e.source, ∀ z ∈ e.source, dist (e y) (e z) = dist y z := by
  have hp : 0 < p := Fact.out
  obtain ⟨a, _, ha⟩ := AddCircle.eq_coe_Ico x
  let q := (AddCircle.openPartialHomeomorphCoe p (a - p / 2)).restrOpen
    (Ioo (a - p / 8) (a + p / 8)) isOpen_Ioo
  let e := q.symm
  have hq (t : ℝ) : e.symm t = (↑t : AddCircle p) := rfl
  have hlift (y : AddCircle p) (hy : y ∈ e.source) : (↑(e y) : AddCircle p) = y :=
    e.left_inv hy
  refine ⟨e, ?_, fun t _ => hq t, ?_, ?_⟩
  · have h : a ∈ q.source := by
      change a ∈ Ioo (a - p / 2) (a - p / 2 + p) ∩ Ioo (a - p / 8) (a + p / 8)
      exact ⟨⟨by linarith only [hp], by linarith only [hp]⟩,
        ⟨by linarith only [hp], by linarith only [hp]⟩⟩
    rw [← ha]
    exact q.map_source h
  · intro t ht
    let f := fun s : ℝ => s - t + e (↑t : AddCircle p)
    have hf : ContDiff ℝ ∞ f := (contDiff_id.sub contDiff_const).add contDiff_const
    have ht' : f t ∈ e.target := by
      unfold f
      rw [sub_self, zero_add]
      exact e.map_source ht
    apply hf.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(hf.continuous.tendsto t).eventually
      (e.open_target.eventually_mem ht')] with s hs
    have hqs : e.symm (f s) = (↑s : AddCircle p) := by
      unfold f
      rw [hq, AddCircle.coe_add, AddCircle.coe_sub, hlift _ ht, sub_add_cancel]
    rw [← hqs, e.right_inv hs]
  · intro y hy z hz
    have hy' : e y ∈ Ioo (a - p / 8) (a + p / 8) := (e.map_source hy).2
    have hz' : e z ∈ Ioo (a - p / 8) (a + p / 8) := (e.map_source hz).2
    have h : |e y - e z| ≤ |p| / 2 := by
      rw [abs_of_pos hp, abs_le]
      exact ⟨by linarith only [hy'.1, hz'.2, hp], by linarith only [hy'.2, hz'.1, hp]⟩
    rw [Real.dist_eq, ← (AddCircle.norm_coe_eq_abs_iff p hp.ne').mpr h,
      AddCircle.coe_sub, hlift _ hy, hlift _ hz, dist_eq_norm]

end FourDimensions.Internal.Cylinder
end
end
