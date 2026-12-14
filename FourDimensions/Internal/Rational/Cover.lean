module

public import FourDimensions.Statements.Field2
public import FourDimensions.Statements.HolderPatch

/-! # Compact chart covers and the strict uniform tolerance -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open Metric
open scoped Manifold

variable {n : ℕ} {X : Type*} [MetricSpace X]

/-- A finite collection of compact coordinate patches of precisely the
kind quantified over by Proposition 6.1, covering the entire manifold. -/
theorem finite_patch_cover (n : ℕ) (X : Type*) [MetricSpace X] [CompactSpace X]
    [ChartedSpace (Rn n) X] :
    ∃ S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n)),
      S.Finite ∧ (∀ t ∈ S, t.1 ∈ atlas (Rn n) X ∧ IsCompact t.2 ∧ t.2 ⊆ t.1.target) ∧
      ∀ p : X, ∃ t ∈ S, p ∈ t.1.source ∧ t.1 p ∈ t.2 := by
  let e := chartAt (Rn n) (M := X)
  have hx (x : X) : x ∈ (e x).source := mem_chart_source _ _
  have he (x : X) : (e x).target ∈ 𝓝 (e x x) :=
    (e x).open_target.mem_nhds ((e x).map_source (hx x))
  choose r hr hs using fun x => Metric.nhds_basis_closedBall.mem_iff.mp (he x)
  let U := fun x => (e x).source ∩ (e x) ⁻¹' ball (e x x) (r x)
  have ho (x : X) : IsOpen (U x) := (e x).isOpen_inter_preimage isOpen_ball
  have hU : (univ : Set X) ⊆ ⋃ x, U x :=
    fun x _ => mem_iUnion.mpr ⟨x, hx x, mem_ball_self (hr x)⟩
  obtain ⟨s, hcov⟩ := isCompact_univ.elim_finite_subcover U ho hU
  let k := fun x => (e x, closedBall (e x x) (r x))
  refine ⟨Set.image k (s : Set X), s.finite_toSet.image k, ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨chart_mem_atlas _ x, isCompact_closedBall _ _, hs x⟩
  · intro p
    obtain ⟨x,hx',hp⟩ := mem_iUnion₂.mp (hcov (mem_univ p))
    exact ⟨k x,⟨x,hx',rfl⟩,hp.1,ball_subset_closedBall hp.2⟩

/-- Zeroth-order control on a covering family is enough to retain the
strict phase separation in the second application of Proposition 6.1. -/
theorem patch_sup_bound {α : Ioo (0 : ℝ) 1} {δ : ℝ}
    {S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))}
    (hc : ∀ p : X, ∃ t ∈ S, p ∈ t.1.source ∧ t.1 p ∈ t.2)
    {u v : X → ℝ}
    (hp : ∀ t ∈ S, holder_patch α δ t.2 (fun y => u (t.1.symm y) - v (t.1.symm y)))
    (p : X) : |u p - v p| ≤ δ := by
  obtain ⟨t, ht, hs, hx⟩ := hc p
  have h := (hp t ht).2.1 0 (by decide) (t.1 p) hx
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, t.1.left_inv hs] at h

end FourDimensions.Internal
end
end

