module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth prescriptions near a compact set

Two nested compact neighborhoods separate the interpolation problem
from the region where the extension must vanish. On the intervening
open set all scalar values are allowed.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Glue smooth local selections on a neighborhood of a compact set, with
compact support inside the prescribed open set. -/
theorem compact_smooth_selection {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {T : E → Set ℝ} (hT : ∀ x, Convex ℝ (T x))
    (hloc : ∀ p ∈ K, ∃ f : E → ℝ, ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ f y ∧ f y ∈ T y) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ∀ p ∈ K, ∀ᶠ y in 𝓝 p, f y ∈ T y := by
  let V := ⋃ f : E → ℝ, {p | ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ f y ∧ f y ∈ T y}
  have hv : IsOpen V := isOpen_iUnion fun _ => isOpen_setOfPred_eventually_nhds
  have hKV : K ⊆ V := fun p hp => mem_iUnion.mpr (hloc p hp)
  obtain ⟨W,hw,hKW,hWU⟩ := exists_compact_between hK hU hKU
  obtain ⟨L,hl,hKL,hLV⟩ := exists_compact_between hK (isOpen_interior.inter hv)
    (subset_inter hKW hKV)
  let t (p : E) := {v : ℝ | (p ∈ L → v ∈ T p) ∧ (p ∉ W → v = 0)}
  have ht (p : E) : Convex ℝ (t p) := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun hp => hT p (hx.1 hp) (hy.1 hp) ha hb hab, ?_⟩
    intro hp
    rw [hx.2 hp, hy.2 hp, smul_zero, smul_zero, add_zero]
  have hs (p : E) : ∃ s ∈ 𝓝 p, ∃ f : E → ℝ, ContDiffOn ℝ ∞ f s ∧ ∀ y ∈ s, f y ∈ t y := by
    by_cases hp : p ∈ L
    · obtain ⟨f,hf⟩ := mem_iUnion.mp (hLV hp).2
      have hf' : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ f y ∧ f y ∈ T y := hf
      have hw' := isOpen_interior.mem_nhds (hLV hp).1
      refine ⟨_, inter_mem hw' hf', f, fun _ hy => hy.2.1.contDiffWithinAt, ?_⟩
      exact fun _ hy => ⟨fun _ => hy.2.2, fun hn => (hn (interior_subset hy.1)).elim⟩
    · exact ⟨Lᶜ, hl.isClosed.isOpen_compl.mem_nhds hp, fun _ => 0, contDiffOn_const,
        fun _ hy => ⟨fun h => (hy h).elim, fun _ => rfl⟩⟩
  obtain ⟨f,hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E) (n := ⊤) ht
    (by simpa only [contMDiffOn_iff_contDiffOn] using hs)
  have hsup : Function.support (⇑f) ⊆ W := fun p hp => by
    by_contra hn
    exact hp ((hf p).2 hn)
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff,
    HasCompactSupport.of_support_subset_isCompact hw hsup,
    (closure_minimal hsup hw.isClosed).trans hWU, fun p hp => ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (hKL hp)] with y hy
  exact (hf y).1 (interior_subset hy)

end FourDimensions.Internal
end
end
