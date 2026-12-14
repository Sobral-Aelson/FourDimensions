module

public import FourDimensions.Internal.Rational.Domains
import FourDimensions.Internal.Rational.Cover

/-! # Open chart covers adapted to prescribed compact patches -/

public section
noncomputable section
set_option autoImplicit false
open Set

namespace FourDimensions.Internal

/-- Enlarge the prescribed compact patches in their own charts and add
enough patches to cover the whole manifold. Each enlarged patch has
compact closure in the corresponding coordinate target. -/
theorem exists_openChartCover {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
    [ChartedSpace (Rn n) X] {S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))}
    (hS : S.Finite)
    (hs : ∀ t ∈ S, t.1 ∈ atlas (Rn n) X ∧ IsCompact t.2 ∧ t.2 ⊆ t.1.target) :
    ∃ S' : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n)),
      S'.Finite ∧ openChartCover S' ∧ ∀ t ∈ S, ∃ t' ∈ S', t'.1 = t.1 ∧ t.2 ⊆ t'.2 := by
  obtain ⟨T, hT, ht, hc⟩ := finite_patch_cover n X
  have hr (t) (h : t ∈ S ∪ T) :
      t.1 ∈ atlas (Rn n) X ∧ IsCompact t.2 ∧ t.2 ⊆ t.1.target :=
    h.elim (hs t) (ht t)
  choose! V ho hv hcl hk using fun t (h : t ∈ S ∪ T) =>
    exists_open_between_and_isCompact_closure (hr t h).2.1 t.1.open_target (hr t h).2.2
  let F := fun t : OpenPartialHomeomorph X (Rn n) × Set (Rn n) => (t.1, V t)
  refine ⟨Set.image F (S ∪ T), (hS.union hT).image F, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨t, h, rfl⟩
    exact ⟨(hr t h).1, ho t h, hk t h, hcl t h⟩
  · intro p
    obtain ⟨t, h, hp, hx⟩ := hc p
    have hu : t ∈ S ∪ T := Or.inr h
    exact ⟨F t, mem_image_of_mem F hu, hp, hv t hu hx⟩
  · intro t h
    have hu : t ∈ S ∪ T := Or.inl h
    exact ⟨F t, mem_image_of_mem F hu, rfl, hv t hu⟩

end FourDimensions.Internal
end
end
