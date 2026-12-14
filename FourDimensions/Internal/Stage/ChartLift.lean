module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Pulling a scalar function back through a chart and extending by zero -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace FourDimensions.Internal

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The pullback on the chart source, with value zero elsewhere. -/
def chartPull (e : OpenPartialHomeomorph X Y) (g : Y → ℝ) : X → ℝ :=
  e.source.indicator (g ∘ e)

theorem chartPull_of_mem (e : OpenPartialHomeomorph X Y) (g : Y → ℝ)
    {x : X} (hx : x ∈ e.source) : chartPull e g x = g (e x) :=
  indicator_of_mem hx _

theorem chartPull_of_notMem (e : OpenPartialHomeomorph X Y) (g : Y → ℝ)
    {x : X} (hx : x ∉ e.source) : chartPull e g x = 0 :=
  indicator_of_notMem hx _

theorem tsupport_chartPull_subset [T2Space X] {e : OpenPartialHomeomorph X Y}
    {K : Set Y} (hK : IsCompact K) (hsub : K ⊆ e.target) {g : Y → ℝ}
    (hg : tsupport g ⊆ K) : tsupport (chartPull e g) ⊆ e.symm '' K := by
  refine closure_minimal ?_ (hK.image_of_continuousOn (e.continuousOn_symm.mono hsub)).isClosed
  intro x hx
  have hx' : chartPull e g x ≠ 0 := hx
  have hxS : x ∈ e.source := by
    by_contra hn
    exact hx' (chartPull_of_notMem e g hn)
  rw [chartPull_of_mem e g hxS] at hx'
  exact ⟨e x,hg (subset_closure (show e x ∈ Function.support g from hx')),e.left_inv hxS⟩

end FourDimensions.Internal
end
end
