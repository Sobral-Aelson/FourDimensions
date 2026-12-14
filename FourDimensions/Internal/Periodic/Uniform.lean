module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Compact control of the periodic remainder -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem small_at_pair {F : ℝ → E → ℝ} (hz : ∀ x, F 0 x = 0) {x y : E}
    (hx : ContDiffAt ℝ 1 (Function.uncurry F) (0,x))
    (hy : ContDiffAt ℝ 1 (Function.uncurry F) (0,y)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z : ℝ × E × E in 𝓝 (0,x,y),
      |F z.1 z.2.1 - F z.1 z.2.2| ≤ δ * ‖z.2.1 - z.2.2‖ := by
  by_cases e : x = y
  · subst y
    let D := fderiv ℝ (Function.uncurry F) (0,x)
    have hzero (v : E) : D (0,v) = 0 := by
      have hd := (hx.differentiableAt_one.hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:ℝ) x)).fderiv
      change fderiv ℝ (F 0) x = _ at hd
      rw [show F 0 = fun _ => 0 from funext hz, fderiv_const_apply] at hd
      exact (congrArg (fun L : E →L[ℝ] ℝ => L v) hd).symm
    have ht : Tendsto (fun z : ℝ × E × E => ((z.1,z.2.1),(z.1,z.2.2)))
        (𝓝 (0,x,x)) (𝓝 (((0:ℝ),x),((0:ℝ),x))) :=
      (show Continuous (fun z : ℝ × E × E => ((z.1,z.2.1),(z.1,z.2.2))) by fun_prop).tendsto _
    filter_upwards [ht.eventually ((hx.hasStrictFDerivAt one_ne_zero).isLittleO.def hδ)]
      with z h
    change ‖F z.1 z.2.1 - F z.1 z.2.2 - D ((z.1,z.2.1) - (z.1,z.2.2))‖ ≤
      δ * ‖(z.1,z.2.1) - (z.1,z.2.2)‖ at h
    simpa [Prod.mk_sub_mk, hzero, Prod.norm_def, -map_sub, Real.norm_eq_abs] using h
  have h₁ : ContinuousAt (fun z : ℝ × E × E => F z.1 z.2.1) (0,x,y) :=
    hx.continuousAt.comp (x := (0,x,y)) (g := Function.uncurry F) (f := fun z : ℝ × E × E => (z.1,z.2.1)) (by fun_prop)
  have h₂ : ContinuousAt (fun z : ℝ × E × E => F z.1 z.2.2) (0,x,y) :=
    hy.continuousAt.comp (x := (0,x,y)) (g := Function.uncurry F) (f := fun z : ℝ × E × E => (z.1,z.2.2)) (by fun_prop)
  have h₃ : ContinuousAt (fun z : ℝ × E × E => δ * ‖z.2.1 - z.2.2‖) (0,x,y) := by fun_prop
  exact ((h₁.sub h₂).abs.eventually_lt h₃ (by
    simpa [hz] using mul_pos hδ (norm_pos_iff.mpr (sub_ne_zero.mpr e)))).mono fun _ h => h.le

/-- An identically zero slice of a jointly C¹ family has nearby slices with
arbitrarily small Lipschitz constant on any fixed compact regular set. -/
theorem small_on_compact {F : ℝ → E → ℝ} (hz : ∀ x, F 0 x = 0) {K : Set E}
    (hK : IsCompact K) (hF : ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry F) (0,x))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ K, ∀ y ∈ K, |F r x - F r y| ≤ δ * ‖x-y‖ := by
  let S : Set (ℝ × E × E) := {z | |F z.1 z.2.1 - F z.1 z.2.2| ≤ δ * ‖z.2.1 - z.2.2‖}
  have h : S ∈ 𝓝 (0:ℝ) ×ˢ 𝓝ˢ (K ×ˢ K) := by
    apply (hK.prod hK).mem_prod_nhdsSet_of_forall
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [← nhds_prod_eq]
    exact small_at_pair hz (hF x hx) (hF y hy) hδ
  obtain ⟨U, hu, V, hv, hs⟩ := Filter.mem_prod_iff.mp h
  filter_upwards [hu] with t ht
  exact fun x hx y hy => hs (show (t,x,y) ∈ U ×ˢ V from
    ⟨ht, subset_of_mem_nhdsSet hv ⟨hx,hy⟩⟩)

end FourDimensions.Internal
end
end

