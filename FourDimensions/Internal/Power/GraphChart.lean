module

public import FourDimensions.Internal.Operator.Inverse
public import FourDimensions.Internal.Periodic.Cover

/-! # Extension along a parametrized family of immersions

The first coordinate retains the parameter. In the kernel of the full
differential this coordinate vanishes, so it suffices to control the
slice at parameter zero.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma graph_fderiv_injective {X : ℝ × D → E} (hX : DifferentiableAt ℝ X 0)
    (hi : Function.Injective (fderiv ℝ (fun v : D => X (0,v)) 0)) :
    Function.Injective (fderiv ℝ (fun p : ℝ × D => (p.1, X p)) 0) := by
  let i := ContinuousLinearMap.inr ℝ ℝ D
  let π := ContinuousLinearMap.fst ℝ ℝ D
  have hd := hX.hasFDerivAt
  have hi' : HasFDerivAt (fun v : D => X (0,v)) ((fderiv ℝ X 0).comp i) 0 :=
    hd.comp 0 i.hasFDerivAt
  rw [hi'.fderiv] at hi
  have hg := (π.hasFDerivAt (x := 0)).prodMk hd
  rw [show fderiv ℝ (fun p : ℝ × D => (p.1, X p)) 0 = π.prod (fderiv ℝ X 0) from hg.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨d,v⟩ h
  have hd0 : d = 0 := congrArg Prod.fst h
  subst d
  have hv : v = 0 := hi ((congrArg Prod.snd h).trans (map_zero _).symm)
  rw [hv]
  rfl

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]

/-- A smooth prescription in a parameter and local chart extends smoothly
along their joint graph if the central slice has a local lower bound. -/
theorem smooth_graph_chart {X : ℝ × D → E} {q : ℝ × D → ℝ}
    (hX : ∀ᶠ p in 𝓝 (0 : ℝ × D), ContDiffAt ℝ ∞ X p)
    (hq : ∀ᶠ p in 𝓝 (0 : ℝ × D), ContDiffAt ℝ ∞ q p)
    {b : ℝ} (hb : 0 < b)
    (hl : ∀ᶠ v in 𝓝 (0 : D), b * ‖v - 0‖ ≤ ‖X (0,v) - X 0‖) :
    ∃ F : ℝ × E → ℝ, (∀ᶠ z in 𝓝 ((0 : ℝ), X 0), ContDiffAt ℝ ∞ F z) ∧
      ∀ᶠ p in 𝓝 (0 : ℝ × D), F (p.1, X p) = q p := by
  let j : ℝ × D → ℝ × E := fun p => (p.1, X p)
  have hd := hX.self_of_nhds.differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (fun v : D => X (0,v)) 0 :=
    hd.comp 0 (ContinuousLinearMap.inr ℝ ℝ D).differentiableAt
  have hi : Function.Injective (fderiv ℝ j 0) :=
    graph_fderiv_injective hd (inj_fderiv_of_local_lower hd' hb hl)
  obtain ⟨K,hK⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  obtain ⟨s,hs,ho,h0⟩ := mem_nhds_iff.mp (hX.and hq)
  have hj : ContDiffOn ℝ ∞ j s := fun _ hp =>
    (contDiffAt_fst.prodMk (hs hp).1).contDiffWithinAt
  have hq' : ContDiffOn ℝ ∞ q s := fun _ hp => (hs hp).2.contDiffWithinAt
  obtain ⟨F,⟨u,hu,hu',hF⟩,_,he⟩ := smooth_patch ho h0 hj hq' hi
    ((fderiv ℝ q 0).comp K) (fun v => by rw [ContinuousLinearMap.comp_apply, hK v])
  refine ⟨F, ?_, he⟩
  filter_upwards [hu] with z hz
  exact hF.contDiffAt (hu'.mem_nhds hz)

end FourDimensions.Internal
end
end
