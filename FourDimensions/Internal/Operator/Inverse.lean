module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Local extensions with a prescribed derivative in Proposition 2.1

A linear left inverse of the derivative turns the parametrization into a
local diffeomorphism. Subtracting the prescribed linear function before
extension makes the remaining differential vanish at the base point.
-/

public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma smooth_left_inverse {p : D} {f : D → D}
    (hf : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x)
    (hd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ D : D →L[ℝ] D) p) :
    ∃ i : D → D, (∀ᶠ y in 𝓝 (f p), ContDiffAt ℝ ∞ i y) ∧
      ∀ᶠ x in 𝓝 p, i (f x) = x := by
  have hp := hf.self_of_nhds
  let e := hp.toOpenPartialHomeomorph f hd (by simp)
  have hs : p ∈ e.source := hp.mem_toOpenPartialHomeomorph_source hd (by simp)
  have ht : f p ∈ e.target := e.map_source hs
  have hleft : e.symm (f p) = p := e.left_inv hs
  have hlim : Tendsto e.symm (𝓝 (f p)) (𝓝 p) := by
    simpa only [hleft] using (e.continuousAt_symm ht).tendsto
  refine ⟨e.symm, ?_, ?_⟩
  · have hnhds := (ContinuousLinearEquiv.refl ℝ D).nhds
    rw [← hd.fderiv] at hnhds
    have hder := (hp.continuousAt_fderiv (by simp)).tendsto.eventually
      (eventually_mem_set.mpr hnhds)
    filter_upwards [e.open_target.mem_nhds ht, hlim.eventually hf, hlim.eventually hder]
      with y hy hfy hdy
    obtain ⟨l, hl⟩ := hdy
    have hy' := (hfy.differentiableAt (by simp)).hasFDerivAt
    rw [← hl] at hy'
    exact e.contDiffAt_symm hy hy' hfy
  · filter_upwards [e.open_source.mem_nhds hs] with x hx
    exact e.left_inv hx

/-- Extend the local values of a smooth function on the image of an immersion,
using any prescribed ambient derivative that agrees in tangent directions. -/
theorem smooth_patch {s : Set D} (hs : IsOpen s) {p : D} (hp : p ∈ s)
    {j : D → E} {g : D → ℝ} (hj : ContDiffOn ℝ ∞ j s) (hg : ContDiffOn ℝ ∞ g s)
    (hi : Function.Injective (fderiv ℝ j p)) (l : E →L[ℝ] ℝ)
    (hl : ∀ v, l (fderiv ℝ j p v) = fderiv ℝ g p v) :
    ∃ F : E → ℝ, (∃ u ∈ 𝓝 (j p), IsOpen u ∧ ContDiffOn ℝ ∞ F u) ∧
      fderiv ℝ F (j p) = l ∧ ∀ᶠ x in 𝓝 p, F (j x) = g x := by
  obtain ⟨K, hK⟩ :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  have hj' := ((hj.contDiffAt (hs.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hg' := ((hg.contDiffAt (hs.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hKj : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ (K ∘ j) x := by
    filter_upwards [hs.mem_nhds hp] with x hx
    exact K.contDiff.contDiffAt.comp x (hj.contDiffAt (hs.mem_nhds hx))
  have hd : HasFDerivAt (K ∘ j) (ContinuousLinearEquiv.refl ℝ D : D →L[ℝ] D) p := by
    have heq : K.comp (fderiv ℝ j p) = (ContinuousLinearEquiv.refl ℝ D : D →L[ℝ] D) :=
      ContinuousLinearMap.ext hK
    rw [← heq]
    exact K.hasFDerivAt.comp p hj'
  obtain ⟨i, hsm, hleft⟩ := smooth_left_inverse hKj hd
  let r := i ∘ K
  have hrp : r (j p) = p := hleft.self_of_nhds
  have hr : ∀ᶠ y in 𝓝 (j p), ContDiffAt ℝ ∞ r y := by
    filter_upwards [K.continuous.continuousAt.tendsto.eventually hsm] with y hy
    exact hy.comp y K.contDiff.contDiffAt
  let b := g - l ∘ j
  have hb : HasFDerivAt b (0 : D →L[ℝ] ℝ) p := by
    have heq : l.comp (fderiv ℝ j p) = fderiv ℝ g p := ContinuousLinearMap.ext hl
    have hd' := hg'.sub (l.hasFDerivAt.comp p hj')
    rw [heq, sub_self] at hd'
    exact hd'
  let F := (⇑l) + b ∘ r
  refine ⟨F, ?_, ?_, ?_⟩
  · have ht : Tendsto r (𝓝 (j p)) (𝓝 p) := by
      simpa only [hrp] using hr.self_of_nhds.continuousAt.tendsto
    have hF : ∀ᶠ y in 𝓝 (j p), ContDiffAt ℝ ∞ F y := by
      filter_upwards [hr, ht.eventually (eventually_mem_set.mpr (hs.mem_nhds hp))]
        with y hy hry
      have hb' : ContDiffAt ℝ ∞ b (r y) :=
        (hg.contDiffAt (hs.mem_nhds hry)).sub
          (l.contDiff.contDiffAt.comp _ (hj.contDiffAt (hs.mem_nhds hry)))
      exact l.contDiff.contDiffAt.add (hb'.comp y hy)
    obtain ⟨u, hu, hu', hy⟩ := mem_nhds_iff.mp hF
    refine ⟨u, hu'.mem_nhds hy, hu', ?_⟩
    intro y hy
    exact (show ContDiffAt ℝ ∞ F y from hu hy).contDiffWithinAt
  · have hr' := (hr.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    rw [← hrp] at hb
    have hF := l.hasFDerivAt.add (hb.comp (j p) hr')
    simpa only [ContinuousLinearMap.zero_comp, add_zero] using hF.fderiv
  · filter_upwards [hleft] with x hx
    change r (j x) = x at hx
    change l (j x) + (g (r (j x)) - l (j (r (j x)))) = g x
    rw [hx, add_sub_cancel]

end FourDimensions.Internal

end
end
