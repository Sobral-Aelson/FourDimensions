module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # One-sided bounds and tangent extension for Proposition 2.1 -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Abstract form of the four support bounds used in the extension argument. -/
structure SlopeControl (L : E → ℝ) : Prop where
  low : ∀ v, ‖v‖ / 4 ≤ L v
  high : ∀ v, L v ≤ ‖v‖
  add : ∀ x y, L (x + y) ≤ L x + L y
  hom : ∀ t : ℝ, 0 < t → ∀ v, L (t • v) = t * L v

namespace SlopeControl

variable {L : E → ℝ} (h : SlopeControl L)
include h

theorem nonneg (v : E) : 0 ≤ L v := (by positivity : 0 ≤ ‖v‖ / 4).trans (h.low v)

theorem zero : L 0 = 0 := le_antisymm ((h.high 0).trans_eq norm_zero) (h.nonneg _)

theorem sub (x y : E) : L x - L y ≤ L (x - y) := by
  rw [sub_le_iff_le_add]
  simpa using h.add (x - y) y

theorem continuous : Continuous L := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_sub_le_iff]
  refine ⟨(h.sub x y).trans (h.high _), ?_⟩
  rw [norm_sub_rev]
  exact (h.sub y x).trans (h.high _)

private theorem tangent_bound {κ : ℝ} {p : D} {j : D → E} {g : D → ℝ}
    (hj : DifferentiableAt ℝ j p) (hg : DifferentiableAt ℝ g p)
    (hs : ∀ᶠ x in 𝓝 p, g x - g p ≤ κ * L (j x - j p)) (v : D) :
    fderiv ℝ g p v ≤ κ * L (fderiv ℝ j p v) := by
  have a := (hg.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have b := (hj.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have c : Tendsto (fun t : ℝ => p + t • v) (𝓝[>] 0) (𝓝 p) := by
    have ht : Continuous (fun t : ℝ => p + t • v) := by fun_prop
    simpa using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply le_of_tendsto_of_tendsto a ((h.continuous.tendsto _ |>.comp b).const_mul κ)
  filter_upwards [c.eventually hs, self_mem_nhdsWithin] with t ht ht'
  have ht0 : 0 < t := ht'
  change t⁻¹ • _ ≤ κ * L (t⁻¹ • _)
  rw [smul_eq_mul, h.hom _ (inv_pos.mpr ht0), mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (inv_pos.mpr ht0).le

variable [FiniteDimensional ℝ E]

private theorem extend_linear {κ : ℝ} (hk : 0 ≤ κ)
    (J : D →L[ℝ] E) (B : D →L[ℝ] ℝ) (hi : Function.Injective J)
    (hb : ∀ v, B v ≤ κ * L (J v)) :
    ∃ l : E →L[ℝ] ℝ, (∀ v, l (J v) = B v) ∧ ∀ w, l w ≤ κ * L w := by
  let e := LinearEquiv.ofInjective J.toLinearMap hi
  let f : E →ₗ.[ℝ] ℝ := ⟨LinearMap.range J.toLinearMap, B.toLinearMap.comp e.symm.toLinearMap⟩
  obtain ⟨g, hg, hg'⟩ := exists_extension_of_le_sublinear f (fun w => κ * L w)
    (fun c hc x => by rw [h.hom _ hc, mul_left_comm])
    (fun x y => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (h.add _ _) hk)
    (fun x => by
      have he : J (e.symm x) = (x : E) := LinearEquiv.ofInjective_symm_apply _ _
      exact (hb (e.symm x)).trans_eq (by rw [he]))
  refine ⟨g.toContinuousLinearMap, fun v => ?_, hg'⟩
  have hx := hg (e v)
  change g (J v) = B (e.symm (e v)) at hx
  rw [e.symm_apply_apply] at hx
  exact hx

/-- A dominated first-order extension on the ambient space at one chart point. -/
theorem tangent_extension {κ : ℝ} (hk : 0 ≤ κ) {p : D} {j : D → E} {g : D → ℝ}
    (hj : DifferentiableAt ℝ j p) (hg : DifferentiableAt ℝ g p)
    (hi : Function.Injective (fderiv ℝ j p))
    (hs : ∀ᶠ x in 𝓝 p, g x - g p ≤ κ * L (j x - j p)) :
    ∃ l : E →L[ℝ] ℝ, (∀ v, l (fderiv ℝ j p v) = fderiv ℝ g p v) ∧
      ∀ w, l w ≤ κ * L w :=
  h.extend_linear hk _ _ hi (h.tangent_bound hj hg hs)

end SlopeControl

end FourDimensions.Internal
end
end

