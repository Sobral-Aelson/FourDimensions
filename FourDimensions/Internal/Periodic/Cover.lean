module

public import FourDimensions.Internal.Periodic.PhaseGeometry

/-! # Local immersion and lifting for the periodic image

The lower bound in phase and projective coordinates gives a local lower
bound in the ambient space. Fibers related by the periodic and antipodal
identifications can be represented inside any chosen neighborhood.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

/-- A local lower bound based at one point forces the derivative there to be injective. -/
theorem inj_fderiv_of_local_lower {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : D → E} {x : D} (hf : DifferentiableAt ℝ f x) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ y in 𝓝 x, c * ‖y - x‖ ≤ ‖f y - f x‖) :
    Function.Injective (fderiv ℝ f x) := by
  intro u v huv
  by_contra hne
  have hpos := mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hlim := (hf.hasFDerivAt.hasLineDerivAt (u - v)).tendsto_slope_zero_right.norm
  rw [map_sub, huv, sub_self, norm_zero] at hlim
  have ht : Tendsto (fun t : ℝ => x + t • (u - v)) (𝓝[>] 0) (𝓝 x) :=
    ((show Continuous (fun t : ℝ => x + t • (u - v)) by fun_prop).tendsto' _ _ (by simp))
      |>.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht0, hb, hs⟩ :=
    (hp.and ((ht.eventually h).and (hlim.eventually_lt_const hpos))).exists
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hb
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht0, inv_mul_lt_iff₀ ht0,
    mul_left_comm t] at hs
  exact hs.not_ge hb

/-- The punctured parametrization is immersive, and every sufficiently close
point of its image can be represented in any chosen neighborhood of the base point. -/
theorem periodic_cover {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (he : 0 < ε) (j : Rn 4 → E) (hj : ContDiffOn ℝ ∞ j {x | x ≠ 0})
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ x y : Punctured, C * periodicDist ε x y ≤ ‖j x.val - j y.val‖)
    (hi : ∀ (t : ℝ) (z : Sphere) (y : Punctured),
      (t : Real.Angle) = (periodicArg ε y : Real.Angle) →
      (z.val = (periodicDir y).val ∨ z.val = -(periodicDir y).val) →
      j (periodicPoint ε t z) = j y.val) :
    (∀ x ∈ {x : Rn 4 | x ≠ 0}, Function.Injective (fderiv ℝ j x)) ∧
      ∀ x ∈ {x : Rn 4 | x ≠ 0}, ∀ V ∈ 𝓝 x, ∀ᶠ z in 𝓝 (j x),
        z ∈ Set.image j {x : Rn 4 | x ≠ 0} → z ∈ Set.image j V := by
  obtain ⟨C, hC, hbound⟩ := hl
  let D := {x : Rn 4 | x ≠ 0}
  have hD : IsOpen D := isOpen_ne
  constructor
  · intro x hx
    let p : Punctured := ⟨x, hx⟩
    obtain ⟨c, hc, hlocal⟩ := periodic_lower he p
    have hd := (hj.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)
    apply inj_fderiv_of_local_lower hd (mul_pos hC hc)
    rw [← hD.nhdsWithin_eq hx]
    apply (eventually_nhds_subtype_iff D p (fun y => C * c * ‖y - x‖ ≤ ‖j y - j x‖)).mp
    filter_upwards [hlocal] with y hy
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hy hC.le).trans (hbound y p)
  · intro x hx V hV
    let p : Punctured := ⟨x, hx⟩
    obtain ⟨δ, hδ, hlift⟩ := periodic_lift he p V hV
    filter_upwards [Metric.ball_mem_nhds (j x) (mul_pos hC hδ)] with z hz
    rintro ⟨y, hy, rfl⟩
    let q : Punctured := ⟨y, hy⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hqp := lt_of_mul_lt_mul_left ((hbound q p).trans_lt hz) hC.le
    obtain ⟨t, w, ht, hw, hmem⟩ := hlift q hqp
    exact ⟨periodicPoint ε t w, hmem, hi t w q ht hw⟩

end FourDimensions.Internal
end
end
