module

public import FourDimensions.Internal.Periodic.PhaseData
public import FourDimensions.Internal.Periodic.Expansion

/-! # Local geometry of the phase and projective coordinates

The coordinates are locally oriented at a fixed vector. Conversely, a
small distance in the quotient permits lifting the phase and direction
close to the chosen representatives. The smooth map (u,z) ↦ exp(u) z
recovers the spatial point from either choice.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace FourDimensions.Internal

/-- The logarithmic phase is continuous on the punctured space. -/
theorem periodicArg_continuous (ε : ℝ) : Continuous (periodicArg ε) :=
  continuous_const.mul (continuous_subtype_val.norm.log fun x => norm_ne_zero_iff.mpr x.property)

/-- The oriented unit direction varies continuously on the punctured space. -/
theorem periodicDir_continuous : Continuous periodicDir := by
  have h : Continuous (fun x : Punctured => x.val) := continuous_subtype_val
  exact ((h.norm.inv₀ fun x => norm_ne_zero_iff.mpr x.property).smul h).subtype_mk _

private lemma phaseDist_small {t s : ℝ} (h : |t - s| ≤ Real.pi) :
    phaseDist t s = |t - s| := by
  rw [phaseDist, dist_eq_norm, ← Real.Angle.coe_sub]
  apply (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).mpr
  rw [abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_div_cancel_left₀ _ two_ne_zero]
  exact h

private lemma aligned_chart (ε : ℝ) (x : Punctured) :
    ∀ᶠ y in 𝓝 x, |periodicArg ε y - periodicArg ε x| =
      phaseDist (periodicArg ε y) (periodicArg ε x) ∧
      ‖(periodicDir y).val - (periodicDir x).val‖ = projectiveDist (periodicDir y) (periodicDir x) := by
  have hp := ((periodicArg_continuous ε).sub (continuous_const (y := periodicArg ε x))).abs
  have hd : Continuous (fun y : Punctured => (periodicDir y).val) :=
    continuous_subtype_val.comp periodicDir_continuous
  have hc : Continuous (fun _ : Punctured => (periodicDir x).val) := continuous_const
  have h₁ : ∀ᶠ y in 𝓝 x, |periodicArg ε y - periodicArg ε x| < Real.pi :=
    (hp.tendsto x).eventually_lt_const (by simpa using Real.pi_pos)
  have h₂ : ∀ᶠ y in 𝓝 x, ‖(periodicDir y).val - (periodicDir x).val‖ <
      ‖(periodicDir y).val + (periodicDir x).val‖ := by
    apply (hd.sub hc).norm.continuousAt.eventually_lt (hd.add hc).norm.continuousAt
    rw [Pi.sub_apply, Pi.add_apply, sub_self, norm_zero, ← two_smul ℝ, norm_smul,
      (periodicDir x).property]
    norm_num [Real.norm_eq_abs]
  filter_upwards [h₁, h₂] with y hy hz
  exact ⟨(phaseDist_small hy.le).symm, (min_eq_left hz.le).symm⟩

private lemma product_dist_le {ε : ℝ} (he : 0 < ε) (x y : Punctured)
    (t : ℝ) (z : Sphere) (ht : |t - periodicArg ε x| = phaseDist (periodicArg ε y) (periodicArg ε x))
    (hz : ‖z.val - (periodicDir x).val‖ = projectiveDist (periodicDir y) (periodicDir x)) :
    dist (t / ε, z.val) (periodicArg ε x / ε, (periodicDir x).val) ≤ periodicDist ε y x := by
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
  dsimp only
  rw [← sub_div, abs_div, abs_of_pos he, periodicDist, ← ht, ← hz]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (div_nonneg (abs_nonneg _) he.le))

private def recoverPoint (p : ℝ × Rn 4) := Real.exp p.1 • p.2

private lemma recoverPoint_C1 : ContDiff ℝ 1 recoverPoint := contDiff_fst.exp.smul contDiff_snd

/-- The quotient distance controls ambient displacement locally at each nonzero vector. -/
theorem periodic_lower {ε : ℝ} (he : 0 < ε) (x : Punctured) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, c * ‖y.val - x.val‖ ≤ periodicDist ε y x := by
  let P := fun y => (periodicArg ε y / ε, (periodicDir y).val)
  have hc : Continuous P := ((periodicArg_continuous ε).div_const ε).prodMk
    (continuous_subtype_val.comp periodicDir_continuous)
  have hP (y : Punctured) : recoverPoint (P y) = y.val := periodic_rep he y
  obtain ⟨C, V, hV, hC⟩ := (recoverPoint_C1.contDiffAt (x := P x)).exists_lipschitzOnWith
  have hpos : 0 < (C : ℝ) + 1 := by positivity
  refine ⟨((C : ℝ) + 1)⁻¹, inv_pos.mpr hpos, ?_⟩
  filter_upwards [aligned_chart ε x, (hc.tendsto x).eventually (eventually_mem_set.mpr hV)]
    with y hy hv
  have h := hC.dist_le_mul (P y) hv (P x) (mem_of_mem_nhds hV)
  rw [hP, hP, dist_eq_norm] at h
  rw [inv_mul_le_iff₀ hpos]
  exact h.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (product_dist_le he x y _ _ hy.1 hy.2) dist_nonneg hpos.le)

private lemma choose_phase (t s : ℝ) :
    ∃ u : ℝ, (u : Real.Angle) = (t : Real.Angle) ∧ |u - s| = phaseDist t s := by
  obtain ⟨v, w, hv, hw, _, _, h, _⟩ := phase_reps t s
  refine ⟨v - w + s, ?_, by rw [add_sub_cancel_right, h]⟩
  rw [Real.Angle.coe_add, Real.Angle.coe_sub, hv, hw, sub_add_cancel]

private lemma choose_direction (y x : Sphere) :
    ∃ z : Sphere, (z.val = y.val ∨ z.val = -y.val) ∧ ‖z.val - x.val‖ = projectiveDist y x := by
  rcases le_total ‖y.val - x.val‖ ‖y.val + x.val‖ with h | h
  · exact ⟨y, Or.inl rfl, (min_eq_left h).symm⟩
  · refine ⟨⟨-y.val, by rw [norm_neg, y.property]⟩, Or.inr rfl, ?_⟩
    change ‖-y.val - x.val‖ = _
    rw [show -y.val - x.val = -(y.val + x.val) by abel, norm_neg, projectiveDist, min_eq_right h]

/-- Nearby quotient classes have representatives in any prescribed ambient
neighborhood of the given punctured point. -/
theorem periodic_lift {ε : ℝ} (he : 0 < ε) (x : Punctured) (U : Set (Rn 4))
    (hU : U ∈ 𝓝 x.val) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Punctured, periodicDist ε y x < δ →
      ∃ (t : ℝ) (z : Sphere), (t : Real.Angle) = (periodicArg ε y : Real.Angle) ∧
        (z.val = (periodicDir y).val ∨ z.val = -(periodicDir y).val) ∧ periodicPoint ε t z ∈ U := by
  let p := (periodicArg ε x / ε, (periodicDir x).val)
  have h : recoverPoint p = x.val := periodic_rep he x
  have hp : recoverPoint ⁻¹' U ∈ 𝓝 p :=
    (recoverPoint_C1.continuous.tendsto p) (by rw [h]; exact hU)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp hp
  refine ⟨δ, hδ, fun y hy => ?_⟩
  obtain ⟨t, ht, ht'⟩ := choose_phase (periodicArg ε y) (periodicArg ε x)
  obtain ⟨z, hz, hz'⟩ := choose_direction (periodicDir y) (periodicDir x)
  exact ⟨t, z, ht, hz, hb (Metric.mem_ball.mpr ((product_dist_le he x y t z ht' hz').trans_lt hy))⟩

end FourDimensions.Internal
end
end
