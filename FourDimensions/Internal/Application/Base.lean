module

public import FourDimensions.Internal.Application.Periodic

/-! # Unperturbed profiles in the two applications of Proposition 6.1

The rotation changes sign after a full phase period. Evenness of the
periodic solution therefore gives a scalar field on the phase circle.
-/

public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace FourDimensions.Internal

/-- The homogeneous part restricted to the sphere gives the original
logarithmic solution, including the prescribed value at zero. -/
theorem angular_base (a : Param) :
    angular a (fun p => phi a (unitPoint p)) = logProfile a := by
  funext x
  by_cases hx : x = 0
  · subst x
    simp only [angular_zero, logProfile, dite_true]
  have he : ‖x‖ • (unitPoint (direction x hx)).val = x :=
    smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
  rw [angular_value _ _ hx, ← phiTotal_eq, ← phiTotal_smul, he, phiTotal, sub_add_cancel]

/-- A full phase period negates the spatial vector and preserves its value. -/
theorem waveBase_periodic (a : Param) (ε : ℝ) :
    Function.Periodic (fun (t : ℝ) (x : Sphere) => periodicV a ε (turn t x.val)) (2 * Real.pi) := by
  intro t
  funext x
  simp only [turn_two_pi_neg, periodicV_even]

/-- The unperturbed angular part of the periodic profile on the phase circle. -/
@[expose] def waveBase (a : Param) (ε : ℝ) : Real.Angle → Sphere → ℝ :=
  (waveBase_periodic a ε).lift

/-- Evaluation at any real lift of a phase. -/
theorem waveBase_coe (a : Param) (ε t : ℝ) (x : Sphere) :
    waveBase a ε ↑t x = periodicV a ε (turn t x.val) := by
  exact congrFun ((waveBase_periodic a ε).lift_coe t) x

/-- The angular profile takes the same value at both lifts of a
projective direction. -/
theorem waveBase_even (a : Param) (ε : ℝ) (t : Real.Angle) (x y : Sphere)
    (h : x.val = -y.val) : waveBase a ε t x = waveBase a ε t y := by
  rw [← Real.Angle.coe_toReal t, waveBase_coe, waveBase_coe, h, map_neg, periodicV_even]

/-- At arbitrary initial phase the reconstructed profile is the
original periodic solution composed with the corresponding rotation. -/
theorem phaseWave_base (a : Param) (ε t : ℝ) :
    phaseWave ε (waveBase a ε) ↑t = periodicV a ε ∘ turn t := by
  funext x
  by_cases hx : x = 0
  · rw [hx, wave_zero, Function.comp_apply, map_zero, periodicV_zero]
  have hr := norm_pos_iff.mpr hx
  have he : ‖x‖ • (direction x hx).val = x := smul_inv_smul₀ hr.ne' _
  rw [phaseWave, dite_eq_right hx, ← Real.Angle.coe_add, waveBase_coe,
    add_comm t, turn_add, ← periodicV_smul a ε hr, ← map_smul, he, Function.comp_apply]

/-- Initial phase zero recovers the physical solution of §5. -/
theorem phaseWave_base_zero (a : Param) (ε : ℝ) :
    phaseWave ε (waveBase a ε) 0 = periodicV a ε := by
  rw [← Real.Angle.coe_zero, phaseWave_base]
  funext x
  rw [Function.comp_apply, turn_zero]

private theorem phiTotal_pole (a : Param) {x : Rn 4} (hn : ‖x‖ = 1) (hy : Y1 x ^ 2 = 1)
    (hb : B x = 0) :
    phiTotal a x = 1 / 4 + 1 / 32 * (Real.log (a.val + 1) / Real.log a.val) := by
  let p : Punctured := ⟨x, norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)⟩
  have hP : P (hopf p) = 1 := by
    change (Y1 x / ‖x‖ ^ 2) ^ 2 - (Y2 x / ‖x‖ ^ 2) ^ 2 = 1
    have h := hopf_quadratic x
    rw [hn, hb, hy] at h
    rw [hn, one_pow, div_one, div_one, hy]
    linarith only [h]
  have hz : z p = 0 := by
    change B x / ‖x‖ ^ 2 = 0
    rw [hb, zero_div]
  have hG : G p = 1 := by norm_num [G, hP, hz]
  have hp : ‖p.val‖ = 1 := hn
  rw [phiTotal_eq a p, phi, hp, hP, hz, hG]
  ring

/-- At the pole (1,0) the angular terms cancel, leaving the precise
difference needed for strict separation of phases under perturbation. -/
theorem waveBase_gap (a : Param) (ε : ℝ) (w : Sphere) (hw : w.val = coords 1 0) :
    waveBase a ε 0 w - waveBase a ε ↑Real.pi w = 2 * a.val / ε := by
  have hy : Y1 w.val = 1 := by
    rw [hw]
    change ‖(1 : ℂ)‖ ^ 2 - ‖(0 : ℂ)‖ ^ 2 = 1
    simp
  have hb : B w.val = 0 := by simp [hw, B, xi, eta, coords]
  have hyt : Y1 (turn Real.pi w.val) = -1 := by
    rw [Y1_turn, hy, Real.sin_pi, Real.cos_pi]
    ring
  have hbt : B (turn Real.pi w.val) = 0 := by
    rw [B_turn, hb, Real.sin_pi, zero_mul, mul_zero, sub_zero]
  have ht := ((turn Real.pi).norm_map w.val).trans w.property
  rw [← Real.Angle.coe_zero, waveBase_coe, waveBase_coe, turn_zero]
  dsimp only [periodicV]
  rw [ht, w.property, Real.log_one, mul_zero, turn_zero, turn_zero,
    phiTotal_pole a w.property (by rw [hy, one_pow]) hb,
    phiTotal_pole a ht (by rw [hyt]; norm_num) hbt, hy, hyt]
  ring

/-- Simultaneously choose the initial angular profile and the pole in
the two-phase test for the periodic application. -/
theorem exists_waveBase (a : Param) (ε : ℝ) :
    ∃ (h₀ : Real.Angle → Sphere → ℝ) (w : Sphere),
      (∀ t : ℝ, ∀ x : Sphere, h₀ ↑t x = periodicV a ε (turn t x.val)) ∧
      phaseWave ε h₀ 0 = periodicV a ε ∧ w.val = coords 1 0 ∧
      h₀ 0 w - h₀ ↑Real.pi w = 2 * a.val / ε := by
  have hn : ‖coords 1 0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← pair_norm_sq]
    change ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 ^ 2
    simp
  exact ⟨waveBase a ε, ⟨_, hn⟩, waveBase_coe a ε, phaseWave_base_zero a ε, rfl,
    waveBase_gap a ε _ rfl⟩

end FourDimensions.Internal
end
end
