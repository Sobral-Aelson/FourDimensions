module

public import FourDimensions.Statements.LocalHolderGradient
public import FourDimensions.Internal.Log.Regularity

/-! # Local Hölder control of the logarithmic gradient

Normalize a pair by its larger radius. One normalized point lies on the
unit sphere, so a continuous gradient smooth away from zero admits a uniform
secant bound for these pairs. Scaling back costs one logarithm, absorbed
by the positive power 1 − α on every compact set of radii.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric

namespace FourDimensions.Internal

/-- Uniform secant bound when one point lies on the sphere and the other in the closed ball. -/
theorem normalized_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Rn 4 → E) (hg : Continuous g) (hd : ∀ x ≠ 0, ContDiffAt ℝ 1 g x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖x‖ = 1 → ‖y‖ ≤ 1 → ‖g x - g y‖ ≤ C * ‖x - y‖ := by
  let K := sphere (0 : Rn 4) 1 ×ˢ closedBall (0 : Rn 4) 1
  have hK : IsCompact K := (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
  have h : ∀ᶠ p in (atTop : Filter ℝ) ×ˢ 𝓝ˢ K,
      ‖g p.2.1 - g p.2.2‖ ≤ p.1 * ‖p.2.1 - p.2.2‖ := by
    apply hK.mem_prod_nhdsSet_of_forall
    rintro ⟨x,y⟩ ⟨hx,_⟩
    have hx' : x ≠ 0 := by rintro rfl; simp at hx
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ z : Rn 4 × Rn 4 in 𝓝 (x,y),
        ‖g z.1 - g z.2‖ ≤ C * ‖z.1 - z.2‖ := by
      by_cases he : x = y
      · subst y
        obtain ⟨L, V, hV, hL⟩ := (hd x hx').exists_lipschitzOnWith
        refine ⟨L, ?_⟩
        rw [nhds_prod_eq]
        filter_upwards [prod_mem_prod hV hV] with z hz
        simpa only [dist_eq_norm] using hL.dist_le_mul z.1 hz.1 z.2 hz.2
      · let C := (‖g x - g y‖ + 1) / ‖x - y‖
        have h₁ : Continuous (fun z : Rn 4 × Rn 4 => ‖g z.1 - g z.2‖) := by fun_prop
        have h₂ : Continuous (fun z : Rn 4 × Rn 4 => C * ‖z.1 - z.2‖) := by fun_prop
        refine ⟨C, (h₁.continuousAt.eventually_lt h₂.continuousAt ?_).mono fun _ h => h.le⟩
        change ‖g x - g y‖ < (‖g x - g y‖ + 1) / ‖x - y‖ * ‖x - y‖
        rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he))]
        exact lt_add_one _
    apply mem_prod_iff.mpr
    refine ⟨Ici C, Ici_mem_atTop _, {z | ‖g z.1 - g z.2‖ ≤ C * ‖z.1 - z.2‖}, hC, ?_⟩
    exact fun p hp => le_trans hp.2 (mul_le_mul_of_nonneg_right hp.1 (norm_nonneg _))
  obtain ⟨C, hc, hC⟩ := ((eventually_ge_atTop 0).and h.curry).exists
  refine ⟨C, hc, fun x y hx hy => hC.self_of_nhdsSet (x,y) ?_⟩
  exact ⟨by simpa only [mem_sphere, dist_zero_right] using hx,
    by simpa only [mem_closedBall, dist_zero_right] using hy⟩

private theorem log_secant (a : Param) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Rn 4, x ≠ 0 → ‖y‖ ≤ ‖x‖ →
      ‖fderiv ℝ (logProfile a) x - fderiv ℝ (logProfile a) y‖ ≤
        C * (1 + |Real.log ‖x‖|) * ‖x - y‖ := by
  let F := fderiv ℝ (logProfile a)
  let G := fderiv ℝ B
  let g := fun x => (F x, G x)
  have hg : Continuous g :=
    ((logProfile_C1 a).continuous_fderiv one_ne_zero).prodMk
      ((cross_terms_smooth (n := 1)).1.continuous_fderiv one_ne_zero)
  have hd (x : Rn 4) (hx : x ≠ 0) : ContDiffAt ℝ 1 g x :=
    ((logProfile_C2 a x hx).fderiv_right (by norm_num)).prodMk
      ((cross_terms_smooth (n := 2)).1.contDiffAt.fderiv_right (by norm_num))
  obtain ⟨C, hC, hb⟩ := normalized_bound g hg hd
  refine ⟨C, hC, fun x y hx hy => ?_⟩
  let X := ‖x‖⁻¹ • x
  let Y := ‖x‖⁻¹ • y
  have hr := norm_pos_iff.mpr hx
  have hX : ‖X‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  have hY : ‖Y‖ ≤ 1 := by
    rw [show Y = ‖x‖⁻¹ • y from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_le_iff₀ hr).mpr (by rwa [mul_one])
  have hX' : ‖x‖ • X = x := smul_inv_smul₀ hr.ne' _
  have hY' : ‖x‖ • Y = y := smul_inv_smul₀ hr.ne' _
  have hdist : ‖x‖ * ‖X - Y‖ = ‖x - y‖ := by
    rw [← Real.norm_of_nonneg hr.le, ← norm_smul, smul_sub, hX', hY']
  have hXY := hb X Y hX hY
  rw [Prod.norm_def, max_le_iff] at hXY
  have hF : ‖F X - F Y‖ ≤ C * ‖X - Y‖ := hXY.1
  have hG : ‖G X - G Y‖ ≤ C * ‖X - Y‖ := hXY.2
  have ha : ‖a.val * Real.log ‖x‖‖ ≤ |Real.log ‖x‖| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos a.property.1]
    exact mul_le_of_le_one_left (abs_nonneg _) a.property.2.le
  have heX := logProfile_deriv_scale a hr X
  have heY := logProfile_deriv_scale a hr Y
  rw [hX'] at heX
  rw [hY'] at heY
  rw [heX, heY, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le,
    add_sub_add_comm, ← smul_sub]
  calc
    _ ≤ ‖x‖ * (‖F X - F Y‖ + ‖(a.val * Real.log ‖x‖) • (G X - G Y)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hr.le
    _ ≤ ‖x‖ * (C * ‖X - Y‖ + |Real.log ‖x‖| * (C * ‖X - Y‖)) := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add hF (mul_le_mul ha hG (norm_nonneg _) (abs_nonneg _))) hr.le
    _ = _ := by rw [← hdist]; ring

private theorem bounded_log_weight {β : ℝ} (hβ : 0 < β) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r : ℝ, 0 < r → r ≤ R → (1 + |Real.log r|) * r ^ β ≤ L := by
  let w := fun r : ℝ => r ^ β + |r ^ β * Real.log (r ^ β)| / β
  have hp : Continuous (fun r : ℝ => r ^ β) := continuous_id.rpow_const fun _ => Or.inr hβ.le
  have hw : Continuous w := hp.add ((Real.continuous_mul_log.comp hp).abs.div_const β)
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := 0) (b := R)).bddAbove_image hw.continuousOn
  refine ⟨max L 0, le_max_right _ _, fun r hr hR => ?_⟩
  have he : (1 + |Real.log r|) * r ^ β = w r := by
    dsimp only [w]
    rw [Real.log_rpow hr, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _),
      abs_of_pos hβ]
    field_simp
  rw [he]
  exact (hL (mem_image_of_mem w ⟨hr.le, hR⟩)).trans (le_max_left _ _)

/-- The gradient of the logarithmic solution is Hölder continuous with every
exponent strictly between zero and one on each compact subset of four-space. -/
theorem log_holder (a : Param) (α : Ioo (0 : ℝ) 1) :
    local_holder_gradient (logProfile a) α := by
  refine ⟨logProfile_C1 a, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨C, hC, hc⟩ := log_secant a
  let β := 1 - α.val
  have hβ : 0 < β := sub_pos.mpr α.property.2
  obtain ⟨L, hL, hl⟩ := bounded_log_weight hβ R
  let D := C * 2 ^ β * L
  have hpair (x y : Rn 4) (hx : x ∈ K) (hy : ‖y‖ ≤ ‖x‖) :
      ‖fderiv ℝ (logProfile a) x - fderiv ℝ (logProfile a) y‖ ≤ D * ‖x - y‖ ^ α.val := by
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero] at hy
      rw [hx0, norm_le_zero_iff.mp hy, sub_self, norm_zero]
      unfold D
      positivity
    have hdist : ‖x - y‖ ≤ 2 * ‖x‖ :=
      (norm_sub_le x y).trans ((add_le_add le_rfl hy).trans_eq (two_mul _).symm)
    have he : ‖x - y‖ = ‖x - y‖ ^ β * ‖x - y‖ ^ α.val := by
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) hβ.le α.property.1.le,
        show β + α.val = 1 from sub_add_cancel _ _, Real.rpow_one]
    refine (hc x y hx0 hy).trans ?_
    calc
      _ = C * (1 + |Real.log ‖x‖|) * (‖x - y‖ ^ β * ‖x - y‖ ^ α.val) := by rw [← he]
      _ ≤ C * (1 + |Real.log ‖x‖|) * ((2 * ‖x‖) ^ β * ‖x - y‖ ^ α.val) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) hdist hβ.le) (by positivity)) (by positivity)
      _ = C * 2 ^ β * ((1 + |Real.log ‖x‖|) * ‖x‖ ^ β) * ‖x - y‖ ^ α.val := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hl _ (norm_pos_iff.mpr hx0) (hR x hx)) (by positivity)) (by positivity)
  refine ⟨D, by unfold D; positivity, fun x hx y hy => ?_⟩
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact hpair x y hx h
  · rw [norm_sub_rev, norm_sub_rev x]
    exact hpair y x hy h

end FourDimensions.Internal
end
end
