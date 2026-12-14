module

public import FourDimensions.Internal.Power.OperatorScale
public import FourDimensions.Internal.Power.OperatorBounds
public import FourDimensions.Internal.Log.Image
public import FourDimensions.Internal.Rational.Extension

/-! # The power operator of Remark 4.3

The family uses the scale χ(δ ℓ(M)) and a compactly supported correction
of the trace-free part of the logarithmic operator. The ellipticity
constants are fixed before the choice of δ.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

private lemma power_scale_distance (ℓ : Sym →L[ℝ] ℝ) {χ : ℝ → ℝ} {K δ : ℝ}
    (hK : 0 ≤ K) (hχ : ∀ x y, ‖χ x - χ y‖ ≤ K * ‖x - y‖)
    (hδ : 0 < δ) (M N : Sym) :
    ‖χ (δ * ℓ (M + N)) - χ (δ * ℓ M)‖ ≤ δ * (K * ‖ℓ‖) * ‖N‖ := by
  apply (hχ _ _).trans
  rw [← mul_sub, map_add, add_sub_cancel_left, norm_mul, Real.norm_of_nonneg hδ.le]
  calc
    _ ≤ K * (δ * (‖ℓ‖ * ‖N‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ℓ.le_opNorm N) hδ.le) hK
    _ = _ := by ring

private lemma power_operator_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : Sym →L[ℝ] E) (g : E → ℝ) (e : ℝ × E → ℝ)
    (hg : ContDiff ℝ ∞ g) (he : ContDiff ℝ ∞ e) (δ : ℝ)
    {T : Sym → ℝ} (ht : ContDiff ℝ ∞ T) (hp : ∀ M, 0 < T M) :
    let f := fun y => g y + δ * e (δ,y)
    ContDiff ℝ ∞ (fun M => tr M / 4 + T M * f ((T M)⁻¹ • π M)) := by
  intro f
  have hf : ContDiff ℝ ∞ f :=
    hg.add (contDiff_const.mul (he.comp (contDiff_const.prodMk contDiff_id)))
  have hY : ContDiff ℝ ∞ (fun M => (T M)⁻¹ • π M) :=
    (ht.inv (fun M => (hp M).ne')).smul π.contDiff
  exact (trCLM.contDiff.div_const 4).add (ht.mul (hf.comp hY))

/-- A single pair of ellipticity constants works for all sufficiently
small positive δ. The prescribed zero condition applies on the entire
region where the scale is at least one half. -/
theorem power_operator (ℓ : Sym →L[ℝ] ℝ) {F : Sym → ℝ} (hF : ContDiff ℝ ∞ F)
    (he : elliptic F) (h0 : F 0 = 0) (g : ↥(normalSpace Bspace) → ℝ)
    (hrep : ∀ M, F M = tr M / 4 + g (project Bspace M))
    (htail : ∃ R k : ℝ, 0 < R ∧ ∀ y : ↥(normalSpace Bspace), R ≤ ‖y‖ → g y = k)
    (e : ℝ × ↥(normalSpace Bspace) → ℝ) (he' : ContDiff ℝ ∞ e)
    (hs : HasCompactSupport e) (he0 : ∀ δ : ℝ, e (δ, 0) = 0) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∃ G : Sym → ℝ, ContDiff ℝ ∞ G ∧ G 0 = 0 ∧
        (∀ M N : Sym, psd N →
          l * tr N ≤ G (M + N) - G M ∧ G (M + N) - G M ≤ L * tr N) ∧
        ∀ M : Sym, 1 / 2 ≤ δ * ℓ M →
          (let Y := (δ * ℓ M)⁻¹ • project Bspace M
           g Y + δ * e (δ, Y) = -(tr M / (4 * (δ * ℓ M)))) → G M = 0 := by
  obtain ⟨l, L, hl, hlL, h⟩ := he
  have hg := smooth_of_representation Bspace hF hrep
  rw [hrep, tr_zero, map_zero, zero_div, zero_add] at h0
  obtain ⟨χ, hχ, hpos, hid, K, hK, hχL⟩ := power_scale_cutoff
  obtain ⟨C, D, hC, hD, heL, hscale⟩ :=
    @power_scale_control ↥(normalSpace Bspace) inferInstance inferInstance inferInstance
      g hg h0 htail e he' hs he0
  refine ⟨l / 2, L + l / 2, half_pos hl, le_add_of_nonneg_left (hl.le.trans hlL), ?_⟩
  let B := D + C * (K * ‖ℓ‖)
  have hb : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ * B < l / 2 := by
    have ht : Tendsto (fun δ : ℝ => δ * B) (𝓝[>] 0) (𝓝 (0 * B)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    rw [zero_mul] at ht
    exact ht.eventually (gt_mem_nhds (half_pos hl))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)), hb] with δ hδ hδ' hδB
  have hδp : 0 < δ := hδ
  have hδ1 : δ < 1 := hδ'
  let T := fun M => χ (δ * ℓ M)
  let f := fun y => g y + δ * e (δ,y)
  let G := fun M => tr M / 4 + T M * f ((T M)⁻¹ • project Bspace M)
  have ht : ContDiff ℝ ∞ T := hχ.comp (contDiff_const.mul ℓ.contDiff)
  have hp (M : Sym) : 0 < T M := hpos _
  refine ⟨G, @power_operator_smooth ↥(normalSpace Bspace) inferInstance inferInstance
    (project Bspace) g e hg he' δ T ht hp, ?_, ?_, ?_⟩
  · simp only [G, f, tr_zero, map_zero, smul_zero, h0, he0, zero_div, mul_zero, add_zero]
  · exact power_trace_control h hrep hδp hC hD (mul_nonneg hK (norm_nonneg ℓ)) (heL δ)
      (hscale δ hδp hδ1.le) hp (power_scale_distance ℓ hK hχL hδp) hδB.le
  · intro M hM hY
    have hT : T M = δ * ℓ M := hid _ hM
    have ht' : 0 < δ * ℓ M := hT ▸ hp M
    dsimp only [G, f]
    dsimp only at hY
    rw [hT, hY, ← div_div, mul_neg, mul_div_cancel₀ _ ht'.ne', add_neg_cancel]

end FourDimensions.Internal
end
end
