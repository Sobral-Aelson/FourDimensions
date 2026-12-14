module

public import FourDimensions.Internal.Operator.Matrix
public import FourDimensions.Statements.SymbolBounds

/-! # Ellipticity of the two principal forms in Section 6 -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

/-- Differentiate positive increments at zero while retaining both global
ellipticity constants, including singular semidefinite directions. -/
theorem elliptic_derivative_bounds {F : Sym → ℝ} (hf : Differentiable ℝ F)
    (he : elliptic F) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ M N : Sym, psd N →
      l * tr N ≤ fderiv ℝ F M N ∧ fderiv ℝ F M N ≤ L * tr N := by
  obtain ⟨l,L,hl,hL,h⟩ := he
  refine ⟨l,L,hl,hL,?_⟩
  intro M N hp
  have hd := ((hf M).hasFDerivAt.hasLineDerivAt N).tendsto_slope_zero_right
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0,
      l * tr N ≤ t⁻¹ • (F (M + t • N) - F M) ∧
      t⁻¹ • (F (M + t • N) - F M) ≤ L * tr N := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hn : psd (t • N) := by
      intro w
      rw [form_smul]
      exact mul_nonneg ht'.le (hp w)
    obtain ⟨h₁,h₂⟩ := h M (t • N) hn
    rw [tr_smul, mul_left_comm] at h₁
    rw [tr_smul, mul_left_comm] at h₂
    rw [smul_eq_mul, le_inv_mul_iff₀ ht', inv_mul_le_iff₀ ht']
    exact ⟨h₁,h₂⟩
  exact ⟨ge_of_tendsto hd (hs.mono fun _ h => h.1), le_of_tendsto hd (hs.mono fun _ h => h.2)⟩

/-- The radial and tangential parts of a pulled-back phase covector are
orthogonal, so the nonzero covectors stay nonzero at every positive frequency. -/
theorem phase_covector {ε s : ℝ} {w ζ : Rn 4} (he : 0 < ε) (hw : ‖w‖ = 1)
    (ho : ⟪w,ζ⟫ = 0) (hn : s ≠ 0 ∨ ζ ≠ 0) :
    (ε * s) • w + ζ ≠ 0 ∧ ‖(ε * s) • w + ζ‖ ^ 2 = ε^2 * s^2 + ‖ζ‖ ^ 2 := by
  have h : ‖(ε * s) • w + ζ‖ ^ 2 = ε^2 * s^2 + ‖ζ‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, ho, norm_smul, hw,
      mul_one, Real.norm_eq_abs, sq_abs, mul_pow, mul_zero, mul_zero, add_zero]
  refine ⟨fun hz => ?_,h⟩
  have hp : 0 < ε^2 * s^2 + ‖ζ‖ ^ 2 := by
    rcases hn with hs | hz'
    · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos he) (sq_pos_of_ne_zero hs))
        (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (sq_pos_of_pos (norm_pos_iff.mpr hz'))
  rw [← h,hz,norm_zero] at hp
  norm_num at hp

variable {n : ℕ}

private theorem uniform_quadratic_bound {K : Set (Rn n)} (hK : IsCompact K)
    (Q : Rn n → Rn n → ℝ)
    (hc : ContinuousOn (fun z : Rn n × Rn n => Q z.1 z.2) (K ×ˢ sphere 0 1))
    (hs : ∀ y t ζ, Q y (t • ζ) = t ^ 2 * Q y ζ)
    (hp : ∀ y ∈ K, ∀ ζ, ζ ≠ 0 → 0 < Q y ζ) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ y ∈ K, ∀ ζ, ζ ≠ 0 →
      l * ‖ζ‖ ^ 2 ≤ Q y ζ ∧ Q y ζ ≤ L * ‖ζ‖ ^ 2 := by
  let S := K ×ˢ sphere (0 : Rn n) 1
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hmem (y) (hy : y ∈ K) (ζ : Rn n) (hz : ζ ≠ 0) : (y,‖ζ‖⁻¹ • ζ) ∈ S := by
    refine ⟨hy,?_⟩
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (𝕜 := ℝ) hz
  by_cases hn : S.Nonempty
  · obtain ⟨v,hv,hmin⟩ := hS.exists_isMinOn hn hc
    obtain ⟨w,hw,hmax⟩ := hS.exists_isMaxOn hn hc
    have hv' : ‖v.2‖ = 1 := mem_sphere_zero_iff_norm.mp hv.2
    refine ⟨Q v.1 v.2,Q w.1 w.2,hp v.1 hv.1 v.2 (norm_pos_iff.mp (by rw [hv']; norm_num)),
      hmin hw,?_⟩
    intro y hy ζ hz
    have ha : Q v.1 v.2 ≤ Q y (‖ζ‖⁻¹ • ζ) := hmin (hmem y hy ζ hz)
    have hb : Q y (‖ζ‖⁻¹ • ζ) ≤ Q w.1 w.2 := hmax (hmem y hy ζ hz)
    have hq : Q y ζ = ‖ζ‖ ^ 2 * Q y (‖ζ‖⁻¹ • ζ) := by
      rw [← hs,smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]
    rw [hq, mul_comm (Q v.1 v.2), mul_comm (Q w.1 w.2)]
    exact ⟨mul_le_mul_of_nonneg_left ha (sq_nonneg _),
      mul_le_mul_of_nonneg_left hb (sq_nonneg _)⟩
  exact ⟨1,1,one_pos,le_rfl,fun y hy ζ hz => (hn ⟨_,hmem y hy ζ hz⟩).elim⟩

/-- The same chart coefficients give the two-sided symbol inequality.
The trace of the rank-one matrix supplies a continuous positive quadratic
form, independently of the base field used to evaluate the derivative. -/
theorem chart_symbol_bounds {X : Type*} [TopologicalSpace X] {F : Sym → ℝ}
    (hf : ContDiff ℝ ∞ F) (he : elliptic F) (H₀ : X → Sym)
    (e : OpenPartialHomeomorph X (Rn n)) (a : Fin n → Fin n → Rn n → Sym)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) e.target)
    (h : ∀ y ∈ e.target, ∀ ζ : Rn n, ζ ≠ 0 → ∃ v : Rn 4, v ≠ 0 ∧
      ∀ w : Rn 4, form (∑ i, ∑ j, (ζ i * ζ j) • a i j y) w w = ⟪v,w⟫ ^ 2) :
    symbol_bounds F H₀ e a := by
  have hd := hf.differentiable (by simp)
  obtain ⟨l,L,hl,hL,hbound⟩ := elliptic_derivative_bounds hd he
  refine ⟨fun _ _ => hd _,?_⟩
  intro K hK hs
  let B := fun (y ζ : Rn n) => ∑ i, ∑ j, (ζ i * ζ j) • a i j y
  have hp (y) (hy : y ∈ K) (ζ) (hz : ζ ≠ 0) : psd (B y ζ) ∧ 0 < tr (B y ζ) := by
    obtain ⟨v,hv,hv'⟩ := h y (hs hy) ζ hz
    have hpsd : psd (B y ζ) := fun w => (hv' w).symm ▸ sq_nonneg _
    have hne : B y ζ ≠ 0 := by
      intro hb
      have h₁ : form (B y ζ) v v = ⟪v,v⟫ ^ 2 := hv' v
      rw [hb, form_zero, real_inner_self_eq_norm_sq] at h₁
      exact (sq_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hv))).ne h₁
    exact ⟨hpsd,(norm_pos_iff.mpr hne).trans_le (psd_norm_le_trace _ hpsd)⟩
  have hc : ContinuousOn (fun z : Rn n × Rn n => tr (B z.1 z.2)) (K ×ˢ sphere 0 1) := by
    apply trCLM.continuous.comp_continuousOn
    unfold B
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    have hi (k : Fin n) : Continuous (fun z : Rn n × Rn n => z.2 k) :=
      (EuclideanSpace.proj k).continuous.comp continuous_snd
    exact ((hi i).mul (hi j)).continuousOn.smul
      ((ha i j).continuousOn.comp continuous_fst.continuousOn (fun _ hz => hs hz.1))
  have hq (y : Rn n) (t : ℝ) (ζ : Rn n) : tr (B y (t • ζ)) = t ^ 2 * tr (B y ζ) := by
    rw [← tr_smul]
    unfold B
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, sq,
      mul_mul_mul_comm t _ t _]
  obtain ⟨c,C,hc',hC,hq'⟩ := uniform_quadratic_bound hK (fun y ζ => tr (B y ζ)) hc hq
    (fun _ hy _ hz => (hp _ hy _ hz).2)
  refine ⟨l*c,L*C,mul_pos hl hc',mul_le_mul hL hC hc'.le (hl.le.trans hL),?_⟩
  intro y hy ζ
  by_cases hz : ζ = 0
  · simp [hz]
  obtain ⟨h₁,h₂⟩ := hq' y hy ζ hz
  obtain ⟨h₃,h₄⟩ := hbound (H₀ (e.symm y)) (B y ζ) (hp _ hy _ hz).1
  rw [mul_assoc, mul_assoc L]
  exact ⟨(mul_le_mul_of_nonneg_left h₁ hl.le).trans h₃,
    h₄.trans (mul_le_mul_of_nonneg_left h₂ (hl.le.trans hL))⟩

end FourDimensions.Internal
end
end
