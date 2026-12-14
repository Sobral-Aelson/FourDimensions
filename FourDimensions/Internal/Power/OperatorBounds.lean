module

public import FourDimensions.Internal.Operator.Matrix

/-! # Trace inequalities for the rescaled operator

Freezing t preserves both ellipticity constants of the unperturbed
operator. Varying t and adding the compact correction each cost at most
a constant times δ tr N for a positive semidefinite increment N.
-/

public section
noncomputable section
set_option autoImplicit false

namespace FourDimensions.Internal

private lemma fixed_scale_trace {F : Sym → ℝ} {l L : ℝ}
    (h : ∀ M N : Sym, psd N →
      l * tr N ≤ F (M + N) - F M ∧ F (M + N) - F M ≤ L * tr N)
    {t : ℝ} (ht : 0 < t) (M N : Sym) (hn : psd N) :
    l * tr N ≤ t * F (t⁻¹ • (M + N)) - t * F (t⁻¹ • M) ∧
      t * F (t⁻¹ • (M + N)) - t * F (t⁻¹ • M) ≤ L * tr N := by
  have hp : psd (t⁻¹ • N) := by
    intro v
    rw [form_smul]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (hn v)
  obtain ⟨h₁, h₂⟩ := h (t⁻¹ • M) _ hp
  have hu := mul_le_mul_of_nonneg_left h₁ ht.le
  have hv := mul_le_mul_of_nonneg_left h₂ ht.le
  rw [tr_smul, mul_left_comm t l, mul_inv_cancel_left₀ ht.ne', mul_sub] at hu
  rw [tr_smul, mul_left_comm t L, mul_inv_cancel_left₀ ht.ne', mul_sub] at hv
  rw [smul_add]
  exact ⟨hu,hv⟩

private lemma norm_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (x : E) : ‖a • x‖ = ‖a‖ * ‖x‖ := norm_smul _ _

private lemma fixed_scale_correction {W : Submodule ℝ Sym}
    {e : ℝ × ↥(normalSpace W) → ℝ} {δ D t : ℝ}
    (hδ : 0 < δ) (hD : 0 ≤ D) (ht : 0 < t)
    (he : ∀ x y, ‖e (δ,x) - e (δ,y)‖ ≤ D * ‖x - y‖)
    (M N : Sym) (hn : psd N) :
    ‖δ * t * e (δ,t⁻¹ • project W (M + N)) - δ * t * e (δ,t⁻¹ • project W M)‖ ≤
      δ * D * tr N := by
  have hπ : ‖project W N‖ ≤ tr N :=
    ((normalSpace W).norm_orthogonalProjectionOnto_apply_le N).trans (psd_norm_le_trace N hn)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (mul_pos hδ ht).le]
  apply (mul_le_mul_of_nonneg_left (he _ _) (mul_pos hδ ht).le).trans
  rw [← smul_sub t⁻¹ (project W (M + N)) (project W M), ← map_sub, add_sub_cancel_left,
    @norm_scale ↥(normalSpace W) inferInstance inferInstance,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  calc
    _ = δ * D * ‖project W N‖ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hπ (mul_nonneg hδ.le hD)

private lemma trace_with_errors {l L z A B a b X Y U d c : ℝ}
    (hz : 0 ≤ z) (h₁ : l * z ≤ A - B ∧ A - B ≤ L * z)
    (h₂ : ‖a - b‖ ≤ d * z) (h₃ : ‖X - U‖ ≤ c * z)
    (h₄ : U = A + a) (h₅ : Y = B + b) (h : d + c ≤ l / 2) :
    l / 2 * z ≤ X - Y ∧ X - Y ≤ (L + l / 2) * z := by
  rw [Real.norm_eq_abs] at h₂ h₃
  have he := mul_le_mul_of_nonneg_right h hz
  obtain ⟨ha,hb⟩ := abs_le.mp h₂
  obtain ⟨hu,hv⟩ := abs_le.mp h₃
  constructor
  · linarith only [ha,hu,h₁.1,h₄,h₅,he]
  · linarith only [hb,hv,h₁.2,h₄,h₅,he]

/-- The same lower and upper constants work at every matrix once the
two perturbation bounds are sufficiently small. -/
theorem power_trace_control {W : Submodule ℝ Sym} {F : Sym → ℝ} {l L : ℝ}
    (h : ∀ M N : Sym, psd N →
      l * tr N ≤ F (M + N) - F M ∧ F (M + N) - F M ≤ L * tr N)
    {g : ↥(normalSpace W) → ℝ} (hr : ∀ M, F M = tr M / 4 + g (project W M))
    {e : ℝ × ↥(normalSpace W) → ℝ} {δ C D K : ℝ} (hδ : 0 < δ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (he : ∀ x y, ‖e (δ,x) - e (δ,y)‖ ≤ D * ‖x - y‖)
    (hs : ∀ x : ↥(normalSpace W), ∀ t s : ℝ, 0 < t → 0 < s →
      let f := fun y => g y + δ * e (δ,y)
      ‖t * f (t⁻¹ • x) - s * f (s⁻¹ • x)‖ ≤ C * ‖t - s‖)
    {T : Sym → ℝ} (ht : ∀ M, 0 < T M)
    (htL : ∀ M N, ‖T (M + N) - T M‖ ≤ δ * K * ‖N‖)
    (hb : δ * (D + C * K) ≤ l / 2) :
    let f := fun y => g y + δ * e (δ,y)
    let G := fun M => tr M / 4 + T M * f ((T M)⁻¹ • project W M)
    ∀ M N : Sym, psd N →
      l / 2 * tr N ≤ G (M + N) - G M ∧ G (M + N) - G M ≤ (L + l / 2) * tr N := by
  intro f G M N hn
  let J := fun (X : Sym) (t : ℝ) => tr X / 4 + t * f (t⁻¹ • project W X)
  have hfix (X : Sym) : J X (T M) =
      T M * F ((T M)⁻¹ • X) + δ * T M * e (δ,(T M)⁻¹ • project W X) := by
    dsimp only [J, f]
    rw [hr, tr_smul, map_smul]
    have ht' := ht M
    field_simp
    ring
  have hscale : ‖G (M + N) - J (M + N) (T M)‖ ≤ C * (δ * K) * tr N := by
    dsimp only [G, J]
    rw [add_sub_add_left_eq_sub, mul_assoc C]
    exact (hs _ _ _ (ht (M + N)) (ht M)).trans
      (mul_le_mul_of_nonneg_left ((htL M N).trans
        (mul_le_mul_of_nonneg_left (psd_norm_le_trace N hn) (mul_nonneg hδ.le hK))) hC)
  exact trace_with_errors (tr_nonneg _ hn) (fixed_scale_trace h (ht M) M N hn)
    (fixed_scale_correction hδ hD (ht M) he M N hn) hscale (hfix (M + N)) (hfix M)
    (by rw [mul_left_comm C δ, ← mul_add]; exact hb)

end FourDimensions.Internal
end
end
