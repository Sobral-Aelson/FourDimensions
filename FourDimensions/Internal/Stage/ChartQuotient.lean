module

public import FourDimensions.Internal.Stage.ChartIncrementHolder

/-! # Differentiating a chart difference quotient -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff Interval

namespace FourDimensions.Internal

variable {n : ℕ} {f : Rn n → ℝ} {v y : Rn n} {t : ℝ} {V : Set (Rn n)}
  {α : Ioo (0 : ℝ) 1}

/-- The difference quotient in a fixed direction. The equation will
only be used at nonzero step sizes. -/
def chartQuotient (f : Rn n → ℝ) (v : Rn n) (t : ℝ) : Rn n → ℝ :=
  t⁻¹ • ((fun z => f (z + t • v)) - f)

private theorem translate_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Rn n → E} {w : Rn n} (hg : DifferentiableAt ℝ g (y + w)) :
    DifferentiableAt ℝ (fun z => g (z + w)) y :=
  hg.comp (f := fun z => z + w) y (differentiableAt_id.add_const w)

/-- Differentiation through the difference quotient, up to both slots
of the original Hessian. -/
theorem chartQuotient_jet (hy : ContDiffAt ℝ 2 f y) (hz : ContDiffAt ℝ 2 f (y + t • v)) :
    ContDiffAt ℝ 2 (chartQuotient f v t) y ∧
    fderiv ℝ (chartQuotient f v t) y = t⁻¹ • (fderiv ℝ f (y + t • v) - fderiv ℝ f y) ∧
    fderiv ℝ (fderiv ℝ (chartQuotient f v t)) y =
      t⁻¹ • (fderiv ℝ (fderiv ℝ f) (y + t • v) - fderiv ℝ (fderiv ℝ f) y) := by
  let w := t • v
  have h (p : Rn n) (hp : ContDiffAt ℝ 2 f p) (hp' : ContDiffAt ℝ 2 f (p+w)) :
      fderiv ℝ (chartQuotient f v t) p = t⁻¹ • (fderiv ℝ f (p+w) - fderiv ℝ f p) := by
    have df := hp.differentiableAt (by simp)
    have dg := translate_diff (w := w) (hp'.differentiableAt (by simp))
    unfold chartQuotient
    rw [fderiv_const_smul (dg.sub df), fderiv_sub dg df, fderiv_comp_add_right]
  have he : fderiv ℝ (chartQuotient f v t) =ᶠ[𝓝 y]
      t⁻¹ • ((fun p => fderiv ℝ f (p+w)) - fderiv ℝ f) := by
    filter_upwards [hy.eventually (by simp),
      (continuousAt_id.add_const w).preimage_mem_nhds (hz.eventually (by simp))] with p hp hp'
    exact h p hp hp'
  refine ⟨?_,h y hy hz,?_⟩
  · have h' : ContDiffAt ℝ 2 (fun z => f (z+w)) y :=
      hz.comp (f := fun z => z+w) y (contDiffAt_id.add contDiffAt_const)
    exact (h'.sub hy).const_smul t⁻¹
  · have df := (hy.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    have dg := translate_diff (w := w) (hz.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    rw [he.fderiv_eq,fderiv_const_smul (dg.sub df),fderiv_sub dg df,fderiv_comp_add_right]

/-- The value and gradient of the quotient extend to the diagonal
by averaging the gradient and Hessian of the original solution. -/
theorem chartQuotient_lower (ht : t ≠ 0) (hV : IsOpen V)
    (hs : segment ℝ y (y + t • v) ⊆ V) (hf : ContDiffOn ℝ 2 f V) :
    (chartQuotient f v t y, fderiv ℝ (chartQuotient f v t) y) =
      (segmentDerivative f (y,y+t • v) v, segmentDerivative (fderiv ℝ f) (y,y+t • v) v) := by
  have h (p) (hp : p ∈ segment ℝ y (y+t • v)) :=
    hf.contDiffAt (hV.mem_nhds (hs hp))
  have h₀ := segmentDerivative_apply_sub
    (fun p hp => (h p hp).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num))
  have h₁ := segmentDerivative_apply_sub (fun p hp => (h p hp).fderiv_right (by norm_num))
  rw [(chartQuotient_jet (h _ (left_mem_segment ℝ y _)) (h _ (right_mem_segment ℝ y _))).2.1]
  simp only [add_sub_cancel_left,map_smul] at h₀ h₁
  change (t⁻¹ • (f (y+t • v) - f y),_) = _
  rw [← h₀,← h₁,inv_smul_smul₀ ht,inv_smul_smul₀ ht]

/-- Each individual quotient has a locally α-Hölder Hessian. A bound
uniform in the step requires a separate elliptic estimate. -/
theorem chartQuotient_hessian (hy : ContDiffAt ℝ 2 f y)
    (hz : ContDiffAt ℝ 2 f (y + t • v))
    (h₀ : LocalPower α (fderiv ℝ (fderiv ℝ f)) y)
    (h₁ : LocalPower α (fderiv ℝ (fderiv ℝ f)) (y + t • v)) :
    LocalPower α (fderiv ℝ (fderiv ℝ (chartQuotient f v t))) y := by
  let T := fun p : Rn n => p + t • v
  have hT : ContDiffAt ℝ 1 T y := contDiffAt_id.add contDiffAt_const
  have h := (h₁.precomp (g := T) hT).prodMk h₀
  let G := fun p : (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) × (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) =>
    t⁻¹ • (p.1 - p.2)
  have hG : ContDiff ℝ 1 G := (contDiff_fst.sub contDiff_snd).const_smul _
  apply (h.postcomp hG.contDiffAt).congr
  filter_upwards [hy.eventually (by simp),
    hT.continuousAt.preimage_mem_nhds (hz.eventually (by simp))] with p hp hp'
  exact (chartQuotient_jet (v := v) (t := t) hp hp').2.2.symm

end FourDimensions.Internal
end
end
