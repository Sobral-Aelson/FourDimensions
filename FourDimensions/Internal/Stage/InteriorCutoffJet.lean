module

public import FourDimensions.Internal.Stage.ChartQuotientEstimates
public import FourDimensions.Internal.Stage.FrozenMaximum

/-! # Cutoff derivatives and the principal equation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace FourDimensions.Internal

variable {n : ℕ} {χ q : Rn n → ℝ} {x : Rn n} {α : Ioo (0 : ℝ) 1}

/-- Terms left after removing the principal Hessian of the unknown
from the product rule. The only field inputs are value and gradient. -/
def cutoffError (χ : Rn n → ℝ) (y : Rn n) (u : ℝ) (p : Rn n →L[ℝ] ℝ) :
    Rn n →L[ℝ] Rn n →L[ℝ] ℝ :=
  let d := fderiv ℝ χ y
  d.smulRight p + (u • fderiv ℝ (fderiv ℝ χ) y + p.smulRight d)

/-- The full product rule includes both ordered mixed terms. -/
theorem cutoff_hessian (hχ : ContDiffAt ℝ 2 χ x) (hq : ContDiffAt ℝ 2 q x) :
    fderiv ℝ (fderiv ℝ (χ * q)) x =
      χ x • fderiv ℝ (fderiv ℝ q) x + cutoffError χ x (q x) (fderiv ℝ q x) := by
  have he : fderiv ℝ (χ * q) =ᶠ[𝓝 x] χ • fderiv ℝ q + q • fderiv ℝ χ := by
    filter_upwards [hχ.eventually (by simp),hq.eventually (by simp)] with z h₁ h₂
    exact fderiv_mul (h₁.differentiableAt (by norm_num)) (h₂.differentiableAt (by norm_num))
  have a := hχ.differentiableAt (by norm_num)
  have b := hq.differentiableAt (by norm_num)
  have c := (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have d := (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  rw [he.fderiv_eq, fderiv_add (a.smul d) (b.smul c), fderiv_smul a d, fderiv_smul b c,
    add_assoc]
  rfl

private theorem smooth_scale {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → ℝ} {g : E → G}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (fun z => f z • g z) :=
  hf.smul hg

private theorem error_smooth (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ 1 (fun p : Rn n × ℝ × (Rn n →L[ℝ] ℝ) =>
      cutoffError χ p.1 p.2.1 p.2.2) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have he : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ χ)) := hd.fderiv_right (by simp)
  have hd' : ContDiff ℝ 1 (fderiv ℝ χ) := hd.of_le (by simp)
  have hp : ContDiff ℝ 1 (fun p : Rn n × ℝ × (Rn n →L[ℝ] ℝ) => p.2.2) := contDiff_snd.snd
  exact ((hd'.comp contDiff_fst).smulRight hp).add
    ((smooth_scale contDiff_snd.fst (he.comp contDiff_fst)).add
      (hp.smulRight (hd'.comp contDiff_fst)))

/-- The product retains the full exponent in the Hessian slot. -/
theorem cutoff_hessian_holder (hχ : ContDiff ℝ ∞ χ) (hq : ContDiffAt ℝ 2 q x)
    (hh : LocalPower α (fderiv ℝ (fderiv ℝ q)) x) :
    LocalPower α (fderiv ℝ (fderiv ℝ (χ * q))) x := by
  have hy : LocalPower α id x := localPower_of_smooth α contDiffAt_id
  have hv := localPower_of_smooth α (hq.of_le (by norm_num))
  have hp := localPower_of_smooth α (hq.fderiv_right (m := 1) (by norm_num))
  have hc := localPower_of_smooth α ((hχ.of_le (by simp)).contDiffAt (x := x))
  have he := (hy.prodMk (hv.prodMk hp)).postcomp (error_smooth hχ).contDiffAt
  apply ((hc.smul hh).add he).congr
  filter_upwards [hq.eventually (by simp)] with y hqy
  exact (cutoff_hessian ((hχ.of_le (by simp)).contDiffAt) hqy).symm

/-- The gradient and shifted residual of the cutoff field depend only
on the spatial point, the frozen coefficient data, and the lower jets. -/
def cutoffOutput (χ : Rn n → ℝ) (z : Rn n × QuotientData n) :
    (Rn n →L[ℝ] ℝ) × ℝ :=
  let y := z.1
  let u := z.2.2.1
  let p := z.2.2.2
  (χ y • p + u • fderiv ℝ χ y,
    χ y * z.2.1.2 + frozenTrace z.2.1.1 (cutoffError χ y u p) - χ y * u)

theorem cutoffOutput_smooth (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ 1 (cutoffOutput χ) := by
  have hv : ContDiff ℝ 1 (fun z : Rn n × QuotientData n => z.2.2.1) := contDiff_snd.snd.fst
  have hp : ContDiff ℝ 1 (fun z : Rn n × QuotientData n => z.2.2.2) := contDiff_snd.snd.snd
  have hc : ContDiff ℝ 1 (fun z : Rn n × QuotientData n => χ z.1) :=
    (hχ.of_le (by simp)).comp contDiff_fst
  have hd : ContDiff ℝ 1 (fun z : Rn n × QuotientData n => fderiv ℝ χ z.1) :=
    (hχ.fderiv_right (by simp)).comp contDiff_fst
  have he : ContDiff ℝ 1 (fun z : Rn n × QuotientData n => cutoffError χ z.1 z.2.2.1 z.2.2.2) :=
    (error_smooth hχ).comp (contDiff_fst.prodMk (hv.prodMk hp))
  have ht : ContDiff ℝ 1 (fun z : Rn n × QuotientData n =>
      frozenTrace z.2.1.1 (cutoffError χ z.1 z.2.2.1 z.2.2.2)) := by
    simp only [frozenTrace_apply]
    apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    apply ContDiff.mul _ ((he.clm_apply contDiff_const).clm_apply contDiff_const)
    fun_prop
  exact ((hc.smul hp).add (hv.smul hd)).prodMk
    (((hc.mul contDiff_snd.fst.snd).add ht).sub (hc.mul hv))

theorem cutoffOutput_eq (hχ : ContDiff ℝ ∞ χ) (hq : ContDiffAt ℝ 2 q x)
    (A : Fin n → Fin n → ℝ) (g : ℝ)
    (he : ∑ i, ∑ j, fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) * A i j = g) :
    cutoffOutput χ (x,(A,g),q x,fderiv ℝ q x) =
      (fderiv ℝ (χ * q) x, frozenTrace A (fderiv ℝ (fderiv ℝ (χ * q)) x) - (χ * q) x) := by
  have hA : frozenTrace A (fderiv ℝ (fderiv ℝ q) x) = g := by
    rw [frozenTrace_apply,← he]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _))
  rw [cutoff_hessian ((hχ.of_le (by simp)).contDiffAt) hq, map_add, map_smul, hA,
    fderiv_mul (hχ.differentiable (by simp) x) (hq.differentiableAt (by norm_num))]
  rfl

end FourDimensions.Internal
end
end
