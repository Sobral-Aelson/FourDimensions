module

public import FourDimensions.Internal.Stage.LocalPower
public import FourDimensions.Statements.Rn

/-! # Hölder control of the full Hessian through a smooth chart change

The two terms of the second derivative chain rule depend smoothly on
the base point and the two input derivatives. Only the second derivative
of the scalar field needs an independent Hölder estimate.
-/

public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {n : ℕ}

private def pulledHessian (g : Rn n → Rn n)
    (p : Rn n × (Rn n →L[ℝ] ℝ) × (Rn n →L[ℝ] Rn n →L[ℝ] ℝ)) :
    Rn n →L[ℝ] Rn n →L[ℝ] ℝ :=
  let T := ContinuousLinearMap.compL ℝ (Rn n) (Rn n) ℝ
  (T p.2.1).comp (fderiv ℝ (fderiv ℝ g) p.1) +
    (T.flip (fderiv ℝ g p.1)).comp (p.2.2.comp (fderiv ℝ g p.1))

private theorem pulledHessian_smooth {g : Rn n → Rn n}
    {p : Rn n × (Rn n →L[ℝ] ℝ) × (Rn n →L[ℝ] Rn n →L[ℝ] ℝ)}
    (hg : ContDiffAt ℝ ∞ g p.1) : ContDiffAt ℝ 1 (pulledHessian g) p := by
  let T := ContinuousLinearMap.compL ℝ (Rn n) (Rn n) ℝ
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) p.1 := hg.fderiv_right (by simp)
  have hd₁ : ContDiffAt ℝ 1 (fun z => fderiv ℝ g z.1) p :=
    (hd.of_le (by simp)).fst''
  have hd₂ : ContDiffAt ℝ 1 (fun z => fderiv ℝ (fderiv ℝ g) z.1) p :=
    (hd.fderiv_right (by simp)).fst''
  have h₁ : ContDiffAt ℝ 1 (fun z => T z.2.1) p :=
    contDiffAt_const.clm_apply contDiffAt_snd.fst
  have h₂ : ContDiffAt ℝ 1 (fun z => T.flip (fderiv ℝ g z.1)) p :=
    contDiffAt_const.clm_apply hd₁
  exact (h₁.clm_comp hd₂).add (h₂.clm_comp (contDiffAt_snd.snd.clm_comp hd₁))

private theorem hessian_chain {f : Rn n → ℝ} {g : Rn n → Rn n} {x : Rn n}
    (hg : ContDiffAt ℝ 2 g x) (hf : ContDiffAt ℝ 2 f (g x)) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) x =
      pulledHessian g (x, fderiv ℝ f (g x), fderiv ℝ (fderiv ℝ f) (g x)) := by
  have he : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x] fun y =>
      ((fderiv ℝ f ∘ g) y).comp (fderiv ℝ g y) := by
    filter_upwards [hg.eventually (by simp),
      hg.continuousAt.preimage_mem_nhds (hf.eventually (by simp))] with y hy hy'
    change ContDiffAt ℝ 2 f (g y) at hy'
    exact fderiv_comp y (hy'.differentiableAt (by simp)) (hy.differentiableAt (by simp))
  have dg := hg.differentiableAt (by simp)
  have ddg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have ddf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  rw [he.fderiv_eq, fderiv_clm_comp (ddf.comp x dg) ddg, fderiv_comp x ddf dg]
  rfl

/-- The Hessian remains locally Hölder with the same exponent when the
scalar field is composed with a smooth change of coordinates. -/
theorem holder_hessian_comp {α : Ioo (0 : ℝ) 1} {f : Rn n → ℝ} {g : Rn n → Rn n}
    {x : Rn n} (hg : ContDiffAt ℝ ∞ g x) (hf : ContDiffAt ℝ 2 f (g x))
    (h : LocalPower α (fderiv ℝ (fderiv ℝ f)) (g x)) :
    LocalPower α (fderiv ℝ (fderiv ℝ (f ∘ g))) x := by
  have hg₁ : ContDiffAt ℝ 1 g x := hg.of_le (by simp)
  have hg₂ : ContDiffAt ℝ 2 g x := hg.of_le (by simp)
  have h₀ : LocalPower α id x := localPower_of_smooth α contDiffAt_id
  have h₁ := localPower_of_smooth α
    ((hf.fderiv_right (m := 1) (by norm_num)).comp x hg₁)
  have hj := h₀.prodMk (h₁.prodMk (h.precomp hg₁))
  apply (hj.postcomp (g := pulledHessian g) (pulledHessian_smooth hg)).congr
  filter_upwards [hg₂.eventually (by simp),
    hg.continuousAt.preimage_mem_nhds (hf.eventually (by simp))] with y hy hy'
  exact (hessian_chain hy (show ContDiffAt ℝ 2 f (g y) from hy')).symm

end FourDimensions.Internal
end
end
