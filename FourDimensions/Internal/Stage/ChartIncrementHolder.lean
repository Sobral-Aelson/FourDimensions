module

public import FourDimensions.Internal.Stage.ChartIncrement

/-! # Hölder control of the finite increment coefficients -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff Interval

namespace FourDimensions.Internal

variable {n : ℕ} {F : Sym → ℝ} {b c : Rn n → Sym} {d : Fin n → Rn n → Sym}
  {a : Fin n → Fin n → Rn n → Sym} {f : Rn n → ℝ}
  {x : Rn n} {α : Ioo (0 : ℝ) 1}

private theorem scalar_field {g : Rn n → Sym} (hg : ContDiffAt ℝ ∞ g x) :
    LocalPower α (fun p : Rn n × Rn n => g p.2) (x,x) :=
  localPower_of_smooth α ((hg.of_le (by simp)).comp (x,x) contDiffAt_snd)

private theorem mean_field {g : Rn n → Sym} (hg : ContDiffAt ℝ ∞ g x) (v : Rn n) :
    LocalPower α (fun p => segmentDerivative g p v) (x,x) :=
  (localPower_of_smooth α (hg.fderiv_right (m := 1) (by simp))).segmentDerivative.clm_apply
    (localPower_of_smooth α contDiffAt_const)

/-- Both lower jet slots and all coefficients enter the two-point
estimate. The Hessian carries the original exponent. -/
theorem chartMatrix_localPower (hb : ContDiffAt ℝ ∞ b x) (hc : ContDiffAt ℝ ∞ c x)
    (hd : ∀ i, ContDiffAt ℝ ∞ (d i) x) (ha : ∀ i j, ContDiffAt ℝ ∞ (a i j) x)
    (hf : ContDiffAt ℝ 2 f x) (hh : LocalPower α (fderiv ℝ (fderiv ℝ f)) x) :
    LocalPower α (chartMatrix b c d a f) x := by
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  have he (i) : LocalPower α (fun _ => e i) x := localPower_of_smooth α contDiffAt_const
  have h₀ := localPower_of_smooth α (hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num))
  have h₁ := localPower_of_smooth α (hf.fderiv_right (m := 1) (by norm_num))
  have h (g : Rn n → Sym) (hg : ContDiffAt ℝ ∞ g x) : LocalPower α g x :=
    localPower_of_smooth α (hg.of_le (by simp))
  unfold chartMatrix
  dsimp only
  refine LocalPower.add (LocalPower.add ((h b hb).add (h₀.smul (h c hc))) ?_) ?_
  · apply LocalPower.sum
    intro i _
    exact (h₁.clm_apply (he i)).smul (h _ (hd i))
  · apply LocalPower.sum
    intro i _
    apply LocalPower.sum
    intro j _
    exact ((hh.clm_apply (he i)).clm_apply (he j)).smul (h _ (ha i j))

/-- No inverse step-size enters the bound for the forcing. -/
theorem chartRemainder_localPower (hb : ContDiffAt ℝ ∞ b x) (hc : ContDiffAt ℝ ∞ c x)
    (hd : ∀ i, ContDiffAt ℝ ∞ (d i) x) (ha : ∀ i j, ContDiffAt ℝ ∞ (a i j) x)
    (hf : ContDiffAt ℝ 2 f x) (hh : LocalPower α (fderiv ℝ (fderiv ℝ f)) x) (v : Rn n) :
    LocalPower α (chartRemainder b c d a f v) (x,x) := by
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  have he (w : Rn n) : LocalPower α (fun _ => w) (x,x) := localPower_of_smooth α contDiffAt_const
  have h₀ : LocalPower α (fun p => f p.1) (x,x) :=
    localPower_of_smooth α ((hf.of_le (by norm_num)).comp (x,x) contDiffAt_fst)
  have h₁ := localPower_of_smooth α (hf.fderiv_right (m := 1) (by norm_num))
  have h₁' : LocalPower α (fun p => fderiv ℝ f p.1) (x,x) :=
    h₁.precomp (g := Prod.fst) contDiffAt_fst
  have h₂ : LocalPower α (fun p => fderiv ℝ (fderiv ℝ f) p.1) (x,x) :=
    hh.precomp (g := Prod.fst) contDiffAt_fst
  have hf₀ := h₁.segmentDerivative.clm_apply (he v)
  have hf₁ := hh.segmentDerivative.clm_apply (he v)
  unfold chartRemainder
  dsimp only
  refine LocalPower.add (LocalPower.add ((mean_field hb v).add
    ((hf₀.smul (scalar_field hc)).add (h₀.smul (mean_field hc v)))) ?_) ?_
  · apply LocalPower.sum
    intro i _
    exact ((hf₁.clm_apply (he (e i))).smul (scalar_field (hd i))).add
      ((h₁'.clm_apply (he (e i))).smul (mean_field (hd i) v))
  · apply LocalPower.sum
    intro i _
    apply LocalPower.sum
    intro j _
    exact ((h₂.clm_apply (he (e i))).clm_apply (he (e j))).smul (mean_field (ha i j) v)

/-- The implicit constant for the coefficient array and forcing is
shared by all pairs of nearby endpoints, including coincident pairs. -/
theorem chart_increment_localPower (hF : ContDiff ℝ ∞ F)
    (hb : ContDiffAt ℝ ∞ b x) (hc : ContDiffAt ℝ ∞ c x)
    (hd : ∀ i, ContDiffAt ℝ ∞ (d i) x) (ha : ∀ i j, ContDiffAt ℝ ∞ (a i j) x)
    (hf : ContDiffAt ℝ 2 f x) (hh : LocalPower α (fderiv ℝ (fderiv ℝ f)) x) (v : Rn n) :
    LocalPower α (fun p =>
      ((fun i j => chartPrincipal F b c d a f i j p),chartForcing F b c d a f v p)) (x,x) := by
  let H := chartMatrix b c d a f
  let D := fun p : Rn n × Rn n => segmentDerivative F (H p.1,H p.2)
  have hH : LocalPower α H x := chartMatrix_localPower hb hc hd ha hf hh
  have hy : LocalPower α (fun p => H p.1) (x,x) :=
    hH.precomp (x := (x,x)) (g := Prod.fst) contDiffAt_fst
  have hz : LocalPower α (fun p => H p.2) (x,x) :=
    hH.precomp (x := (x,x)) (g := Prod.snd) contDiffAt_snd
  have hD : LocalPower α D (x,x) := (hy.prodMk hz).postcomp (g := segmentDerivative F)
    ((segmentDerivative_smooth hF).of_le (by simp)).contDiffAt
  have hg := hD.clm_apply (chartRemainder_localPower hb hc hd ha hf hh v)
  have hA : LocalPower α (fun p : Rn n × Rn n => fun i j => a i j p.2) (x,x) := by
    apply localPower_of_smooth
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    exact ((ha i j).of_le (by simp)).comp (x,x) contDiffAt_snd
  let g := fun z : (Sym →L[ℝ] ℝ) × (Fin n → Fin n → Sym) => fun i j => z.1 (z.2 i j)
  have hg' : ContDiff ℝ 1 g := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    unfold g
    fun_prop
  exact ((hD.prodMk hA).postcomp (g := g) hg'.contDiffAt).prodMk
    (hg.postcomp (g := fun r => -r) contDiffAt_id.neg)

end FourDimensions.Internal
end
end
