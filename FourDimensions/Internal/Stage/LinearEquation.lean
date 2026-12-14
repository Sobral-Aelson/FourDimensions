module

public import FourDimensions.Internal.Stage.DirectionalGain
public import FourDimensions.Internal.Stage.LocalClass

/-! # Passing a principal equation to the diagonal -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff Interval

namespace FourDimensions.Internal

variable {n : ℕ} {f g : Rn n → ℝ} {A : Fin n → Fin n → Rn n → ℝ}
  {α : Ioo (0 : ℝ) 1} {x : Rn n} {l : ℝ}

/-- The coordinate Hessian entry in the same order used by the symbol. -/
def secondEntry (f : Rn n → ℝ) (i j : Fin n) (y : Rn n) : ℝ :=
  fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Contraction with the entire array, without assuming symmetry. -/
def principalPart (A : Fin n → Fin n → Rn n → ℝ) (f : Rn n → ℝ) (y : Rn n) : ℝ :=
  ∑ i, ∑ j, secondEntry f i j y * A i j y

theorem secondEntry_reg {k : ℕ} (hf : LocalClass α (k+2) f x) (i j : Fin n) :
    LocalClass α k (secondEntry f i j) x :=
  (hf.fderiv.fderiv.apply_fixed (EuclideanSpace.single i 1)).apply_fixed (EuclideanSpace.single j 1)


/-- Directional differentiation commutes with the Fréchet derivative
for a C² field. -/
theorem directional_fderiv {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {u : E → G} {y : E}
    (hu : ContDiffAt ℝ 2 u y) (v : E) :
    fderiv ℝ (fun z => fderiv ℝ u z v) y = fderiv ℝ (fderiv ℝ u) y v := by
  let T : (E →L[ℝ] G) →L[ℝ] G := ContinuousLinearMap.apply ℝ G v
  have hD := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hd := (T.hasFDerivAt.comp y hD).fderiv
  refine hd.trans ?_
  ext w
  exact (hu.isSymmSndFDerivAt (by simp)).eq w v

/-- The Hessian of the directional derivative is the directional
derivative of the Hessian. -/
theorem directional_hessian (hf : ContDiffAt ℝ 3 f x) (v : Rn n) :
    fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ f z v)) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v := by
  have h : fderiv ℝ (fun z => fderiv ℝ f z v) =ᶠ[𝓝 x]
      fun z => fderiv ℝ (fderiv ℝ f) z v :=
    (hf.eventually (by simp)).mono fun _ hy => directional_fderiv (hy.of_le (by norm_num)) v
  exact h.fderiv_eq.trans (directional_fderiv (hf.fderiv_right (by norm_num)) v)

private theorem directional_slope {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {u : E → G} {y : E}
    (hu : DifferentiableAt ℝ u y) (v : E) :
    Tendsto (fun t : ℝ => t⁻¹ • (u (y+t • v) - u y)) (𝓝[≠] 0) (𝓝 (fderiv ℝ u y v)) := by
  have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  have hc : HasDerivAt (fun s : ℝ => u (y+s • v)) (fderiv ℝ u y v) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by simpa only [zero_smul,add_zero] using hu.hasFDerivAt) hl
  simpa only [zero_add,zero_smul,add_zero] using hc.tendsto_slope_zero

/-- Passing a finite increment equation to its diagonal uses only
continuity of the pair coefficients, since the original field is
already C³ at this stage of the induction. -/
theorem principal_diagonal (hf : ContDiffAt ℝ 3 f x) (v : Rn n)
    (P : Rn n × Rn n → Fin n → Fin n → ℝ) (G : Rn n × Rn n → ℝ)
    (hc : ContinuousAt (fun p => (P p,G p)) (x,x))
    (he : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
      ∑ i, ∑ j, (t⁻¹ • (fderiv ℝ (fderiv ℝ f) (x+t • v) -
        fderiv ℝ (fderiv ℝ f) x)) (e i) (e j) * P (x,x+t • v) i j = G (x,x+t • v)) :
    principalPart (fun i j y => P (y,y) i j) (fun y => fderiv ℝ f y v) x = G (x,x) := by
  let H := fderiv ℝ (fderiv ℝ f)
  let T := fun t : ℝ => x + t • v
  have hT : HasDerivAt T v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hT₀ : T 0 = x := by simp [T]
  let q := fun t : ℝ => t⁻¹ • (H (T t) - H x)
  have hq : Tendsto q (𝓝[≠] 0) (𝓝 (fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ f z v)) x)) := by
    rw [directional_hessian hf v]
    exact directional_slope (u := H) ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt_one v
  have ht : Tendsto T (𝓝[≠] 0) (𝓝 x) :=
    hT₀ ▸ (hT.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hp := hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds ht)
  refine tendsto_nhds_unique ?_ hp.snd_nhds
  apply Filter.Tendsto.congr' he
  unfold principalPart secondEntry
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  let M := fun S : Rn n →L[ℝ] Rn n →L[ℝ] ℝ =>
    S (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hM : Continuous M := (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  exact (hM.continuousAt.tendsto.comp hq).mul
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hp.fst_nhds i) j)

@[simp] theorem segmentDerivative_diag {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (u : E → G) (y : E) :
    segmentDerivative u (y,y) = fderiv ℝ u y := by
  simp [segmentDerivative]

end FourDimensions.Internal
end
end
