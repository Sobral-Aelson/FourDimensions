module

public import FourDimensions.Internal.Stage.AveragedSymbol

/-! # Hölder estimates for averages on moving segments -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff Interval

namespace FourDimensions.Internal

variable {E G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {x : E} {α : Ioo (0 : ℝ) 1}

omit [NormedSpace ℝ E] in
theorem LocalPower.add {f g : E → G} (hf : LocalPower α f x) (hg : LocalPower α g x) :
    LocalPower α (fun y => f y + g y) x :=
  (hf.prodMk hg).postcomp (g := fun p : G × G => p.1 + p.2) (contDiffAt_fst.add contDiffAt_snd)

omit [NormedSpace ℝ E] in
theorem LocalPower.smul {f : E → ℝ} {g : E → G}
    (hf : LocalPower α f x) (hg : LocalPower α g x) :
    LocalPower α (fun y => f y • g y) x :=
  (hf.prodMk hg).postcomp (g := fun p : ℝ × G => p.1 • p.2) (contDiffAt_fst.smul contDiffAt_snd)

omit [NormedSpace ℝ E] in
theorem LocalPower.clm_apply {f : E → G →L[ℝ] H} {g : E → G}
    (hf : LocalPower α f x) (hg : LocalPower α g x) :
    LocalPower α (fun y => f y (g y)) x :=
  (hf.prodMk hg).postcomp (g := fun p : (G →L[ℝ] H) × G => p.1 p.2) (contDiffAt_fst.clm_apply contDiffAt_snd)

theorem LocalPower.sum {ι : Type} (s : Finset ι) {f : ι → E → G}
    (h : ∀ i ∈ s, LocalPower α (f i) x) :
    LocalPower α (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact localPower_of_smooth α contDiffAt_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
theorem LocalPower.eventually {f : E → G} (hf : LocalPower α f x) :
    ∀ᶠ y in 𝓝 x, LocalPower α f y := by
  obtain ⟨s,hs,C,hC,h⟩ := hf
  filter_upwards [eventually_eventually_nhds.mpr (eventually_mem_set.mpr hs)] with y hy
  exact ⟨s,hy,C,hC,h⟩

private theorem lineMap_pair_norm (p q : E × E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖AffineMap.lineMap p.1 p.2 t - AffineMap.lineMap q.1 q.2 t‖ ≤ ‖p - q‖ := by
  rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module, add_sub_add_comm,
    ← smul_sub, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),Real.norm_of_nonneg ht.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (p-q)) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (norm_snd_le (p-q)) ht.1)).trans_eq ?_
  rw [← add_mul,sub_add_cancel,one_mul]

/-- The same two-point bound controls the mean derivative as a function
of both endpoints. This applies in particular to the first derivative
of the actual C²,α solution. -/
theorem LocalPower.segmentDerivative {f : E → G} (hf : LocalPower α (fderiv ℝ f) x) :
    LocalPower α (Internal.segmentDerivative f) (x,x) := by
  obtain ⟨s,hs,C,hC,h⟩ := hf
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (fderiv ℝ f) y :=
    (LocalPower.eventually (f := fderiv ℝ f) (α := α) ⟨s,hs,C,hC,h⟩).mono
      (fun _ hy => hy.continuousAt)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hc)
  let V := ball x r ×ˢ ball x r
  have hv : V ∈ 𝓝 (x,x) := prod_mem_nhds (ball_mem_nhds _ hr) (ball_mem_nhds _ hr)
  let P := fun (p : E × E) (t : ℝ) => AffineMap.lineMap p.1 p.2 t
  have hp (p : E × E) (hP : p ∈ V) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      P p t ∈ ball x r :=
    (convex_ball x r).segment_subset hP.1 hP.2 (lineMap_mem_segment ℝ _ _ ht)
  have hi (p : E × E) (hP : p ∈ V) : IntervalIntegrable (fun t => fderiv ℝ f (P p t))
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hg : ContinuousAt (P p) t := by
      simp only [P,AffineMap.lineMap_apply_module]
      fun_prop
    have h' : ContinuousAt (fderiv ℝ f) (P p t) := (hr' (hp p hP t ht)).2
    exact (h'.comp hg).continuousWithinAt
  refine ⟨V,hv,C,hC,fun p hP q hQ => ?_⟩
  unfold Internal.segmentDerivative
  rw [← intervalIntegral.integral_sub (hi p hP) (hi q hQ)]
  suffices h' : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖fderiv ℝ f (P p t) - fderiv ℝ f (P q t)‖ ≤ C * ‖p - q‖ ^ α.val by
    simpa only [sub_zero,abs_one,mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const h'
  intro t ht
  have hT : t ∈ Icc (0 : ℝ) 1 := by
    rw [← uIcc_of_le zero_le_one]
    exact uIoc_subset_uIcc ht
  exact (h _ (hr' (hp p hP t hT)).1 _ (hr' (hp q hQ t hT)).1).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (lineMap_pair_norm p q hT) α.property.1.le) hC)

end FourDimensions.Internal
end
end
