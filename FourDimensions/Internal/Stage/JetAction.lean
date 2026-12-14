module

public import FourDimensions.Internal.Stage.Background
public import FourDimensions.Internal.Operator.Charts

/-! # Hölder bounds for affine differential operators on a two-jet domain -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

universe u
variable {n : ℕ} {X : Type u} [MetricSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
  {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))}

attribute [local instance] Metric.Sigma.metricSpace arrayModule holderModule

/-- Field values and the two derivatives at the coordinates of a point. -/
private def chartJet (e : OpenPartialHomeomorph X (Rn n)) (f : Field2 n X) (x : X) :
    Rn n × ℝ × JetPair n :=
  (e x, f.val x, fderiv ℝ (f.val ∘ e.symm) (e x),
    fderiv ℝ (fderiv ℝ (f.val ∘ e.symm)) (e x))

private def chartAction (c : Rn n → Sym) (d : Fin n → Rn n → Sym)
    (a : Fin n → Fin n → Rn n → Sym) (z : Rn n × ℝ × JetPair n) : Sym :=
  let v := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  z.2.1 • c z.1 + (∑ i, z.2.2.1 (v i) • d i z.1) +
    ∑ i, ∑ j, z.2.2.2 (v i) (v j) • a i j z.1

variable {H : Field2 n X → X → Sym}
  {e : OpenPartialHomeomorph X (Rn n)} {he : e ∈ atlas (Rn n) X}
  {b c : Rn n → Sym} {d : Fin n → Rn n → Sym} {a : Fin n → Fin n → Rn n → Sym}

private theorem chartAction_eq (hc : coefficients H e he b c d a) (f : Field2 n X)
    {x : X} (hx : x ∈ e.source) :
    H f x - H (fieldConst n X 0) x = chartAction c d a (chartJet e f x) := by
  have ht := e.map_source hx
  have hk := coefficients_const hc ht 0
  have hf := hc.2.2.2.2 f _ ht
  simp only [Function.comp_apply, e.left_inv hx, zero_smul, add_zero] at hk hf
  rw [hf, hk]
  unfold chartAction chartJet
  dsimp only
  abel

private theorem chartAction_smooth (hc : coefficients H e he b c d a)
    {z : Rn n × ℝ × JetPair n} (hz : z.1 ∈ e.target) :
    ContDiffAt ℝ 1 (chartAction c d a) z := by
  have h (g : Rn n → Sym) (hg : ContDiffOn ℝ ∞ g e.target) :
      ContDiffAt ℝ 1 (fun w : Rn n × ℝ × JetPair n => g w.1) z :=
    ((hg.contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)).comp z
      (contDiffAt_fst)
  have sm (f : Rn n × ℝ × JetPair n → ℝ) (g : Rn n → Sym)
      (hf : ContDiffAt ℝ 1 f z) (hg : ContDiffOn ℝ ∞ g e.target) :
      ContDiffAt ℝ 1 (fun w => f w • g w.1) z :=
    hf.smul (h g hg)
  unfold chartAction
  dsimp only
  refine ContDiffAt.add (ContDiffAt.add ?_ ?_) ?_
  · exact sm _ _ (by fun_prop) hc.2.1
  · apply ContDiffAt.sum
    intro i _
    exact sm _ _ (by fun_prop) (hc.2.2.1 i)
  · apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact sm _ _ (by fun_prop) (hc.2.2.2.1 i j)

private theorem chartJet_estimate {w : JetArray α S} {f : Field2 n X} (hf : matchesJets w f)
    (t : ↥S) {x y : X} (hx : t.val.1 x ∈ t.val.2) (hy : t.val.1 y ∈ t.val.2)
    {L : ℝ} (hL : 0 < L) (hxy : ‖t.val.1 x - t.val.1 y‖ ≤ L * dist x y)
    (hs : dist x y ≤ 1) :
    dist (chartJet t.val.1 f x) (chartJet t.val.1 f y) ≤
      max L (max ‖w.1‖ (‖w.2‖ * L ^ α.val)) * dist x y ^ α.val := by
  have hv := holderEval_sub w.1 x y
  rw [hf.1, hf.1] at hv
  have hd := holderEval_sub w.2 (⟨t,⟨_,hx⟩⟩ : ChartSites S) (⟨t,⟨_,hy⟩⟩ : ChartSites S)
  rw [hf.2, hf.2, Metric.Sigma.dist_same, Subtype.dist_eq, dist_eq_norm] at hd
  have hr : dist x y ≤ dist x y ^ α.val := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hs α.property.1.le α.property.2.le
  have hp := Real.rpow_le_rpow (norm_nonneg _) hxy α.property.1.le
  rw [Real.mul_rpow hL.le dist_nonneg] at hp
  have hn := Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α.val
  rw [Prod.dist_eq, Prod.dist_eq (x := (chartJet t.val.1 f x).2),
    max_mul_of_nonneg _ _ hn, max_mul_of_nonneg _ _ hn]
  apply max_le_max
  · rw [dist_eq_norm]
    exact hxy.trans (mul_le_mul_of_nonneg_left hr hL.le)
  apply max_le_max
  · rw [dist_eq_norm]
    exact hv
  · rw [mul_assoc]
    refine (dist_eq_norm (chartJet t.val.1 f x).2.2 (chartJet t.val.1 f y).2.2).le.trans ?_
    exact hd.trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))

private theorem local_chartAction {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : X → Y} {g : Y → Sym} {x : X} {s : Set X} {C : ℝ}
    (hs : s ∈ 𝓝 x) (hC : 0 ≤ C)
    (hJ : ∀ y ∈ s, ∀ z ∈ s, dist (J y) (J z) ≤ C * dist y z ^ α.val)
    (hg : ContDiffAt ℝ 1 g (J x)) :
    ∃ t ∈ 𝓝 x, t ⊆ s ∧ ∃ D : ℝ, 0 ≤ D ∧
      ∀ y ∈ t, ∀ z ∈ t, ‖g (J y) - g (J z)‖ ≤ D * dist y z ^ α.val := by
  have hc : ContinuousAt J x := by
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hlim : ContinuousAt (fun y => C * dist y x ^ α.val) x :=
      continuousAt_const.mul ((continuousAt_id.dist continuousAt_const).rpow_const
        (Or.inr α.property.1.le))
    have ht : Tendsto (fun y => C * dist y x ^ α.val) (𝓝 x) (𝓝 0) := by
      simpa only [dist_self, Real.zero_rpow α.property.1.ne', mul_zero] using hlim.tendsto
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (eventually_mem_set.mpr hs |>.mono fun y hy => hJ y hy x (mem_of_mem_nhds hs)) ht
  obtain ⟨K, V, hV, hK⟩ := hg.exists_lipschitzOnWith
  refine ⟨s ∩ J ⁻¹' V, inter_mem hs (hc.preimage_mem_nhds hV), inter_subset_left,
    K * C, mul_nonneg K.coe_nonneg hC, fun y hy z hz => ?_⟩
  rw [← dist_eq_norm, mul_assoc]
  exact (hK.dist_le_mul _ hy.2 _ hz.2).trans
    (mul_le_mul_of_nonneg_left (hJ y hy.1 z hz.1) K.coe_nonneg)

variable (hc : ∀ e, ∀ he : e ∈ atlas (Rn n) X, ∃ b c d a, coefficients H e he b c d a)
include hc

/-- The two coordinates of the graph control the full jet on each open patch.
The exponent is unchanged when passing to the manifold metric. -/
theorem matchesJets.action_local (hmetric : chart_metric (n := n) (X := X))
    (hs : openChartCover S) {w : JetArray α S} {f : Field2 n X}
    (hw : matchesJets w f) (x : X) :
    ∃ s ∈ 𝓝 x, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ s, ∀ z ∈ s,
      ‖(H f y - H (fieldConst n X 0) y) - (H f z - H (fieldConst n X 0) z)‖ ≤
        C * dist y z ^ α.val := by
  obtain ⟨t, ht, hx, hxt⟩ := hs.2 x
  obtain ⟨he, ho, _, _⟩ := hs.1 t ht
  obtain ⟨b, c, d, a, hcoef⟩ := hc _ he
  obtain ⟨W, hW, hsub, _, L, _, hL, hpair⟩ := hmetric t.1 he x hx
  let s := W ∩ (t.1 ⁻¹' t.2) ∩ Metric.ball x (1 / 2)
  have hsx : s ∈ 𝓝 x :=
    inter_mem (inter_mem hW ((t.1.continuousAt hx).preimage_mem_nhds (ho.mem_nhds hxt)))
      (Metric.ball_mem_nhds x (by norm_num))
  let C := max L (max ‖w.1‖ (‖w.2‖ * L ^ α.val))
  have hJ : ∀ y ∈ s, ∀ z ∈ s, dist (chartJet t.1 f y) (chartJet t.1 f z) ≤
      C * dist y z ^ α.val := by
    intro y hy z hz
    refine chartJet_estimate hw ⟨t,ht⟩ hy.1.2 hz.1.2 hL (hpair _ hy.1.1 _ hz.1.1).2 ?_
    have h₁ := Metric.mem_ball.mp hy.2
    have h₂ := Metric.mem_ball.mp hz.2
    exact (dist_triangle_right y z x).trans
      ((add_le_add h₁.le h₂.le).trans (by norm_num))
  have hsm : ContDiffAt ℝ 1 (chartAction c d a) (chartJet t.1 f x) :=
    chartAction_smooth hcoef (t.1.map_source hx)
  obtain ⟨V,hV,hVs,D,hD,hd⟩ := local_chartAction hsx (le_max_of_le_left hL.le) hJ hsm
  refine ⟨V,hV,D,hD,fun y hy z hz => ?_⟩
  rw [chartAction_eq hcoef f (hsub (hVs hy).1.1), chartAction_eq hcoef f (hsub (hVs hz).1.1)]
  exact hd y hy z hz

omit hc in
private theorem holderEval_continuous_comp {D F V : Type*} [MetricSpace D] [TopologicalSpace V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : D)
    {f : V → HolderSpace α D F} (hf : Continuous f) :
    Continuous (fun v => holderEval α F p (f v)) :=
  (holderEval α F p).continuous.comp hf

/-- At a fixed point the action varies continuously in the jet-domain norm. -/
theorem JetDomain.action_continuous {u : U → Field2 n X}
    {i : U →L[ℝ] HolderSpace α X ℝ} (hu : JetDomain u i) (x : X) :
    Continuous (fun v => H (u v) x - H (fieldConst n X 0) x) := by
  obtain ⟨hi,S,_,hs,E,hE⟩ := hu
  obtain ⟨t, ht, hx, hy⟩ := hs.2 x
  obtain ⟨b, c, d, a, hcoef⟩ := hc t.1 (hs.1 _ ht).1
  let p : ChartSites S := ⟨⟨t,ht⟩,⟨t.1 x,hy⟩⟩
  have hjet : Continuous (fun v => chartJet t.1 (u v) x) := by
    have h₁ := (holderEval α ℝ x).continuous.comp i.continuous
    have hval : Continuous (fun v => (E v).val) := continuous_subtype_val.comp E.continuous
    have h₂ : Continuous (fun v => holderEval α (JetPair n) p (E v).val.2) :=
      holderEval_continuous_comp p hval.snd
    have hpair := continuous_const (y := t.1 x) |>.prodMk (h₁.prodMk h₂)
    apply hpair.congr
    intro v
    exact Prod.ext rfl (Prod.ext (hi v x) ((hE v).2 _ _))
  have hcont : Continuous (fun v => chartAction c d a (chartJet t.1 (u v) x)) := by
    rw [continuous_iff_continuousAt]
    intro v
    exact (chartAction_smooth (z := chartJet t.1 (u v) x) hcoef
      (t.1.map_source hx)).continuousAt.comp (f := fun w => chartJet t.1 (u w) x)
        hjet.continuousAt
  exact hcont.congr (fun v => (chartAction_eq hcoef _ hx).symm)

end FourDimensions.Internal
end
end
