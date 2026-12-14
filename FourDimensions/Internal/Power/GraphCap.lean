module

public import FourDimensions.Internal.Power.GraphChart
public import FourDimensions.Internal.Log.Cap
public import FourDimensions.Internal.Log.Compact

/-! # Projective representatives for the graph in Remark 4.3

Compactness controls all representatives whose images approach a fixed
central value. After a possible sign change, each lies in the selected cap.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E]
  {X : ℝ × Rn 4 → E} {q : ℝ × Rn 4 → ℝ}

private lemma graph_cap_bound (x : Sphere) {b : ℝ} (hb : 0 < b)
    (hl : ∀ x y : Sphere, b * projectiveDist x y ≤ ‖X (0,x.val) - X (0,y.val)‖) :
    ∀ᶠ v in 𝓝 (0 : ↥(capSpace x)), b * ‖v - 0‖ ≤ ‖X (0,cap x v) - X (0,cap x 0)‖ := by
  have hu := Metric.ball_mem_nhds (0 : ↥(capSpace x)) zero_lt_one
  have ht := ((cap_smooth x).contDiffAt hu).continuousAt
  have hd : ‖cap x 0 - x.val‖ < ‖cap x 0 + x.val‖ := by
    rw [cap_zero, sub_self, norm_zero, ← two_smul ℝ, norm_smul, x.property]
    norm_num
  filter_upwards [hu, (ht.sub continuousAt_const).norm.eventually_lt
    (ht.add continuousAt_const).norm hd] with v hv hle
  have h := hl ⟨cap x v, cap_unit x v hv⟩ x
  change b * min ‖cap x v-x.val‖ ‖cap x v+x.val‖ ≤ _ at h
  change ‖cap x v - x.val‖ < ‖cap x v + x.val‖ at hle
  rw [min_eq_left hle.le] at h
  rw [cap_zero, sub_zero]
  exact (mul_le_mul_of_nonneg_left (cap_bound x v) hb.le).trans h

private lemma graph_nearby (x : Sphere) (hk : IsCompact (univ : Set Sphere))
    (hX : ∀ y : Sphere, ContinuousAt X (0,y.val)) {b : ℝ} (hb : 0 < b)
    (hl : ∀ x y : Sphere, b * projectiveDist x y ≤ ‖X (0,x.val) - X (0,y.val)‖)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), X (0,x.val)), ∀ y : Sphere, X (z.1,y.val) = z.2 →
      projectiveDist x y < r := by
  let P := fun (z : ℝ × E) (y : Sphere) => X (z.1,y.val) = z.2 → projectiveDist x y < r
  let z₀ := ((0 : ℝ), X (0,x.val))
  suffices H : ∀ᶠ z in 𝓝 z₀, ∀ y ∈ (univ : Set Sphere), P z y from
    H.mono fun _ h y => h y (mem_univ _)
  apply hk.eventually_forall_of_forall_eventually
  intro y _
  by_cases hy : X (0,y.val) = X (0,x.val)
  · have hdist := hl x y
    rw [hy, sub_self, norm_zero] at hdist
    have hlt := (nonpos_of_mul_nonpos_right hdist hb).trans_lt hr
    have hc : Continuous (fun p : (ℝ × E) × Sphere => projectiveDist x p.2) := by
      have hv : Continuous (fun p : (ℝ × E) × Sphere => p.2.val) :=
        continuous_subtype_val.comp continuous_snd
      exact (continuous_const.sub hv).norm.min (continuous_const.add hv).norm
    have ht : Tendsto (fun p : (ℝ × E) × Sphere => projectiveDist x p.2)
        (𝓝 (z₀,y)) (𝓝 (projectiveDist x y)) := hc.tendsto _
    filter_upwards [ht.eventually_lt_const hlt] with p hp
    exact fun _ => hp
  · have hv : ContinuousAt (fun p : (ℝ × E) × Sphere => (p.1.1,p.2.val)) (z₀,y) := by
      fun_prop
    have hc : ContinuousAt (fun p : (ℝ × E) × Sphere => X (p.1.1,p.2.val)) (z₀,y) :=
      (hX y).comp (f := fun p : (ℝ × E) × Sphere => (p.1.1,p.2.val)) hv
    have hd : ContinuousAt (fun p : (ℝ × E) × Sphere => p.1.2) (z₀,y) :=
      continuousAt_fst.snd
    filter_upwards [(hc.ne_iff_eventually_ne hd).mp hy] with p hp
    exact fun h => (hp h).elim

private lemma graph_cap_lift (x : Sphere) (hk : IsCompact (univ : Set Sphere))
    (hX : ∀ y : Sphere, ContinuousAt X (0,y.val)) {b : ℝ} (hb : 0 < b)
    (hl : ∀ x y : Sphere, b * projectiveDist x y ≤ ‖X (0,x.val) - X (0,y.val)‖)
    (he : ∀ d : ℝ, 0 < d → ∀ x y : Sphere, x.val = -y.val →
      X (d,x.val) = X (d,y.val) ∧ q (d,x.val) = q (d,y.val))
    {F : ℝ × E → ℝ} (hF : ∀ᶠ p in 𝓝 (0 : ℝ × ↥(capSpace x)),
      F (p.1, X (p.1,cap x p.2)) = q (p.1,cap x p.2)) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), X (0,x.val)), ∀ y : Sphere, 0 < z.1 → X (z.1,y.val) = z.2 →
      F z = q (z.1,y.val) := by
  obtain ⟨r,hr,hrF⟩ := Metric.mem_nhds_iff.mp hF
  have hd : ∀ᶠ z in 𝓝 ((0 : ℝ), X (0,x.val)), ‖z.1‖ < r :=
    continuousAt_fst.norm.eventually_lt continuousAt_const (by simpa using hr)
  filter_upwards [hd, graph_nearby x hk hX hb hl (lt_min hr zero_lt_one)] with z hz hnear
  intro y hd' hy
  obtain ⟨u,heq,hmin,hu⟩ := orient_pair x y
  have hdist := hnear y hy
  rw [← heq, projectiveDist, min_eq_left hmin, norm_sub_rev] at hdist
  obtain ⟨v,_,hv⟩ := cap_covers x u (lt_min_iff.mp hdist).2
  have hv' := cap_bound x v
  rw [hv] at hv'
  have hp : (z.1,v) ∈ Metric.ball (0 : ℝ × ↥(capSpace x)) r := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt hz (hv'.trans_lt (lt_min_iff.mp hdist).1)
  have h := hrF hp
  change F (z.1, X (z.1,cap x v)) = q (z.1,cap x v) at h
  have hu' : X (z.1,u.val) = X (z.1,y.val) ∧ q (z.1,u.val) = q (z.1,y.val) := by
    rcases hu with e|e
    · rw [e]
      exact ⟨rfl,rfl⟩
    · exact he _ hd' u y e
  rwa [hv, hu'.1, hu'.2, hy, Prod.mk.eta] at h

variable [NormedSpace ℝ E]

private lemma graph_cap_smooth (x : Sphere)
    (hX : ∀ᶠ p in 𝓝 ((0 : ℝ), x.val), ContDiffAt ℝ ∞ X p) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ↥(capSpace x)),
      ContDiffAt ℝ ∞ (fun z : ℝ × ↥(capSpace x) => X (z.1,cap x z.2)) p := by
  let f := fun p : ℝ × ↥(capSpace x) => (p.1,cap x p.2)
  have hc : ∀ᶠ p in 𝓝 (0 : ℝ × ↥(capSpace x)), ContDiffAt ℝ ∞ f p := by
    have hs : ∀ᶠ p in 𝓝 (0 : ℝ × ↥(capSpace x)), p.2 ∈ Metric.ball 0 1 :=
      continuousAt_snd.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)
    filter_upwards [hs] with p hp
    have ht := (cap_smooth x).contDiffAt (Metric.isOpen_ball.mem_nhds hp)
    exact contDiffAt_fst.prodMk (ht.comp p contDiffAt_snd)
  have hf : f 0 = ((0 : ℝ), x.val) := Prod.ext rfl (cap_zero x)
  rw [← hf] at hX
  filter_upwards [hc, hc.self_of_nhds.continuousAt.tendsto.eventually hX] with p hp hx
  exact hx.comp p hp

/-- A cap chart gives a smooth local extension valid on every nearby image,
independently of the choice of representative. -/
theorem smooth_graph_cap [FiniteDimensional ℝ E] (x : Sphere) (hk : IsCompact (univ : Set Sphere))
    (hX : ∀ y : Sphere, ∀ᶠ p in 𝓝 ((0 : ℝ), y.val), ContDiffAt ℝ ∞ X p)
    (hq : ∀ y : Sphere, ∀ᶠ p in 𝓝 ((0 : ℝ), y.val), ContDiffAt ℝ ∞ q p)
    {b : ℝ} (hb : 0 < b)
    (hl : ∀ x y : Sphere, b * projectiveDist x y ≤ ‖X (0,x.val) - X (0,y.val)‖)
    (he : ∀ d : ℝ, 0 < d → ∀ x y : Sphere, x.val = -y.val →
      X (d,x.val) = X (d,y.val) ∧ q (d,x.val) = q (d,y.val)) :
    ∃ F : ℝ × E → ℝ, ∀ᶠ z in 𝓝 ((0 : ℝ), X (0,x.val)), ContDiffAt ℝ ∞ F z ∧
      ∀ y : Sphere, 0 < z.1 → X (z.1,y.val) = z.2 → F z = q (z.1,y.val) := by
  obtain ⟨F,hF,hmatch⟩ := smooth_graph_chart (graph_cap_smooth x (hX x))
    (graph_cap_smooth x (hq x)) hb (graph_cap_bound x hb hl)
  change ∀ᶠ z in 𝓝 ((0 : ℝ), X (0,cap x 0)), ContDiffAt ℝ ∞ F z at hF
  rw [cap_zero] at hF
  exact ⟨F, hF.and (graph_cap_lift x hk (fun y => (hX y).self_of_nhds.continuousAt)
    hb hl he hmatch)⟩

end FourDimensions.Internal
end
end
