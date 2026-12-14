module

public import FourDimensions.Internal.Estimate.Family
public import FourDimensions.Internal.Estimate.ScaleLimits
public import FourDimensions.Internal.Limits.Rescaling
public import FourDimensions.Internal.Model.Proof

/-! # Exclusion of the limiting model configurations in Proposition 3.1

The normalized maximum survives passage to the limit. Thus distinct
parameters give a genuine model pair, while a repeated point lies in
the C³ region where the tangent argument is available.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace FourDimensions.Internal

private def chartEval (v : Rn 4) (r : ℝ × ℝ × ℝ × ℝ) (p : ℝ × ℂ) : ℝ :=
  diagH (chartFamily r) (chartLift p) v

private lemma chartEval_scale (a : Param) (ρ : Scale a) (p : ℝ × ℂ) (v : Rn 4) :
    chartEval v (scaleParams a ρ) p = diagH (rescaled a ρ) (chartLift p) v := by
  have hx : xi (chartLift p) ≠ 0 := Complex.exp_ne_zero _
  apply diagH_congr
  filter_upwards [xi_open.mem_nhds hx] with x h
  exact scale_family_eq a ρ x h

private lemma chartEval_limit (A l : ℝ) (hA : 0 ≤ A) (v : Rn 4) :
    chartEval v (0, Real.sqrt A, l, 0) = fun p => modelH A l p v := by
  funext p
  have hx : xi (chartLift p) ≠ 0 := Complex.exp_ne_zero _
  change diagH _ _ _ = diagH (modelFn A l) (chartLift p) v
  apply diagH_congr
  filter_upwards [xi_open.mem_nhds hx] with x h
  exact chart_family_eq A l hA x h

private lemma lift_smooth {k : WithTop ℕ∞} : ContDiff ℝ k chartLift := by
  have hw : ContDiff ℝ k (fun p : ℝ × ℂ => wave p.1) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).cexp
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp hw
  · exact Complex.imCLM.contDiff.comp hw
  · exact Complex.reCLM.contDiff.comp (hw.mul contDiff_snd)
  · exact Complex.imCLM.contDiff.comp (hw.mul contDiff_snd)

private lemma chartEval_smooth (A l : ℝ) (hA : 0 ≤ A) (p : ℝ × ℂ) (v : Rn 4)
    (n : ℕ) (hn : n = 0 ∨ ¬(A = 0 ∧ p.2 = 0)) :
    ContDiffAt ℝ n (Function.uncurry (chartEval v)) ((0, Real.sqrt A, l, 0), p) := by
  let r := ((0, Real.sqrt A, l, 0) : ℝ × ℝ × ℝ × ℝ)
  have hx : xi (chartLift p) ≠ 0 := Complex.exp_ne_zero _
  have hf : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1 + 1) (Function.uncurry chartFamily)
      (r, chartLift p) := by
    suffices h : ContDiffAt ℝ (↑(n + 1 + 1 : ℕ)) (Function.uncurry chartFamily)
        (r, chartLift p) by simpa using h
    apply chart_smooth _ _ hx
    rcases hn with rfl | hne
    · exact Or.inl rfl
    right
    have hr : eta (chartLift p) / xi (chartLift p) = p.2 :=
      mul_div_cancel_left₀ _ (show wave p.1 ≠ 0 from hx)
    have hpos : 0 < A + ‖p.2‖ ^ 2 := by
      by_cases hp : p.2 = 0
      · exact add_pos_of_pos_of_nonneg
          (lt_of_le_of_ne hA (fun h => hne ⟨h.symm, hp⟩)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos hA (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp))
    dsimp only [r]
    rw [Real.sq_sqrt hA, (scale_zero _ hx).1, (scale_zero _ hx).2, hr]
    rw [Complex.sq_norm, Complex.normSq_apply] at hpos
    linarith only [hpos, sq_nonneg p.2.re, sq_nonneg p.2.im]
  have hg : ContDiffAt ℝ n
      (fun y : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℂ) => (y.1, chartLift y.2)) (r,p) :=
    contDiffAt_fst.prodMk (lift_smooth.contDiffAt.comp _ contDiffAt_snd)
  exact (family_diagH (F := chartFamily) n hf v).comp (r,p) hg

private lemma phase_separates {p q : ℝ × ℂ} (hne : p ≠ q)
    (h : |p.1 - q.1| ≤ Real.pi / 2) :
    (p.1 : AddCircle Real.pi) ≠ (q.1 : AddCircle Real.pi) ∨ p.2 ≠ q.2 := by
  by_contra! he
  have hn := (AddCircle.norm_coe_eq_abs_iff Real.pi Real.pi_ne_zero).mpr
    (by rwa [abs_of_pos Real.pi_pos] : |p.1 - q.1| ≤ |Real.pi| / 2)
  rw [AddCircle.coe_sub, he.1, sub_self, norm_zero] at hn
  exact hne (Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp hn.symm)) he.2)

/-- A bounded sequence of chart parameters has a limit along the common filter. -/
private lemma chart_compact_limit (U : Ultrafilter ℕ) {p : ℕ → ℝ × ℂ}
    (hp : ∀ᶠ i in (U : Filter ℕ), ‖p i‖ ≤ 2 * Real.pi) :
    ∃ x, Tendsto p (U : Filter ℕ) (𝓝 x) := by
  obtain ⟨x, _, hx⟩ := compact_limit U (isCompact_closedBall (0 : ℝ × ℂ) (2 * Real.pi))
    (x := p) (by simpa only [Metric.mem_closedBall, dist_zero_right] using hp)
  exact ⟨x, hx⟩

/-- A rescaled small-secant sequence contradicts the model sign theorem,
both for distinct limits and for a common limit with a nonzero tangent. -/
theorem model_contradiction (U : Ultrafilter ℕ) (a : ℕ → Param)
    (ρ : (i : ℕ) → Scale (a i)) (p q : ℕ → ℝ × ℂ) (ε : ℕ → ℝ)
    (ha : Tendsto (fun i => (a i).val) (U : Filter ℕ) (𝓝 0))
    (hr : Tendsto (fun i => (ρ i).val) (U : Filter ℕ) (𝓝 0))
    (hε : Tendsto ε (U : Filter ℕ) (𝓝 0))
    (hs : ∀ᶠ i in (U : Filter ℕ), ‖p i‖ ≤ 2 * Real.pi ∧ ‖q i‖ ≤ 2 * Real.pi ∧
      |(p i).1 - (q i).1| ≤ Real.pi / 2 ∧ p i ≠ q i ∧
      max (Real.sqrt ((a i).val / (ρ i).val ^ 2)) (max ‖(p i).2‖ ‖(q i).2‖) = 1 ∧
      ∀ v ∈ cone, diagH (rescaled (a i) (ρ i)) (chartLift (p i)) v -
        diagH (rescaled (a i) (ρ i)) (chartLift (q i)) v ≤
          (10 * ε i) * ‖v‖ ^ 2 * ‖p i - q i‖) : False := by
  obtain ⟨A, l, hA, _, hal, hP⟩ := scale_limits U a ρ ha hr
  obtain ⟨x, hp⟩ := chart_compact_limit U (p := p) (hs.mono fun _ h => h.1)
  obtain ⟨y, hq⟩ := chart_compact_limit U (p := q) (hs.mono fun _ h => h.2.1)
  have hmax : max (Real.sqrt A) (max ‖x.2‖ ‖y.2‖) = 1 :=
    tendsto_nhds_unique_of_eventuallyEq
      (hP.snd_nhds.fst_nhds.max (hp.snd_nhds.norm.max hq.snd_nhds.norm)) tendsto_const_nhds
      (hs.mono fun _ h => h.2.2.2.2.1)
  have hex : ¬ (A = 0 ∧ x.2 = 0 ∧ y.2 = 0) := by
    rintro ⟨ha', hx, hy⟩
    norm_num [ha', hx, hy] at hmax
  have hb (v : Rn 4) (hv : v ∈ cone) : ∀ᶠ i in (U : Filter ℕ),
      chartEval v (scaleParams (a i) (ρ i)) (p i) - chartEval v (scaleParams (a i) (ρ i)) (q i)
        ≤ (10 * ε i) * ‖v‖ ^ 2 * ‖p i - q i‖ := by
    filter_upwards [hs] with i hi
    rw [chartEval_scale, chartEval_scale]
    exact hi.2.2.2.2.2 v hv
  have he (v : Rn 4) : Tendsto (fun i => 10 * ε i * ‖v‖ ^ 2) (U : Filter ℕ) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hε.const_mul 10).mul_const (‖v‖ ^ 2)
  by_cases hxy : x = y
  · subst y
    have hn : ∀ᶠ i in (U : Filter ℕ), p i ≠ q i := hs.mono fun _ h => h.2.2.2.1
    obtain ⟨d, hd, ht⟩ := chord_limit U (x := p) (y := q) hn
    have hne : ¬(A = 0 ∧ x.2 = 0) := fun h => hex ⟨h.1, h.2, h.2⟩
    obtain ⟨v, hv, hpos⟩ := (modelH_tangent A l hA.1 hal x hne d
      (norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero))).1
    have hlim := tangent_limit hP hp hq (he v) hn ht (F := chartEval v)
      (chartEval_smooth A l hA.1 x v 1 (Or.inr hne)) (hb v hv)
    rw [chartEval_limit A l hA.1] at hlim
    exact hpos.not_ge hlim
  · have hphase : |x.1 - y.1| ≤ Real.pi / 2 :=
      le_of_tendsto (hp.fst_nhds.sub hq.fst_nhds).abs (hs.mono fun _ h => h.2.2.1)
    obtain ⟨v, hv, hpos⟩ := (modelH_pair A l hA.1 hal x y (phase_separates hxy hphase) hex).1
    have hlim := pair_limit hP hp hq (he v) (F := chartEval v)
      (chartEval_smooth A l hA.1 x v 0 (Or.inl rfl)).continuousAt
      (chartEval_smooth A l hA.1 y v 0 (Or.inl rfl)).continuousAt (hb v hv)
    rw [chartEval_limit A l hA.1] at hlim
    exact hpos.not_ge hlim

end FourDimensions.Internal
end
end
