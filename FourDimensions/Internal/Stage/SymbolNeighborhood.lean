module

public import FourDimensions.Internal.Stage.BootstrapReduction

/-! # Uniform ellipticity near the center of a chart

Include the proposed lower bound as an extra real parameter. Compactness
of the unit sphere then gives a single neighborhood of the center and a
single positive margin, without requiring a nonempty sphere.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace FourDimensions.Internal

private theorem compact_positive_margin {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) (x : X) (Q : X → Y → ℝ)
    (hc : ∀ w ∈ K, ContinuousAt (fun z : X × Y => Q z.1 z.2) (x,w))
    (hp : ∀ w ∈ K, 0 < Q x w) :
    ∃ r l : ℝ, 0 < r ∧ 0 < l ∧ ∀ p ∈ ball x r, ∀ w ∈ K, l ≤ Q p w := by
  have h : ∀ᶠ p : X × ℝ in 𝓝 (x,0), ∀ w ∈ K, p.2 < Q p.1 w := by
    apply hK.eventually_forall_of_forall_eventually
    intro w hw
    have hd : ContinuousAt (fun z : (X × ℝ) × Y => Q z.1.1 z.2) ((x,0),w) :=
      (hc w hw).comp (x := ((x,(0 : ℝ)),w)) (f := fun z : (X × ℝ) × Y => (z.1.1,z.2))
        (continuousAt_fst.fst.prodMk continuousAt_snd)
    exact continuousAt_fst.snd.eventually_lt hd (hp w hw)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r,r / 2,hr,half_pos hr,fun p hP w hw => ?_⟩
  have hm : (p,r / 2) ∈ ball (x,(0 : ℝ)) r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hP,by simpa only [Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)] using
      half_lt_self hr⟩
  exact (show r / 2 < Q p w from hs hm w hw).le

variable {n : ℕ} {F : Sym → ℝ} {a : Fin n → Fin n → Rn n → Sym} {x : Rn n}

/-- Strict positivity of the principal symbol at one base point and matrix
implies a uniform quadratic lower bound throughout a joint open ball. -/
theorem symbol_neighborhood {M : Sym} (hF : ContDiff ℝ ∞ F)
    (ha : ∀ i j, ContinuousAt (a i j) x)
    (hp : ∀ ζ : Rn n, ζ ≠ 0 →
      0 < fderiv ℝ F M (∑ i, ∑ j, (ζ i * ζ j) • a i j x)) :
    ∃ r l : ℝ, 0 < r ∧ 0 < l ∧ ∀ p ∈ ball (x,M) r, ∀ ζ : Rn n,
      l * ‖ζ‖ ^ 2 ≤ fderiv ℝ F p.2 (∑ i, ∑ j, (ζ i * ζ j) • a i j p.1) := by
  let Q (p : Rn n × Sym) (ζ : Rn n) :=
    fderiv ℝ F p.2 (∑ i, ∑ j, (ζ i * ζ j) • a i j p.1)
  have hc (w : Rn n) (_ : w ∈ sphere (0 : Rn n) 1) :
      ContinuousAt (fun z : (Rn n × Sym) × Rn n => Q z.1 z.2) ((x,M),w) := by
    apply ((hF.continuous_fderiv (by simp)).continuousAt.comp
      (f := fun z : (Rn n × Sym) × Rn n => z.1.2) continuousAt_fst.snd).clm_apply
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    have hv (k : Fin n) : ContinuousAt (fun z : (Rn n × Sym) × Rn n => z.2 k) ((x,M),w) :=
      ((EuclideanSpace.proj k).continuous.comp continuous_snd).continuousAt
    exact ((hv i).mul (hv j)).smul ((ha i j).comp
      (f := fun z : (Rn n × Sym) × Rn n => z.1.1) continuousAt_fst.fst)
  obtain ⟨r,l,hr,hl,hb⟩ := compact_positive_margin (isCompact_sphere (0 : Rn n) 1) (x,M) Q hc
    (fun w hw => hp w (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hw).trans_ne one_ne_zero)))
  refine ⟨r,l,hr,hl,fun p hP ζ => ?_⟩
  by_cases hz : ζ = 0
  · simp [hz]
  let w := ‖ζ‖⁻¹ • ζ
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz
  have hs (t : ℝ) : Q p (t • w) = t ^ 2 * Q p w := by
    unfold Q
    rw [← smul_eq_mul, ← map_smul]
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, sq,
      mul_mul_mul_comm t _ t _]
  have he : Q p ζ = ‖ζ‖ ^ 2 * Q p w := by
    rw [← hs, show ‖ζ‖ • w = ζ from smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _]
  change l * ‖ζ‖ ^ 2 ≤ Q p ζ
  rw [he,mul_comm l]
  exact mul_le_mul_of_nonneg_left (hb p hP w (mem_sphere_zero_iff_norm.mpr hw)) (sq_nonneg _)

/-- One ball of chart points works for every argument of the principal
coefficients and every segment between two matrix values of the solution. -/
theorem chart_symbol_segments {V : Set (Rn n)} {b c : Rn n → Sym} {d : Fin n → Rn n → Sym}
    {f : Rn n → ℝ} (hV : IsOpen V) (hx : x ∈ V) (hF : ContDiff ℝ ∞ F)
    (hb : ContDiffOn ℝ ∞ b V) (hc : ContDiffOn ℝ ∞ c V)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) V) (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) V)
    (hf : ContDiffOn ℝ 2 f V)
    (hp : ∀ ζ : Rn n, ζ ≠ 0 → 0 < fderiv ℝ F (chartMatrix b c d a f x)
      (∑ i, ∑ j, (ζ i * ζ j) • a i j x)) :
    ∃ r l : ℝ, 0 < r ∧ 0 < l ∧ ball x r ⊆ V ∧
      ∀ y ∈ ball x r, ∀ z ∈ ball x r, ∀ w ∈ ball x r,
      ∀ M ∈ segment ℝ (chartMatrix b c d a f z) (chartMatrix b c d a f w), ∀ ζ : Rn n,
        l * ‖ζ‖ ^ 2 ≤ fderiv ℝ F M (∑ i, ∑ j, (ζ i * ζ j) • a i j y) := by
  have hU := hV.mem_nhds hx
  have ha' (i j) := (ha i j).continuousOn.continuousAt hU
  obtain ⟨R,l,hR,hl,hq⟩ := symbol_neighborhood hF ha' hp
  let H := chartMatrix b c d a f
  have hH : ContinuousAt H x := by
    have h := hf.contDiffAt hU
    have h₁ := h.continuousAt_fderiv (by simp)
    have h₂ := (h.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv (by simp)
    unfold H chartMatrix
    dsimp only
    refine ContinuousAt.add (ContinuousAt.add ((hb.continuousOn.continuousAt hU).add
      (h.continuousAt.smul (hc.continuousOn.continuousAt hU))) ?_) ?_
    · apply tendsto_finsetSum
      intro i _
      exact (h₁.clm_apply continuousAt_const).smul ((hd i).continuousOn.continuousAt hU)
    · apply tendsto_finsetSum
      intro i _
      apply tendsto_finsetSum
      intro j _
      exact ((h₂.clm_apply continuousAt_const).clm_apply continuousAt_const).smul (ha' i j)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hU
    (inter_mem (ball_mem_nhds x hR) (hH.preimage_mem_nhds (ball_mem_nhds _ hR))))
  refine ⟨r,l,hr,hl,fun _ hy => (hs hy).1,fun y hy z hz w hw M hM ζ => ?_⟩
  have hm : M ∈ ball (H x) R :=
    (convex_ball (H x) R).segment_subset (hs hz).2.2 (hs hw).2.2 hM
  apply hq (y,M) _ ζ
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨(hs hy).2.1,hm⟩

end FourDimensions.Internal
end
end
