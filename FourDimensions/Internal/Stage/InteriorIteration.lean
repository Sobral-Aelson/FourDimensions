module

public import FourDimensions.Internal.Stage.LinearGain

/-! # From the linear interior estimate to full nonlinear smoothness -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff Interval

namespace FourDimensions.Internal

variable {n : ℕ} {F : Sym → ℝ} {b c : Rn n → Sym} {d : Fin n → Rn n → Sym}
  {a : Fin n → Fin n → Rn n → Sym} {f : Rn n → ℝ}
  {x : Rn n} {V : Set (Rn n)} {α : Ioo (0 : ℝ) 1} {k : ℕ}

/-- All terms in the affine expression are Cᵏ,α when f is Cᵏ⁺²,α. -/
theorem chartMatrix_reg (hb : ContDiffAt ℝ ∞ b x) (hc : ContDiffAt ℝ ∞ c x)
    (hd : ∀ i, ContDiffAt ℝ ∞ (d i) x) (ha : ∀ i j, ContDiffAt ℝ ∞ (a i j) x)
    (hf : LocalClass α (k+2) f x) :
    LocalClass α k (chartMatrix b c d a f) x := by
  have h (u : Rn n → Sym) (hu : ContDiffAt ℝ ∞ u x) := LocalClass.of_smooth α k hu
  unfold chartMatrix
  dsimp only
  refine LocalClass.add (LocalClass.add ((h b hb).add (hf.lower.lower.smul (h c hc))) ?_) ?_
  · apply LocalClass.sum
    intro i _
    exact (hf.fderiv.lower.apply_fixed (EuclideanSpace.single i 1)).smul (h _ (hd i))
  · apply LocalClass.sum
    intro i _
    apply LocalClass.sum
    intro j _
    exact (secondEntry_reg hf i j).smul (h _ (ha i j))

private theorem remainder_reg (hb : ContDiffAt ℝ ∞ b x) (hc : ContDiffAt ℝ ∞ c x)
    (hd : ∀ i, ContDiffAt ℝ ∞ (d i) x) (ha : ∀ i j, ContDiffAt ℝ ∞ (a i j) x)
    (hf : LocalClass α (k+2) f x) (v : Rn n) :
    LocalClass α k (fun y => chartRemainder b c d a f v (y,y)) x := by
  have h (u : Rn n → Sym) (hu : ContDiffAt ℝ ∞ u x) := LocalClass.of_smooth α k hu
  have h' (u : Rn n → Sym) (hu : ContDiffAt ℝ ∞ u x) :=
    (LocalClass.of_smooth α (k+1) hu).fderiv.apply_fixed v
  simp only [chartRemainder,segmentDerivative_diag]
  refine LocalClass.add (LocalClass.add ((h' b hb).add
    (((hf.fderiv.lower.apply_fixed v).smul (h _ hc)).add (hf.lower.lower.smul (h' _ hc)))) ?_) ?_
  · apply LocalClass.sum
    intro i _
    exact ((hf.fderiv.fderiv.apply_fixed v |>.apply_fixed (EuclideanSpace.single i 1)).smul
      (h _ (hd i))).add ((hf.fderiv.lower.apply_fixed (EuclideanSpace.single i 1)).smul (h' _ (hd i)))
  · apply LocalClass.sum
    intro i _
    apply LocalClass.sum
    intro j _
    exact (secondEntry_reg hf i j).smul (h' _ (ha i j))

/-- The principal coefficients and forcing of the differentiated
equation inherit the full local regularity of the two-jet. -/
theorem chart_diagonal_reg (hF : ContDiff ℝ ∞ F)
    (hb : ContDiffAt ℝ ∞ b x) (hc : ContDiffAt ℝ ∞ c x)
    (hd : ∀ i, ContDiffAt ℝ ∞ (d i) x) (ha : ∀ i j, ContDiffAt ℝ ∞ (a i j) x)
    (hf : LocalClass α (k+2) f x) (v : Rn n) :
    (∀ i j, LocalClass α k (fun y => chartPrincipal F b c d a f i j (y,y)) x) ∧
    LocalClass α k (fun y => chartForcing F b c d a f v (y,y)) x := by
  have hD := (chartMatrix_reg hb hc hd ha hf).postcomp
    (g := fderiv ℝ F) (hF.fderiv_right (m := ∞) (by simp)).contDiffAt
  simp only [chartPrincipal,chartForcing,segmentDerivative_diag]
  refine ⟨fun i j => hD.clm_apply (LocalClass.of_smooth α k (ha i j)),?_⟩
  exact (hD.clm_apply (remainder_reg hb hc hd ha hf v)).postcomp
    (g := fun z : ℝ => -z) contDiffAt_id.neg

/-- Once the first gain gives C³, the finite increment identity
passes to the diagonal on a neighborhood of the center. -/
theorem chart_diagonal_equation (hV : IsOpen V) (hx : x ∈ V)
    (hF : ContDiff ℝ ∞ F) (hb : ContDiffOn ℝ ∞ b V) (hc : ContDiffOn ℝ ∞ c V)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) V) (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) V)
    (hf : ContDiffOn ℝ 2 f V) (h₃ : LocalClass α 3 f x)
    (he : ∀ y ∈ V, F (chartMatrix b c d a f y) = 0) (v : Rn n) :
    principalPart (fun i j y => chartPrincipal F b c d a f i j (y,y))
      (fun y => fderiv ℝ f y v) =ᶠ[𝓝 x] fun y => chartForcing F b c d a f v (y,y) := by
  filter_upwards [hV.mem_nhds hx,h₃.eventually] with y hy hfy
  have hU := hV.mem_nhds hy
  have hJ := chart_increment_localPower hF (hb.contDiffAt hU) (hc.contDiffAt hU)
    (fun i => (hd i).contDiffAt hU) (fun i j => (ha i j).contDiffAt hU)
    (hf.contDiffAt hU) (LocalClass.two.mp hfy.lower).2 v
  refine principal_diagonal (f := f) (x := y) hfy.contDiffAt v
    (fun p i j => chartPrincipal F b c d a f i j p) (chartForcing F b c d a f v) hJ.continuousAt ?_
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hU
  have ht : ∀ᶠ t : ℝ in 𝓝 0, y+t • v ∈ ball y r := by
    have hc' : ContinuousAt (fun t : ℝ => y+t • v) 0 := by fun_prop
    exact hc'.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using mem_ball_self (x := y) hr))
  filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with t ht hz
  exact chart_principal_step ht (add_sub_cancel_left y (t • v)) hV
    (((convex_ball y r).segment_subset (mem_ball_self hr) hz).trans hR)
    hF hb hc hd ha hf ((he _ (hR hz)).trans (he _ hy).symm)

/-- Nonlinear interior smoothness reduces to a single linear estimate
on Euclidean balls. Only the center test is needed at the actual field.
The same Hölder exponent persists at every finite order. -/
theorem interior_bootstrap_of_linear_estimate (hest : LinearInteriorEstimate n) :
    InteriorBootstrap n := by
  intro α V x hV hx F b c d a f hF hb hc hd ha hf hh he hp
  have h₂ : LocalClass α 2 f x :=
    LocalClass.two.mpr ⟨hf.contDiffAt (hV.mem_nhds hx),hh⟩
  have h₁ (v : Rn n) : LocalClass α 2 (fun y => fderiv ℝ f y v) x :=
    LocalClass.two.mpr (directional_gain_of_linear_estimate hest
      hV hx hF hb hc hd ha hf hh he hp v)
  have h₃ : LocalClass α 3 f x :=
    LocalClass.succ.mpr ⟨(LocalClass.succ.mp h₂).1,LocalClass.of_apply h₁⟩
  obtain ⟨r,l,hr,hl,_,hm⟩ := chart_symbol_averaged hV hx hF hb hc hd ha hf hp
  let A := fun i j y => chartPrincipal F b c d a f i j (y,y)
  have hpos : ∀ᶠ y in 𝓝 x, ∀ ζ : Rn n,
      l * ‖ζ‖ ^ 2 ≤ ∑ i, ∑ j, (ζ i * ζ j) * A i j y := by
    filter_upwards [ball_mem_nhds x hr] with y hy
    intro ζ
    have h := hm y hy y hy y hy ζ
    simp only [map_sum,map_smul,smul_eq_mul] at h
    exact h
  have hU := hV.mem_nhds hx
  have h (k : ℕ) : LocalClass α (k+2) f x := by
    induction k with
    | zero => exact h₂
    | succ k ih =>
      refine LocalClass.succ.mpr ⟨(LocalClass.succ.mp h₂).1,LocalClass.of_apply ?_⟩
      intro v
      obtain ⟨hA,hg⟩ := chart_diagonal_reg hF (hb.contDiffAt hU)
        (hc.contDiffAt hU) (fun i => (hd i).contDiffAt hU)
        (fun i j => (ha i j).contDiffAt hU) ih v
      exact linear_regular_of_interior_estimate hest hl hpos (h₁ v) hA hg
        (chart_diagonal_equation hV hx hF hb hc hd ha hf h₃ he v)
  exact contDiffAt_infty.mpr fun k => ((h k).mono (Nat.le_add_right k 2)).contDiffAt

end FourDimensions.Internal
end
end
