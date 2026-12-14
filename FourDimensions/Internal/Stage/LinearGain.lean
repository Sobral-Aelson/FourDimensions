module

public import FourDimensions.Internal.Stage.LinearEquation

/-! # First regularity gain for a linear equation with Hölder derivatives -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff Interval

namespace FourDimensions.Internal

variable {n : ℕ} {f g : Rn n → ℝ} {A : Fin n → Fin n → Rn n → ℝ}
  {α : Ioo (0 : ℝ) 1} {x : Rn n} {l : ℝ}

/-- The scalar right-hand side after differentiating by a finite
difference. The differentiation is represented by an average. -/
def linearIncrement (A : Fin n → Fin n → Rn n → ℝ) (f g : Rn n → ℝ) (v : Rn n)
    (p : Rn n × Rn n) : ℝ :=
  segmentDerivative g p v -
    ∑ i, ∑ j, secondEntry f i j p.1 * segmentDerivative (A i j) p v

private theorem linear_data (hf : LocalClass α 2 f x)
    (ha : ∀ i j, LocalClass α 1 (A i j) x) (hg : LocalClass α 1 g x) (v : Rn n) :
    LocalPower α (fun p : Rn n × Rn n =>
      ((fun i j => A i j p.2),linearIncrement A f g v p)) (x,x) := by
  have hv : LocalPower α (fun _ => v) (x,x) := localPower_of_smooth α contDiffAt_const
  have h (u : Rn n → ℝ) (hu : LocalClass α 1 u x) :
      LocalPower α (fun p => segmentDerivative u p v) (x,x) :=
    hu.fderiv.power.segmentDerivative.clm_apply hv
  have h₁ : LocalPower α (fun p : Rn n × Rn n => fun i j => A i j p.2) (x,x) := by
    apply localPower_of_smooth
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      ((LocalClass.succ.mp (ha i j)).1).comp (x,x) contDiffAt_snd
  have h₂ : LocalPower α (fun p : Rn n × Rn n =>
      ∑ i, ∑ j, secondEntry f i j p.1 * segmentDerivative (A i j) p v) (x,x) := by
    apply LocalPower.sum
    intro i _
    apply LocalPower.sum
    intro j _
    have h' : LocalPower α (fun p => secondEntry f i j p.1) (x,x) :=
      (secondEntry_reg (k := 0) hf i j).power.precomp (g := Prod.fst) (x := (x,x)) contDiffAt_fst
    exact h'.smul (h _ (ha i j))
  exact h₁.prodMk (((h g hg).prodMk h₂).postcomp (g := fun p : ℝ × ℝ => p.1 - p.2)
    (contDiffAt_fst.sub contDiffAt_snd))

private theorem linear_step {y z : Rn n} {v : Rn n} {t : ℝ} (ht : t ≠ 0)
    (hs : z - y = t • v)
    (ha : ∀ i j, ∀ p ∈ segment ℝ y z, ContDiffAt ℝ 1 (A i j) p)
    (hg : ∀ p ∈ segment ℝ y z, ContDiffAt ℝ 1 g p)
    (hy : principalPart A f y = g y) (hz : principalPart A f z = g z) :
    let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
    ∑ i, ∑ j, (t⁻¹ • (fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) y)) (e i) (e j) *
      A i j z = linearIncrement A f g v (y,z) := by
  have h₁ (i j) := segmentDerivative_apply_sub (ha i j)
  have h₂ := segmentDerivative_apply_sub hg
  simp only [hs,map_smul,smul_eq_mul] at h₁ h₂
  unfold linearIncrement
  apply mul_left_cancel₀ ht
  rw [mul_sub,h₂,← hz,← hy]
  unfold principalPart
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm t (secondEntry f i j y),h₁]
  simp only [secondEntry,smul_apply,sub_apply,smul_eq_mul]
  field_simp
  ring

/-- A C²,α solution of a uniformly elliptic scalar equation with C¹,α
data gains one derivative from the common interior estimate. -/
theorem linear_gain_one (hest : LinearInteriorEstimate n)
    (hf : LocalClass α 2 f x) (ha : ∀ i j, LocalClass α 1 (A i j) x)
    (hg : LocalClass α 1 g x) (hl : 0 < l)
    (hp : ∀ᶠ y in 𝓝 x, ∀ ζ : Rn n, l * ‖ζ‖ ^ 2 ≤ ∑ i, ∑ j, (ζ i * ζ j) * A i j y)
    (he : principalPart A f =ᶠ[𝓝 x] g) :
    LocalClass α 3 f x := by
  have hA : ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ 1 (A i j) y :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (ha i j).eventually.mono (fun _ h => (LocalClass.succ.mp h).1)
  have hG := (LocalClass.succ.mp hg).1.eventually (by simp)
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp
    (hp.and (he.and (hA.and (hG.and ((LocalClass.two.mp hf).1.eventually (by simp))))))
  have hF : ContDiffOn ℝ 2 f (ball x r) :=
    fun _ hy => (show ContDiffAt ℝ 2 f _ from (hR hy).2.2.2.2).contDiffWithinAt
  refine LocalClass.succ.mpr ⟨(LocalClass.succ.mp hf).1, LocalClass.of_apply ?_⟩
  intro v
  obtain ⟨ρ,m,C,hρ,hm,hC,hsub,hq⟩ := quotient_family_of_endpoints hr hl isOpen_ball
    (Subset.rfl : ball x r ⊆ ball x r) hF (LocalClass.two.mp hf).2 v
    (fun p i j => A i j p.2) (linearIncrement A f g v) (linear_data hf ha hg v)
    (fun _ _ _ hz => (hR hz).1)
    (fun y hy t ht hz => linear_step ht (add_sub_cancel_left y (t • v))
      (fun i j _ hu => (hR ((convex_ball x r).segment_subset hy hz hu)).2.2.1 i j)
      (fun _ hu => (hR ((convex_ball x r).segment_subset hy hz hu)).2.2.2.1)
      (hR hy).2.1 (hR hz).2.1)
  apply LocalClass.two.mpr
  refine directional_gain_of_data hest v hρ hm hC (fun y hy => ?_) (fun t ht hv => ?_)
  · have hs : ball x ρ ⊆ ball x r := (ball_subset_ball (le_add_of_nonneg_right hρ.le)).trans hsub
    exact (hF.contDiffAt (isOpen_ball.mem_nhds (hs hy))).differentiableAt (by simp)
  · exact ⟨fun y i j => A i j (y+t • v),fun y => linearIncrement A f g v (y,y+t • v),hq t ht hv⟩

private theorem linear_directional_equation (hf : LocalClass α 3 f x)
    (ha : ∀ i j, LocalClass α 1 (A i j) x) (hg : LocalClass α 1 g x)
    (he : principalPart A f =ᶠ[𝓝 x] g) (v : Rn n) :
    principalPart A (fun y => fderiv ℝ f y v) =ᶠ[𝓝 x]
      fun y => linearIncrement A f g v (y,y) := by
  have hA : ∀ᶠ y in 𝓝 x, ∀ i j, LocalClass α 1 (A i j) y :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (ha i j).eventually
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp
    (he.and (hA.and (hg.eventually.and hf.eventually)))
  filter_upwards [ball_mem_nhds x hr] with y hy
  obtain ⟨he',hA',hg',hf'⟩ := hR hy
  have hc := (linear_data hf'.lower hA' hg' v).continuousAt
  refine principal_diagonal (f := f) (x := y) hf'.contDiffAt v
    (fun p i j => A i j p.2) (linearIncrement A f g v) hc ?_
  have ht : ∀ᶠ t : ℝ in 𝓝 0, y+t • v ∈ ball x r := by
    have hc' : ContinuousAt (fun t : ℝ => y+t • v) 0 := by fun_prop
    exact hc'.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using hy))
  filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with t ht hz
  have hs := (convex_ball x r).segment_subset hy hz
  exact linear_step ht (add_sub_cancel_left y (t • v))
    (fun i j _ hu => (LocalClass.succ.mp ((hR (hs hu)).2.1 i j)).1)
    (fun _ hu => (LocalClass.succ.mp (hR (hs hu)).2.2.1).1) he' (hR hz).1

private theorem linear_forcing_reg {k : ℕ} (hf : LocalClass α (k+2) f x)
    (ha : ∀ i j, LocalClass α (k+1) (A i j) x) (hg : LocalClass α (k+1) g x)
    (v : Rn n) :
    LocalClass α k (fun y => linearIncrement A f g v (y,y)) x := by
  simp only [linearIncrement,segmentDerivative_diag]
  refine (hg.fderiv.apply_fixed v).sub ?_
  apply LocalClass.sum
  intro i _
  apply LocalClass.sum
  intro j _
  exact (secondEntry_reg hf i j).smul ((ha i j).fderiv.apply_fixed v)

/-- Linear interior regularity at every finite order. At each induction
step the differentiated equation has the same principal part and
one fewer derivative on the data. -/
theorem linear_regular_of_interior_estimate (hest : LinearInteriorEstimate n)
    (hl : 0 < l)
    (hp : ∀ᶠ y in 𝓝 x, ∀ ζ : Rn n, l * ‖ζ‖ ^ 2 ≤ ∑ i, ∑ j, (ζ i * ζ j) * A i j y)
    {k : ℕ} (hf : LocalClass α 2 f x) (ha : ∀ i j, LocalClass α k (A i j) x)
    (hg : LocalClass α k g x) (he : principalPart A f =ᶠ[𝓝 x] g) :
    LocalClass α (k+2) f x := by
  induction k generalizing f g with
  | zero => exact hf
  | succ k ih =>
    have ha₀ (i j) := (ha i j).mono (show 1 ≤ k+1 by omega)
    have hg₀ := hg.mono (show 1 ≤ k+1 by omega)
    have h₁ := linear_gain_one hest hf ha₀ hg₀ hl hp he
    have ha' (i j) := (ha i j).lower
    have h₂ := ih hf ha' hg.lower he
    refine LocalClass.succ.mpr ⟨(LocalClass.succ.mp hf).1,LocalClass.of_apply ?_⟩
    intro v
    exact ih (h₁.fderiv.apply_fixed v) ha' (linear_forcing_reg h₂ ha hg v)
      (linear_directional_equation h₁ ha₀ hg₀ he v)

end FourDimensions.Internal
end
end
