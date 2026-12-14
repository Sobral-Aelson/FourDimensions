module

public import FourDimensions.Internal.Stage.ChartQuotientEstimates
import FourDimensions.Internal.Stage.HolderJetLimit

/-! # Directional regularity from the scalar linear interior estimate -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff Interval

namespace FourDimensions.Internal

/-- The local linear estimate needed for one derivative gain.
The smaller radius and bound are chosen before the equation, hence
uniformly for the full family of difference quotients. -/
def LinearInteriorEstimate (n : ℕ) : Prop :=
  ∀ (α : Ioo (0 : ℝ) 1) (x : Rn n) (r l C : ℝ), 0 < r → 0 < l → 0 ≤ C →
    ∃ ρ D : ℝ, 0 < ρ ∧ ρ ≤ r ∧ 0 ≤ D ∧
      ∀ (A : Rn n → Fin n → Fin n → ℝ) (g q : Rn n → ℝ),
        let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
        let J := fun y => ((A y,g y),q y,fderiv ℝ q y)
        ContDiffOn ℝ 2 q (ball x r) →
        (∀ y ∈ ball x r, LocalPower α (fderiv ℝ (fderiv ℝ q)) y) →
        (∀ y ∈ ball x r, ∀ ζ : Rn n, l * ‖ζ‖ ^ 2 ≤ ∑ i, ∑ j, (ζ i * ζ j) * A y i j) →
        (∀ y ∈ ball x r, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ q) y (e i) (e j) * A y i j = g y) →
        (∀ y ∈ ball x r, ‖J y‖ ≤ C) →
        (∀ y ∈ ball x r, ∀ z ∈ ball x r, ‖J y - J z‖ ≤ C * ‖y - z‖ ^ α.val) →
        (∀ y ∈ ball x ρ, ‖fderiv ℝ (fderiv ℝ q) y‖ ≤ D) ∧
        ∀ y ∈ ball x ρ, ∀ z ∈ ball x ρ,
          ‖fderiv ℝ (fderiv ℝ q) y - fderiv ℝ (fderiv ℝ q) z‖ ≤ D * ‖y - z‖ ^ α.val

variable {n : ℕ} {F : Sym → ℝ} {b c : Rn n → Sym} {d : Fin n → Rn n → Sym}
  {a : Fin n → Fin n → Rn n → Sym} {f : Rn n → ℝ}
  {x : Rn n} {V : Set (Rn n)} {α : Ioo (0 : ℝ) 1}

/-- Pointwise convergence for the chosen nonzero steps follows directly
from the directional derivative on the line. -/
theorem chartQuotient_tendsto (hf : DifferentiableAt ℝ f x) (v : Rn n) :
    Tendsto (fun t => chartQuotient f v t x) (𝓝[≠] 0) (𝓝 (fderiv ℝ f x v)) := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h := hf.hasFDerivAt
  have hc : HasDerivAt (fun s : ℝ => f (x+s • v)) (fderiv ℝ f x v) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by simpa only [zero_smul,add_zero] using h) hl
  simpa only [zero_add,zero_smul,add_zero,chartQuotient,Pi.smul_apply,Pi.sub_apply] using
    hc.tendsto_slope_zero

/-- Uniform linear data for a family of directional quotients give a
derivative gain after the common interior estimate is applied. -/
theorem directional_gain_of_data (hest : LinearInteriorEstimate n) (v : Rn n)
    {r l C : ℝ} (hr : 0 < r) (hl : 0 < l) (hC : 0 ≤ C)
    (hf : ∀ y ∈ ball x r, DifferentiableAt ℝ f y)
    (hq : ∀ t : ℝ, t ≠ 0 → ‖t • v‖ < r →
      ∃ (A : Rn n → Fin n → Fin n → ℝ) (g : Rn n → ℝ),
      let q := chartQuotient f v t
      let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
      let J := fun y => ((A y,g y),q y,fderiv ℝ q y)
      ContDiffOn ℝ 2 q (ball x r) ∧
      (∀ y ∈ ball x r, LocalPower α (fderiv ℝ (fderiv ℝ q)) y) ∧
      (∀ y ∈ ball x r, ∀ ζ : Rn n, l * ‖ζ‖ ^ 2 ≤ ∑ i, ∑ j, (ζ i * ζ j) * A y i j) ∧
      (∀ y ∈ ball x r, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ q) y (e i) (e j) * A y i j = g y) ∧
      (∀ y ∈ ball x r, ‖J y‖ ≤ C) ∧
      ∀ y ∈ ball x r, ∀ z ∈ ball x r, ‖J y - J z‖ ≤ C * ‖y - z‖ ^ α.val) :
    let g := fun y => fderiv ℝ f y v
    ContDiffAt ℝ 2 g x ∧ LocalPower α (fderiv ℝ (fderiv ℝ g)) x := by
  obtain ⟨ρ,D,hρ,hρr,hD,h⟩ := hest α x r l C hr hl hC
  let W := ball x ρ
  have hW : W ⊆ ball x r := ball_subset_ball hρr
  let q := chartQuotient f v
  let g := fun y => fderiv ℝ f y v
  have hg (y) (hy : y ∈ W) : Tendsto (fun t => q t y) (𝓝[≠] 0) (𝓝 (g y)) :=
    chartQuotient_tendsto (hf y (hW hy)) v
  have ht : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ ‖t • v‖ < r := by
    have hc' : ContinuousAt (fun t : ℝ => ‖t • v‖) 0 := by fun_prop
    exact (eventually_mem_set.mpr self_mem_nhdsWithin).and
      ((hc'.eventually_lt continuousAt_const (by simpa using hr)).filter_mono nhdsWithin_le_nhds)
  have hbds : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      ContDiffOn ℝ 2 (q t) W ∧
      (∀ y ∈ W, ‖fderiv ℝ (q t) y‖ ≤ C) ∧
      (∀ y ∈ W, ∀ z ∈ W, ‖fderiv ℝ (q t) y - fderiv ℝ (q t) z‖ ≤ C * ‖y-z‖ ^ α.val) ∧
      (∀ y ∈ W, ‖fderiv ℝ (fderiv ℝ (q t)) y‖ ≤ D) ∧
      ∀ y ∈ W, ∀ z ∈ W,
        ‖fderiv ℝ (fderiv ℝ (q t)) y - fderiv ℝ (fderiv ℝ (q t)) z‖ ≤ D * ‖y-z‖ ^ α.val := by
    filter_upwards [ht] with t ht'
    obtain ⟨A,g₀,hq₀,hq₁,hq₂,hq₃,hq₄,hq₅⟩ := hq t ht'.1 ht'.2
    refine ⟨hq₀.mono hW,fun y hy => ?_,fun y hy z hz => ?_,
      h A g₀ (q t) hq₀ hq₁ hq₂ hq₃ hq₄ hq₅⟩
    · have hy' := hq₄ y (hW hy)
      simp only [Prod.norm_def,max_le_iff] at hy'
      exact hy'.2.2
    · have hy' := hq₅ y (hW hy) z (hW hz)
      simp only [Prod.norm_def,max_le_iff] at hy'
      exact hy'.2.2
  obtain ⟨hgc,_,hgh⟩ := contDiffOn_two_of_holder_bounds (f := q) (g := g) isOpen_ball hg
    (hbds.mono fun _ h => h.1) (hbds.mono fun _ h => h.2.1) (hbds.mono fun _ h => h.2.2.1)
    (hbds.mono fun _ h => h.2.2.2.1) (hbds.mono fun _ h => h.2.2.2.2)
  exact ⟨hgc.contDiffAt (ball_mem_nhds x hρ),W,ball_mem_nhds x hρ,D,hD,hgh⟩

/-- With the scalar linear interior estimate, every directional
derivative is C² with locally α-Hölder Hessian at the center. -/
theorem directional_gain_of_linear_estimate (hest : LinearInteriorEstimate n)
    (hV : IsOpen V) (hx : x ∈ V) (hF : ContDiff ℝ ∞ F)
    (hb : ContDiffOn ℝ ∞ b V) (hc : ContDiffOn ℝ ∞ c V)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) V) (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) V)
    (hf : ContDiffOn ℝ 2 f V) (hh : LocalPower α (fderiv ℝ (fderiv ℝ f)) x)
    (he : ∀ y ∈ V, F (chartMatrix b c d a f y) = 0)
    (hp : ∀ ζ : Rn n, ζ ≠ 0 → 0 < fderiv ℝ F (chartMatrix b c d a f x)
      (∑ i, ∑ j, (ζ i * ζ j) • a i j x)) (v : Rn n) :
    let g := fun y => fderiv ℝ f y v
    ContDiffAt ℝ 2 g x ∧ LocalPower α (fderiv ℝ (fderiv ℝ g)) x := by
  obtain ⟨r,l,C,hr,hl,hC,hsub,hq⟩ := chart_quotient_estimates
    hV hx hF hb hc hd ha hf hh he hp v
  refine directional_gain_of_data hest v hr hl hC (fun y hy => ?_) (fun t ht hv => ?_)
  · have hV' : ball x r ⊆ V := (ball_subset_ball (le_add_of_nonneg_right hr.le)).trans hsub
    exact (hf.contDiffAt (hV.mem_nhds (hV' hy))).differentiableAt (by simp)
  · exact ⟨fun y i j => chartPrincipal F b c d a f i j (y,y+t • v),
      fun y => chartForcing F b c d a f v (y,y+t • v),hq t ht hv⟩

end FourDimensions.Internal
end
end
