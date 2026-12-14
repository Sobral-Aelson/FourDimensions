module

public import FourDimensions.Internal.Stage.SymbolNeighborhood
import FourDimensions.Internal.Power.Integral

/-! # Averaging the derivative along a segment -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff Interval

namespace FourDimensions.Internal

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G}

/-- The mean Fréchet derivative, with both endpoints as variables. -/
def segmentDerivative (F : E → G) (p : E × E) : E →L[ℝ] G :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ F (AffineMap.lineMap p.1 p.2 t)

private theorem segment_derivative_cont {x y : E}
    (hf : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ 1 F z) :
    ContinuousOn (fun t => fderiv ℝ F (AffineMap.lineMap x y t)) (uIcc (0 : ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have hp : ContinuousAt (fun s : ℝ => AffineMap.lineMap x y s) t := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  exact ((hf _ (lineMap_mem_segment ℝ x y ht)).continuousAt_fderiv one_ne_zero
    |>.comp hp).continuousWithinAt

/-- No differentiability of a sampled solution beyond its two-jet is
needed to linearize the equation between the two matrix values. -/
theorem segmentDerivative_apply_sub [CompleteSpace G] {x y : E}
    (hf : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ 1 F z) :
    segmentDerivative F (x,y) (y - x) = F y - F x := by
  have hc := segment_derivative_cont hf
  have ht (t : ℝ) (h : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => F (AffineMap.lineMap x y s))
        (fderiv ℝ F (AffineMap.lineMap x y t) (y-x)) t := by
    rw [uIcc_of_le zero_le_one] at h
    have hp : HasDerivAt (fun s : ℝ => AffineMap.lineMap x y s) (y-x) t := by
      simpa only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, one_smul] using
        ((hasDerivAt_id' t).smul_const (y-x)).add_const x
    exact (hf _ (lineMap_mem_segment ℝ x y h)).differentiableAt_one.hasFDerivAt
      |>.comp_hasDerivAt t hp
  unfold segmentDerivative
  rw [ContinuousLinearMap.intervalIntegral_apply hc.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt ht (hc.clm_apply continuousOn_const).intervalIntegrable,
    AffineMap.lineMap_apply_one,AffineMap.lineMap_apply_zero]

/-- Smoothness holds at equal endpoints as well. -/
theorem segmentDerivative_smooth [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (segmentDerivative F) := by
  let g := fun p : (E × E) × ℝ => AffineMap.lineMap p.1.1 p.1.2 p.2
  have hg : ContDiff ℝ ∞ g := by
    simp only [g,AffineMap.lineMap_apply_module]
    fun_prop
  have h := (hf.fderiv_right (m := ∞) (by simp)).comp hg
  exact contDiffOn_univ.mp (smooth_segment_integral (f := fderiv ℝ F ∘ g)
    isOpen_univ (fun _ _ _ _ => h.contDiffAt))

theorem le_segmentDerivative {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {x y u : E} {l : ℝ}
    (hl : ∀ z ∈ segment ℝ x y, l ≤ fderiv ℝ f z u) :
    l ≤ segmentDerivative f (x,y) u := by
  have hc := segment_derivative_cont (x := x) (y := y)
    (fun z _ => (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt (x := z))
  unfold segmentDerivative
  rw [ContinuousLinearMap.intervalIntegral_apply hc.intervalIntegrable]
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (f := fun _ => l) zero_le_one
    intervalIntegrable_const (hc.clm_apply (continuousOn_const (c := u))).intervalIntegrable
    (fun t ht => hl _ (lineMap_mem_segment ℝ x y ht))
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h

/-- A common quadratic lower bound works for every nearby coefficient
argument and both independent matrix endpoints after averaging. -/
theorem chart_symbol_averaged {n : ℕ} {V : Set (Rn n)} {x : Rn n} {F : Sym → ℝ}
    {b c : Rn n → Sym} {d : Fin n → Rn n → Sym} {a : Fin n → Fin n → Rn n → Sym}
    {f : Rn n → ℝ} (hV : IsOpen V) (hx : x ∈ V) (hF : ContDiff ℝ ∞ F)
    (hb : ContDiffOn ℝ ∞ b V) (hc : ContDiffOn ℝ ∞ c V)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) V) (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) V)
    (hf : ContDiffOn ℝ 2 f V)
    (hp : ∀ ζ : Rn n, ζ ≠ 0 → 0 < fderiv ℝ F (chartMatrix b c d a f x)
      (∑ i, ∑ j, (ζ i * ζ j) • a i j x)) :
    ∃ r l : ℝ, 0 < r ∧ 0 < l ∧ ball x r ⊆ V ∧
      ∀ y ∈ ball x r, ∀ z ∈ ball x r, ∀ w ∈ ball x r, ∀ ζ : Rn n,
        l * ‖ζ‖ ^ 2 ≤ segmentDerivative F (chartMatrix b c d a f z, chartMatrix b c d a f w)
          (∑ i, ∑ j, (ζ i * ζ j) • a i j y) := by
  obtain ⟨r,l,hr,hl,hsub,h⟩ := chart_symbol_segments hV hx hF hb hc hd ha hf hp
  refine ⟨r,l,hr,hl,hsub,fun y hy z hz w hw ζ => ?_⟩
  exact le_segmentDerivative hF (fun M hM => h y hy z hz w hw M hM ζ)

end FourDimensions.Internal
end
end
