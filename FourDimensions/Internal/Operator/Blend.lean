module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import FourDimensions.Internal.Operator.Mollify
public import FourDimensions.Internal.Operator.Slope

/-! # Preserving the prescribed values during smoothing in Proposition 2.1

Blend the mollification with the original function by a smooth cutoff supported
in the smooth neighborhood. The uniform mollification error controls the extra
slope caused by variation of the cutoff.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff NNReal

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem blend_slope {L : E → ℝ} (h : SlopeControl L) {θ a δ : ℝ} (ha : 0 < a)
    {χ m f : E → ℝ} {C : ℝ≥0} (hC : LipschitzWith C χ) (hCa : C * δ ≤ a)
    (hχ : range χ ⊆ Icc 0 1) (hm : ∀ x y, m x - m y ≤ θ * L (x - y))
    (hf : ∀ x y, f x - f y ≤ θ * L (x - y)) (herr : ∀ x, |f x - m x| ≤ δ)
    (x y : E) :
    f x + χ x * (m x - f x) - (f y + χ y * (m y - f y)) ≤ (θ + 4 * a) * L (x - y) := by
  have hd := hC.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm] at hd
  have hcross : (χ x - χ y) * (m y - f y) ≤ 4 * a * L (x - y) := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul, abs_sub_comm (m y)]
    refine le_trans (mul_le_mul hd (herr y) (abs_nonneg _) (by positivity)) ?_
    rw [mul_right_comm]
    calc
      _ ≤ a * ‖x - y‖ := mul_le_mul_of_nonneg_right hCa (norm_nonneg _)
      _ ≤ 4 * a * L (x - y) := by
        linarith only [mul_le_mul_of_nonneg_left (h.low (x - y)) ha.le]
  obtain ⟨hlo, hhi⟩ := hχ (mem_range_self x)
  calc
    _ = χ x * (m x - m y) + (1 - χ x) * (f x - f y) + (χ x - χ y) * (m y - f y) := by ring
    _ ≤ χ x * (θ * L (x - y)) + (1 - χ x) * (θ * L (x - y)) + 4 * a * L (x - y) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hm x y) hlo)
        (mul_le_mul_of_nonneg_left (hf x y) (sub_nonneg.mpr hhi))) hcross
    _ = _ := by ring

variable [FiniteDimensional ℝ E]

/-- Smooth a strict one-sided slope bound, preserving values on a compact set
where the function is already smooth on a neighborhood. -/
theorem smooth_blend {L : E → ℝ} (h : SlopeControl L) {θ : ℝ} (hθ : 0 < θ) (h1 : θ < 1)
    {K : Set E} (hK : IsCompact K) {m : E → ℝ} (hm : ∀ x y, m x - m y ≤ θ * L (x - y))
    (hc : ∃ R c : ℝ, 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → m x = c)
    (hd : ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ ∞ m U) :
    ∃ (g : E → ℝ) (k : ℝ), 0 < k ∧ k < 1 ∧ ContDiff ℝ ∞ g ∧
      (∀ x y, g x - g y ≤ k * L (x - y)) ∧
      (∃ R c : ℝ, 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → g x = c) ∧ ∀ x ∈ K, g x = m x := by
  obtain ⟨U, hU, hKU, hdU⟩ := hd
  obtain ⟨V, hV, hKV, hVU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ, hχ01, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hK.isClosed hKV
  have hz (x : E) (hx : x ∉ V) : χ x = 0 :=
    Function.notMem_support.mp (fun hmem => hx (interior_subset (hsupp.subset hmem)))
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.intro hV hz) hχ (by simp)
  let a := (1 - θ) / 8
  have ha : 0 < a := div_pos (sub_pos.mpr h1) (by norm_num)
  let δ := a / (C + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hCa : (C : ℝ) * δ ≤ a := by
    refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le) ?_
    exact (mul_div_cancel₀ _ (by positivity : (C : ℝ) + 1 ≠ 0)).le
  have hu (x : E) : θ * L x ≤ ‖x‖ :=
    (mul_le_of_le_one_left (h.nonneg x) h1.le).trans (h.high x)
  obtain ⟨f, hf, hfL, herr, R, c, hR, hconst⟩ :=
    mollify_slope m (fun v => θ * L v) hm hu hc δ hδ
  refine ⟨fun x => f x + χ x * (m x - f x), θ + 4 * a, by positivity,
    by unfold a; linarith, ?_, blend_slope h ha hC hCa hχ01 hm hfL herr, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ V
    · have hmx := hdU.contDiffAt (hU.mem_nhds (hVU hx))
      exact hf.contDiffAt.add (hχ.contDiffAt.mul (hmx.sub hf.contDiffAt))
    · apply hf.contDiffAt.congr_of_eventuallyEq
      filter_upwards [hV.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [hz y hy]
  · obtain ⟨S, hS, hb⟩ := hV.isBounded.exists_pos_norm_le
    refine ⟨R + S, c, add_pos hR hS, fun x hx => ?_⟩
    have hxV : x ∉ V := fun hv => (not_le.mpr (lt_add_of_pos_left S hR)) (hx.trans (hb x hv))
    simp [hz x hxV, hconst x ((le_add_of_nonneg_right hS.le).trans hx)]
  · intro x hx
    simp [(hone x).mp hx]

end FourDimensions.Internal
end
end
