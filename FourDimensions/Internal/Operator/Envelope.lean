module

public import FourDimensions.Internal.Operator.Slope

/-! # Constant extension outside a ball under the support slope bound

Choose a minimizer at each point of the ambient space. Subadditivity gives
the slope by testing the first point with the minimizer of the second.
-/

public section
noncomputable section
set_option autoImplicit false
open Set
namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma envelope_far {L : E → ℝ} (h : SlopeControl L) {θ : ℝ} (hθ : 0 < θ)
    {K : Set E} (hK : IsCompact K) {f : E → ℝ} {p q : E} (hp : p ∈ K)
    (hmin : IsMinOn f K p) (hq : q ∈ K) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → ∀ y ∈ K, f q ≤ f y + θ * L (x - y) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn id K)
  have hb : 0 ≤ B := (norm_nonneg p).trans (hB p hp)
  have hd : 0 ≤ (f q - f p) / θ := div_nonneg (sub_nonneg.mpr (hmin hq)) hθ.le
  refine ⟨B + 4 * ((f q - f p) / θ) + 1, by positivity, ?_⟩
  intro x hx y hy
  have hy' : ‖y‖ ≤ B := hB y hy
  have hd' : (f q - f p) / θ ≤ L (x - y) := by
    apply le_trans _ (h.low _)
    linarith only [hx, hy', norm_sub_norm_le x y]
  have hpy : f p ≤ f y := hmin hy
  linarith only [hpy, (div_le_iff₀ hθ).mp hd']

/-- A slope-preserving extension from a nonempty compact set, capped at the
maximum of the data. The extension is constant outside a ball. -/
theorem capped_extension [FiniteDimensional ℝ E] {L : E → ℝ} (h : SlopeControl L)
    {θ : ℝ} (hθ : 0 < θ) {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    {f : E → ℝ} (hf : Continuous f)
    (hs : ∀ x ∈ K, ∀ y ∈ K, f x - f y ≤ θ * L (x - y)) :
    ∃ m : E → ℝ, (∀ x y, m x - m y ≤ θ * L (x - y)) ∧
      (∃ R c : ℝ, 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → m x = c) ∧ ∀ x ∈ K, m x = f x := by
  let cost := fun x y : E => f y + θ * L (x - y)
  have hc (x : E) : Continuous (cost x) :=
    hf.add ((h.continuous.comp (continuous_const.sub continuous_id)).const_mul θ)
  choose z hz hm using fun x => hK.exists_isMinOn hne (hc x).continuousOn
  let u := fun x : E => cost x (z x)
  have hu (x y : E) : u x - u y ≤ θ * L (x - y) := by
    have he : u x ≤ cost x (z y) := hm x (hz y)
    have hd := h.sub (x - z y) (y - z y)
    rw [sub_sub_sub_cancel_right] at hd
    dsimp only [u, cost] at he ⊢
    linarith only [he, mul_le_mul_of_nonneg_left hd hθ.le]
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne hf.continuousOn
  refine ⟨fun x => min (u x) (f q), ?_, ?_, ?_⟩
  · intro x y
    rw [sub_le_iff_le_add, add_min]
    exact le_min ((min_le_left _ _).trans (sub_le_iff_le_add.mp (hu x y)))
      ((min_le_right _ _).trans (le_add_of_nonneg_left (mul_nonneg hθ.le (h.nonneg _))))
  · obtain ⟨R, hR, hr⟩ := envelope_far h hθ hK hp hmin hq
    exact ⟨R, f q, hR, fun x hx => min_eq_right (hr x hx (z x) (hz x))⟩
  · intro x hx
    have he : u x ≤ cost x x := hm x hx
    have hu' : u x = f x := by
      apply le_antisymm
      · simpa only [cost, sub_self, h.zero, mul_zero, add_zero] using he
      · exact sub_le_iff_le_add'.mp (hs x hx (z x) (hz x))
    change min (u x) (f q) = f x
    rw [hu', min_eq_left (show f x ≤ f q from hmax hx)]

end FourDimensions.Internal
end
end
