module

public import FourDimensions.Internal.Rational.StereoDerivative
public import FourDimensions.Internal.Operator.Charts
public import FourDimensions.Internal.Operator.Secants

/-! # Stereographic embedding of the base field -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- No two finite points have the same image. -/
theorem stereo_injective : Function.Injective (stereo (E := E)) := by
  intro x y he
  have hz := stereo_chord_sq x y
  rw [he, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hz
  by_contra h
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  exact (ne_of_lt (by positivity : 0 < 4 * ‖x - y‖ ^ 2 /
    ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)))) hz

/-- The exact chord identity gives a uniform lower bound on bounded sets. -/
theorem stereo_lower {R : ℝ} {x y : E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    2 / (1 + R ^ 2) * ‖x - y‖ ≤ ‖stereo x - stereo y‖ := by
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), stereo_chord_sq, mul_pow, div_pow,
    div_mul_eq_mul_div, show (2 : ℝ) ^ 2 = 4 by norm_num]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [sq (1 + R ^ 2)]
  exact mul_le_mul
    (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) _)
    (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hy 2) _) (by positivity) (by positivity)

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X]

/-- Transfer a compact smooth parametrization to the sphere. The recorded
differential is the differential into the ambient inner product space. -/
theorem stereo_embedding (hc : chart_metric (n := n) (X := X)) {j : X → E}
    (hj : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, E) ∞ j)
    {b : ℝ} (hb : 0 < b) (hl : ∀ x y, b * dist x y ≤ ‖j x - j y‖) (hz : 0 ∉ range j) :
    let f := stereo ∘ j
    ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, WithLp 2 (E × ℝ)) ∞ f ∧
    IsEmbedding f ∧
    (∀ p : X, Function.Injective (mfderiv 𝓘(ℝ, Rn n) 𝓘(ℝ, WithLp 2 (E × ℝ)) f p)) ∧
    (∀ p : X, ‖f p‖ = 1) ∧ stereo 0 ∉ range f := by
  intro f
  have hf : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, WithLp 2 (E × ℝ)) ∞ f :=
    stereo_smooth.contMDiff.comp hj
  obtain ⟨R,hR⟩ := (isCompact_range hj.continuous).isBounded.exists_norm_le
  have hp : 0 < 2 / (1 + R ^ 2) * b := by positivity
  have hm (x y) : 2 / (1 + R ^ 2) * b * dist x y ≤ ‖f x - f y‖ := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hl x y) (by positivity)).trans
      (stereo_lower (hR _ (mem_range_self x)) (hR _ (mem_range_self y)))
  have hi : Function.Injective f := by
    intro x y h
    have ht := hm x y
    rw [h, sub_self, norm_zero] at ht
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right ht hp)
  refine ⟨hf, (hf.continuous.isClosedEmbedding hi).isEmbedding,
    inj_mfderiv_of_lower hc hf hp hm, fun x => stereo_norm (j x), ?_⟩
  rintro ⟨x,hx⟩
  exact hz ⟨x,stereo_injective hx⟩

/-- The stereographic image of the base field in Proposition 6.1. -/
theorem stereo_base_embedding (W : Submodule ℝ Sym) (H : X → Sym) (hw : ∀ Z ∈ W, tr Z = 0)
    (hc : chart_metric (n := n) (X := X)) (hH : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ H)
    (hcrit : criterion W H) :
    let V := WithLp 2 (↥(normalSpace W) × ℝ)
    let f := stereo ∘ (project W) ∘ H
    ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, V) ∞ f ∧ IsEmbedding f ∧
    (∀ p : X, Function.Injective (mfderiv 𝓘(ℝ, Rn n) 𝓘(ℝ, V) f p)) ∧
    (∀ p : X, ‖f p‖ = 1) ∧ stereo 0 ∉ range f := by
  have hπ : ContDiff ℝ ∞ (project W) :=
    @ContinuousLinearMap.contDiff ℝ Sym ↥(normalSpace W) _ inferInstance inferInstance
      inferInstance inferInstance ∞ (project W)
  obtain ⟨⟨b,hb,hl⟩,hz,_⟩ :=
    secant_data W hw H hH.continuous hcrit (manifold_lip hc hH)
  exact @stereo_embedding ↥(normalSpace W) inferInstance inferInstance n X _ _ _ _
    hc _ (hπ.contMDiff.comp hH) b hb hl hz

/-- Nonempty admissible data force positive dimension of the normal space.
The empty case uses the trace directly. -/
theorem normalSpace_positive [Nonempty X] (W : Submodule ℝ Sym) (H : X → Sym)
    (hw : ∀ Z ∈ W, tr Z = 0) (hc : chart_metric (n := n) (X := X))
    (hH : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ H) (hcrit : criterion W H) :
    0 < Module.finrank ℝ ↥(normalSpace W) := by
  obtain ⟨_, hz, _⟩ := secant_data W hw H hH.continuous hcrit (manifold_lip hc hH)
  obtain ⟨x⟩ := ‹Nonempty X›
  have hn : project W (H x) ≠ 0 := fun h => hz ⟨x,h⟩
  let _ : Nontrivial ↥(normalSpace W) := ⟨_,_,hn⟩
  exact Module.finrank_pos

end FourDimensions.Internal
end
end

