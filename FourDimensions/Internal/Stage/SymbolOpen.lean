module

public import FourDimensions.Internal.Rational.Cover
public import FourDimensions.Internal.Rational.Maximum

/-! # Stability of strict ellipticity at a nearby solution -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff Manifold

namespace FourDimensions.Internal

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] {H : Field2 n X → X → Sym}
    {h₀ : Field2 n X} {F : Sym → ℝ}

/-- A chart at each point on which the second-order part of the same
affine field gives a positive principal quadratic form at that point. -/
def pointwiseElliptic (G : Sym → ℝ) (H : Field2 n X → X → Sym) (u : Field2 n X) : Prop :=
  ∀ x : X, ∃ e, ∃ he : e ∈ atlas (Rn n) X, x ∈ e.source ∧
    ∃ b c d a, coefficients H e he b c d a ∧
      ∀ ζ : Rn n, ζ ≠ 0 →
        0 < fderiv ℝ G (H u x) (∑ i, ∑ j, (ζ i * ζ j) • a i j (e x))

omit [ChartedSpace (Rn n) X] [IsManifold 𝓘(ℝ, Rn n) ∞ X] in
private theorem symbol_patch_margin {H₀ : X → Sym} {e : OpenPartialHomeomorph X (Rn n)}
    {a : Fin n → Fin n → Rn n → Sym}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) e.target)
    (hb : symbol_bounds F H₀ e a) {K : Set (Rn n)} (hK : IsCompact K) (hs : K ⊆ e.target) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ e.source, e x ∈ K → ∀ T : Sym →L[ℝ] ℝ,
      ‖T - fderiv ℝ F (H₀ x)‖ ≤ δ → ∀ ζ : Rn n, ζ ≠ 0 →
        0 < T (∑ i, ∑ j, (ζ i * ζ j) • a i j (e x)) := by
  let B := fun (y ζ : Rn n) => ∑ i, ∑ j, (ζ i * ζ j) • a i j y
  have hc : ContinuousOn (fun z : Rn n × Rn n => B z.1 z.2) (K ×ˢ sphere 0 1) := by
    unfold B
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    have hi (k : Fin n) : Continuous (fun z : Rn n × Rn n => z.2 k) :=
      (EuclideanSpace.proj k).continuous.comp continuous_snd
    exact ((hi i).mul (hi j)).continuousOn.smul
      ((ha i j).continuousOn.comp continuous_fst.continuousOn (fun _ hz => hs hz.1))
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hc
  obtain ⟨l,_,hl,_,hsym⟩ := hb.2 K hK hs
  have hp : 0 < |C| + 1 := by positivity
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (div_pos hl hp))]
    with δ hδ hδ'
  intro x hx hKx T ht ζ hz
  let w := ‖ζ‖⁻¹ • ζ
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz
  have hw' : ‖B (e x) w‖ ≤ C := hC (e x,w) ⟨hKx,mem_sphere_zero_iff_norm.mpr hw⟩
  have hu : ‖(T - fderiv ℝ F (H₀ x)) (B (e x) w)‖ < l := by
    apply ((T - fderiv ℝ F (H₀ x)).le_of_opNorm_le ht _).trans_lt
    have h' : δ < l / (|C| + 1) := hδ'
    exact (mul_le_mul_of_nonneg_left
      (hw'.trans ((le_abs_self C).trans (lt_add_one _).le)) (show 0 < δ from hδ).le).trans_lt
      ((lt_div_iff₀ hp).mp h')
  have h₁ : l ≤ fderiv ℝ F (H₀ x) (B (e x) w) := by
    simpa only [B, e.left_inv hx, hw, one_pow, mul_one] using (hsym (e x) hKx w).1
  rw [sub_apply, Real.norm_eq_abs] at hu
  have hpos : 0 < T (B (e x) w) := by linarith only [h₁,(abs_lt.mp hu).1]
  have hscale (t : ℝ) : B (e x) (t • w) = t ^ 2 • B (e x) w := by
    unfold B
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, sq,
      mul_mul_mul_comm t _ t _]
  have heq : ‖ζ‖ • w = ζ := smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _
  change 0 < T (B (e x) ζ)
  rw [← heq, hscale, map_smul, smul_eq_mul]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hz)) hpos

/-- One derivative tolerance works over the entire manifold. The compact
patches and their coefficients are chosen before the perturbed operator
or field. No bound on lower-order terms is required for this conclusion. -/
theorem exists_symbol_margin [CompactSpace X] (hc : ellipticCharts F H h₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : Sym → ℝ) (u : Field2 n X),
      (∀ x, ‖fderiv ℝ G (H u x) - fderiv ℝ F (H h₀ x)‖ ≤ δ) →
      pointwiseElliptic G H u := by
  obtain ⟨S,hS,hv,hcover⟩ := finite_patch_cover n X
  have hm : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ S,
      ∃ he : t.1 ∈ atlas (Rn n) X, ∃ b c d a, coefficients H t.1 he b c d a ∧
        ∀ x ∈ t.1.source, t.1 x ∈ t.2 → ∀ T : Sym →L[ℝ] ℝ,
          ‖T - fderiv ℝ F (H h₀ x)‖ ≤ δ → ∀ ζ : Rn n, ζ ≠ 0 →
            0 < T (∑ i, ∑ j, (ζ i * ζ j) • a i j (t.1 x)) := by
    apply (eventually_all_finite hS).mpr
    intro t ht
    obtain ⟨he,hK,hs⟩ := hv t ht
    obtain ⟨b,c,d,a,ha,hb⟩ := hc t.1 he
    filter_upwards [symbol_patch_margin ha.2.2.2.1 hb hK hs] with δ hδ
    exact ⟨he,b,c,d,a,ha,hδ⟩
  obtain ⟨δ,hδ,h⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and hm).exists
  refine ⟨δ,hδ,?_⟩
  intro G u hu x
  obtain ⟨t,ht,hx,hK⟩ := hcover x
  obtain ⟨he,b,c,d,a,ha,hb⟩ := h t ht
  exact ⟨t.1,he,hx,b,c,d,a,ha,hb x hx hK _ (hu x)⟩

end FourDimensions.Internal
end
end
