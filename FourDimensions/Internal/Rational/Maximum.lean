module

public import FourDimensions.Statements.Coefficients
public import FourDimensions.Statements.SymbolBounds
public import FourDimensions.Internal.Rational.MaxHessian

/-! # The maximum principle for the shifted linearization in Proposition 6.1

The affine action on two-jets gives the pointwise linearization after removing
the constant jet. At an extremum the first derivatives disappear, leaving the
principal symbol paired with the Hessian and a zeroth order term.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

/-- A constant scalar field, regarded as a C² field. -/
def fieldConst (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] (c : ℝ) : Field2 n X :=
  ⟨fun _ => c, contMDiff_const⟩

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X]

/-- Pointwise linearization of the scalar equation at the reference field. -/
def linearized (F : Sym → ℝ) (H : Field2 n X → X → Sym)
    (h₀ u : Field2 n X) (p : X) : ℝ :=
  fderiv ℝ F (H h₀ p) (H u p - H (fieldConst n X 0) p)

/-- The two chart hypotheses of Proposition 6.1, with their original joint witnesses. -/
def ellipticCharts (F : Sym → ℝ) (H : Field2 n X → X → Sym) (h₀ : Field2 n X) : Prop :=
  ∀ e, ∀ he : e ∈ atlas (Rn n) X,
    ∃ b c d a, coefficients H e he b c d a ∧ symbol_bounds F (H h₀) e a

variable {F : Sym → ℝ} {H : Field2 n X → X → Sym} {h₀ : Field2 n X}
  {e : OpenPartialHomeomorph X (Rn n)} {he : e ∈ atlas (Rn n) X}
  {b c : Rn n → Sym} {d : Fin n → Rn n → Sym} {a : Fin n → Fin n → Rn n → Sym}
  {y : Rn n}

/-- The action on a constant field in local coordinates. -/
theorem coefficients_const (hc : coefficients H e he b c d a) (hy : y ∈ e.target) (k : ℝ) :
    H (fieldConst n X k) (e.symm y) = b y + k • c y := by
  have hk := hc.2.2.2.2 (fieldConst n X k) y hy
  have h0 : fderiv ℝ ((fieldConst n X k).val ∘ e.symm) = 0 := fderiv_const k
  have h00 : fderiv ℝ (0 : Rn n → Rn n →L[ℝ] ℝ) = 0 := fderiv_const 0
  simp [h0, h00] at hk
  exact hk

/-- The scalar zeroth order coefficient is the value of the linearization on one. -/
theorem linearized_one (F : Sym → ℝ) (h₀ : Field2 n X)
    (hc : coefficients H e he b c d a) (hy : y ∈ e.target) :
    linearized F H h₀ (fieldConst n X 1) (e.symm y) =
      fderiv ℝ F (H h₀ (e.symm y)) (c y) := by
  rw [linearized, coefficients_const hc hy, coefficients_const hc hy, zero_smul,
    one_smul, add_zero, add_sub_cancel_left]

/-- At a critical point the difference from the zeroth order term is exactly
the pairing with the second derivative. -/
theorem linearized_critical (F : Sym → ℝ) (h₀ u : Field2 n X)
    (hc : coefficients H e he b c d a) (hy : y ∈ e.target)
    (hcrit : fderiv ℝ (u.val ∘ e.symm) y = 0) :
    let v := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
    linearized F H h₀ u (e.symm y) -
        u.val (e.symm y) * linearized F H h₀ (fieldConst n X 1) (e.symm y) =
      ∑ i, ∑ j, fderiv ℝ (fderiv ℝ (u.val ∘ e.symm)) y (v i) (v j) *
        fderiv ℝ F (H h₀ (e.symm y)) (a i j y) := by
  have hu := hc.2.2.2.2 u y hy
  simp only [hcrit, zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hu
  rw [linearized_one F h₀ hc hy, linearized, hu, coefficients_const hc hy, zero_smul,
    add_zero, add_assoc, add_sub_cancel_left, map_add, map_smul, smul_eq_mul,
    Function.comp_apply, add_sub_cancel_left]
  simp only [map_sum, map_smul, smul_eq_mul]

omit [ChartedSpace (Rn n) X] [IsManifold 𝓘(ℝ, Rn n) ∞ X] in
private lemma symbol_dyads {H₀ : X → Sym} (hs : symbol_bounds F H₀ e a)
    (hy : y ∈ e.target) (z : Rn n) :
    0 ≤ ∑ i, ∑ j, (z i * z j) * fderiv ℝ F (H₀ (e.symm y)) (a i j y) := by
  obtain ⟨l, _, hl, _, hz⟩ :=
    hs.2 {y} isCompact_singleton (singleton_subset_iff.mpr hy)
  have h := (mul_nonneg hl.le (sq_nonneg _)).trans (hz y (mem_singleton y) z).1
  simpa only [map_sum, map_smul, smul_eq_mul] using h

/-- The local maximum and minimum comparisons for the linearized equation. -/
theorem linearized_extrema (hc : ellipticCharts F H h₀) (u : Field2 n X) (p : X) :
    (IsLocalMax u.val p →
      linearized F H h₀ u p ≤ u.val p * linearized F H h₀ (fieldConst n X 1) p) ∧
    (IsLocalMin u.val p →
      u.val p * linearized F H h₀ (fieldConst n X 1) p ≤ linearized F H h₀ u p) := by
  let e := chartAt (Rn n) p
  let y := e p
  let f := u.val ∘ e.symm
  let v := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  have hp : p ∈ e.source := mem_chart_source _ _
  have hy : y ∈ e.target := e.map_source hp
  have hpy : e.symm y = p := e.left_inv hp
  have ht : Tendsto e.symm (𝓝 y) (𝓝 p) := hpy ▸ e.continuousAt_symm hy
  have hf : ContDiffAt ℝ 2 f y :=
    (u.property.comp_contMDiffOn (contMDiffOn_chart_symm (x := p))).contDiffOn.contDiffAt
      (e.open_target.mem_nhds hy)
  obtain ⟨b, c, d, a, hcoef, hsym⟩ := hc e (chart_mem_atlas _ p)
  have hA := symbol_dyads hsym hy
  have hD := hf.isSymmSndFDerivAt (by simp)
  constructor
  · intro h
    have hm : IsLocalMax f y := by
      change ∀ᶠ z in 𝓝 y, u.val (e.symm z) ≤ u.val (e.symm y)
      rw [hpy]
      exact ht.eventually h
    have hle := dyad_contraction_nonpos hA v _ hD (hessian_nonpos_max hf hm)
    rw [← linearized_critical F h₀ u hcoef hy hm.fderiv_eq_zero, hpy] at hle
    exact sub_nonpos.mp hle
  · intro h
    have hm : IsLocalMin f y := by
      change ∀ᶠ z in 𝓝 y, u.val (e.symm y) ≤ u.val (e.symm z)
      rw [hpy]
      exact ht.eventually h
    have hle := dyad_contraction_nonneg hA v _ hD (hessian_nonneg_min hf hm)
    rw [← linearized_critical F h₀ u hcoef hy hm.fderiv_eq_zero, hpy] at hle
    exact sub_nonneg.mp hle

/-- The zeroth order coefficient is continuous by its chart formula. -/
theorem linearized_one_continuous (hc : ellipticCharts F H h₀)
    (hf : ContDiff ℝ ∞ F) (hh : Continuous (H h₀)) :
    Continuous (linearized F H h₀ (fieldConst n X 1)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let e := chartAt (Rn n) p
  have hp : p ∈ e.source := mem_chart_source _ _
  obtain ⟨b, c, d, a, hcoef, _⟩ := hc e (chart_mem_atlas _ p)
  have hcp : ContinuousAt (c ∘ e) p :=
    (hcoef.2.1.continuousOn.continuousAt
      (e.open_target.mem_nhds (e.map_source hp))).comp (e.continuousAt hp)
  have hfp := ((hf.continuous_fderiv (by simp)).comp hh).continuousAt (x := p)
  apply (hfp.clm_apply hcp).congr
  filter_upwards [e.open_source.mem_nhds hp] with x hx
  have h := linearized_one F h₀ hcoef (e.map_source hx)
  rw [e.left_inv hx] at h
  exact h.symm

/-- A single shift leaves any prescribed positive margin along the
interpolation. The compact space may be empty. -/
theorem exists_linearized_shift [CompactSpace X] (hc : ellipticCharts F H h₀)
    (hf : ContDiff ℝ ∞ F) (hh : Continuous (H h₀)) {δ : ℝ} (hd : 0 < δ) :
    ∃ μ : ℝ, 0 < μ ∧ δ ≤ μ ∧ ∀ x, linearized F H h₀ (fieldConst n X 1) x + δ ≤ μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (linearized_one_continuous hc hf hh).continuousOn
  have hδ : δ ≤ max C 0 + δ := le_add_of_nonneg_left (le_max_right _ _)
  refine ⟨_, hd.trans_le hδ, hδ, fun x => add_le_add_left ?_ _⟩
  have hx := hC x (mem_univ _)
  rw [Real.norm_eq_abs] at hx
  exact (le_abs_self _).trans (hx.trans (le_max_left _ _))

/-- Compactness turns the two extremum comparisons into a uniform estimate
for the shifted equation. The observation point also witnesses nonemptiness. -/
theorem compact_max_estimate [CompactSpace X] (u : Field2 n X) (L c : X → ℝ)
    (hext : ∀ x, (IsLocalMax u.val x → L x ≤ u.val x * c x) ∧
      (IsLocalMin u.val x → u.val x * c x ≤ L x))
    {δ μ K : ℝ} (hd : 0 < δ) (hμ : ∀ x, c x + δ ≤ μ)
    (hK : ∀ x, |L x - μ * u.val x| ≤ K) (p : X) : δ * |u.val p| ≤ K := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn ⟨p, mem_univ _⟩
    u.property.continuous.abs.continuousOn
  have hm (y : X) : |u.val y| ≤ |u.val x| := hx (mem_univ y)
  apply (mul_le_mul_of_nonneg_left (hm p) hd.le).trans
  rcases le_total 0 (u.val x) with hp | hn
  · rw [abs_of_nonneg hp]
    have h : IsLocalMax u.val x := Filter.Eventually.of_forall fun y =>
      (le_abs_self _).trans ((hm y).trans_eq (abs_of_nonneg hp))
    nlinarith only [(hext x).1 h, mul_le_mul_of_nonneg_right (hμ x) hp,
      (abs_le.mp (hK x)).1]
  · rw [abs_of_nonpos hn]
    have h : IsLocalMin u.val x := Filter.Eventually.of_forall fun y =>
      neg_le_neg_iff.mp ((neg_le_abs _).trans ((hm y).trans_eq (abs_of_nonpos hn)))
    nlinarith only [(hext x).2 h, mul_le_mul_of_nonpos_right (hμ x) hn,
      (abs_le.mp (hK x)).2]

/-- A C⁰ bound holds uniformly along the interpolation from a
reference operator having the extremum signs of the Laplace operator. -/
theorem interpolated_max_estimate [CompactSpace X] (hc : ellipticCharts F H h₀)
    (u : Field2 n X) (D : X → ℝ)
    (hD : ∀ x, (IsLocalMax u.val x → D x ≤ 0) ∧ (IsLocalMin u.val x → 0 ≤ D x))
    {δ μ K t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hd : 0 < δ) (hdμ : δ ≤ μ)
    (hμ : ∀ x, linearized F H h₀ (fieldConst n X 1) x + δ ≤ μ)
    (hK : ∀ x, |(1 - t) * D x + t * linearized F H h₀ u x - μ * u.val x| ≤ K)
    (p : X) : δ * |u.val p| ≤ K := by
  refine compact_max_estimate u (fun x => (1 - t) * D x + t * linearized F H h₀ u x)
    (fun x => t * linearized F H h₀ (fieldConst n X 1) x) ?_ hd ?_ hK p
  · intro x
    have hext := linearized_extrema hc u x
    constructor
    · intro h
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) ((hD x).1 h),
        mul_le_mul_of_nonneg_left (hext.1 h) ht.1]
    · intro h
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) ((hD x).2 h),
        mul_le_mul_of_nonneg_left (hext.2 h) ht.1]
  · intro x
    nlinarith only [mul_le_mul_of_nonneg_left (hμ x) ht.1,
      mul_le_mul_of_nonneg_left hdμ (sub_nonneg.mpr ht.2)]

end FourDimensions.Internal
end
end
