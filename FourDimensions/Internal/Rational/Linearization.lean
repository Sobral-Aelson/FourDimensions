module

public import FourDimensions.Internal.Rational.Maximum

/-! # Directional differentiation of the two-jet equation

The chart identity makes the dependence of the matrix on the scalar field
affine. Its constant part cancels in the directional derivative. When a
Banach space realization of the equation is available, evaluation of its
Fréchet derivative must agree with this pointwise calculation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X]
  {F : Sym → ℝ} {H : Field2 n X → X → Sym} {h₀ : Field2 n X}

/-- An affine line of C² fields. -/
def fieldLine (h u : Field2 n X) (t : ℝ) : Field2 n X :=
  ⟨h.val + t • u.val, h.property.add ((contMDiff_const (c := t)).mul u.property)⟩

theorem line_jet {f g : Rn n → ℝ} {y : Rn n}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (t : ℝ) :
    fderiv ℝ (f + t • g) y = fderiv ℝ f y + t • fderiv ℝ g y ∧
    fderiv ℝ (fderiv ℝ (f + t • g)) y =
      fderiv ℝ (fderiv ℝ f) y + t • fderiv ℝ (fderiv ℝ g) y := by
  have eq : fderiv ℝ (f + t • g) =ᶠ[𝓝 y] fderiv ℝ f + t • fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z h₁ h₂
    have df := h₁.differentiableAt (by simp)
    have dg := h₂.differentiableAt (by simp)
    rw [fderiv_add df (dg.const_smul t), fderiv_const_smul dg]
    rfl
  refine ⟨eq.eq_of_nhds, ?_⟩
  have df := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have dg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  rw [eq.fderiv_eq, fderiv_add df (dg.const_smul t), fderiv_const_smul dg]

/-- In every chart, the linear part of the affine matrix action is
the difference between the output on the direction and on zero. -/
theorem coefficients_fieldLine
    {e : OpenPartialHomeomorph X (Rn n)} {he : e ∈ atlas (Rn n) X}
    {b c : Rn n → Sym} {d : Fin n → Rn n → Sym} {a : Fin n → Fin n → Rn n → Sym}
    (hc : coefficients H e he b c d a) {y : Rn n} (hy : y ∈ e.target)
    (h u : Field2 n X) (t : ℝ) :
    H (fieldLine h u t) (e.symm y) =
      H h (e.symm y) + t • (H u (e.symm y) - H (fieldConst n X 0) (e.symm y)) := by
  have hs (k : Field2 n X) : ContDiffAt ℝ 2 (k.val ∘ e.symm) y :=
    (k.property.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he))).contDiffOn
      |>.contDiffAt (e.open_target.mem_nhds hy)
  obtain ⟨h₁, h₂⟩ := line_jet (hs h) (hs u) t
  have hcomp : (fieldLine h u t).val ∘ e.symm =
      h.val ∘ e.symm + t • (u.val ∘ e.symm) := rfl
  rw [coefficients_const hc hy, zero_smul, add_zero, hc.2.2.2.2 _ y hy,
    hc.2.2.2.2 h y hy, hc.2.2.2.2 u y hy]
  simp only [hcomp, h₁, h₂, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply,
    smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, smul_sub, smul_add,
    Finset.smul_sum]
  abel

/-- The matrix path formula at any point of the manifold. -/
theorem ellipticCharts.fieldLine_eq (hc : ellipticCharts F H h₀)
    (h u : Field2 n X) (t : ℝ) (p : X) :
    H (fieldLine h u t) p = H h p + t • (H u p - H (fieldConst n X 0) p) := by
  let e := chartAt (Rn n) p
  have hp : p ∈ e.source := mem_chart_source _ _
  obtain ⟨_, _, _, _, hcoef, _⟩ := hc e (chart_mem_atlas _ p)
  simpa only [e.left_inv hp] using coefficients_fieldLine hcoef (e.map_source hp) h u t

/-- Directional derivative at the reference field evaluated at one point. -/
theorem linearized_hasDerivAt (hc : ellipticCharts F H h₀) (u : Field2 n X) (p : X) :
    HasDerivAt (fun t => F (H (fieldLine h₀ u t) p)) (linearized F H h₀ u p) 0 := by
  let e := chartAt (Rn n) p
  have hp : p ∈ e.source := mem_chart_source _ _
  obtain ⟨_, _, _, _, _, hs⟩ := hc e (chart_mem_atlas _ p)
  have hf : DifferentiableAt ℝ F (H h₀ p) := by
    simpa only [e.left_inv hp] using hs.1 (e p) (e.map_source hp)
  let v := H u p - H (fieldConst n X 0) p
  have hl : HasDerivAt (fun t : ℝ => H h₀ p + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (H h₀ p)
  apply (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => congrArg F (hc.fieldLine_eq h₀ u t p)

/-- Evaluation of a Fréchet derivative agrees with the pointwise
linearization when the equations agree along the given variation. -/
theorem eval_linearized {X₂ X₀ : Type*} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] (hc : ellipticCharts F H h₀)
    {G : X₂ → X₀} {L : X₂ →L[ℝ] X₀} {a : X₂} (hG : HasFDerivAt G L a)
    (ev : X₀ →L[ℝ] ℝ) (x : X₂) (u : Field2 n X) (p : X)
    (heq : ∀ᶠ t : ℝ in 𝓝 0, ev (G (a + t • x)) = F (H (fieldLine h₀ u t) p)) :
    ev (L x) = linearized F H h₀ u p := by
  have hl : HasDerivAt (fun t : ℝ => a + t • x) x 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add a
  have h := hG.comp_hasDerivAt_of_eq 0 hl (by simp)
  have he := ev.hasFDerivAt.comp_hasDerivAt 0 h
  exact he.unique ((linearized_hasDerivAt hc u p).congr_of_eventuallyEq heq)

end FourDimensions.Internal
end
end
