module

public import FourDimensions.Internal.Stage.RotationModel
import FourDimensions.Internal.Stage.RotationFrame
import FourDimensions.Internal.Stage.DenseDerivative
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Differentiating rotation evaluations in operator norm -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

namespace RotationModel

variable {E Q : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {ι : Type} [Fintype ι]
  (m : RotationModel E Q)

open NormedSpace

private def radial (l : List (E →L[ℝ] E)) (x : E) : Q →L[ℝ] ℝ :=
  m.ev l (NormedSpace.normalize x)

private theorem smooth_normalize {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ NormedSpace.normalize x := by
  have hn : ContDiffAt ℝ ∞ (fun z : E => ‖z‖) x := contDiffAt_id.norm ℝ hx
  exact (hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

private theorem radial_cont {l : List (E →L[ℝ] E)} (hl : l.length ≤ 2)
    (ha : admissibleWord l) {x : E} (hx : x ≠ 0) :
    ContinuousAt (m.radial l) x := by
  have hn := (smooth_normalize hx).continuousAt
  have hlim : ContinuousAt (fun y => 4 * ‖NormedSpace.normalize y - NormedSpace.normalize x‖) x :=
    continuousAt_const.mul (hn.sub continuousAt_const).norm
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun y => 4 * ‖NormedSpace.normalize y - NormedSpace.normalize x‖) (𝓝 x) (𝓝 0) from ?_)
  · filter_upwards [eventually_ne_nhds hx] with y hy
    rw [dist_eq_norm]
    exact m.lip l hl ha _ _ (norm_normalize hy) (norm_normalize hx)
  · simpa only [sub_self, norm_zero, mul_zero] using hlim.tendsto

variable (A : ι → E →L[ℝ] E) (c : ι → E → E →L[ℝ] ℝ)

private def radialDerivative (l : List (E →L[ℝ] E)) (x : E) : E →L[ℝ] Q →L[ℝ] ℝ :=
  ∑ i, (c i x).smulRight (m.radial (A i :: l) x)

omit [Fintype ι] in
private theorem admissible_cons (hA : ∀ i, admissibleWord [A i]) {l : List (E →L[ℝ] E)}
    (ha : admissibleWord l) (i : ι) : admissibleWord (A i :: l) := by
  intro B hB
  rcases List.mem_cons.mp hB with rfl | h
  · exact hA i _ (List.mem_singleton_self _)
  · exact ha B h

variable (hA : ∀ i, admissibleWord [A i])
  (hframe : ∀ x : E, x ≠ 0 → ∀ v : E, fderiv ℝ NormedSpace.normalize x v =
    ∑ i, c i x v • A i (NormedSpace.normalize x))

include hA hframe in
private theorem radial_scalar {l : List (E →L[ℝ] E)}
    (hl : l.length ≤ 1) (ha : admissibleWord l) {x : E} (hx : x ≠ 0)
    {q : Q} {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ k : List (E →L[ℝ] E), k.length ≤ 3 → admissibleWord k →
      ∀ y, ‖y‖ = 1 → m.ev k y q = rotationWord k f y) :
    HasFDerivAt (fun y => m.radial l y q) ((m.radialDerivative A c l x).flip q) x := by
  have h₁ := (smooth_normalize hx).differentiableAt (by simp)
  have h₂ := (rotationWord_contDiff (k := 3) (hf.of_le (by simp)) l
    (m := 1) (by omega)).differentiable (by simp) (NormedSpace.normalize x)
  have hd := h₂.hasFDerivAt.comp x h₁.hasFDerivAt
  have hder : (m.radialDerivative A c l x).flip q =
      (fderiv ℝ (rotationWord l f) (NormedSpace.normalize x)).comp (fderiv ℝ NormedSpace.normalize x) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.flip_apply, radialDerivative, sum_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.comp_apply,
      hframe x hx v, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    unfold radial
    rw [he _ (by simp only [List.length_cons]; omega) (admissible_cons A hA ha i) _
      (norm_normalize hx)]
    rfl
  rw [hder]
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact he _ (by omega) ha _ (norm_normalize hy)

variable (hc : ∀ i, ∀ x ≠ 0, ContDiffAt ℝ ∞ (c i) x)

include hA hframe hc in
private theorem radial_smooth (k : ℕ) (l : List (E →L[ℝ] E))
    (hl : k + l.length ≤ 2) (ha : admissibleWord l) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ k (m.radial l) x := by
  induction k generalizing l x with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    refine ⟨{0}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds hx, fun y hy => ?_⟩
    exact (m.radial_cont (by omega) ha hy).continuousWithinAt
  | succ k ih =>
    have hd (y : E) (hy : y ≠ 0) : ContDiffAt ℝ k (m.radialDerivative A c l) y := by
      unfold radialDerivative
      apply ContDiffAt.sum
      intro i _
      have hb : ContDiffAt ℝ k (c i) y := (hc i y hy).of_le (by simp)
      exact hb.smulRight (ih (A i :: l) (by simp only [List.length_cons]; omega)
        (admissible_cons A hA ha i) hy)
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨m.radialDerivative A c l, ⟨{0}ᶜ,isClosed_singleton.isOpen_compl.mem_nhds hx,
      fun y hy => ?_⟩,hd x hx⟩
    apply hasFDerivAt_of_dense_eval m.dense (hd y hy).continuousAt
    filter_upwards [eventually_ne_nhds (show y ≠ 0 from hy)] with z hz
    rintro q ⟨f,hf,he⟩
    exact m.radial_scalar A c hA hframe (by omega) ha hz hf he

/-- The lower-order word evaluations are differentiable in operator norm.
On the unit sphere this evaluation has the same norm test and separates
the same elements as the original model. -/
theorem exists_sphere_model [FiniteDimensional ℝ E] (m : RotationModel E Q) :
    Nonempty (SphereModel E Q) := by
  obtain ⟨ι, _, A, c, ha, hc, hframe⟩ := exists_rotation_frame E
  let χ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let F : E → Q →L[ℝ] ℝ := fun x => (1 - χ x) • m.radial [] x
  have he (x : E) (hx : ‖x‖ = 1) : F x = m.ev [] x := by
    have hχ := χ.zero_of_le_dist (x := x)
      (by rw [dist_zero_right, hx]; change 1 / 2 ≤ (1 : ℝ); norm_num)
    simp only [F, radial, hχ, sub_zero, one_smul, normalize_eq_self_of_norm_eq_one hx]
  have hF : ContDiff ℝ 2 F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0 : Q →L[ℝ] ℝ))).congr_of_eventuallyEq
      filter_upwards [χ.eventuallyEq_one_of_mem_ball (mem_ball_self χ.rIn_pos)] with y hy
      change χ y = 1 at hy
      simp only [F, hy, sub_self, zero_smul]
    have hd : ContDiffAt ℝ 2 (m.radial []) x :=
      m.radial_smooth A c ha hframe hc 2 [] (by simp) (by simp [admissibleWord]) hx
    have hχ : ContDiffAt ℝ 2 (⇑χ) x := χ.contDiff.contDiffAt
    exact (contDiffAt_const.sub hχ).smul hd
  refine ⟨⟨F,hF,?_,?_,?_⟩⟩
  · intro q r h
    apply m.ext
    intro x hx
    rw [← he x hx]
    exact h x hx
  · intro f hf
    obtain ⟨q,hq⟩ := m.smooth f hf
    refine ⟨q,fun x hx => ?_⟩
    rw [he x hx,hq x hx]
  · intro q f hf hq
    apply m.norm q f hf
    intro x hx
    rw [← he x hx]
    exact hq x hx

end RotationModel
end FourDimensions.Internal
end
end
