module

public import FourDimensions.Internal.Stage.ChainCoordinates
public import FourDimensions.Internal.Viscosity.Matrix

/-! # Smooth coefficient matrices in the weighted pullback Hessian

The coefficient of each first chart derivative includes both the
mixed product term and the curvature of the coordinate map. The
coefficient of each second chart derivative uses a symmetric product
of two pulled-back coordinate covectors.
-/

public section
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace FourDimensions.Internal

/-- Symmetrization leaves diagonal evaluations unchanged. -/
theorem form_symmSecond (B : Rn 4 →L[ℝ] Rn 4 →L[ℝ] ℝ) (w : Rn 4) :
    form (symmSecond B) w w = B w w := by
  let C := (1 / 2 : ℝ) • (B + B.flip)
  have hC (i j : Fin 4) : (symmSecond B).val (i,j) =
      C (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    change (B (e i) (e j) + B (e j) (e i)) / 2 = _
    simp only [C,e,EuclideanSpace.basisFun_apply,smul_apply,add_apply,
      ContinuousLinearMap.flip_apply,smul_eq_mul]
    ring
  have hw : C w w = B w w := by
    simp only [C,smul_apply,add_apply,ContinuousLinearMap.flip_apply,smul_eq_mul]
    ring
  rw [← hw, ← sum_single_bilinear C w]
  unfold form
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hC, mul_comm (w i), mul_assoc]

private theorem smooth_outer {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Rn 4 → U →L[ℝ] ℝ} {B : Rn 4 → V}
    {x : Rn 4} (hA : ContDiffAt ℝ ∞ A x) (hB : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (fun y => (A y).smulRight (B y)) x := by
  let S := ContinuousLinearMap.smulRightL ℝ U V
  have hs : ContDiffAt ℝ ∞ (fun y => S (A y)) x :=
    (@ContinuousLinearMap.contDiff ℝ (U →L[ℝ] ℝ) (V →L[ℝ] U →L[ℝ] V)
      _ inferInstance inferInstance inferInstance inferInstance ∞ S).contDiffAt.comp x hA
  exact hs.clm_apply hB

private theorem smooth_scale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : Rn 4 → ℝ} {f : Rn 4 → V} {x : Rn 4}
    (hr : ContDiffAt ℝ ∞ r x) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => r y • f y) x := hr.smul hf

/-- Use one family of smooth matrices for both the chart formula and
the symbol calculation. No assumption on the rank of φ is needed here. -/
theorem local_matrices {n : ℕ} (φ : Rn 4 → Rn n) (r : Rn 4 → ℝ) :
    ∃ (d : Fin n → Rn 4 → Sym) (a : Fin n → Fin n → Rn 4 → Sym),
      ∀ x : Rn 4, ContDiffAt ℝ ∞ φ x → ContDiffAt ℝ ∞ r x →
        (∀ i, ContDiffAt ℝ ∞ (d i) x) ∧ (∀ i j, ContDiffAt ℝ ∞ (a i j) x) ∧
        (∀ i w, form (d i x) w w = ((2 * fderiv ℝ r x w) • fderiv ℝ φ x w +
          r x • fderiv ℝ (fderiv ℝ φ) x w w) i) ∧
        ∀ i j w, form (a i j x) w w = r x * (fderiv ℝ φ x w i * fderiv ℝ φ x w j) := by
  let π : Fin n → Rn n →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let D := fun i x => (π i).comp (fderiv ℝ φ x)
  let S := fun i => ContinuousLinearMap.compL ℝ (Rn 4) (Rn n) ℝ (π i)
  let DD := fun i x => (S i).comp (fderiv ℝ (fderiv ℝ φ) x)
  let d := fun i x => symmSecond
    (((2 : ℝ) • fderiv ℝ r x).smulRight (D i x) + r x • DD i x)
  let a := fun i j x => symmSecond (r x • (D i x).smulRight (D j x))
  refine ⟨d,a,?_⟩
  intro x hφ hr
  have hDφ : ContDiffAt ℝ ∞ (fderiv ℝ φ) x := hφ.fderiv_right (by simp)
  have hDr : ContDiffAt ℝ ∞ (fderiv ℝ r) x := hr.fderiv_right (by simp)
  have hD (i) : ContDiffAt ℝ ∞ (D i) x := (contDiffAt_const (c := π i)).clm_comp hDφ
  have hDD (i) : ContDiffAt ℝ ∞ (DD i) x :=
    (contDiffAt_const (c := S i)).clm_comp (hDφ.fderiv_right (by simp))
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have ht := smooth_outer ((contDiffAt_const (c := (2 : ℝ))).smul hDr) (hD i)
    exact symmSecond.contDiff.contDiffAt.comp x (ht.add (smooth_scale hr (hDD i)))
  · intro i j
    exact symmSecond.contDiff.contDiffAt.comp x (smooth_scale hr (smooth_outer (hD i) (hD j)))
  · intro i w
    unfold d
    rw [form_symmSecond]
    simp only [D, DD, S, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      PiLp.add_apply, PiLp.smul_apply]
    rfl
  · intro i j w
    unfold a
    rw [form_symmSecond]
    simp only [D, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply]
    rfl

end FourDimensions.Internal
end
end
