module

public import FourDimensions.Internal.Estimate.HessianConvention
public import FourDimensions.Internal.Operator.Matrix

/-! # Smooth dependence of the real Hessian matrix

The symmetric part of a continuous bilinear form depends linearly on
the form. At C² points no symmetrization is needed, and this construction
recovers the matrix characterized by the Hessian relation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

/-- Matrix of the symmetric part in the standard real basis. -/
def symmSecond : (Rn 4 →L[ℝ] Rn 4 →L[ℝ] ℝ) →L[ℝ] Sym :=
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let A : (Rn 4 →L[ℝ] Rn 4 →L[ℝ] ℝ) →ₗ[ℝ] Sym :=
    { toFun := fun D => ⟨WithLp.toLp 2 (fun ij =>
        (D (e ij.1) (e ij.2) + D (e ij.2) (e ij.1)) / 2), fun i j => by
          change (_ + _) / 2 = (_ + _) / 2
          rw [add_comm]⟩
      map_add' := by
        intro D D'
        apply Subtype.ext
        apply PiLp.ext
        intro ij
        simp only [add_apply, Submodule.coe_add, PiLp.add_apply]
        ring
      map_smul' := by
        intro c D
        apply Subtype.ext
        apply PiLp.ext
        intro ij
        simp only [smul_apply, smul_eq_mul, Submodule.coe_smul_of_tower,
          PiLp.smul_apply, RingHom.id_apply]
        ring }
  ⟨A, by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 × Fin 4 => ℝ)).comp
    apply continuous_pi
    intro ij
    exact (((continuous_id.clm_apply continuous_const).clm_apply continuous_const).add
      ((continuous_id.clm_apply continuous_const).clm_apply continuous_const)).div_const _⟩

/-- Coordinate Hessian as a symmetric matrix for use in smooth families. -/
def hessMatrix (f : Rn 4 → ℝ) (x : Rn 4) : Sym :=
  symmSecond (fderiv ℝ (fderiv ℝ f) x)

theorem form_basis (M : Sym) (i j : Fin 4) :
    form M (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j) =
      M.val (i, j) := by
  simp [form, EuclideanSpace.basisFun_apply]

theorem hessMatrix_eq_of_has_hessian {f : Rn 4 → ℝ} {x : Rn 4} {M : Sym}
    (h : has_hessian f x M) : hessMatrix f x = M := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  apply Subtype.ext
  apply PiLp.ext
  rintro ⟨i, j⟩
  change (fderiv ℝ (fderiv ℝ f) x (e i) (e j) + fderiv ℝ (fderiv ℝ f) x (e j) (e i)) / 2 =
    M.val (i, j)
  rw [h.2.2, h.2.2, form_basis, form_basis, M.property j i]
  ring

theorem hessMatrix_spec {f : Rn 4 → ℝ} {x : Rn 4} (h : ContDiffAt ℝ 2 f x) :
    has_hessian f x (hessMatrix f x) := by
  obtain ⟨M, hM⟩ := matrix_of_C2 h
  rw [hessMatrix_eq_of_has_hessian hM]
  exact hM

theorem hessMatrix_smooth {n : WithTop ℕ∞} {f : Rn 4 → ℝ} {x : Rn 4}
    (h : ContDiffAt ℝ (n + 2) f x) : ContDiffAt ℝ n (hessMatrix f) x := by
  have h' := h.fderiv_right (m := n + 1) (by rw [add_assoc, one_add_one_eq_two])
  exact symmSecond.contDiff.contDiffAt.comp x (h'.fderiv_right le_rfl)

theorem hessMatrix_neg (f : Rn 4 → ℝ) (x : Rn 4) :
    hessMatrix (-f) x = -hessMatrix f x := by
  have he : fderiv ℝ (-f) = -fderiv ℝ f := by ext y : 1; exact fderiv_neg
  rw [hessMatrix, hessMatrix, he, fderiv_neg]
  exact map_neg symmSecond _

theorem hessMatrix_add {f g : Rn 4 → ℝ} {x : Rn 4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    hessMatrix (f + g) x = hessMatrix f x + hessMatrix g x := by
  have he : fderiv ℝ (f + g) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hy hz
    exact fderiv_add (hy.differentiableAt (by simp)) (hz.differentiableAt (by simp))
  rw [hessMatrix, he.fderiv_eq, fderiv_add (hessMatrix_spec hf).2.1 (hessMatrix_spec hg).2.1,
    map_add]
  rfl

theorem hessMatrix_add_linear {f : Rn 4 → ℝ} {x : Rn 4}
    (hf : ContDiffAt ℝ 2 f x) (l : Rn 4 →L[ℝ] ℝ) :
    hessMatrix (f + ⇑l) x = hessMatrix f x := by
  have he : fderiv ℝ (⇑l) = fun _ => l := by
    funext y
    exact l.hasFDerivAt.fderiv
  have hl : hessMatrix (⇑l) x = 0 := by
    rw [hessMatrix, he, fderiv_const_apply]
    exact map_zero symmSecond
  rw [hessMatrix_add hf l.contDiff.contDiffAt, hl, add_zero]

end FourDimensions.Internal

end
end
