module

public import FourDimensions.Statements.HasHessian
public import FourDimensions.Internal.Geometry.Lines

/-! # Coordinate and directional Hessians for Proposition 3.1

The matrix in the original real coordinates represents the full second Fréchet
derivative. Its diagonal evaluations transform by restriction to affine lines.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology

namespace FourDimensions.Internal

/-- Evaluation of the real Hessian on a repeated vector. -/
def diagH (f : Rn 4 → ℝ) (x v : Rn 4) : ℝ := fderiv ℝ (fderiv ℝ f) x v v

/-- The second Fréchet derivative of a C² function gives a symmetric matrix
in the original real coordinates, satisfying the Hessian relation. -/
theorem matrix_of_C2 {f : Rn 4 → ℝ} {x : Rn 4} (hf : ContDiffAt ℝ 2 f x) :
    ∃ M : Sym, has_hessian f x M := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let D := fderiv ℝ (fderiv ℝ f) x
  let M : Sym := ⟨WithLp.toLp 2 (fun ij => D (e ij.1) (e ij.2)),
    fun i j => hf.isSymmSndFDerivAt (by simp) (e i) (e j)⟩
  refine ⟨M, ?_, (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one, ?_⟩
  · filter_upwards [hf.eventually (by simp)] with y hy
    exact hy.differentiableAt (by simp)
  · intro v w
    have expand (u : Rn 4) : (∑ i, u i • e i) = u := e.sum_repr u
    calc
      _ = D (∑ i, v i • e i) (∑ j, w j • e j) := by rw [expand, expand]
      _ = form M v w := by
        rw [map_sum D, sum_apply, form]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul D, smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul, smul_eq_mul]
        change v i * (w j * D (e i) (e j)) = v i * D (e i) (e j) * w j
        ring

/-- Linear changes of variables transport both arguments of the Hessian. -/
theorem diagH_comp {f : Rn 4 → ℝ} (T : Rn 4 →L[ℝ] Rn 4) (x v : Rn 4)
    (hf : ContDiffAt ℝ 2 f (T x)) : diagH (f ∘ T) x v = diagH f (T x) (T v) := by
  rw [diagH, diagH, hessian_on_line _ _ _ (hf.comp x T.contDiff.contDiffAt),
    hessian_on_line _ _ _ hf]
  simp only [Function.comp_apply, map_add, map_smul]

/-- Linearity of diagonal Hessians in the scalar function at a C² point. -/
theorem diagH_linear {f g : Rn 4 → ℝ} {x : Rn 4} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (a b : ℝ) (v : Rn 4) :
    diagH (fun y => a * f y + b * g y) x v = a * diagH f x v + b * diagH g x v := by
  have eq : fderiv ℝ (a • f + b • g) =ᶠ[𝓝 x]
      a • fderiv ℝ f + b • fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hy hz
    have df := hy.differentiableAt (by simp)
    have dg := hz.differentiableAt (by simp)
    rw [fderiv_add (df.const_smul a) (dg.const_smul b), fderiv_const_smul df,
      fderiv_const_smul dg]
    rfl
  have df := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have dg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  change fderiv ℝ (fderiv ℝ (a • f + b • g)) x v v = _
  rw [eq.fderiv_eq, fderiv_add (df.const_smul a) (dg.const_smul b),
    fderiv_const_smul df, fderiv_const_smul dg]
  rfl

end FourDimensions.Internal
end
end
