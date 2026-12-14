module

public import FourDimensions.Statements.Rn

/-! # Euclidean frames for positive principal symbols -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix
open scoped MatrixOrder

namespace FourDimensions.Internal

variable {n : ℕ}

/-- Only the symmetric part of the principal array acts on Hessians. -/
private theorem symmetrize_contraction (a b : Fin n → Fin n → ℝ)
    (h : ∀ i j, b i j = b j i) :
    (∑ i, ∑ j, a i j * b i j) =
      ∑ i, ∑ j, ((a i j + a j i) / 2) * b i j := by
  have he : (∑ i, ∑ j, a j i * b i j) = ∑ i, ∑ j, a i j * b i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h j i]
  simp only [div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib,he]
  ring

private theorem posDef_symmetric_part (a : Fin n → Fin n → ℝ)
    (ha : ∀ ζ : Rn n, ζ ≠ 0 → 0 < ∑ i, ∑ j, (ζ i * ζ j) * a i j) :
    (Matrix.of (fun i j => (a i j + a j i) / 2)).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext ?_),?_⟩
  · intro i j
    simp only [Matrix.of_apply,add_comm]
  intro x hx
  let ζ : Rn n := WithLp.toLp 2 x
  have hζ : ζ ≠ 0 := by
    intro h
    apply hx
    exact congrArg WithLp.ofLp h
  have hp := ha ζ hζ
  refine hp.trans_eq ?_
  calc
    _ = ∑ i, ∑ j, a i j * (x i * x j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        mul_comm (x i * x j) (a i j)
    _ = _ := by
      rw [symmetrize_contraction a (fun i j => x i * x j) (fun i j => mul_comm _ _)]
      simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Matrix.of_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Square root factorization of a real positive definite matrix. -/
private theorem gram_factor {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.PosDef) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, IsUnit M.det ∧
      ∀ i j, A i j = ∑ k, M i k * M j k := by
  let M := CFC.sqrt A
  have he : M * M = A := CFC.sqrt_mul_sqrt_self A ha.posSemidef.nonneg
  have hs : M.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (CFC.sqrt_nonneg A).posSemidef.isHermitian
  refine ⟨M,?_,?_⟩
  · have hd : IsUnit (M.det * M.det) := by
      rw [← Matrix.det_mul,he]
      exact (Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hd.ne_zero)
  intro i j
  rw [← he,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [hs.apply j k]

private theorem matrix_column_form (M : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin n → Rn n) (B : Rn n →L[ℝ] Rn n →L[ℝ] ℝ) :
    (∑ i, ∑ j, (∑ k, M i k * M j k) * B (e i) (e j)) =
      ∑ k, B (∑ i, M i k • e i) (∑ j, M j k • e j) := by
  have hf (k : Fin n) : B (∑ i, M i k • e i) (∑ j, M j k • e j) =
      ∑ i, ∑ j, M i k * M j k * B (e i) (e j) := by
    rw [map_sum B,_root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul B, _root_.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  simp_rw [hf,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- A single invertible frame reduces a constant positive principal
symbol to the Euclidean Laplacian on every symmetric Hessian. The
supplied coefficients need not be symmetric. -/
theorem elliptic_frame (a : Fin n → Fin n → ℝ)
    (ha : ∀ ζ : Rn n, ζ ≠ 0 → 0 < ∑ i, ∑ j, (ζ i * ζ j) * a i j) :
    ∃ T : Rn n ≃L[ℝ] Rn n, ∀ B : Rn n →L[ℝ] Rn n →L[ℝ] ℝ,
      (∀ x y, B x y = B y x) →
      (∑ i, ∑ j, a i j * B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =
        ∑ k, B (T (EuclideanSpace.single k (1 : ℝ))) (T (EuclideanSpace.single k (1 : ℝ))) := by
  obtain ⟨M,hM,hgram⟩ := gram_factor (posDef_symmetric_part a ha)
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let T := (Matrix.toLinearEquiv b M hM).toContinuousLinearEquiv
  let e (k : Fin n) := EuclideanSpace.single k (1 : ℝ)
  have hb (i : Fin n) : b i = e i := EuclideanSpace.basisFun_apply _ _ i
  have he (k : Fin n) : T (e k) = ∑ i, M i k • e i := by
    change (Matrix.toLinearEquiv b M hM) (e k) = _
    simp only [← hb,Matrix.toLinearEquiv_apply, Matrix.toLin_self]
  refine ⟨T,fun B hB => ?_⟩
  change (∑ i, ∑ j, a i j * B (e i) (e j)) = ∑ k, B (T (e k)) (T (e k))
  rw [symmetrize_contraction a (fun i j => B (e i) (e j)) (fun i j => hB _ _)]
  simp only [Matrix.of_apply] at hgram
  simp_rw [he,hgram]
  exact matrix_column_form M e B

end FourDimensions.Internal
end
end
