module

public import FourDimensions.Statements.Criterion
public import FourDimensions.Statements.Project
public import FourDimensions.Statements.Elliptic

/-! # Symmetric matrix estimates for the support function in §2

The Frobenius pairing is the entrywise sum on the symmetric subspace.
The Schur product theorem gives its nonnegativity on the positive cone.
Testing against the difference between a scalar identity and the matrix
itself then bounds the Frobenius norm by the trace.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped RealInnerProductSpace
namespace FourDimensions.Internal

/-- Frobenius pairing in the coordinates of the symmetric subspace. -/
theorem inner_entries (M N : Sym) :
    ⟪M, N⟫ = ∑ i : Fin 4, ∑ j : Fin 4, M.val (i,j) * N.val (i,j) := by
  change ⟪M.val, N.val⟫ = _
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Real.inner_apply]

/-- Trace is pairing against the identity. -/
theorem tr_inner (M : Sym) : tr M = ⟪identityMatrix, M⟫ := by
  rw [inner_entries]
  simp [tr, identityMatrix]

theorem tr_identity : tr identityMatrix = 4 := by
  norm_num [tr, identityMatrix]

theorem tr_add (M N : Sym) : tr (M + N) = tr M + tr N := by
  simp only [tr_inner, inner_add_right]

theorem tr_sub (M N : Sym) : tr (M - N) = tr M - tr N := by
  simp only [tr_inner, inner_sub_right]

theorem tr_neg (M : Sym) : tr (-M) = -tr M := by
  simp only [tr_inner, inner_neg_right]

theorem tr_zero : tr 0 = 0 := by
  rw [tr_inner, inner_zero_right]

theorem tr_smul (r : ℝ) (M : Sym) : tr (r • M) = r * tr M := by
  rw [tr_inner, tr_inner]
  exact real_inner_smul_right identityMatrix M r

/-- The trace as a continuous linear map. -/
def trCLM : Sym →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := tr
      map_add' := tr_add
      map_smul' := tr_smul }

theorem form_add (M N : Sym) (v w : Rn 4) :
    form (M + N) v w = form M v w + form N v w := by
  simp only [form, Submodule.coe_add, PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem form_sub (M N : Sym) (v w : Rn 4) :
    form (M - N) v w = form M v w - form N v w := by
  simp only [form, Submodule.coe_sub, PiLp.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem form_neg (M : Sym) (v w : Rn 4) : form (-M) v w = -form M v w := by
  simp only [form, Submodule.coe_neg, PiLp.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]

theorem form_zero (v w : Rn 4) : form 0 v w = 0 := by
  simp [form]

theorem form_smul (r : ℝ) (M : Sym) (v w : Rn 4) :
    form (r • M) v w = r * form M v w := by
  simp only [form, Submodule.coe_smul_of_tower, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Evaluation on a pair of vectors as a continuous linear function of the matrix. -/
def formCLM (v w : Rn 4) : Sym →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun M := form M v w
      map_add' M N := form_add M N v w
      map_smul' r M := form_smul r M v w }

/-- Symmetric rank-one test matrix, also defined for the zero vector. -/
def dyad (v : Rn 4) : Sym :=
  ⟨WithLp.toLp 2 (fun ij => v ij.1 * v ij.2), fun i j => mul_comm (v i) (v j)⟩

theorem inner_dyad (M : Sym) (v : Rn 4) : ⟪M, dyad v⟫ = form M v v := by
  rw [inner_entries, form]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change M.val (i,j) * (v i * v j) = v i * M.val (i,j) * v j
  ring

theorem tr_dyad (v : Rn 4) : tr (dyad v) = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [tr, dyad, WithLp.ofLp_toLp, sq]

theorem form_identity (v : Rn 4) : form identityMatrix v v = ‖v‖ ^ 2 := by
  rw [← inner_dyad, ← tr_inner, tr_dyad]

theorem form_dyad (v w : Rn 4) : form (dyad v) w w = ⟪v, w⟫ ^ 2 := by
  rw [form, PiLp.inner_apply, sq, Finset.sum_mul_sum]
  simp only [Real.inner_apply, dyad, WithLp.ofLp_toLp]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem psd_dyad (v : Rn 4) : psd (dyad v) := by
  intro w
  rw [form_dyad]
  exact sq_nonneg _

theorem norm_dyad (v : Rn 4) : ‖dyad v‖ = ‖v‖ ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_dyad, form_dyad, real_inner_self_eq_norm_sq]

/-- The quadratic form is bounded by the Frobenius norm on the unit sphere. -/
theorem form_bound (M : Sym) (v : Rn 4) : |form M v v| ≤ ‖M‖ * ‖v‖ ^ 2 := by
  rw [← inner_dyad, ← norm_dyad]
  exact abs_real_inner_le_norm M (dyad v)

theorem psd_identity : psd identityMatrix := by
  intro v
  rw [form_identity]
  exact sq_nonneg _

private lemma psd_entries (M : Sym) (hM : psd M) :
    (Matrix.of fun i j : Fin 4 => M.val (i,j)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    exact M.property j i
  · intro x
    simpa only [form, WithLp.ofLp_toLp, star_trivial, dotProduct, Matrix.mulVec,
      Matrix.of_apply, Finset.mul_sum, mul_assoc] using hM (WithLp.toLp 2 x)

/-- The Schur product applied to the all-ones vector computes the matrix pairing. -/
theorem psd_inner (M N : Sym) (hM : psd M) (hN : psd N) : 0 ≤ ⟪M, N⟫ := by
  rw [inner_entries]
  have h := (psd_entries M hM).hadamard (psd_entries N hN)
  simpa only [star_trivial, dotProduct, Matrix.mulVec, Matrix.hadamard_apply,
    Matrix.of_apply, one_mul, mul_one] using h.dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))

theorem tr_nonneg (M : Sym) (hM : psd M) : 0 ≤ tr M := by
  rw [tr_inner]
  exact psd_inner _ M psd_identity hM

/-- The positive cone lies in the region where the trace dominates the norm. -/
theorem psd_norm_le_trace (M : Sym) (hM : psd M) : ‖M‖ ≤ tr M := by
  by_cases h : M = 0
  · rw [h, norm_zero, tr_zero]
  have hB : psd (‖M‖ • identityMatrix - M) := by
    intro v
    rw [form_sub, form_smul, form_identity]
    exact sub_nonneg.mpr (le_trans (le_abs_self _) (form_bound M v))
  have hp := psd_inner _ M hB hM
  have he : ⟪‖M‖ • identityMatrix, M⟫ = ‖M‖ * ⟪identityMatrix, M⟫ :=
    real_inner_smul_left identityMatrix M ‖M‖
  rw [inner_sub_left, he, ← tr_inner, real_inner_self_eq_norm_sq, sq] at hp
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h)).mp (sub_nonneg.mp hp)

end FourDimensions.Internal
end
end
