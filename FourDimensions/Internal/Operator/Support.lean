module

public import FourDimensions.Internal.Operator.Matrix
public import FourDimensions.Statements.Criterion
public import FourDimensions.Statements.Project

/-! # The support function in §2

The admissible trace-one slice is compact and contains the quarter identity.
Subtracting this matrix leaves the normal space component of every support.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace FourDimensions.Internal

/-- The support function from (2.1). For trace-free W, `support_attained` identifies
its value with the maximum required in the criterion. -/
def supportMax (W : Submodule ℝ Sym) (M : Sym) := sSup (supportValues W M)

private def supports (W : Submodule ℝ Sym) : Set Sym :=
  {A | psd A ∧ tr A = 1 ∧ ∀ Z ∈ W, ⟪A, Z⟫ = 0}

private lemma supports_compact (W : Submodule ℝ Sym) : IsCompact (supports W) := by
  have hp : IsClosed {A : Sym | psd A} := by
    change IsClosed {A : Sym | ∀ v : Rn 4, 0 ≤ form A v v}
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun v => isClosed_le continuous_const (formCLM v v).continuous)
  have ht : IsClosed {A : Sym | tr A = 1} := isClosed_eq trCLM.continuous continuous_const
  have ho : IsClosed {A : Sym | ∀ Z ∈ W, ⟪A, Z⟫ = 0} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro Z
    exact isClosed_iInter (fun _ => isClosed_eq (continuous_id.inner continuous_const)
      continuous_const)
  apply (isCompact_closedBall (0 : Sym) 1).of_isClosed_subset (hp.inter (ht.inter ho))
  rintro A ⟨hA, htr, _⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (psd_norm_le_trace A hA).trans_eq htr

private lemma sym_smul_left (r : ℝ) (M N : Sym) : ⟪r • M, N⟫ = r * ⟪M, N⟫ :=
  real_inner_smul_left M N r

private lemma sym_smul_right (r : ℝ) (M N : Sym) : ⟪M, r • N⟫ = r * ⟪M, N⟫ :=
  real_inner_smul_right M N r

private lemma quarter_mem (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0) :
    (1 / 4 : ℝ) • identityMatrix ∈ supports W := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [form_smul, form_identity]
    positivity
  · rw [tr_smul, tr_identity]
    norm_num
  · intro Z hz
    rw [sym_smul_left, ← tr_inner, hw Z hz, mul_zero]

/-- The supremum of the support values is attained for every matrix. -/
theorem support_attained (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0) (M : Sym) :
    IsGreatest (supportValues W M) (supportMax W M) := by
  have hc : Continuous (fun A : Sym => ⟪A, M⟫) := continuous_id.inner continuous_const
  obtain ⟨A, ha, hmax⟩ := (supports_compact W).exists_isMaxOn
    ⟨_, quarter_mem W hw⟩ hc.continuousOn
  have hg : IsGreatest (supportValues W M) ⟪A, M⟫ := by
    refine ⟨⟨A, ha.1, ha.2.1, ha.2.2, rfl⟩, ?_⟩
    rintro _ ⟨D, hd, ht, ho, rfl⟩
    exact hmax (show D ∈ supports W from ⟨hd, ht, ho⟩)
  rw [supportMax, hg.csSup_eq]
  exact hg

/-- A matrix in the normal space is trace free. -/
theorem tr_normal (W : Submodule ℝ Sym) (X : ↥(normalSpace W)) : tr X = 0 := by
  rw [tr_inner]
  exact Submodule.inner_right_of_mem_orthogonal
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) X.property

/-- Matrices in the normal space pair trivially with translations in W. -/
theorem normal_orthogonal (W : Submodule ℝ Sym) (X : ↥(normalSpace W)) (Z : Sym)
    (hz : Z ∈ W) : ⟪X.val, Z⟫ = 0 :=
  Submodule.inner_left_of_mem_orthogonal (Submodule.mem_sup_right hz) X.property

/-- The projection annihilates every translation in W. -/
theorem project_kill (W : Submodule ℝ Sym) (Z : Sym) (hz : Z ∈ W) : project W Z = 0 := by
  rw [project, Submodule.orthogonalProjectionOnto_eq_zero_iff]
  exact Submodule.le_orthogonal_orthogonal _ (Submodule.mem_sup_right hz)

private lemma support_inner_split (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0)
    (A : Sym) (ht : tr A = 1) (ho : ∀ Z ∈ W, ⟪A, Z⟫ = 0) (M : Sym) :
    ⟪A, M⟫ = tr M / 4 + ⟪A, (project W M).val⟫ := by
  let D := A - (1 / 4 : ℝ) • identityMatrix
  have hd : D ∈ normalSpace W := by
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro X hX
    obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hX
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hY
    have h₁ : tr D = 0 := by
      dsimp only [D]
      rw [tr_sub, ht, tr_smul, tr_identity]
      norm_num
    have h₂ : ⟪D, Z⟫ = 0 := by
      dsimp only [D]
      rw [inner_sub_left, ho Z hZ, sym_smul_left, ← tr_inner, hw Z hZ,
        mul_zero, sub_zero]
    rw [inner_add_right, sym_smul_right, real_inner_comm identityMatrix,
      ← tr_inner, h₁, h₂, mul_zero, add_zero]
  have h : ⟪D, (project W M).val⟫ = ⟪D, M⟫ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := normalSpace W) ⟨D, hd⟩ M
  dsimp only [D] at h
  rw [inner_sub_left, inner_sub_left, sym_smul_left, sym_smul_left,
    ← tr_inner, ← tr_inner, tr_normal] at h
  linarith only [h]

/-- The exact trace and projected support decomposition of (2.1). -/
theorem support_decompose (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0) (M : Sym) :
    supportMax W M = tr M / 4 + supportMax W (project W M) := by
  have h := support_attained W hw M
  have hp := support_attained W hw (project W M)
  apply le_antisymm
  · obtain ⟨A, ha, ht, ho, he⟩ := h.1
    rw [← he, support_inner_split W hw A ht ho M]
    exact add_le_add_right (hp.2 ⟨A, ha, ht, ho, rfl⟩) _
  · obtain ⟨A, ha, ht, ho, he⟩ := hp.1
    rw [← he, ← support_inner_split W hw A ht ho M]
    exact h.2 ⟨A, ha, ht, ho, rfl⟩

/-- The support function vanishes at the origin. -/
theorem support_zero (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0) :
    supportMax W 0 = 0 := by
  obtain ⟨A, _, _, _, he⟩ := (support_attained W hw 0).1
  rw [← he, inner_zero_right]

/-- The support function is dominated by the Frobenius norm. -/
theorem support_upper (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0) (M : Sym) :
    supportMax W M ≤ ‖M‖ := by
  obtain ⟨A, ha, ht, _, he⟩ := (support_attained W hw M).1
  rw [← he]
  calc
    ⟪A, M⟫ ≤ ‖A‖ * ‖M‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ 1 * ‖M‖ := mul_le_mul_of_nonneg_right ((psd_norm_le_trace A ha).trans_eq ht)
      (norm_nonneg _)
    _ = ‖M‖ := one_mul _

/-- Testing against a translated and scaled normal matrix gives the lower bound. -/
theorem support_lower (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0) (X : ↥(normalSpace W)) :
    ‖X‖ / 4 ≤ supportMax W X := by
  by_cases hx : X = 0
  · have hxnorm : ‖X‖ = 0 := norm_eq_zero.mpr hx
    have hxval : X.val = (0 : Sym) := congrArg Subtype.val hx
    rw [hxnorm, zero_div, hxval, support_zero W hw]
  have hp : 0 < ‖X‖ := norm_pos_iff.mpr hx
  let A : Sym := (1 / 4 : ℝ) • (identityMatrix + ‖X‖⁻¹ • X.val)
  have ha : psd A := by
    intro v
    dsimp only [A]
    rw [form_smul, form_add, form_identity, form_smul]
    apply mul_nonneg (by norm_num)
    rw [inv_mul_eq_div, ← neg_le_iff_add_nonneg, ← neg_div, div_le_iff₀ hp]
    have hb := (abs_le.mp (form_bound X.val v)).1
    rw [Submodule.norm_coe] at hb
    linarith only [hb]
  have ht : tr A = 1 := by
    dsimp only [A]
    rw [tr_smul, tr_add, tr_identity, tr_smul, tr_normal, mul_zero, add_zero]
    norm_num
  have ho (Z : Sym) (hz : Z ∈ W) : ⟪A, Z⟫ = 0 := by
    dsimp only [A]
    rw [sym_smul_left, inner_add_left, ← tr_inner, hw Z hz,
      sym_smul_left, normal_orthogonal W X Z hz, mul_zero, add_zero, mul_zero]
  have he : ⟪A, X.val⟫ = ‖X‖ / 4 := by
    dsimp only [A]
    rw [sym_smul_left, inner_add_left, ← tr_inner, tr_normal, sym_smul_left,
      real_inner_self_eq_norm_sq, Submodule.norm_coe, sq, inv_mul_cancel_left₀ hp.ne']
    ring
  exact (support_attained W hw X).2 ⟨A, ha, ht, ho, he⟩

/-- Subadditivity uses a single maximizing matrix for the sum. -/
theorem support_add_le (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0) (M N : Sym) :
    supportMax W (M + N) ≤ supportMax W M + supportMax W N := by
  obtain ⟨A, ha, ht, ho, he⟩ := (support_attained W hw (M + N)).1
  rw [← he, inner_add_right]
  exact add_le_add ((support_attained W hw M).2 ⟨A, ha, ht, ho, rfl⟩)
    ((support_attained W hw N).2 ⟨A, ha, ht, ho, rfl⟩)

/-- Positive homogeneity, including the zero scalar. -/
theorem support_smul (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0)
    (r : ℝ) (hr : 0 ≤ r) (M : Sym) : supportMax W (r • M) = r * supportMax W M := by
  have h := support_attained W hw M
  have hs := support_attained W hw (r • M)
  apply le_antisymm
  · obtain ⟨A, ha, ht, ho, he⟩ := hs.1
    rw [← he, sym_smul_right]
    exact mul_le_mul_of_nonneg_left (h.2 ⟨A, ha, ht, ho, rfl⟩) hr
  · obtain ⟨A, ha, ht, ho, he⟩ := h.1
    rw [← he, ← sym_smul_right]
    exact hs.2 ⟨A, ha, ht, ho, rfl⟩

/-- The two support estimates on positive semidefinite increments in §2. -/
theorem support_psd (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0) (N : Sym)
    (hn : psd N) : supportMax W (-N) ≤ 0 ∧ supportMax W N ≤ tr N := by
  refine ⟨?_, (support_upper W hw N).trans (psd_norm_le_trace N hn)⟩
  obtain ⟨A, ha, _, _, he⟩ := (support_attained W hw (-N)).1
  rw [← he, inner_neg_right]
  exact neg_nonpos.mpr (psd_inner A N ha hn)

end FourDimensions.Internal
end
end
