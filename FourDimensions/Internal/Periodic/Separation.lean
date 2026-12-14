module

public import FourDimensions.Internal.Periodic.Proof
public import FourDimensions.Internal.Periodic.Signs
public import FourDimensions.Internal.Periodic.Image
public import FourDimensions.Internal.Operator.Support

/-! # Separation of the periodic Hessian image in §5

Rank-one supports convert unit test inequalities into bounds for the support
function. The two-point bounds survive projection by cancellation of the trace
in the two opposite differences. The criterion uses the metric on the image.
-/

public section
noncomputable section
set_option autoImplicit false
namespace FourDimensions.Internal

/-- A rank-one test is admissible when its unit vector is null for every form in W. -/
theorem form_le_support {W : Submodule ℝ Sym} (hw : ∀ Z ∈ W, tr Z = 0)
    (M : Sym) (v : Rn 4) (hv : ‖v‖ = 1) (hz : ∀ Z ∈ W, form Z v v = 0) :
    form M v v ≤ supportMax W M := by
  apply (support_attained W hw M).2
  refine ⟨dyad v, psd_dyad v, ?_, ?_, ?_⟩
  · rw [tr_dyad, hv, one_pow]
  · intro Z hZ
    rw [real_inner_comm, inner_dyad, hz Z hZ]
  · rw [real_inner_comm, inner_dyad]

/-- For W = 0 every unit vector gives an admissible rank-one test. -/
theorem form_le_support_bot (M : Sym) (v : Rn 4) (hv : ‖v‖ = 1) :
    form M v v ≤ supportMax ⊥ M := by
  apply form_le_support _ M v hv
  · intro Z hZ
    rw [Submodule.mem_bot] at hZ
    rw [hZ, form_zero]
  · intro Z hZ
    rw [Submodule.mem_bot] at hZ
    rw [hZ, tr_zero]

/-- Symmetry of the pulled-back phase and projective distance. -/
theorem periodicDist_comm (ε : ℝ) (x y : Punctured) :
    periodicDist ε x y = periodicDist ε y x := by
  rw [periodicDist, periodicDist, phaseDist, phaseDist, dist_comm, projectiveDist,
    projectiveDist, norm_sub_rev, add_comm (periodicDir x).val]

private lemma image_form (a : Param) {ε : ℝ} (he : 0 < ε) (x : Punctured) (v : Rn 4) :
    form (periodicImage a ε x) v v = phaseH a ε (periodicArg ε x) (periodicDir x).val v := by
  rw [← periodicLift_form, periodicLift, periodic_rep he]
  rfl

/-- For a common small frequency the periodic Hessians satisfy the pairwise
lower bound and the two strict single-point inequalities of Proposition 2.1. -/
theorem periodic_separated (a : Param) {c : ℝ} (hc : 0 < c) (h : HessianEstimate a c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∃ C : ℝ, 0 < C ∧ ∀ x y : Punctured, C * periodicDist ε x y ≤
        supportMax ⊥ (periodicImage a ε x - periodicImage a ε y)) ∧
      ∀ x : Punctured, 0 < supportMax ⊥ (periodicImage a ε x) ∧
        0 < supportMax ⊥ (-periodicImage a ε x) := by
  obtain ⟨δ, C, hδ, hC, hl⟩ := periodic_lower_bound a hc h
  obtain ⟨η, hη, hs⟩ := phaseH_signs a
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro ε he hε
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hε
  refine ⟨⟨C, hC, ?_⟩, ?_⟩
  · intro x y
    obtain ⟨v, hv, hv'⟩ := hl ε he h₁ (periodicArg ε x) (periodicArg ε y)
      (periodicDir x) (periodicDir y)
    apply le_trans _ (form_le_support_bot _ v hv)
    rw [form_sub, image_form a he, image_form a he]
    exact hv'
  · intro x
    obtain ⟨⟨u, hu, hp⟩, ⟨v, hv, hn⟩⟩ := hs ε he h₂ (periodicArg ε x) (periodicDir x)
    constructor
    · apply lt_of_lt_of_le _ (form_le_support_bot _ u hu)
      rwa [image_form a he]
    · apply lt_of_lt_of_le _ (form_le_support_bot _ v hv)
      rwa [form_neg, image_form a he, neg_pos]

variable {X : Type*} {d : X → X → ℝ} {H : X → Sym} {W : Submodule ℝ Sym}

/-- Pass to the range with its induced matrix metric. The upper bound on
matrix differences converts the given lower bound into the metric criterion. -/
theorem criterion_range (hw : ∀ Z ∈ W, tr Z = 0)
    (hL : ∃ L : ℝ, 0 < L ∧ ∀ x y, ‖H x - H y‖ ≤ L * d x y)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ x y, C * d x y ≤ supportMax W (H x - H y))
    (hs : ∀ x, 0 < supportMax W (H x) ∧ 0 < supportMax W (-H x)) :
    criterion W (fun x : ↥(Set.range H) => x.val) := by
  obtain ⟨L, hL, hu⟩ := hL
  obtain ⟨C, hC, hl⟩ := hb
  refine ⟨C / L, div_pos hC hL, ?_, ?_⟩
  · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    refine ⟨_, support_attained W hw (H x - H y), ?_⟩
    change C / L * dist (H x) (H y) ≤ _
    rw [dist_eq_norm]
    apply (mul_le_mul_of_nonneg_left (hu x y) (div_pos hC hL).le).trans
    rw [← mul_assoc, div_mul_cancel₀ _ hL.ne']
    exact hl x y
  · rintro ⟨_, x, rfl⟩
    exact ⟨_, _, support_attained W hw (H x), (hs x).1,
      support_attained W hw (-H x), (hs x).2⟩

/-- Lower bounds in both orders cancel the scalar trace contribution,
giving the same lower bound on the norm of the projected difference. -/
theorem projected_lower (hw : ∀ Z ∈ W, tr Z = 0) (hd : ∀ x y, d x y = d y x)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ x y, C * d x y ≤ supportMax W (H x - H y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, C * d x y ≤ ‖project W (H x) - project W (H y)‖ := by
  obtain ⟨C, hC, hl⟩ := hb
  have he (x y : X) : C * d x y ≤ (tr (H x) - tr (H y)) / 4 +
      ‖project W (H x) - project W (H y)‖ := by
    apply (hl x y).trans
    rw [support_decompose W hw, tr_sub, map_sub]
    exact add_le_add_right (support_upper W hw _) _
  refine ⟨C, hC, fun x y => ?_⟩
  have hr := he y x
  rw [hd y x] at hr
  have hn : ‖project W (H y) - project W (H x)‖ = ‖project W (H x) - project W (H y)‖ :=
    norm_sub_rev _ _
  rw [hn] at hr
  linarith only [hr, he x y]

end FourDimensions.Internal
end
end
