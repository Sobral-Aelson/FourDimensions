module

public import FourDimensions.Internal.Stage.RotationModel
public import Mathlib.Analysis.Normed.Lp.lpSpace
import FourDimensions.Internal.Rational.FiniteSphere

/-! # Completion of smooth rotation arrays

An array stores every admissible mixed rotation derivative through order three at
every unit vector, including the empty word. Its supremum norm is the rotation norm.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal.RotationArray

/-- One coordinate of the rotation norm. -/
structure Site (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  word : List (E →L[ℝ] E)
  short : word.length ≤ 3
  admissible : admissibleWord word
  point : E
  unit : ‖point‖ = 1

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bounded arrays before imposing compatibility of their coordinates. -/
abbrev Values (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ↥(lp (fun _ : Site E => ℝ) ⊤)

/-- The arrays represented by smooth ambient functions. -/
def smoothArrays (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ (Values E) where
  carrier := {q | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ ∀ i : Site E, q i = rotationWord i.word f i.point}
  zero_mem' := by
    refine ⟨0, contDiff_const, fun i => ?_⟩
    have h := rotationWord_smul (f := (0 : E → ℝ)) (k := 3) contDiff_const 0 i.word i.short
    rw [zero_smul, zero_smul] at h
    exact (congrFun h i.point).symm
  add_mem' := by
    rintro q r ⟨f, hf, hq⟩ ⟨g, hg, hr⟩
    refine ⟨f + g, hf.add hg, fun i => ?_⟩
    have hg' : ContDiff ℝ 3 ((-1 : ℝ) • g) := contDiff_const.smul (hg.of_le (by simp))
    change q i + r i = _
    rw [hq, hr, show f + g = f - (-1 : ℝ) • g by simp,
      rotationWord_sub (k := 3) hg' (hf.of_le (by simp)) _ i.short,
      rotationWord_smul (k := 3) (hg.of_le (by simp)) _ _ i.short]
    simp
  smul_mem' := by
    rintro c q ⟨f, hf, hq⟩
    refine ⟨c • f, contDiff_const.smul hf, fun i => ?_⟩
    change c • q i = _
    rw [hq, rotationWord_smul (k := 3) (hf.of_le (by simp)) _ _ i.short]
    rfl

/-- Completion in the common supremum norm of all the coordinates. -/
abbrev Space (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ↥(smoothArrays E).topologicalClosure

/-- Coordinate projection, extended by zero for indices outside the rotation norm. -/
def ev (l : List (E →L[ℝ] E)) (x : E) : Space E →L[ℝ] ℝ := by
  classical
  exact if h : l.length ≤ 3 ∧ admissibleWord l ∧ ‖x‖ = 1 then
    (lp.evalCLM ℝ (fun _ : Site E => ℝ) ⊤ ⟨l, h.1, h.2.1, x, h.2.2⟩).comp
      (smoothArrays E).topologicalClosure.subtypeL
  else 0

theorem ev_apply {l : List (E →L[ℝ] E)} (hl : l.length ≤ 3) (ha : admissibleWord l)
    {x : E} (hx : ‖x‖ = 1) (q : Space E) :
    ev l x q = q.val ⟨l, hl, ha, x, hx⟩ := by
  rw [ev, dite_eq_left (And.intro hl ⟨ha, hx⟩)]
  rfl

theorem ev_bound {l : List (E →L[ℝ] E)} (hl : l.length ≤ 3) (ha : admissibleWord l)
    {x : E} (hx : ‖x‖ = 1) (q : Space E) : ‖ev l x q‖ ≤ ‖q‖ := by
  rw [ev_apply hl ha hx]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero q.val _

/-- Compatibility with all the rotation derivatives of one smooth representative. -/
def represented (q : Space E) (f : E → ℝ) : Prop :=
  ∀ l : List (E →L[ℝ] E), l.length ≤ 3 → admissibleWord l →
    ∀ x, ‖x‖ = 1 → ev l x q = rotationWord l f x

theorem represented_of_mem {q : Space E} {f : E → ℝ}
    (h : ∀ i : Site E, q.val i = rotationWord i.word f i.point) : represented q f := by
  intro l hl ha x hx
  rw [ev_apply hl ha hx]
  exact h _

theorem dense_smooth :
    Dense {q : Space E | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ represented q f} := by
  intro q
  apply closure_subtype.mpr
  refine closure_mono (s := (smoothArrays E : Set (Values E))) ?_ q.property
  intro u hu
  refine ⟨⟨u, (smoothArrays E).le_topologicalClosure hu⟩, ?_, rfl⟩
  obtain ⟨f, hf, h⟩ := hu
  exact ⟨f, hf, represented_of_mem h⟩

theorem exists_representative [FiniteDimensional ℝ E] (f : E → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ q : Space E, represented q f := by
  let a (i : Site E) := rotationWord i.word f i.point
  obtain ⟨C, _, hb⟩ := rotationBound_exists 3 (hf.of_le (by simp))
  have h : Memℓp a ⊤ := by
    refine memℓp_infty ⟨C, forall_mem_range.mpr (fun i => ?_)⟩
    rw [Real.norm_eq_abs]
    exact hb i.word i.short i.admissible i.point i.unit
  let q : Values E := ⟨a, h⟩
  have hq : q ∈ smoothArrays E := ⟨f, hf, fun _ => rfl⟩
  exact ⟨⟨q, (smoothArrays E).le_topologicalClosure hq⟩, represented_of_mem (fun _ => rfl)⟩

theorem norm_iff {q : Space E} {f : E → ℝ} (h : represented q f)
    {C : ℝ} (hc : 0 ≤ C) : ‖q‖ ≤ C ↔ RotationBound 3 f C := by
  constructor
  · intro hq l hl ha x hx
    rw [← h l hl ha x hx, ← Real.norm_eq_abs]
    exact (ev_bound hl ha hx q).trans hq
  intro hb
  apply lp.norm_le_of_forall_le (f := q.val) hc
  rintro ⟨l, hl, ha, x, hx⟩
  rw [← ev_apply hl ha hx, h l hl ha x hx, Real.norm_eq_abs]
  exact hb l hl ha x hx

/-- Up through order two the Lipschitz estimate on smooth arrays passes to
the closure in operator norm. -/
theorem ev_lip (l : List (E →L[ℝ] E)) (hl : l.length ≤ 2) (ha : admissibleWord l)
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖ev l x - ev l y‖ ≤ 4 * ‖x - y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  have hc : IsClosed {r : Space E | ‖(ev l x - ev l y) r‖ ≤ 4 * ‖x - y‖ * ‖r‖} :=
    isClosed_le (ev l x - ev l y).continuous.norm (continuous_const.mul continuous_norm)
  refine closure_minimal ?_ hc (dense_smooth q)
  rintro r ⟨f, hf, hr⟩
  have hb := (norm_iff hr (norm_nonneg _)).mp le_rfl
  have h := rotationWord_lipschitz (j := 2) (hf.of_le (by simp)) (norm_nonneg _) hb l hl ha
    ⟨x, by simp [hx]⟩ ⟨y, by simp [hy]⟩
  rw [Subtype.dist_eq, dist_eq_norm, mul_right_comm] at h
  change ‖ev l x r - ev l y r‖ ≤ _
  rw [Real.norm_eq_abs, hr l (by omega) ha x hx, hr l (by omega) ha y hy]
  exact h

end FourDimensions.Internal.RotationArray
end
end
