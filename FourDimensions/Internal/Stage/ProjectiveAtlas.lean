module

public import FourDimensions.Internal.Stage.ProjectiveMetric
import FourDimensions.Internal.Stage.ProjectiveCoordinates

/-! # The smooth atlas on projective three-space

A set-theoretic representative defines the forward map. On its domain
the value is independent of the representative, so continuity follows
by descent from the ordinary sphere.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

namespace FourDimensions.Internal

/-- Smooth sections and ambient coordinates give smooth chart transitions.
This also applies when the distinguished lifts are not unit vectors. -/
theorem manifold_of_quotientCharts {n : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (Rn n) X]
    {p : Punctured → X} {S : Set (Rn 4)} (h : quotientCharts (n := n) p S) :
    IsManifold 𝓘(ℝ, Rn n) ∞ X := by
  apply isManifold_of_contDiffOn
  intro e f he hf
  obtain ⟨σ,_,hσ,hs,_⟩ := h e he
  obtain ⟨_,φ,_,_,hφ⟩ := h f hf
  have lift (y : Rn n) (hy : y ∈ (e.symm.trans f).source) :
      ContDiffAt ℝ ∞ φ (σ y) ∧ φ (σ y) = f (e.symm y) := by
    obtain ⟨_,hn,hp⟩ := hs y hy.1
    have hm : p ⟨σ y,hn⟩ ∈ f.source := hp.symm ▸ hy.2
    obtain ⟨hd,ha⟩ := hφ ⟨σ y,hn⟩ hm
    obtain ⟨_,_,heq⟩ := ha.self_of_nhds
    exact ⟨hd,heq.trans (congrArg f hp)⟩
  apply ContDiffOn.congr (f := φ ∘ σ)
  · intro y hy
    exact ((lift y hy.1).1.comp y
      (hσ.contDiffAt (e.open_target.mem_nhds hy.1.1))).contDiffWithinAt
  · intro y hy
    exact (lift y hy.1).2.symm

namespace Projective

private def rep : Space → Sphere := Function.surjInv line_surjective

private theorem line_rep (x : Space) : line (rep x) = x :=
  Function.surjInv_eq line_surjective x

private theorem sign_rep (x : Sphere) :
    (rep (line x)).val = x.val ∨ (rep (line x)).val = -x.val :=
  (line_eq _ _).mp (line_rep (line x))

private def domain (u : Sphere) : Set Space := {x | ⟪u.val, (rep x).val⟫ ≠ 0}

private theorem line_mem (u x : Sphere) : line x ∈ domain u ↔ ⟪u.val, x.val⟫ ≠ 0 := by
  change ⟪u.val, (rep (line x)).val⟫ ≠ 0 ↔ _
  rcases sign_rep x with hx | hx
  · rw [hx]
  · rw [hx, inner_neg_right, neg_ne_zero]

private theorem project_mem (u : Sphere) (x : Punctured) :
    project x ∈ domain u ↔ ⟪u.val, x.val⟫ ≠ 0 := by
  rw [project, line_mem]
  change ⟪u.val, ‖x.val‖⁻¹ • x.val⟫ ≠ 0 ↔ _
  rw [real_inner_smul_right, mul_ne_zero_iff,
    and_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr x.property))]

private theorem open_domain (u : Sphere) : IsOpen (domain u) := by
  apply line_quotient.isCoinducing.isOpen_preimage.mp
  have he : line ⁻¹' domain u = {x : Sphere | ⟪u.val,x.val⟫ ≠ 0} :=
    Set.ext (line_mem u)
  rw [he]
  exact isOpen_ne_fun (continuous_const.inner continuous_subtype_val) continuous_const

/-- Hyperplane complements cover the quotient, with coordinates smooth
at every nonzero representative of a line in the chart. -/
theorem exists_atlas : ∃ (_ : ChartedSpace (Rn 3) Space),
    quotientCharts (n := 3) project {x | ‖x‖ = 1} := by
  choose σ φ hσ hs hφ hinv using projective_coordinates
  let sectionAt (u : Sphere) (y : Rn 3) : Sphere := ⟨σ u y,(hs u y).1⟩
  let coord (u : Sphere) (z : Space) := φ u (rep z).val
  have value (u x : Sphere) (hx : ⟪u.val,x.val⟫ ≠ 0) :
      coord u (line x) = φ u x.val := by
    unfold coord
    rcases sign_rep x with he | he
    · rw [he]
    · rw [he, ← neg_one_smul ℝ x.val]
      exact (hφ u x.val hx).2 _ (by norm_num)
  have hc (u : Sphere) : ContinuousOn (coord u) (domain u) := by
    apply (line_quotient.continuousOn_isOpen_iff (open_domain u)).mpr
    apply ContinuousOn.congr (f := φ u ∘ Subtype.val)
    · intro x hx
      exact (hφ u x.val ((line_mem u x).mp hx)).1.continuousAt.comp_continuousWithinAt
        continuous_subtype_val.continuousWithinAt
    · intro x hx
      exact value u x ((line_mem u x).mp hx)
  let chart (u : Sphere) : OpenPartialHomeomorph Space (Rn 3) :=
    { toFun := coord u
      invFun := line ∘ sectionAt u
      source := domain u
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun y _ => (line_mem u (sectionAt u y)).mpr (hs u y).2.1
      left_inv' := fun x hx =>
        ((line_eq _ (rep x)).mpr (hinv u (rep x) hx)).trans (line_rep x)
      right_inv' := fun y _ =>
        (value u (sectionAt u y) (hs u y).2.1).trans (hs u y).2.2
      continuousOn_toFun := hc u
      continuousOn_invFun := (line_continuous.comp
        ((hσ u).continuous.subtype_mk fun y => (hs u y).1)).continuousOn
      open_source := open_domain u
      open_target := isOpen_univ }
  let C : ChartedSpace (Rn 3) Space :=
    { atlas := range chart
      chartAt := chart ∘ rep
      mem_chart_source := fun x => inner_self_ne_zero.mpr (unitPoint (rep x)).property
      chart_mem_atlas := fun x => ⟨rep x,rfl⟩ }
  refine ⟨C, ?_⟩
  rintro _ ⟨u,rfl⟩
  refine ⟨σ u, φ u, (hσ u).contDiffOn, ?_, ?_⟩
  · intro y _
    exact ⟨(hs u y).1, (unitPoint (sectionAt u y)).property, project_unit (sectionAt u y)⟩
  · intro x hx
    have hm := (project_mem u x).mp hx
    refine ⟨(hφ u x.val hm).1, ?_⟩
    have ho : IsOpen {z : Rn 4 | ⟪u.val,z⟫ ≠ 0} :=
      isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const
    filter_upwards [ho.mem_nhds hm, eventually_ne_nhds x.property] with z hz hn
    let w : Punctured := ⟨z,hn⟩
    have hw := (project_mem u w).mpr hz
    refine ⟨hn, hw, ?_⟩
    exact ((value u (periodicDir w) ((line_mem u _).mp hw)).trans
      ((hφ u z hz).2 ‖z‖⁻¹ (inv_ne_zero (norm_ne_zero_iff.mpr hn)))).symm

end Projective
end FourDimensions.Internal
end
end
