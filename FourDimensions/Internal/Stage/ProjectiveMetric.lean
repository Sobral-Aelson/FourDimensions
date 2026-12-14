module

public import FourDimensions.Internal.Stage.Quotient
public import FourDimensions.Internal.Log.Compact

/-! # Real projective space with the shorter chord metric

The pseudometric lives on a separate copy of the sphere. The map from
the ordinary unit sphere to its metric quotient is a quotient map.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace FourDimensions.Internal.Projective

private theorem dist_of_sign (x y z : Sphere) (h : y.val = z.val ∨ y.val = -z.val) :
    projectiveDist x y = projectiveDist x z := by
  rcases h with h | h
  · rw [Subtype.ext h]
  · rw [projectiveDist, projectiveDist, h, sub_neg_eq_add, ← sub_eq_add_neg, min_comm]

/-- Orient both endpoints with respect to the middle point before applying
the ordinary triangle inequality. -/
theorem chord_triangle (x y z : Sphere) :
    projectiveDist x z ≤ projectiveDist x y + projectiveDist y z := by
  obtain ⟨a,ha,ha',hax⟩ := orient_pair y x
  obtain ⟨b,hb,hb',hbz⟩ := orient_pair y z
  rw [projectiveDist_comm x y, ← ha, ← hb, ← dist_of_sign x b z hbz,
    projectiveDist_comm x b, ← dist_of_sign b a x hax, projectiveDist_comm b a,
    projectiveDist, projectiveDist, projectiveDist, min_eq_left ha', min_eq_left hb',
    norm_sub_rev y.val a.val]
  exact (min_le_left _ _).trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)

/-- Unit vectors, with the two signs at distance zero. -/
structure Representative where
  point : Sphere

instance : PseudoMetricSpace Representative where
  dist a b := projectiveDist a.point b.point
  dist_self a := by
    rw [projectiveDist, sub_self, norm_zero, min_eq_left (norm_nonneg _)]
  dist_comm a b := projectiveDist_comm a.point b.point
  dist_triangle a b c := chord_triangle a.point b.point c.point

/-- Metric space of real lines through the origin in four dimensions. -/
abbrev Space := SeparationQuotient Representative

/-- Forget the sign of a unit representative. -/
def line (x : Sphere) : Space := SeparationQuotient.mk (Representative.mk x)

theorem dist_line (x y : Sphere) : dist (line x) (line y) = projectiveDist x y :=
  SeparationQuotient.dist_mk (Representative.mk x) (Representative.mk y)

theorem line_eq (x y : Sphere) : line x = line y ↔ x.val = y.val ∨ x.val = -y.val := by
  rw [← dist_le_zero, dist_line, projectiveDist, min_le_iff, norm_le_zero_iff,
    norm_le_zero_iff, sub_eq_zero, add_eq_zero_iff_eq_neg]

theorem line_surjective : Function.Surjective line := by
  intro z
  obtain ⟨⟨x⟩,hx⟩ := SeparationQuotient.surjective_mk z
  exact ⟨x,hx⟩

theorem line_continuous : Continuous line := by
  apply (LipschitzWith.mk_one _).continuous
  intro x y
  rw [dist_line]
  change projectiveDist x y ≤ dist x.val y.val
  rw [dist_eq_norm]
  exact min_le_left _ _

private theorem sphere_compact : CompactSpace Sphere := isCompact_iff_compactSpace.mp (by
  simpa only [Metric.sphere, dist_zero_right] using! isCompact_sphere (0 : Rn 4) 1)

instance : CompactSpace Space := by
  let _ := sphere_compact
  exact line_surjective.compactSpace line_continuous

theorem line_quotient : IsQuotientMap line := by
  let _ := sphere_compact
  exact IsQuotientMap.of_surjective_continuous line_surjective line_continuous

/-- The line spanned by a nonzero vector. -/
def project (x : Punctured) : Space := line (periodicDir x)

theorem project_unit (x : Sphere) : project (unitPoint x) = line x := by
  rw [project, periodicDir_unit]

theorem project_surjective : Function.Surjective project := by
  intro z
  obtain ⟨x,rfl⟩ := line_surjective z
  exact ⟨unitPoint x, project_unit x⟩

theorem project_fibers : angularFibers project := fun x y => line_eq (periodicDir x) (periodicDir y)

theorem dist_project_unit (x y : Sphere) :
    dist (project (unitPoint x)) (project (unitPoint y)) = projectiveDist x y := by
  rw [project_unit, project_unit, dist_line]

end FourDimensions.Internal.Projective
end
end
