module

public import FourDimensions.Internal.Power.GraphGlue
public import FourDimensions.Internal.Power.GraphCap
public import FourDimensions.Internal.Log.Separation

/-! # A smooth correction on the projected Hessian graph

Work on unit representatives of projective classes. A single compactly
supported extension works for every sufficiently small positive parameter.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

private lemma extend_power_graph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : ℝ × Rn 4 → E} {q : ℝ × Rn 4 → ℝ}
    (hX : ∀ x : Sphere, ∀ᶠ p in 𝓝 ((0 : ℝ), x.val), ContDiffAt ℝ ∞ X p)
    (hq : ∀ x : Sphere, ∀ᶠ p in 𝓝 ((0 : ℝ), x.val), ContDiffAt ℝ ∞ q p)
    {b : ℝ} (hb : 0 < b)
    (hl : ∀ x y : Sphere, b * projectiveDist x y ≤ ‖X (0,x.val) - X (0,y.val)‖)
    (hz : ∀ x : Sphere, X (0,x.val) ≠ 0)
    (he : ∀ d : ℝ, 0 < d → ∀ x y : Sphere, x.val = -y.val →
      X (d,x.val) = X (d,y.val) ∧ q (d,x.val) = q (d,y.val)) :
    ∃ e : ℝ × E → ℝ, ContDiff ℝ ∞ e ∧ HasCompactSupport e ∧
      (∀ d : ℝ, e (d,0) = 0) ∧
      ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ x : Sphere, e (d,X (d,x.val)) = q (d,x.val) := by
  let _ : CompactSpace Sphere := isCompact_iff_compactSpace.mp (by
    simpa only [Metric.sphere, dist_zero_right] using! isCompact_sphere (0 : Rn 4) 1)
  let j : ℝ × Sphere → ℝ × E := fun p => (p.1, X (p.1,p.2.val))
  have hj (x : Sphere) : ContinuousAt j (0,x) := by
    have hv : ContinuousAt (fun p : ℝ × Sphere => (p.1,p.2.val)) (0,x) := by fun_prop
    exact continuousAt_fst.prodMk ((hX x).self_of_nhds.continuousAt.comp
      (f := fun p : ℝ × Sphere => (p.1,p.2.val)) hv)
  let K := range (fun x : Sphere => j (0,x))
  have hK : IsCompact K := by
    apply isCompact_range
    exact continuous_iff_continuousAt.mpr fun x =>
      (hj x).comp (f := fun y => (0,y)) (continuousAt_const.prodMk continuousAt_id)
  let U := {z : ℝ × E | z.2 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun continuous_snd continuous_const
  have hKU : K ⊆ U := by
    rintro _ ⟨x,rfl⟩
    exact hz x
  let T (z : ℝ × E) := {r : ℝ | ∀ y : Sphere, 0 < z.1 → X (z.1,y.val) = z.2 → r = q (z.1,y.val)}
  have hT (z : ℝ × E) : Convex ℝ (T z) := by
    intro u hu v hv s t _ _ hst y hd hy
    rw [hu y hd hy, hv y hd hy, ← add_smul, hst, one_smul]
  obtain ⟨e,hd,hs,hsu,hmatch⟩ := compact_smooth_selection hK hU hKU hT (by
    rintro _ ⟨x,rfl⟩
    exact smooth_graph_cap x isCompact_univ hX hq hb hl he)
  refine ⟨e,hd,hs,?_,?_⟩
  · intro d
    by_contra hn
    exact (hsu (subset_tsupport e (show (d,(0 : E)) ∈ Function.support e from hn))) rfl
  · have hu : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set Sphere), e (j (d,x)) ∈ T (j (d,x)) := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      exact (hj x).tendsto.eventually (hmatch _ (mem_range_self x))
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with d h hd'
    exact fun x => h x (mem_univ x) x hd' rfl

private lemma log_projection_ne_zero (M : Sym)
    (h : 0 < supportMax Bspace M ∧ 0 < supportMax Bspace (-M)) : project Bspace M ≠ 0 := by
  intro hx
  have hp := add_pos h.1 h.2
  rw [support_decompose Bspace Bspace_trace M, support_decompose Bspace Bspace_trace (-M),
    tr_neg, map_neg, hx, neg_zero, Submodule.coe_zero, support_zero Bspace Bspace_trace] at hp
  linarith only [hp]

/-- Remark 4.3. Extend a smooth even prescription along the moving image
of the projected logarithmic Hessians. The zero section is avoided and
the parameter interval is uniform over all projective classes. -/
theorem power_graph_extension (a : Param) {c : ℝ} (hc : 0 < c) (h : HessianEstimate a c)
    (X : ℝ × Rn 4 → ↥(normalSpace Bspace)) (q : ℝ × Rn 4 → ℝ)
    (hX : ∀ x : Sphere, ∀ᶠ p in 𝓝 ((0 : ℝ), x.val), ContDiffAt ℝ ∞ X p)
    (hq : ∀ x : Sphere, ∀ᶠ p in 𝓝 ((0 : ℝ), x.val), ContDiffAt ℝ ∞ q p)
    (h0 : ∀ x : Sphere, X (0,x.val) = project Bspace (logImage a x))
    (he : ∀ d : ℝ, 0 < d → ∀ x y : Sphere, x.val = -y.val →
      X (d,x.val) = X (d,y.val) ∧ q (d,x.val) = q (d,y.val)) :
    ∃ e : ℝ × ↥(normalSpace Bspace) → ℝ, ContDiff ℝ ∞ e ∧ HasCompactSupport e ∧
      (∀ d : ℝ, e (d,0) = 0) ∧
      ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ x : Sphere, e (d,X (d,x.val)) = q (d,x.val) := by
  obtain ⟨hgap,hz⟩ := log_separated a hc h
  obtain ⟨b,hb,hl⟩ := projected_lower Bspace_trace projectiveDist_comm hgap
  refine extend_power_graph hX hq hb ?_ ?_ he
  · intro x y
    rw [h0, h0]
    exact hl x y
  · intro x
    rw [h0]
    exact log_projection_ne_zero _ (hz x)

end FourDimensions.Internal
end
end
