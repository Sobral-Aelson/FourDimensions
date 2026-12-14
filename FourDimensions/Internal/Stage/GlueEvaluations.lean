module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Gluing local extensions of scalar fields

The ambient family is linear and continuous in the parameter at each
point, and C² in the ambient variable at each parameter. These properties
are preserved by successive cutoffs independent of the parameter.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric

namespace FourDimensions.Internal

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

private theorem extend_one_patch {K W : Set E} {p : E} (χ : ContDiffBump p)
    (hW : IsOpen W) (hc : closedBall p χ.rOut ⊆ W) (o : E) (ho : o ∉ W)
    {f F G : E → U →L[ℝ] ℝ}
    (hF : ∀ v, ContDiffOn ℝ 2 (fun x => F x v) W)
    (hf : ∀ x ∈ K ∩ W, F x = f x)
    (hG : ∀ v, ContDiff ℝ 2 (fun x => G x v)) (hGo : G o = 0) :
    ∃ H : E → U →L[ℝ] ℝ, (∀ v, ContDiff ℝ 2 (fun x => H x v)) ∧ H o = 0 ∧
      ∀ x ∈ K, x ∈ ball p χ.rIn ∨ G x = f x → H x = f x := by
  let H (x : E) := G x + χ x • (F x - G x)
  have hoff (x : E) (hx : x ∉ W) : H =ᶠ[𝓝 x] G := by
    have hx' : x ∈ (closedBall p χ.rOut)ᶜ := fun h => hx (hc h)
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
    have hd : χ.rOut ≤ dist y p := le_of_not_ge (fun h => hy (mem_closedBall.mpr h))
    simp only [H, χ.zero_of_le_dist hd, zero_smul, add_zero]
  refine ⟨H,?_, (hoff o ho).eq_of_nhds.trans hGo, ?_⟩
  · intro v
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ W
    · have hs := (hF v).contDiffAt (hW.mem_nhds hx)
      have hχ : ContDiffAt ℝ 2 (⇑χ) x := χ.contDiff.contDiffAt
      exact (hG v).contDiffAt.add (hχ.mul (hs.sub (hG v).contDiffAt))
    · apply (hG v).contDiffAt.congr_of_eventuallyEq
      filter_upwards [hoff x hx] with y hy
      exact DFunLike.congr_fun hy v
  · intro x hx h
    by_cases hx' : x ∈ W
    · have he := hf x ⟨hx,hx'⟩
      rcases h with hb | hg
      · have hχ := (χ.eventuallyEq_one_of_mem_ball hb).eq_of_nhds
        change χ x = 1 at hχ
        unfold H
        rw [hχ, one_smul, add_sub_cancel, he]
      · unfold H
        rw [he, hg, sub_self, smul_zero, add_zero]
    · rw [(hoff x hx').eq_of_nhds]
      exact h.resolve_left (fun hb => hx' (hc
        (closedBall_subset_closedBall χ.rIn_lt_rOut.le (ball_subset_closedBall hb))))

/-- A finite set of patches suffices on the compact image. Every step
preserves the old agreement set and the prescribed zero at the mark. -/
theorem glue_evaluations {K : Set E} (hK : IsCompact K) (o : E)
    (f : E → U →L[ℝ] ℝ)
    (h : ∀ p ∈ K, ∃ (F : E → U →L[ℝ] ℝ) (W : Set E),
      IsOpen W ∧ p ∈ W ∧ o ∉ W ∧ (∀ v, ContDiffOn ℝ 2 (fun x => F x v) W) ∧
      ∀ x ∈ K ∩ W, F x = f x) :
    ∃ G : E → U →L[ℝ] ℝ, (∀ v, ContDiff ℝ 2 (fun x => G x v)) ∧
      G o = 0 ∧ ∀ x ∈ K, G x = f x := by
  classical
  choose F W hW hp ho hF hf using fun p : K => h p p.property
  choose r hr hsub using fun p : K =>
    nhds_basis_closedBall.mem_iff.mp ((hW p).mem_nhds (hp p))
  let χ (p : K) : ContDiffBump (p : E) :=
    ⟨r p / 2, r p, half_pos (hr p), half_lt_self (hr p)⟩
  have hfin (t : Finset K) : ∃ G : E → U →L[ℝ] ℝ,
      (∀ v, ContDiff ℝ 2 (fun x => G x v)) ∧ G o = 0 ∧
      ∀ x ∈ K, ∀ p ∈ t, x ∈ ball (p : E) (χ p).rIn → G x = f x := by
    induction t using Finset.induction with
    | empty =>
      exact ⟨fun _ => 0, fun _ => contDiff_const, rfl,
        fun _ _ p hp => (Finset.notMem_empty p hp).elim⟩
    | insert p t _ ih =>
      obtain ⟨G,hG,hGo,hg⟩ := ih
      obtain ⟨H,hH,hHo,hh⟩ := extend_one_patch (χ p) (hW p) (hsub p) o (ho p)
        (hF p) (hf p) hG hGo
      refine ⟨H,hH,hHo,fun x hx q hq hball => hh x hx ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hmem
      · exact Or.inl hball
      · exact Or.inr (hg x hx q hmem hball)
  obtain ⟨t,ht⟩ := hK.elim_nhds_subcover' (fun x hx => ball x (χ ⟨x,hx⟩).rIn)
    (fun x hx => ball_mem_nhds x (χ ⟨x,hx⟩).rIn_pos)
  obtain ⟨G,hG,hGo,hg⟩ := hfin t
  refine ⟨G,hG,hGo,fun x hx => ?_⟩
  obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp (ht hx)
  exact hg x hx p hp hx'

end FourDimensions.Internal
end
end
