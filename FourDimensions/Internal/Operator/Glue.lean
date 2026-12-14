module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Gluing local extensions with derivative bounds in Proposition 2.1

On the overlap, both functions have the prescribed value at the points
of the compact set. Consequently the term differentiating the cutoff
vanishes there, and the derivative is a convex combination.
-/

public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology Metric
open scoped ContDiff

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma add_patch {K u : Set E} {p : E} (χ : ContDiffBump p)
    (hu : IsOpen u) (hc : closedBall p χ.rOut ⊆ u)
    (f B : E → ℝ) {F : E → ℝ} (hF : ContDiffOn ℝ ∞ F u)
    (hf : ∀ x ∈ K ∩ u, F x = f x ∧ ∀ v, fderiv ℝ F x v ≤ B v)
    {G : E → ℝ} (hG : ContDiff ℝ ∞ G) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ ∀ x ∈ K,
      x ∈ ball p χ.rIn ∨ (G x = f x ∧ ∀ v, fderiv ℝ G x v ≤ B v) →
      H x = f x ∧ ∀ v, fderiv ℝ H x v ≤ B v := by
  let H := G + (⇑χ) * (F - G)
  have hoff : ∀ x ∉ u, H =ᶠ[𝓝 x] G := by
    intro x hx
    have hx' : x ∈ (closedBall p χ.rOut)ᶜ := fun h => hx (hc h)
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
    have hdist : χ.rOut ≤ dist y p := le_of_not_ge (fun h => hy (mem_closedBall.mpr h))
    simp only [H, Pi.add_apply, Pi.mul_apply, χ.zero_of_le_dist hdist, zero_mul, add_zero]
  have hχ : ContDiff ℝ ∞ (⇑χ) := χ.contDiff
  refine ⟨H, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ u
    · have hFx := hF.contDiffAt (hu.mem_nhds hx)
      exact hG.contDiffAt.add (hχ.contDiffAt.mul (hFx.sub hG.contDiffAt))
    · exact hG.contDiffAt.congr_of_eventuallyEq (hoff x hx)
  · intro x hx h
    rcases h with h | ⟨hg, hdg⟩
    · have hx' := hc (closedBall_subset_closedBall χ.rIn_lt_rOut.le
        (ball_subset_closedBall h))
      have he : H =ᶠ[𝓝 x] F := by
        filter_upwards [χ.eventuallyEq_one_of_mem_ball h] with y hy
        change χ y = 1 at hy
        simp only [H, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, hy, one_mul, add_sub_cancel]
      rw [he.eq_of_nhds, he.fderiv_eq]
      exact hf x ⟨hx, hx'⟩
    · by_cases hx' : x ∈ u
      · obtain ⟨hfx, hdf⟩ := hf x ⟨hx, hx'⟩
        have dF := (hF.contDiffAt (hu.mem_nhds hx')).differentiableAt (by simp)
        have dG := hG.contDiffAt.differentiableAt (x := x) (by simp)
        have dχ := hχ.contDiffAt.differentiableAt (x := x) (by simp)
        refine ⟨?_, fun v => ?_⟩
        · simp only [H, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, hg, hfx, sub_self,
            mul_zero, add_zero]
        · unfold H
          rw [fderiv_add dG (dχ.mul (dF.sub dG)), fderiv_mul dχ (dF.sub dG),
            fderiv_sub dF dG, Pi.sub_apply, hfx, hg, sub_self, zero_smul, add_zero,
            add_apply, smul_apply, sub_apply, smul_eq_mul]
          calc
            _ = (1 - χ x) * fderiv ℝ G x v + χ x * fderiv ℝ F x v := by ring
            _ ≤ (1 - χ x) * B v + χ x * B v := add_le_add
              (mul_le_mul_of_nonneg_left (hdg v) (sub_nonneg.mpr χ.le_one))
              (mul_le_mul_of_nonneg_left (hdf v) χ.nonneg)
            _ = B v := by ring
      · have he := hoff x hx'
        rw [he.eq_of_nhds, he.fderiv_eq]
        exact ⟨hg, hdg⟩

/-- A finite collection of smooth local extensions can be glued without
increasing their common derivative bound on the prescribed compact set. -/
theorem glue_patches (L : E → ℝ) (θ : ℝ) {K : Set E} (hK : IsCompact K) (f : E → ℝ)
    (h : ∀ p ∈ K, ∃ (F : E → ℝ) (u : Set E), IsOpen u ∧ p ∈ u ∧ ContDiffOn ℝ ∞ F u ∧
      ∀ x ∈ K ∩ u, F x = f x ∧ ∀ v, fderiv ℝ F x v ≤ θ * L v) :
    ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧
      ∀ x ∈ K, G x = f x ∧ ∀ v, fderiv ℝ G x v ≤ θ * L v := by
  classical
  choose F u hu hp hF hf using fun p : K => h p p.property
  choose r hr hsub using fun p : K =>
    nhds_basis_closedBall.mem_iff.mp ((hu p).mem_nhds (hp p))
  let χ (p : K) : ContDiffBump (p : E) :=
    ⟨r p / 2, r p, half_pos (hr p), half_lt_self (hr p)⟩
  have hfin (t : Finset K) : ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧
      ∀ x ∈ K, ∀ p ∈ t, x ∈ ball (p : E) (χ p).rIn →
        G x = f x ∧ ∀ v, fderiv ℝ G x v ≤ θ * L v := by
    induction t using Finset.induction with
    | empty =>
      refine ⟨fun _ => 0, contDiff_const, ?_⟩
      exact fun _ _ p hp => (Finset.notMem_empty p hp).elim
    | insert p t _ ih =>
      obtain ⟨G, hG, hg⟩ := ih
      obtain ⟨H, hH, hh⟩ := add_patch (χ p) (hu p) (hsub p) f (fun v => θ * L v)
        (hF p) (hf p) hG
      refine ⟨H, hH, ?_⟩
      intro x hx q hq hball
      apply hh x hx
      rcases Finset.mem_insert.mp hq with rfl | hmem
      · exact Or.inl hball
      · exact Or.inr (hg x hx q hmem hball)
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => ball x (χ ⟨x, hx⟩).rIn)
    (fun x hx => ball_mem_nhds x (χ ⟨x, hx⟩).rIn_pos)
  obtain ⟨G, hG, hg⟩ := hfin t
  refine ⟨G, hG, ?_⟩
  intro x hx
  obtain ⟨p, hp, hx'⟩ := mem_iUnion₂.mp (ht hx)
  exact hg x hx p hp hx'

end FourDimensions.Internal

end
end
