module

public import FourDimensions.Internal.Limits.Convergence
public import FourDimensions.Internal.Limits.Smooth

/-! # The unscaled limit and its two domains -/

public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
namespace FourDimensions.Internal

/-- The positive-G locus is open in the ambient space. -/
theorem positive_G_open : IsOpen {x : Rn 4 | ∃ hx : x ≠ 0, 0 < G ⟨x, hx⟩} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨hx, hg⟩
  obtain ⟨hs, ht⟩ := orig_continuous x hx
  have h := ((hs.pow 2).add (ht.pow 2)).eventually
    (lt_mem_nhds (show 0 < pOrig x ^ 2 + tOrig x ^ 2 by
      exact (original_G ⟨x, hx⟩).trans_gt hg))
  filter_upwards [isOpen_ne.mem_nhds hx, h] with y hy hpos
  exact ⟨hy, (original_G ⟨y, hy⟩).symm.trans_gt hpos⟩

/-- Compact convergence of every spatial derivative up through the indicated order. -/
theorem local_original (a : ℕ → Param) (ha : Tendsto (fun n => (a n).val) atTop (𝓝 0))
    {k : ℕ} {U : Set (Rn 4)} (hu : IsOpen U) (hd : ∀ x ∈ U, x ≠ 0)
    (hk : ∀ x, ∀ hx : x ∈ U, k = 2 ∨ 0 < G ⟨x, hd x hx⟩) :
    local_ck k U (fun n => logProfile (a n)) (originalFamily (0, 0)) := by
  have hseq (n : ℕ) (x : Rn 4) (hx : x ∈ U) :=
    original_smooth (Real.sqrt (a n).val, 1 / Real.log (a n).val) x (hd x hx) k
      (Or.inr (by
        dsimp only
        rw [Real.sq_sqrt (a n).property.1.le]
        exact add_pos_of_pos_of_nonneg (a n).property.1
          (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have hlim (x : Rn 4) (hx : x ∈ U) :=
    original_smooth (0, 0) x (hd x hx) k (by
      rcases hk x hx with he | hg
      · exact Or.inl he
      · right
        dsimp only
        rw [zero_pow (by decide : 2 ≠ 0), zero_add]
        exact (original_G ⟨x, hd x hx⟩).trans_gt hg)
  exact local_ck_congr (local_ck_family hu (original_params_tendsto a ha)
    originalFamily hseq hlim) (fun n x hx => original_family_eq _ _ (hd x hx)) (fun _ _ => rfl)

end FourDimensions.Internal
end
end
