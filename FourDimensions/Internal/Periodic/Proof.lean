module

public import FourDimensions.Internal.Periodic.Lower

/-! # The periodic maximum estimate in Lemma 5.1 -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

/-- Pointwise version used for the operator. The same constants work for
every choice of phase lifts and either antipodal representative. -/
theorem periodic_lower_bound (a : Param) {c : ℝ} (hc : 0 < c) (h : HessianEstimate a c) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (t s : ℝ) (x y : Sphere), ∃ v : Rn 4, ‖v‖ = 1 ∧
        C * (phaseDist t s / ε + projectiveDist x y) ≤
          phaseH a ε t x.val v - phaseH a ε s y.val v := by
  obtain ⟨C,hC,h'⟩ := lower_lifted a hc h
  obtain ⟨ε₀,h₀,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h'
  refine ⟨ε₀,C,h₀,hC,?_⟩
  intro ε hε hlt t s x y
  obtain ⟨t',s',ht,hs,ht',hs',heq,hd⟩ := phase_reps t s
  obtain ⟨z,hz,hor,hsign⟩ := orient_pair x y
  have hb := he (show ε ∈ Ioo 0 ε₀ from ⟨hε,hlt⟩)
  obtain ⟨v,hv,h₁⟩ := hb t' s' ht' hs' hd x z hor
  have hd' : projectiveDist x y = ‖x.val-z.val‖ :=
    hz.symm.trans (min_eq_left hor)
  rw [heq, ← hd', phaseH_congr a hε.ne' ht x.val v (unitPoint x).property,
    phaseH_congr a hε.ne' hs z.val v (unitPoint z).property] at h₁
  refine ⟨v,hv,?_⟩
  rcases hsign with hz'|hz'
  · rwa [hz'] at h₁
  · rwa [hz', phaseH_neg a ε s y.val v (unitPoint y).property] at h₁

/-- Lemma 5.1 at any parameter satisfying the common cone estimate. -/
theorem periodic_hessian_estimate (a : Param) {c : ℝ} (hc : 0 < c) (h : HessianEstimate a c) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ ε : Ioi (0 : ℝ), ε.val < ε₀ →
      ∃ v : Rn 4 → ℝ, periodic_formula a ε v ∧
      ∀ (t s : ℝ) (x y : Sphere), ∃ M N : Sym,
        has_hessian v (Real.exp (t / ε.val) • x.val) M ∧
        has_hessian v (Real.exp (s / ε.val) • y.val) N ∧
        ∃ m : ℝ, IsGreatest {r : ℝ | ∃ w : Rn 4, ‖w‖ = 1 ∧ form (M - N) w w = r} m ∧
          C * (phaseDist t s / ε.val + projectiveDist x y) ≤ m := by
  obtain ⟨ε₀, C, he, hC, hl⟩ := periodic_lower_bound a hc h
  refine ⟨ε₀, C, he, hC, fun ε hε => ⟨_, periodicV_formula a ε, ?_⟩⟩
  intro t s x y
  have matrices (t : ℝ) (x : Sphere) :
      ∃ M, has_hessian (periodicV a ε.val) (Real.exp (t / ε.val) • x.val) M := by
    apply matrix_of_C2
    have hn : x.val ≠ 0 := (unitPoint x).property
    exact (periodicV_smooth a _ _ (smul_ne_zero (Real.exp_pos _).ne' hn)).of_le (by simp)
  obtain ⟨M,hM⟩ := matrices t x
  obtain ⟨N,hN⟩ := matrices s y
  obtain ⟨m,hm⟩ := unit_form_max (M-N)
  obtain ⟨w,hw,h₁⟩ := hl ε.val ε.property hε t s x y
  exact ⟨M,N,hM,hN,m,hm,h₁.trans (hm.2 ⟨w,hw,(diagH_sub_form hM hN w).symm⟩)⟩

end FourDimensions.Internal
end
end

