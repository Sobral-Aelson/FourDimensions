module

public import FourDimensions.Internal.Periodic.Smooth
public import FourDimensions.Internal.Periodic.Uniform

/-! # Uniform estimates on bounded lifts of the cylinder -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

private abbrev Domain := ℝ × Rn 4 × Rn 4

private def cylinder : Set Domain :=
  Icc (-(2 * Real.pi)) (2 * Real.pi) ×ˢ
    Metric.sphere (0 : Rn 4) 1 ×ˢ Metric.sphere (0 : Rn 4) 1

private lemma compact_cylinder : IsCompact cylinder :=
  isCompact_Icc.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))

private lemma cylinder_mem {t : ℝ} (ht : |t| ≤ 2 * Real.pi) {x v : Rn 4}
    (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) : (t,x,v) ∈ cylinder :=
  ⟨abs_le.mp ht, by simp [hx], by simp [hv]⟩

private lemma nonzero_of_mem {z : Domain} (hz : z ∈ cylinder) : z.2.1 ≠ 0 := by
  have hh : ‖z.2.1‖ = 1 := by simpa using hz.2.1
  exact norm_ne_zero_iff.mp (hh.trans_ne one_ne_zero)

private def H (a : Param) (w : ℝ × Domain) :=
  regularH a w.1 w.2.1 w.2.2.1 w.2.2.2

private lemma smooth_H (a : Param) (w : ℝ × Domain) (hw : w.2 ∈ cylinder) :
    ContDiffAt ℝ 1 (H a) w := by
  exact regularH_smooth a (ε := Prod.fst) (t := fun y : ℝ × Domain => y.2.1)
    (x := fun y => y.2.2.1) (v := fun y => y.2.2.2)
    (nonzero_of_mem hw) contDiffAt_fst (by fun_prop) (by fun_prop) (by fun_prop)

/-- A uniform Lipschitz bound for bounded lifts of the phase. -/
theorem regularH_lipschitz (a : Param) :
    ∃ L : ℝ, 0 < L ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ t s : ℝ, |t| ≤ 2 * Real.pi →
      |s| ≤ 2 * Real.pi → ∀ x y v : Rn 4, ‖x‖ = 1 → ‖y‖ = 1 → ‖v‖ = 1 →
      |regularH a ε t x v - regularH a ε s y v| ≤ L * (|t-s| + ‖x-y‖) := by
  let K := Icc (0:ℝ) 1 ×ˢ cylinder
  have hl : LocallyLipschitzOn K (H a) := by
    intro w hw
    obtain ⟨C, V, hv, hc⟩ := (smooth_H a w hw.2).exists_lipschitzOnWith
    exact ⟨C, V, mem_nhdsWithin_of_mem_nhds hv, hc⟩
  obtain ⟨C, hC⟩ := hl.exists_lipschitzOnWith_of_compact (isCompact_Icc.prod compact_cylinder)
  refine ⟨↑C + 1, by positivity, ?_⟩
  intro ε hε t s ht hs x y v hx hy hv
  have hh := hC.dist_le_mul (ε,t,x,v) ⟨hε,cylinder_mem ht hx hv⟩ (ε,s,y,v)
    ⟨hε,cylinder_mem hs hy hv⟩
  rw [Real.dist_eq, dist_eq_norm] at hh
  apply hh.trans
  apply mul_le_mul (le_add_of_nonneg_right zero_le_one) _ (norm_nonneg _) (by positivity)
  simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs]
  exact max_le (by positivity)
    (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (max_le (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)))

/-- The first spatial differences of the remainder after the limiting
Hessian are small uniformly over all bounded phase lifts and unit tests. -/
theorem regularH_error (a : Param) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ t : ℝ, |t| ≤ 2 * Real.pi → ∀ x y v : Rn 4,
      ‖x‖ = 1 → ‖y‖ = 1 → ‖v‖ = 1 →
      |(regularH a ε t x v - regularH a 0 t x v) -
        (regularH a ε t y v - regularH a 0 t y v)| ≤ δ * ‖x-y‖ := by
  let F (ε : ℝ) (z : Domain) := H a (ε,z) - H a (0,z)
  have hf (z : Domain) (hz : z ∈ cylinder) : ContDiffAt ℝ 1 (Function.uncurry F) (0,z) := by
    have h := smooth_H a (0,z) hz
    exact h.sub (h.comp (g := H a) (0,z)
      (show ContDiffAt ℝ 1 (fun y : ℝ × Domain => ((0:ℝ),y.2)) (0,z) by fun_prop))
  filter_upwards [small_on_compact (F := F) (fun z => sub_self _) compact_cylinder hf hδ]
    with ε hε
  intro t ht x y v hx hy hv
  have h := hε _ (cylinder_mem ht hx hv) _ (cylinder_mem ht hy hv)
  simpa [F, H, Prod.mk_sub_mk, Prod.norm_def] using h

/-- Uniform boundedness on the two compact unit spheres. -/
theorem regularH_bounded (a : Param) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ x v : Rn 4, ‖x‖ = 1 → ‖v‖ = 1 →
      |diagH (vRegular a ε) x v| ≤ M := by
  have hc : ContinuousOn (H a) (Icc (0:ℝ) 1 ×ˢ cylinder) :=
    fun w hw => (smooth_H a w hw.2).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod compact_cylinder).exists_bound_of_continuousOn hc
  refine ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro ε he x v hx hv
  have h := hM (ε,0,x,v) ⟨he,cylinder_mem (by simp [Real.pi_pos.le]) hx hv⟩
  exact le_trans (by simpa [H, regularH, turn_zero, Real.norm_eq_abs] using h :
    |diagH (vRegular a ε) x v| ≤ M) (le_max_left _ _)

end FourDimensions.Internal
end
end

