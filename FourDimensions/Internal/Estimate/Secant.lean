module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The small-secant observation of §4 -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

/-- A compact set supplies a limiting point without changing the common filter. -/
theorem compact_limit {E : Type*} [TopologicalSpace E] (U : Ultrafilter ℕ)
    {K : Set E} (hK : IsCompact K) {x : ℕ → E} (hx : ∀ᶠ n in (U : Filter ℕ), x n ∈ K) :
    ∃ p ∈ K, Tendsto x (U : Filter ℕ) (𝓝 p) := by
  apply hK.ultrafilter_le_nhds (U.map x)
  exact le_principal_iff.mpr hx

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem chord_limit [FiniteDimensional ℝ E] (U : Ultrafilter ℕ)
    {x y : ℕ → E} (hne : ∀ᶠ n in (U : Filter ℕ), x n ≠ y n) :
    ∃ d : E, ‖d‖ = 1 ∧ Tendsto (fun n => ‖x n - y n‖⁻¹ • (x n - y n))
      (U : Filter ℕ) (𝓝 d) := by
  have h : ∀ᶠ n in (U : Filter ℕ), ‖x n - y n‖⁻¹ • (x n - y n) ∈
      Metric.sphere (0 : E) 1 := by
    filter_upwards [hne] with n hn
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos
      (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  obtain ⟨d, hd, ht⟩ := compact_limit U (isCompact_sphere _ _) h
  exact ⟨d, by simpa [Metric.mem_sphere] using hd, ht⟩

variable {l : Filter ℕ} [l.NeBot] {p : ℕ → P} {q : P} {x y : ℕ → E} {a b d : E}
  {ε : ℕ → ℝ}

omit [NormedSpace ℝ E] [NormedSpace ℝ P] in
/-- At distinct limiting points the small secant inequality passes to the limit directly. -/
theorem pair_limit (hp : Tendsto p l (𝓝 q)) (hx : Tendsto x l (𝓝 a))
    (hy : Tendsto y l (𝓝 b)) (he : Tendsto ε l (𝓝 0)) {F : P → E → ℝ}
    (ha : ContinuousAt (Function.uncurry F) (q,a)) (hb : ContinuousAt (Function.uncurry F) (q,b))
    (hs : ∀ᶠ n in l, F (p n) (x n) - F (p n) (y n) ≤ ε n * ‖x n - y n‖) :
    F q a - F q b ≤ 0 := by
  have ht := (ha.tendsto.comp (hp.prodMk_nhds hx)).sub (hb.tendsto.comp (hp.prodMk_nhds hy))
  simpa using le_of_tendsto_of_tendsto ht (he.mul (hx.sub hy).norm) hs

/-- At a coincident limit strict differentiability applies to the pair with a
common parameter. The parameter increments cancel before division. -/
theorem tangent_limit (hp : Tendsto p l (𝓝 q)) (hx : Tendsto x l (𝓝 a))
    (hy : Tendsto y l (𝓝 a)) (he : Tendsto ε l (𝓝 0))
    (hne : ∀ᶠ n in l, x n ≠ y n)
    (hd : Tendsto (fun n => ‖x n - y n‖⁻¹ • (x n - y n)) l (𝓝 d))
    {F : P → E → ℝ} (hf : ContDiffAt ℝ 1 (Function.uncurry F) (q,a))
    (hs : ∀ᶠ n in l, F (p n) (x n) - F (p n) (y n) ≤ ε n * ‖x n - y n‖) :
    fderiv ℝ (F q) a d ≤ 0 := by
  let D := fderiv ℝ (Function.uncurry F) (q,a)
  let u := fun n => ((p n,x n),(p n,y n))
  have hu : Tendsto u l (𝓝 ((q,a),(q,a))) :=
    (hp.prodMk_nhds hx).prodMk_nhds (hp.prodMk_nhds hy)
  have hr := (((hf.hasStrictFDerivAt one_ne_zero).isLittleO.comp_tendsto hu).norm_right
    ).tendsto_div_nhds_zero
  have hr' : Tendsto (fun n => (F (p n) (x n) - F (p n) (y n) - D (0, x n - y n)) /
      ‖x n - y n‖) l (𝓝 0) := by
    simpa [Function.comp_def, u, Prod.mk_sub_mk, Prod.norm_def, D, -map_sub] using hr
  have hd' : Tendsto (fun n => D (0, ‖x n - y n‖⁻¹ • (x n - y n))) l (𝓝 (D (0,d))) :=
    (D.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hd)
  have hder := (hf.differentiableAt_one.hasFDerivAt.comp a
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) q a)).fderiv
  change fderiv ℝ (F q) a = _ at hder
  rw [hder]
  change D (0,d) ≤ 0
  have ht := he.sub hr'
  rw [sub_zero] at ht
  apply le_of_tendsto_of_tendsto hd' ht
  filter_upwards [hne, hs] with n hn h
  have hp' : 0 < ‖x n - y n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  rw [show ((0:P), ‖x n - y n‖⁻¹ • (x n - y n)) = ‖x n - y n‖⁻¹ • ((0:P),x n-y n) by
    simp, map_smul, smul_eq_mul, ← div_eq_inv_mul, le_sub_iff_add_le, ← add_div,
    add_sub_cancel, div_le_iff₀ hp']
  exact h

end FourDimensions.Internal
end
end

