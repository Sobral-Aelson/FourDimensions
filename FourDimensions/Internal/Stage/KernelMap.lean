module

public import FourDimensions.Internal.Rational.KernelApprox

/-! # The bounded marked averaging operator at a fixed degree

At each point the normalized integral is a continuous linear functional
of the input in the uniform norm. For a Banach space of sphere functions
with continuous evaluations containing the polynomial restrictions,
the closed graph theorem then gives boundedness into its stronger norm.
-/

public section
noncomputable section
set_option autoImplicit false
open Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The normalized integral at one center is a bounded linear functional. -/
private theorem exists_sphere_average_functional
    (μ : Measure ↥(sphere (0 : E) 1)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (n : ℕ) (x : ↥(sphere (0 : E) 1)) :
    ∃ A : C(↥(sphere (0 : E) 1), ℝ) →L[ℝ] ℝ, ∀ f, A f = sphereAverage μ n f x := by
  have hi (f : C(↥(sphere (0 : E) 1), ℝ)) :
      Integrable (fun y => sphereKernel n x y * f y) μ :=
    sphere_integrable μ ((sphereKernel_continuous n x).mul f.continuous)
  let L : C(↥(sphere (0 : E) 1), ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => sphereAverage μ n f x
    map_add' := by
      intro f g
      simp only [sphereAverage, ContinuousMap.add_apply, mul_add]
      rw [integral_add (hi f) (hi g), add_div]
    map_smul' := by
      intro c f
      simp only [sphereAverage, ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
      simp_rw [mul_left_comm (sphereKernel n x _) c]
      rw [integral_const_mul, mul_div_assoc] }
  refine ⟨L.mkContinuous 1 ?_, fun f => rfl⟩
  intro f
  rw [one_mul, Real.norm_eq_abs]
  change |(∫ y, sphereKernel n x y * f y ∂μ) / kernelMass μ n x| ≤ ‖f‖
  have hp := kernelMass_pos μ n x
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm, kernelMass, ← integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (hi f).abs ((sphereKernel_integrable μ n x).mul_const ‖f‖)
  intro y
  change |sphereKernel n x y * f y| ≤ sphereKernel n x y * ‖f‖
  rw [abs_mul, abs_of_nonneg (sphereKernel_nonneg n x y), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (sphereKernel_nonneg n x y)

/-- Marked averaging maps continuous functions boundedly into the sphere
space for each fixed degree. The norm bound may depend on that degree. -/
theorem exists_marked_average_map {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [CompleteSpace Q] (ev : E → Q →L[ℝ] ℝ)
    (he : ∀ q r, (∀ x, ‖x‖ = 1 → ev x q = ev x r) → q = r)
    (hs : ∀ f : E → ℝ, ContDiff ℝ ∞ f → ∃ q, ∀ x, ‖x‖ = 1 → ev x q = f x)
    (n : ℕ) (o : ↥(sphere (0 : E) 1)) :
    ∃ T : C(↥(sphere (0 : E) 1), ℝ) →L[ℝ] Q, ∀ f (x : ↥(sphere (0 : E) 1)),
      ev x.val (T f) = markedAverage (volume : Measure E).toSphere n o f x := by
  let μ := (volume : Measure E).toSphere
  let b := stdOrthonormalBasis ℝ E
  have hrep (f : C(↥(sphere (0 : E) 1), ℝ)) :
      ∃ q : Q, ∀ x : ↥(sphere (0 : E) 1), ev x.val q = markedAverage μ n o f x := by
    obtain ⟨p, _, _, hp⟩ := markedAverage_polynomial b n o f.continuous
    obtain ⟨q, hq⟩ := hs _ (basis_polynomial_contDiff b p ∞)
    exact ⟨q, fun x => (hq x.val (norm_eq_of_mem_sphere x)).trans (hp x).symm⟩
  choose t ht using hrep
  choose A hA using exists_sphere_average_functional μ n
  let B := fun x => A x - A o
  have hb (x : E) (hx : ‖x‖ = 1) (f) :
      ev x (t f) = B ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩ f := by
    simpa only [B, sub_apply, hA, markedAverage] using
      ht f ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
  let L : C(↥(sphere (0 : E) 1), ℝ) →ₗ[ℝ] Q := {
    toFun := t
    map_add' := by
      intro f g
      apply he
      intro x hx
      rw [map_add, hb x hx, hb x hx, hb x hx, map_add]
    map_smul' := by
      intro c f
      apply he
      intro x hx
      rw [map_smul, hb x hx, hb x hx, map_smul, RingHom.id_apply] }
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := L) ?_, ht⟩
  intro u f q hu hq
  apply he
  intro x hx
  let z : ↥(sphere (0 : E) 1) := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
  have hlim := ((ev x).continuous.tendsto q).comp hq
  have hlim' := ((B z).continuous.tendsto f).comp hu
  have heq : ev x ∘ (L ∘ u) = B z ∘ u := funext fun i => hb x hx (u i)
  rw [heq] at hlim
  exact (tendsto_nhds_unique hlim hlim').trans (hb x hx f).symm

end FourDimensions.Internal
end
end
