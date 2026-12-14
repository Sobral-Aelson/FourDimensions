module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The positive polynomial kernel of Proposition 6.1

At a fixed radius a finite cover of a compact metric space supplies a
uniform lower bound on the masses of open balls. Applied on the unit
sphere, this gives a lower bound for the kernel normalization independent
of the center, even before imposing rotational invariance.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace
namespace FourDimensions.Internal

/-- Full support on a compact metric space gives a common positive lower
bound for open balls of each fixed positive radius. -/
theorem uniform_ball_mass {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {r : ℝ} (hr : 0 < r) :
    ∃ b : ℝ, 0 < b ∧ ∀ x : X, b ≤ μ.real (ball x r) := by
  classical
  have hs (s : Finset X) : ∃ b : ℝ, 0 < b ∧ ∀ x ∈ s, b ≤ μ.real (ball x (r / 2)) := by
    induction s using Finset.induction with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert x s _ ih =>
      obtain ⟨b, hb, h⟩ := ih
      have hx : 0 < μ.real (ball x (r / 2)) :=
        ENNReal.toReal_pos (measure_ball_pos μ x (half_pos hr)).ne' (measure_ne_top _ _)
      refine ⟨min b _, lt_min hb hx, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h y hy)
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x : X => ball x (r / 2))
    (fun x _ => ball_mem_nhds x (half_pos hr))
  obtain ⟨b, hb, h⟩ := hs t
  refine ⟨b, hb, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  apply (h y hy).trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  apply ball_subset_ball'
  rw [dist_comm]
  linarith only [mem_ball.mp hxy]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unnormalized degree-n kernel from §6. -/
def sphereKernel (n : ℕ) (x y : ↥(Metric.sphere (0 : E) 1)) : ℝ := ((1 + ⟪x.val, y.val⟫) / 2) ^ n

/-- The degree-one base of the kernel in chord distance coordinates. -/
theorem sphereKernel_base (x y : ↥(Metric.sphere (0 : E) 1)) :
    (1 + ⟪x.val, y.val⟫) / 2 = 1 - dist x y ^ 2 / 4 := by
  change _ = 1 - dist x.val y.val ^ 2 / 4
  rw [dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]
  ring

omit [InnerProductSpace ℝ E] in
/-- A chord on the unit sphere has length at most two. -/
theorem sphere_dist_le_two (x y : ↥(Metric.sphere (0 : E) 1)) : dist x y ≤ 2 := by
  change dist x.val y.val ≤ 2
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by norm_num)

/-- The kernel is nonnegative everywhere, including antipodal pairs. -/
theorem sphereKernel_nonneg (n : ℕ) (x y : ↥(Metric.sphere (0 : E) 1)) :
    0 ≤ sphereKernel n x y := by
  rw [sphereKernel, sphereKernel_base]
  apply pow_nonneg
  linarith only [pow_le_pow_left₀ dist_nonneg (sphere_dist_le_two x y) 2]

/-- The value on the diagonal is one at every degree. -/
theorem sphereKernel_self (n : ℕ) (x : ↥(Metric.sphere (0 : E) 1)) : sphereKernel n x x = 1 := by
  simp [sphereKernel]

/-- Continuity in the integration variable. -/
theorem sphereKernel_continuous (n : ℕ) (x : ↥(Metric.sphere (0 : E) 1)) :
    Continuous (sphereKernel n x) := by
  unfold sphereKernel
  fun_prop

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure ↥(Metric.sphere (0 : E) 1))

/-- The unnormalized mass at the given center. -/
def kernelMass (n : ℕ) (x : ↥(Metric.sphere (0 : E) 1)) : ℝ := ∫ y, sphereKernel n x y ∂μ

/-- The normalized first absolute moment in chord distance. -/
def kernelMoment (n : ℕ) (x : ↥(Metric.sphere (0 : E) 1)) : ℝ :=
  (∫ y, dist x y * sphereKernel n x y ∂μ) / kernelMass μ n x

/-- A common moment bound over all centers. -/
def kernelDelta (n : ℕ) : ℝ := sSup (range (kernelMoment μ n))

/-- Normalized polynomial averaging on the unit sphere. -/
def sphereAverage (n : ℕ) (f : ↥(Metric.sphere (0 : E) 1) → ℝ)
    (x : ↥(Metric.sphere (0 : E) 1)) : ℝ :=
  (∫ y, sphereKernel n x y * f y ∂μ) / kernelMass μ n x

/-- Subtract the value at the marked point to preserve vanishing there. -/
def markedAverage (n : ℕ) (o : ↥(Metric.sphere (0 : E) 1))
    (f : ↥(Metric.sphere (0 : E) 1) → ℝ) (x : ↥(Metric.sphere (0 : E) 1)) : ℝ :=
  sphereAverage μ n f x - sphereAverage μ n f o

variable [FiniteDimensional ℝ E] [IsFiniteMeasure μ]

/-- Continuous real integrands on the sphere are integrable for a finite measure. -/
theorem sphere_integrable {f : ↥(Metric.sphere (0 : E) 1) → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integrability of the spherical kernel. -/
theorem sphereKernel_integrable (n : ℕ) (x : ↥(Metric.sphere (0 : E) 1)) :
    Integrable (sphereKernel n x) μ :=
  sphere_integrable μ (sphereKernel_continuous n x)

variable [μ.IsOpenPosMeasure]

/-- Strict positivity of the mass makes normalization well defined. -/
theorem kernelMass_pos (n : ℕ) (x : ↥(Metric.sphere (0 : E) 1)) : 0 < kernelMass μ n x :=
  integral_pos_of_integrable_nonneg_nonzero (sphereKernel_continuous n x)
    (sphereKernel_integrable μ n x) (sphereKernel_nonneg n x) ((sphereKernel_self n x).trans_ne
      one_ne_zero)

/-- The mass dominates the inner-ball lower estimate uniformly in the center. -/
theorem kernelMass_lower {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (x : ↥(Metric.sphere (0 : E) 1)),
      b * (1 - r ^ 2 / 4) ^ n ≤ kernelMass μ n x := by
  obtain ⟨b, hb, h⟩ := uniform_ball_mass μ hr
  refine ⟨b, hb, fun n x => ?_⟩
  have hp : 0 ≤ 1 - r ^ 2 / 4 := by
    linarith only [pow_le_pow_left₀ hr.le hr' 2]
  have hlow (y : ↥(Metric.sphere (0 : E) 1)) (hy : y ∈ ball x r) :
      (1 - r ^ 2 / 4) ^ n ≤ sphereKernel n x y := by
    rw [sphereKernel, sphereKernel_base, dist_comm x y]
    apply pow_le_pow_left₀ hp
    linarith only [pow_le_pow_left₀ dist_nonneg (mem_ball.mp hy).le 2]
  have hi := sphereKernel_integrable μ n x
  calc
    _ ≤ μ.real (ball x r) * (1 - r ^ 2 / 4) ^ n :=
      mul_le_mul_of_nonneg_right (h x) (pow_nonneg hp n)
    _ ≤ ∫ y in ball x r, sphereKernel n x y ∂μ :=
      setIntegral_ge_of_const_le measurableSet_ball (measure_ne_top _ _) hlow hi.integrableOn
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall (sphereKernel_nonneg n x))

end FourDimensions.Internal
end
end
