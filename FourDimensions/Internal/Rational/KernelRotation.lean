module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import FourDimensions.Internal.Rational.KernelMoment

/-! # Rotation invariance of the surface kernel in Proposition 6.1

Surface measure is induced by the volume of truncated cones. Orthogonal
transformations preserve these volumes and the inner product. Reflections
then identify the normalization and the first moment at any two centers.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped Pointwise RealInnerProductSpace
namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear isometry induces a homeomorphism of the unit sphere. -/
def sphereTransform (T : E ≃ₗᵢ[ℝ] E) :
    ↥(sphere (0 : E) 1) ≃ₜ ↥(sphere (0 : E) 1) :=
  T.toHomeomorph.subtype (p := fun v => v ∈ sphere (0 : E) 1)
    (q := fun v => v ∈ sphere (0 : E) 1)
    (fun x => by
      change x ∈ sphere (0 : E) 1 ↔ T x ∈ sphere (0 : E) 1
      simp)

/-- Simultaneous rotation preserves the unnormalized kernel. -/
theorem sphereKernel_rotate (T : E ≃ₗᵢ[ℝ] E) (n : ℕ) (x y : ↥(sphere (0 : E) 1)) :
    sphereKernel n (sphereTransform T x) (sphereTransform T y) = sphereKernel n x y := by
  change ((1 + ⟪T x.val, T y.val⟫) / 2) ^ n = _
  rw [T.inner_map_map]
  rfl

private lemma cone_preimage (T : E ≃ₗᵢ[ℝ] E) (s : Set ↥(sphere (0 : E) 1)) :
    Ioo (0 : ℝ) 1 • Set.image Subtype.val (sphereTransform T ⁻¹' s) =
      T ⁻¹' (Ioo (0 : ℝ) 1 • Set.image Subtype.val s) := by
  ext x
  rw [mem_preimage, Set.mem_smul, Set.mem_smul]
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨sphereTransform T y, hy, rfl⟩, (map_smul T r y.val).symm⟩
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, he⟩
    refine ⟨r, hr, _, ⟨(sphereTransform T).symm y, ?_, rfl⟩, ?_⟩
    · rwa [mem_preimage, Homeomorph.apply_symm_apply]
    · change r • T.symm y.val = x
      rw [← map_smul, he, T.symm_apply_apply]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Full-support finite surface measure is invariant under every orthogonal map. -/
theorem sphere_measurePreserving (T : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereTransform T) (volume : Measure E).toSphere
      (volume : Measure E).toSphere := by
  have hm := (sphereTransform T).continuous.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs,
    cone_preimage, T.measurePreserving.measure_preimage_emb T.toHomeomorph.measurableEmbedding]

/-- Integrals on the sphere are invariant under a change of orthogonal coordinates. -/
theorem sphere_integral_rotate (T : E ≃ₗᵢ[ℝ] E) (f : ↥(sphere (0 : E) 1) → ℝ) :
    (∫ y, f (sphereTransform T y) ∂(volume : Measure E).toSphere) =
      ∫ y, f y ∂(volume : Measure E).toSphere :=
  (sphere_measurePreserving T).integral_comp (sphereTransform T).measurableEmbedding f

/-- The normalization at a rotated center is unchanged. -/
theorem kernelMass_rotate (T : E ≃ₗᵢ[ℝ] E) (n : ℕ) (x : ↥(sphere (0 : E) 1)) :
    kernelMass (volume : Measure E).toSphere n (sphereTransform T x) =
      kernelMass (volume : Measure E).toSphere n x := by
  rw [kernelMass, ← sphere_integral_rotate T]
  simp only [sphereKernel_rotate, kernelMass]

/-- A common normalization works at every center, including on the zero-sphere. -/
theorem kernelMass_constant (n : ℕ) (x y : ↥(sphere (0 : E) 1)) :
    kernelMass (volume : Measure E).toSphere n x = kernelMass (volume : Measure E).toSphere n y := by
  let T := (ℝ ∙ (x.val - y.val))ᗮ.reflection
  have he : sphereTransform T x = y := Subtype.ext (Submodule.reflection_sub (v := x.val) (w := y.val) (by simp))
  exact ((kernelMass_rotate T n x).symm.trans (congrArg _ he))

/-- The normalized first moment equals the same value at every center. -/
theorem kernelMoment_constant (n : ℕ) (x y : ↥(sphere (0 : E) 1)) :
    kernelMoment (volume : Measure E).toSphere n x =
      kernelMoment (volume : Measure E).toSphere n y := by
  let T := (ℝ ∙ (x.val - y.val))ᗮ.reflection
  have he : sphereTransform T x = y := Subtype.ext (Submodule.reflection_sub (v := x.val) (w := y.val) (by simp))
  have hd (z : ↥(sphere (0 : E) 1)) :
      dist (sphereTransform T x) (sphereTransform T z) = dist x z := T.dist_map x.val z.val
  rw [← he, kernelMoment, kernelMoment, kernelMass_rotate]
  conv_rhs => rw [← sphere_integral_rotate T]
  simp only [sphereKernel_rotate, hd]

/-- For surface measure the uniform coefficient is the exact moment in the paper. -/
theorem kernelDelta_eq_moment (n : ℕ) (x : ↥(sphere (0 : E) 1)) :
    kernelDelta (volume : Measure E).toSphere n =
      kernelMoment (volume : Measure E).toSphere n x := by
  apply le_antisymm _ (kernelMoment_le _ _ _)
  apply Real.sSup_le _ (kernelMoment_bounds _ _ _).1
  rintro _ ⟨y, rfl⟩
  exact (kernelMoment_constant n y x).le

/-- The averaging operators commute with orthogonal changes of variables. -/
theorem sphereAverage_rotate (T : E ≃ₗᵢ[ℝ] E) (n : ℕ) (f : ↥(sphere (0 : E) 1) → ℝ)
    (x : ↥(sphere (0 : E) 1)) :
    sphereAverage (volume : Measure E).toSphere n f (sphereTransform T x) =
      sphereAverage (volume : Measure E).toSphere n (f ∘ sphereTransform T) x := by
  rw [sphereAverage, ← sphere_integral_rotate T, kernelMass_rotate]
  simp only [sphereKernel_rotate, sphereAverage, Function.comp_apply]

end FourDimensions.Internal
end
end
