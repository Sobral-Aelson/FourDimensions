module

public import FourDimensions.Internal.Power.Expansion
public import FourDimensions.Internal.Power.Division
public import FourDimensions.Internal.Log.Operator

/-! # Normalized data for the power family -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

/-- The normalized coefficient of the pole, written without division by δ. -/
def powerScale (a : Param) (ℓ : Sym →L[ℝ] ℝ) (p : ℝ × Rn 4) :=
  1 + p.1 * ℓ (powerK a p)

/-- Normalized projection after killing the quadratic translation. -/
def powerX (a : Param) (ℓ : Sym →L[ℝ] ℝ) (p : ℝ × Rn 4) : ↥(normalSpace Bspace) :=
  (powerScale a ℓ p)⁻¹ • project Bspace (powerK a p)

/-- Error of the old interpolation formula on the new image. -/
def powerError (a : Param) (ℓ : Sym →L[ℝ] ℝ) (g : ↥(normalSpace Bspace) → ℝ)
    (p : ℝ × Rn 4) : ℝ :=
  -(tr (powerK a p) / (4 * powerScale a ℓ p)) - g (powerX a ℓ p)

variable (a : Param) (ℓ : Sym →L[ℝ] ℝ)

private theorem powerScale_smooth {p : ℝ × Rn 4} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (powerScale a ℓ) p :=
  contDiffAt_const.add (contDiffAt_fst.mul (ℓ.contDiff.comp_contDiffAt p (powerK_smooth a p hp)))

private theorem powerScale_zero (x : Rn 4) : powerScale a ℓ (0,x) = 1 := by
  simp [powerScale]

private theorem power_near (x : Sphere) :
    ∀ᶠ p in 𝓝 ((0:ℝ),x.val), p.2 ≠ 0 ∧ 1/2 < powerScale a ℓ p := by
  have hx : ((0:ℝ),x.val).2 ≠ 0 := (unitPoint x).property
  have hs : (1:ℝ)/2 < powerScale a ℓ (0,x.val) := by rw [powerScale_zero]; norm_num
  exact (continuousAt_snd.eventually (eventually_ne_nhds hx)).and
    ((powerScale_smooth a ℓ hx).continuousAt.eventually (lt_mem_nhds hs))

theorem power_scale_uniform :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ x : Sphere, 1/2 ≤ powerScale a ℓ (d,x.val) := by
  let U := {p | (1:ℝ)/2 < powerScale a ℓ p}
  have ht : ({0} : Set ℝ) ×ˢ Metric.sphere (0 : Rn 4) 1 ⊆ interior U := by
    rintro ⟨d,x⟩ ⟨hd,hx⟩
    obtain rfl : d = 0 := hd
    exact mem_interior_iff_mem_nhds.mpr ((power_near a ℓ ⟨x, by simpa using hx⟩).mono
      (fun _ hp => hp.2))
  obtain ⟨u,v,hu,_,hz,hv,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) isOpen_interior ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (hz (mem_singleton _)))] with d hd
  intro x
  have hp : (d,x.val) ∈ U := interior_subset (h ⟨hd,hv (by simpa using x.property)⟩)
  exact le_of_lt hp

private theorem powerX_smooth {p : ℝ × Rn 4} (hp : p.2 ≠ 0) (hs : 1/2 < powerScale a ℓ p) :
    ContDiffAt ℝ ∞ (powerX a ℓ) p := by
  have hπ : ContDiff ℝ ∞ (project Bspace) :=
    @ContinuousLinearMap.contDiff ℝ Sym ↥(normalSpace Bspace) _ inferInstance inferInstance
      inferInstance inferInstance ∞ (project Bspace)
  exact ((powerScale_smooth a ℓ hp).inv (lt_trans (by norm_num) hs).ne').smul
    (hπ.comp_contDiffAt p (powerK_smooth a p hp))

theorem powerX_near (x : Sphere) :
    ∀ᶠ p in 𝓝 ((0:ℝ),x.val), ContDiffAt ℝ ∞ (powerX a ℓ) p :=
  (power_near a ℓ x).mono (fun _ hp => powerX_smooth a ℓ hp.1 hp.2)

theorem powerX_zero (x : Sphere) : powerX a ℓ (0,x.val) = project Bspace (logImage a x) := by
  rw [powerX, powerScale_zero, inv_one, one_smul]
  simp only [powerK, powerRegular_zero, logImage]

variable (g : ↥(normalSpace Bspace) → ℝ)

theorem power_slope_near (hg : ContDiff ℝ ∞ g) (x : Sphere) :
    ∀ᶠ p in 𝓝 ((0:ℝ),x.val), ContDiffAt ℝ ∞ (parameterSlope (powerError a ℓ g)) p := by
  apply parameterSlope_smooth
  filter_upwards [power_near a ℓ x, powerX_near a ℓ x] with p hp hx
  have hn : 0 < powerScale a ℓ p := lt_trans (by norm_num) hp.2
  have ht := trCLM.contDiff.comp_contDiffAt p (powerK_smooth a p hp.1)
  exact (ht.div (contDiffAt_const.mul (powerScale_smooth a ℓ hp.1))
    (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) hn.ne')).neg.sub (hg.comp_contDiffAt p hx)

theorem power_data_even (d : ℝ) (hd : 0 < d) (x y : Sphere) (he : x.val = -y.val) :
    powerX a ℓ (d,x.val) = powerX a ℓ (d,y.val) ∧
    parameterSlope (powerError a ℓ g) (d,x.val) = parameterSlope (powerError a ℓ g) (d,y.val) := by
  simp only [parameterSlope, ite_eq_right hd.ne', powerError, powerX, powerScale,
    powerK_even a d x y he, powerK_even a 0 x y he, and_self]

theorem powerError_zero (hz : ∀ x : Sphere, tr (logImage a x) / 4 +
    g (project Bspace (logImage a x)) = 0) (x : Sphere) :
    powerError a ℓ g (0,x.val) = 0 := by
  rw [powerError, powerScale_zero, powerX_zero, mul_one]
  simp only [powerK, powerRegular_zero]
  exact sub_eq_zero.mpr (neg_eq_of_add_eq_zero_right (hz x))

end FourDimensions.Internal
end
end
