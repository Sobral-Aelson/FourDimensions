module

public import FourDimensions.Internal.Stage.HeatMajorant

/-! # Differentiating the heat convolution in time -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {n j : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {t M : ℝ} {q : Rn n → V} {w : Rn n → ℝ}

/-- At order zero the fixed-domain integral also makes sense at t = 0. -/
def heatAverage (q : Rn n → V) (w : Rn n → ℝ) (x : Rn n) (t : ℝ) :=
  ∫ z, w (x - Real.sqrt t • z) • q z

theorem heatAverage_continuous (hq : HeatProfile q)
    (hw : Continuous w) (hb : ∀ x, ‖w x‖ ≤ M) (x : Rn n) :
    Continuous (heatAverage q w x) := by
  have hc := hq.1
  refine continuous_of_dominated (F := fun t z => w (x - Real.sqrt t • z) • q z)
    (fun t => Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (hq.integrable.norm.const_mul M) (Eventually.of_forall (fun z => by fun_prop))
  intro t
  refine Eventually.of_forall (fun z => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

theorem heatConv_continuousOn (hq : HeatProfile q) (j : ℕ)
    (hw : Continuous w) (hb : ∀ x, ‖w x‖ ≤ M) (x : Rn n) :
    ContinuousOn (heatConv j q w x) (Ioi 0) := by
  have he : EqOn (heatConv j q w x)
      (fun t => (Real.sqrt t)⁻¹ ^ j • heatAverage q w x t) (Ioi 0) :=
    fun _ ht => heatConv_eq j q w x ht
  refine ContinuousOn.congr ?_ he
  intro s hs
  exact (((Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr hs).ne').pow j).smul
    (heatAverage_continuous hq hw hb x).continuousAt).continuousWithinAt

/-- A pointwise kernel identity implies the time equation after
convolution. The integrable bound is local in t and uniform in space
over the integration variable. -/
theorem heatConv_deriv [CompleteSpace V] {p : Rn n → ℝ} (hp : HeatProfile p)
    (hq : HeatProfile q) (L : V →L[ℝ] ℝ)
    (he : ∀ s : ℝ, 0 < s → ∀ z : Rn n, HasDerivAt (fun a => heatScale 0 p a z)
      (L (heatScale 2 q s z)) s)
    (hw : Continuous w) (hM : 0 ≤ M) (hb : ∀ x, ‖w x‖ ≤ M) (x : Rn n) (ht : 0 < t) :
    HasDerivAt (heatConv 0 p w x) (L (heatConv 2 q w x t)) t := by
  obtain ⟨D,hD,U,hU,T,hT,hT',h⟩ := hq.majorant 2 ht x hM
  have hi (s) (hs : 0 < s) := hp.convolution_integrable 0 hw hM hb x hs
  have hj := hq.convolution_integrable 2 hw hM hb x ht
  unfold heatConv
  rw [← L.integral_comp_comm hj]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => w y • heatScale 0 p s (x-y))
    (F' := fun s y => L (w y • heatScale 2 q s (x-y))) hT ?_ (hi t ht)
      (L.integrable_comp hj).aestronglyMeasurable ?_ (hD.const_mul ‖L‖) ?_).2
  · filter_upwards [hT] with s hs
    exact (hi s (hT' hs)).aestronglyMeasurable
  · refine Eventually.of_forall (fun y s hs => ?_)
    apply (L.le_opNorm _).trans
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hb y)
      (norm_nonneg _)).trans (h x (mem_of_mem_nhds hU) s hs y)) (norm_nonneg _)
  · refine Eventually.of_forall (fun y s hs => ?_)
    rw [map_smul]
    exact (he s (hT' hs) (x-y)).const_smul (w y)

end FourDimensions.Internal
end
end
