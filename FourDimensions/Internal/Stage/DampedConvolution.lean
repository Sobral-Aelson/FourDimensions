module

public import FourDimensions.Internal.Stage.GaussianConvolution

/-! # Exponentially damped Gaussian evolution -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {n j : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {t M : ℝ} {q : Rn n → V} {w : Rn n → ℝ}

variable {κ : ℝ}

def dampedConv (j : ℕ) (q : Rn n → V) (w : Rn n → ℝ) (κ : ℝ) (x : Rn n) (t : ℝ) :=
  (-Real.exp (-(κ*t))) • ((Real.sqrt t)⁻¹ ^ j • heatAverage q w x t)

theorem dampedConv_eq (j : ℕ) (q : Rn n → V) (w : Rn n → ℝ) (κ : ℝ) (x : Rn n) (ht : 0 < t) :
    dampedConv j q w κ x t = (-Real.exp (-(κ*t))) • heatConv j q w x t := by
  rw [heatConv_eq _ _ _ _ ht]
  rfl

theorem dampedConv_continuousOn (hq : HeatProfile q) (j : ℕ)
    (hw : Continuous w) (hb : ∀ x, ‖w x‖ ≤ M) (κ : ℝ) (x : Rn n) :
    ContinuousOn (dampedConv j q w κ x) (Ioi 0) := by
  apply ContinuousOn.congr _ (show EqOn _ (fun t => -Real.exp (-(κ*t)) • heatConv j q w x t)
    (Ioi 0) from fun t ht => dampedConv_eq _ _ _ _ _ ht)
  exact ContinuousOn.smul (by fun_prop) (heatConv_continuousOn hq j hw hb x)

theorem dampedConv_fderiv (j : ℕ) (hq : HeatProfile q) (hd : Differentiable ℝ q)
    (hdq : HeatProfile (fderiv ℝ q)) (hw : Continuous w)
    (hM : 0 ≤ M) (hb : ∀ x, ‖w x‖ ≤ M) (κ : ℝ) (x : Rn n) (ht : 0 < t) :
    HasFDerivAt (fun y => dampedConv j q w κ y t)
      (dampedConv (j+1) (fderiv ℝ q) w κ x t) x := by
  simp_rw [dampedConv_eq _ _ _ _ _ ht]
  exact (heatConv_fderiv j hq hd hdq hw hM hb x ht).const_smul _

theorem dampedConv_initial (w : Rn n → ℝ) (κ : ℝ) (x : Rn n) :
    dampedConv 0 gaussBase w κ x 0 = -w x := by
  simp [dampedConv,heatAverage_zero]

theorem dampedConv_initial_continuous (hw : Continuous w) (hb : ∀ x, ‖w x‖ ≤ M)
    (κ : ℝ) (x : Rn n) : Continuous (dampedConv 0 gaussBase w κ x) := by
  have h := heatAverage_continuous (gaussian_profiles n).1 hw hb x
  unfold dampedConv
  simp only [pow_zero, one_smul]
  exact (show Continuous (fun s : ℝ => -Real.exp (-(κ*s))) by fun_prop).smul h

theorem dampedConv_time (hw : Continuous w) (hM : 0 ≤ M)
    (hb : ∀ x, ‖w x‖ ≤ M) (κ : ℝ) (x : Rn n) (ht : 0 < t) :
    HasDerivAt (dampedConv 0 gaussBase w κ x)
      (laplaceTrace n (dampedConv 2 (fderiv ℝ (fderiv ℝ gaussBase)) w κ x t) -
        κ * dampedConv 0 gaussBase w κ x t) t := by
  have hd : HasDerivAt (fun s => -Real.exp (-(κ*s))) (κ * Real.exp (-(κ*t))) t := by
    convert (((hasDerivAt_id' t).const_mul κ).neg.exp).neg using 1
    simp only [Pi.neg_apply]
    ring
  rw [dampedConv_eq _ _ _ _ _ ht,dampedConv_eq _ _ _ _ _ ht,map_smul]
  have he : dampedConv 0 gaussBase w κ x =ᶠ[𝓝 t]
      (fun s => -Real.exp (-(κ*s)) * heatConv 0 gaussBase w x s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact dampedConv_eq _ _ _ _ _ hs
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd.mul (heatConv_gauss_deriv hw hM hb x ht) using 1
  simp only [smul_eq_mul]
  ring

end FourDimensions.Internal
end
end
