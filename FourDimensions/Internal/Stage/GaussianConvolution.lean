module

public import FourDimensions.Internal.Stage.HeatEstimates
public import FourDimensions.Internal.Stage.GaussianBounds
public import FourDimensions.Internal.Stage.GaussianTime

/-! # Gaussian profile bounds for shifted potentials -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {n j : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {t M : ℝ} {q : Rn n → V} {w : Rn n → ℝ}

variable {α : Ioo (0 : ℝ) 1}

theorem heatConv_difference_gain (hq : HeatProfile q) (hd : Differentiable ℝ q)
    (hdq : HeatProfile (fderiv ℝ q)) (j : ℕ) (hw : Continuous w)
    (hM : 0 ≤ M) (hb : ∀ x, ‖w x‖ ≤ M) (hh : ∀ x y, ‖w x - w y‖ ≤ M * dist x y ^ α.val)
    (x y : Rn n) (ht : 0 < t) :
    ‖heatConv j q w x t - heatConv j q w y t‖ ≤
      heatMoment α (fderiv ℝ q) * M * dist x y * t ^ ((α.val - (j+1 : ℕ)) / 2) := by
  have hd' (z : Rn n) := heatConv_fderiv j hq hd hdq hw hM hb z ht
  have hb' (z : Rn n) := heatConv_gain hdq (j+1) hw hb hh z ht (heatConv_cancel j hq hd hdq z ht)
  rw [mul_right_comm _ (dist x y),dist_eq_norm]
  exact (convex_univ : Convex ℝ (univ : Set (Rn n))).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hd' z).hasFDerivWithinAt) (fun z _ => hb' z) (mem_univ y) (mem_univ x)

local instance thirdGroup (n : ℕ) : NormedAddCommGroup (Rn n →L[ℝ] Rn n →L[ℝ] Rn n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := Rn n) (F := Rn n →L[ℝ] Rn n →L[ℝ] ℝ)
    (σ₁₂ := RingHom.id ℝ)

theorem gaussian_profiles (n : ℕ) :
    HeatProfile (gaussBase (n := n)) ∧ HeatProfile (fderiv ℝ (gaussBase (n := n))) ∧
    HeatProfile (fderiv ℝ (fderiv ℝ (gaussBase (n := n)))) ∧
    HeatProfile (fderiv ℝ (fderiv ℝ (fderiv ℝ (gaussBase (n := n))))) := by
  obtain ⟨C,hC,h⟩ := gaussBase_bounds n
  have h₀ := gaussBase_smooth (n := n)
  have h₁ := h₀.fderiv_right (m := ∞) (by simp)
  have h₂ := h₁.fderiv_right (m := ∞) (by simp)
  have h₃ := h₂.fderiv_right (m := ∞) (by simp)
  exact ⟨⟨h₀.continuous,C,hC,fun z => (h z).1⟩,
    ⟨h₁.continuous,C,hC,fun z => (h z).2.1⟩,
    ⟨h₂.continuous,C,hC,fun z => (h z).2.2.1⟩,
    ⟨h₃.continuous,C,hC,fun z => (h z).2.2.2⟩⟩

theorem heatConv_gauss_deriv (hw : Continuous w) (hM : 0 ≤ M)
    (hb : ∀ x, ‖w x‖ ≤ M) (x : Rn n) (ht : 0 < t) :
    HasDerivAt (heatConv 0 gaussBase w x)
      (laplaceTrace n (heatConv 2 (fderiv ℝ (fderiv ℝ gaussBase)) w x t)) t := by
  obtain ⟨h₀,_,h₂,_⟩ := gaussian_profiles n
  have he (s : ℝ) (hs : 0 < s) (y : Rn n) :
      HasDerivAt (fun a => heatScale 0 gaussBase a y)
        (laplaceTrace n (heatScale 2 (fderiv ℝ (fderiv ℝ gaussBase)) s y)) s := by
    exact gaussKernel_hasDerivAt hs y
  exact heatConv_deriv (V := Rn n →L[ℝ] Rn n →L[ℝ] ℝ) (n := n) (q := fderiv ℝ (fderiv ℝ gaussBase))
    h₀ h₂ (laplaceTrace n) he hw hM hb x ht

theorem heatAverage_zero (w : Rn n → ℝ) (x : Rn n) :
    heatAverage gaussBase w x 0 = w x := by
  unfold heatAverage
  simp only [Real.sqrt_zero, zero_smul, sub_zero, integral_const_mul,gaussBase_integral,
    smul_eq_mul,mul_one]

end FourDimensions.Internal
end
end
