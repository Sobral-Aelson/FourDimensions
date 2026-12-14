module

public import FourDimensions.Internal.Estimate.BaseLimit
public import FourDimensions.Internal.Estimate.Blowup
public import FourDimensions.Internal.Estimate.ModelLimit
public import FourDimensions.Internal.Estimate.Rotation

/-! # Two-scale compactness for the cone Hessian estimate -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

/-- Compactness of the chosen unit representatives with a fixed common filter. -/
theorem sphere_limit (U : Ultrafilter ℕ) (x : ℕ → Sphere) :
    ∃ X : Sphere, Tendsto (fun i => (x i).val) (U : Filter ℕ) (𝓝 X.val) := by
  have h : ∀ᶠ i in (U : Filter ℕ), (x i).val ∈ Metric.sphere (0 : Rn 4) 1 :=
    Eventually.of_forall fun i => by simp [(x i).property]
  obtain ⟨X, hX, hx⟩ := compact_limit U (isCompact_sphere _ _) h
  exact ⟨⟨X, by simpa [Metric.mem_sphere] using hX⟩, hx⟩

private lemma affine_limit (T : Rn 4 ≃ₗᵢ[ℝ] Rn 4) {l : Filter ℕ} {x : ℕ → Sphere} {X : Sphere}
    (hx : Tendsto (fun n => (x n).val) l (𝓝 X.val)) (h : eta (T X.val) = 0) :
    Tendsto (fun n => ‖wCoord (T (x n).val)‖) l (𝓝 0) ∧
    ∀ᶠ n in l, xi (T (x n).val) ≠ 0 ∧ ‖wCoord (T (x n).val)‖ ≤ 1 := by
  have ht := (T.continuous.tendsto _).comp hx
  have hn : xi (T X.val) ≠ 0 := by
    intro he
    have hh := pair_norm_sq (T X.val)
    rw [he, h, norm_zero, T.norm_map, X.property] at hh
    norm_num at hh
  have pr (i : Fin 4) : Continuous (fun y : Rn 4 => y i) :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i (𝕜 := ℝ)).continuous
  have hξ : Continuous xi :=
    Complex.equivRealProdCLM.symm.continuous.comp ((pr 0).prodMk (pr 1))
  have hη : Continuous eta :=
    Complex.equivRealProdCLM.symm.continuous.comp ((pr 2).prodMk (pr 3))
  have hx' := (hξ.tendsto _).comp ht
  have hw : Tendsto (fun n => ‖wCoord (T (x n).val)‖) l (𝓝 0) := by
    simpa [wCoord, Function.comp_def, h] using (((hη.tendsto _).comp ht).div hx' hn).norm
  exact ⟨hw, (hx'.eventually (eventually_ne_nhds hn)).and
    (hw.eventually (ge_mem_nhds zero_lt_one))⟩

private lemma second_limit (U : Ultrafilter ℕ) (a : ℕ → Param) (ε : ℕ → ℝ)
    (x y : ℕ → Sphere) (ha : Tendsto (fun n => (a n).val) (U : Filter ℕ) (𝓝 0))
    (he : Tendsto ε (U : Filter ℕ) (𝓝 0)) (X Y : Sphere)
    (hx : Tendsto (fun n => (x n).val) (U : Filter ℕ) (𝓝 X.val))
    (hy : Tendsto (fun n => (y n).val) (U : Filter ℕ) (𝓝 Y.val))
    (hex : same_exception X Y)
    (hs : ∀ i, 0 < ε i ∧ 0 < projectiveDist (x i) (y i) ∧
      ‖(x i).val - (y i).val‖ ≤ ‖(x i).val + (y i).val‖ ∧
      ∀ v ∈ cone, diagH (logProfile (a i)) (x i).val v - diagH (logProfile (a i)) (y i).val v ≤
        ε i * (a i).val ^ (3 / 2 : ℝ) * projectiveDist (x i) (y i) * ‖v‖ ^ 2) :
    False := by
  obtain ⟨T, hX, hY, hB, hrot⟩ := exception_rotation X Y hex
  obtain ⟨hw, hw'⟩ := affine_limit T hx hX
  obtain ⟨hw₂, hw₂'⟩ := affine_limit T hy hY
  let _inst (i : ℕ) : Nonempty (Scale (a i)) :=
    ⟨⟨1,Real.sqrt_le_one.mpr (a i).property.2.le,le_rfl⟩⟩
  have hpair (i : ℕ)
      (hi : (xi (T (x i).val) ≠ 0 ∧ ‖wCoord (T (x i).val)‖ ≤ 1) ∧
        (xi (T (y i).val) ≠ 0 ∧ ‖wCoord (T (y i).val)‖ ≤ 1)) :=
    blowup_pair T hB (a i) (hrot (a i)) (x i) (y i) (hs i).2.1 hi.1.1 hi.2.1
      hi.1.2 hi.2.2 (ε i) (hs i).1 (hs i).2.2.2
  choose! ρ p q hh using hpair
  have hall := (hw'.and hw₂').mono hh
  have hr : Tendsto (fun i => (ρ i).val) (U : Filter ℕ) (𝓝 0) := by
    apply Tendsto.congr' (hall.mono fun i hi => hi.1.symm)
    simpa using ha.sqrt.max (hw.max hw₂)
  exact model_contradiction U a ρ p q ε ha hr he (hall.mono fun _ hi => hi.2)

/-- No sequence of oriented failures can survive both compactness arguments. -/
theorem no_bad_sequence (a : ℕ → Param) (ε : ℕ → ℝ) (x y : ℕ → Sphere)
    (ha : Tendsto (fun n => (a n).val) atTop (𝓝 0)) (he : Tendsto ε atTop (𝓝 0))
    (hs : ∀ i, 0 < ε i ∧ 0 < projectiveDist (x i) (y i) ∧
      ‖(x i).val - (y i).val‖ ≤ ‖(x i).val + (y i).val‖ ∧
      ∀ v ∈ cone, diagH (logProfile (a i)) (x i).val v - diagH (logProfile (a i)) (y i).val v ≤
        ε i * (a i).val ^ (3 / 2 : ℝ) * projectiveDist (x i) (y i) * ‖v‖ ^ 2) :
    False := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨X, hx⟩ := sphere_limit U x
  obtain ⟨Y, hy⟩ := sphere_limit U y
  have hne (i : ℕ) : (x i).val ≠ (y i).val := by
    intro h
    have hp := (lt_min_iff.mp (hs i).2.1).1
    rw [h, sub_self, norm_zero] at hp
    exact lt_irrefl _ hp
  have hsmall : Tendsto (fun i => ε i * (a i).val ^ (3 / 2 : ℝ))
      (U : Filter ℕ) (𝓝 0) := by
    simpa using (he.mul (ha.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 3/2)))).mono_left hu
  apply second_limit U a ε x y (ha.mono_left hu) (he.mono_left hu) X Y hx hy _ hs
  apply base_limit_exception U a x y _ ha hu hsmall X Y hx hy hne (fun i => (hs i).2.2.1)
  intro i v hv
  have h := (hs i).2.2.2 v hv
  rw [projectiveDist, min_eq_left (hs i).2.2.1, mul_right_comm] at h
  exact h

end FourDimensions.Internal
end
end

