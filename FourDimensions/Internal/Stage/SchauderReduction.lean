module

public import FourDimensions.Internal.Stage.Background
import FourDimensions.Internal.Stage.RescaledPath
import FourDimensions.Internal.Stage.JetInterpolation
import FourDimensions.Internal.Stage.LinearizedZeroth

/-! # Reduction of the Schauder path to one shifted solvability result

Subtract the zeroth-order coefficient of the given linearization. A positive
shift of the resulting operator is injective by the maximum principle.
Surjectivity for a single shift would give the entire reference path.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

universe u

variable {n : ℕ} {X : Type u} [MetricSpace X] [CompactSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
  {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {u : U → Field2 n X} {i : U →L[ℝ] HolderSpace α X ℝ}

attribute [local instance] Metric.Sigma.metricSpace arrayModule holderModule

omit [CompactSpace X] in
/-- The value coordinates determine both derivative coordinates, even
for an abstract isometric realization of the graph. -/
theorem JetDomain.eq_zero (hu : JetDomain u i) {v : U}
    (hv : ∀ x, (u v).val x = 0) : v = 0 := by
  obtain ⟨hi,S,_,hs,e,he⟩ := hu
  have h : u v = u 0 := by
    apply Subtype.ext
    funext x
    rw [hv, ← hi, map_zero, map_zero]
  have hz := he v
  rw [h] at hz
  have h0 := he 0
  apply e.injective
  apply Subtype.ext
  apply Prod.ext
  · exact holderEval_ext fun x => (hz.1 x).trans (h0.1 x).symm
  · apply holderEval_ext
    rintro ⟨t,y⟩
    exact (hz.2 t y).trans (h0.2 t y).symm

/-- A strictly positive shift is injective for every reference operator
with the two extremum signs, including on the empty manifold. -/
theorem JetDomain.shift_injective (hu : JetDomain u i) (B : U →L[ℝ] HolderSpace α X ℝ)
    (hB : ∀ v x, (IsLocalMax (u v).val x → holderEval α ℝ x (B v) ≤ 0) ∧
      (IsLocalMin (u v).val x → 0 ≤ holderEval α ℝ x (B v)))
    {κ : ℝ} (hk : 0 < κ) : Function.Injective (B - κ • i) := by
  have hker (v : U) (hv : (B - κ • i) v = 0) : v = 0 := by
    have he (x : X) : holderEval α ℝ x (B v) - κ * (u v).val x = 0 := by
      have h := congrArg (holderEval α ℝ x) hv
      simpa only [sub_apply, smul_apply, map_sub, map_smul, smul_eq_mul, hu.1, map_zero] using h
    have hex (x : X) :
        (IsLocalMax (u v).val x → holderEval α ℝ x (B v) ≤ (u v).val x * 0) ∧
        (IsLocalMin (u v).val x → (u v).val x * 0 ≤ holderEval α ℝ x (B v)) := by
      rw [mul_zero]
      exact hB v x
    apply hu.eq_zero
    intro x
    have h := compact_max_estimate (u v) (fun y => holderEval α ℝ y (B v)) (fun _ => 0)
      hex hk (μ := κ) (K := 0) (fun _ => (zero_add κ).le)
      (fun y => by rw [he y,abs_zero]) x
    exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right h hk)
  intro v w hvw
  exact sub_eq_zero.mp (hker (v-w) (by rw [map_sub,hvw,sub_self]))

/-- Solvability proved by `shifted_solvability`. A single positive κ,
chosen before the arbitrary right-hand side, suffices. The field equation
uses the actual jet domain and the original α. -/
def ShiftedSolvability (n : ℕ) (X : Type u) [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] : Prop :=
  ∀ {α : Ioo (0 : ℝ) 1} {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (u : U → Field2 n X) (i : U →L[ℝ] HolderSpace α X ℝ), JetDomain u i →
  ∀ (F : Sym → ℝ) (H : Field2 n X → X → Sym) (h : Field2 n X),
    ContDiff ℝ ∞ F → ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ (H h) → ellipticCharts F H h →
    ∃ κ : ℝ, 0 < κ ∧ ∀ w : HolderSpace α X ℝ, ∃ v : U, ∀ x,
      linearized F H h (u v) x -
        (u v).val x * linearized F H h (fieldConst n X 1) x - κ * (u v).val x =
      holderEval α ℝ x w

/-- Surjectivity, without any norm estimate on solutions, suffices for
the Schauder path. The shifted coefficient is chosen
independently of the requested positive shift μ. -/
theorem schauder_path_of_solvability (hm : chart_metric (n := n) (X := X))
    (hs : ShiftedSolvability n X) : SchauderPath n X := by
  intro α U _ _ u i hu F H h hf hh hc L hL μ hμ
  have hcomplete : CompleteSpace U := by
    obtain ⟨_,_,_,_,e,_⟩ := hu
    exact e.toIsometryEquiv.completeSpace_iff.mpr inferInstance
  obtain ⟨κ,hk,hsolve⟩ := hs u i hu F H h hf hh hc
  obtain ⟨M,hM⟩ := exists_zeroth_multiplier hu L hL
  let B := L - M.comp i
  have hB (v : U) (x : X) : holderEval α ℝ x (B v) =
      linearized F H h (u v) x - (u v).val x * linearized F H h (fieldConst n X 1) x := by
    rw [show B v = L v - M (i v) from rfl, map_sub, hL, hM, hu.1]
  have hsign (v : U) (x : X) :
      (IsLocalMax (u v).val x → holderEval α ℝ x (B v) ≤ 0) ∧
      (IsLocalMin (u v).val x → 0 ≤ holderEval α ℝ x (B v)) := by
    rw [hB, sub_nonpos, sub_nonneg]
    exact linearized_extrema hc _ _
  have hsurj : Function.Surjective (B - κ • i) := by
    intro w
    obtain ⟨v,hv⟩ := hsolve w
    refine ⟨v,holderEval_ext (fun x => ?_)⟩
    rw [sub_apply, smul_apply, map_sub, map_smul, smul_eq_mul, hB, hu.1]
    exact hv x
  have hA : (B - κ • i).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective (B - κ • i)
      (LinearMap.ker_eq_bot.mpr (hu.shift_injective B hsign hk))
      (LinearMap.range_eq_top.mpr hsurj),rfl⟩
  obtain ⟨hstart,C,hC,hest⟩ := path_of_one_inverse i L M (fun v => fieldSup (u v))
    (fun _ => norm_nonneg _) (fun _ hη => hu.interpolate hm hη) hk hμ hA
  refine ⟨(μ / κ) • B,C,hC,?_,hstart,hest⟩
  intro v x
  rw [smul_apply, map_smul, smul_eq_mul]
  exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos (div_pos hμ hk).le ((hsign v x).1 h),
    fun h => mul_nonneg (div_pos hμ hk).le ((hsign v x).2 h)⟩

end FourDimensions.Internal
end
end
