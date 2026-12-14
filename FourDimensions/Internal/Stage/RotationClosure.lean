module

public import FourDimensions.Internal.Stage.RotationArray
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Rotation derivatives in the completion

Along a skew orbit the values of a word and of its derivative converge
uniformly. The derivative identity therefore survives completion, so the
empty word determines every coordinate of a completed array.
-/

public section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

namespace RotationArray

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Each coordinate differentiates along the orbit to the corresponding longer word. -/
theorem ev_deriv (q : Space E) {l : List (E →L[ℝ] E)} (hl : l.length ≤ 2)
    (ha : admissibleWord l) {A : E →L[ℝ] E} (hA : ∀ z, ⟪z, A z⟫ = 0) (hN : ‖A‖ ≤ 1)
    {x : E} (hx : ‖x‖ = 1) :
    HasDerivAt (fun t => ev l (rotationFlow hA t x) q) (ev (A :: l) x q) 0 := by
  let S := {u : Space E | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ represented u f}
  have : NeBot (𝓝[S] q) := mem_closure_iff_nhdsWithin_neBot.mp (dense_smooth q)
  let z (t : ℝ) := rotationFlow hA t x
  have hz (t) : ‖z t‖ = 1 := ((rotationFlow hA t).norm_map x).trans hx
  have hl' : (A :: l).length ≤ 3 := Nat.succ_le_succ hl
  have ha' : admissibleWord (A :: l) := List.forall_mem_cons.mpr ⟨⟨hA, hN⟩, ha⟩
  let F (u : Space E) (t : ℝ) := ev l (z t) u
  let D (u : Space E) (t : ℝ) := ev (A :: l) (z t) u
  have hu : TendstoUniformly D (D q) (𝓝[S] q) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds q hε)] with u h
    intro t
    dsimp only [D]
    rw [dist_eq_norm, ← map_sub]
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at h
    exact (ev_bound hl' ha' (hz t) (q - u)).trans_lt h
  have hd : ∀ᶠ u in 𝓝[S] q, ∀ t, HasDerivAt (F u) (D u t) t := by
    filter_upwards [self_mem_nhdsWithin] with u h
    obtain ⟨f, hf, hr⟩ := h
    have he : F u = fun t => rotationWord l f (z t) :=
      funext fun t => hr l (by omega) ha _ (hz t)
    have hd := (rotationWord_contDiff (k := 3) (hf.of_le (by simp)) l
      (m := 1) (by omega)).differentiable (by simp)
    intro t
    rw [he, show D u t = rotationWord (A :: l) f (z t) from hr _ hl' ha' _ (hz t)]
    exact rotationFlow_deriv hA hd x t
  have hc (t : ℝ) : Tendsto (fun u => F u t) (𝓝[S] q) (𝓝 (F q t)) :=
    (ev l (z t)).continuous.continuousWithinAt
  have h := hasDerivAt_of_tendstoUniformly hu hd hc 0
  rw [show D q 0 = ev (A :: l) x q by simp only [D, z, rotationFlow_zero]] at h
  exact h

/-- Equality of values on the sphere forces equality of all mixed derivatives. -/
theorem ev_ext (q r : Space E) (he : ∀ x, ‖x‖ = 1 → ev [] x q = ev [] x r) : q = r := by
  have hw (l : List (E →L[ℝ] E)) (hl : l.length ≤ 3) (ha : admissibleWord l) :
      ∀ x, ‖x‖ = 1 → ev l x q = ev l x r := by
    induction l with
    | nil => exact he
    | cons A l ih =>
      rw [List.length_cons] at hl
      obtain ⟨⟨hA, hN⟩, ha'⟩ := List.forall_mem_cons.mp ha
      intro x hx
      have hd := ev_deriv q (l := l) (by omega) ha' hA hN hx
      have h : (fun t => ev l (rotationFlow hA t x) q) =
          fun t => ev l (rotationFlow hA t x) r :=
        funext fun t => ih (by omega) ha' _ (((rotationFlow hA t).norm_map x).trans hx)
      rw [h] at hd
      exact hd.unique (ev_deriv r (l := l) (by omega) ha' hA hN hx)
  apply Subtype.ext
  apply lp.ext
  funext i
  rcases i with ⟨l, hl, ha, x, hx⟩
  rw [← ev_apply hl ha hx, ← ev_apply hl ha hx]
  exact hw l hl ha x hx

end RotationArray

open RotationArray in
/-- Completion of smooth rotation arrays realizes the exact rotation model,
including the zero-dimensional case where the set of coordinates is empty. -/
theorem exists_rotation_model (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (Q : Type) (_ : NormedAddCommGroup Q) (_ : NormedSpace ℝ Q) (_ : CompleteSpace Q),
      Nonempty (RotationModel E Q) := by
  refine ⟨Space E, inferInstance, inferInstance, inferInstance,
    ⟨⟨ev, ev_ext, ?_, ?_, dense_smooth, ev_lip⟩⟩⟩
  · intro f hf
    obtain ⟨q, hq⟩ := exists_representative f hf
    exact ⟨q, hq [] (by simp) (by simp [admissibleWord])⟩
  · intro q f hf he C hc
    obtain ⟨r, hr⟩ := exists_representative f hf
    have eq : q = r := ev_ext q r fun x hx =>
      (he x hx).trans (hr [] (by simp) (by simp [admissibleWord]) x hx).symm
    rw [eq]
    exact norm_iff hr hc

end FourDimensions.Internal
end
