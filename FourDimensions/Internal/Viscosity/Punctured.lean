module

public import FourDimensions.Statements.Viscosity
public import FourDimensions.Internal.Viscosity.Comparison
public import FourDimensions.Internal.Viscosity.Contact

/-! # The viscosity equation at an isolated puncture

As in §5, a quartic penalty and a small linear tilt move an upper
contact off the origin. Strict negativity of the operator on the
penalized Hessian would persist throughout a sufficiently small ball,
contradicting the classical comparison at the new contact point.
The lower contact follows by changing the signs of both the solution
and the operator.
-/

public section
noncomputable section
set_option autoImplicit false
open Filter Metric Topology Set

namespace FourDimensions.Internal

private lemma upper_test {F : Sym → ℝ} {u : Rn 4 → ℝ} (hF : Continuous F)
    (he : elliptic F) (hu : Differentiable ℝ u)
    (hs : ∀ x : Rn 4, x ≠ 0 → ContDiffAt ℝ 2 u x)
    (hp : ∀ x : Rn 4, x ≠ 0 → F (hessMatrix u x) = 0)
    {x : Rn 4} {φ : Rn 4 → ℝ} (hφ : ContDiffAt ℝ 2 φ x) (ht : φ x = u x)
    (hub : ∀ᶠ y in 𝓝 x, u y ≤ φ y) : 0 ≤ F (hessMatrix φ x) := by
  by_cases hx : x = 0
  · subst x
    by_contra! hn
    let ψ := φ + quartic
    have hψ : ContDiffAt ℝ 2 ψ 0 := hφ.add quartic_C2.contDiffAt
    have hψ0 : F (hessMatrix ψ 0) < 0 := by
      unfold ψ
      rw [hessMatrix_add hφ quartic_C2.contDiffAt, quartic_hess_zero, add_zero]
      exact hn
    have hcont : ContinuousAt (hessMatrix ψ) 0 :=
      (hessMatrix_smooth (n := 0) (by simpa only [zero_add] using hψ)).continuousAt
    have hneg : ∀ᶠ y in 𝓝 (0 : Rn 4), F (hessMatrix ψ y) < 0 :=
      (hF.continuousAt.comp hcont).eventually (gt_mem_nhds hψ0)
    have hnear := (hψ.eventually (by simp)).and (hub.and hneg)
    obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnear
    let w := ψ - u
    have hc : ContinuousOn w (closedBall 0 r) := by
      intro y hy
      exact ((hball hy).1.continuousAt.sub (hu y).continuousAt).continuousWithinAt
    have hd : DifferentiableAt ℝ w 0 := (hψ.differentiableAt (by simp)).sub (hu 0)
    have hw : ∀ y ∈ closedBall (0 : Rn 4) r, w 0 + ‖y‖ ^ 4 ≤ w y := by
      intro y hy
      have hy' : u y ≤ φ y := (hball hy).2.1
      have h0 : w 0 = 0 := by simp [w, ψ, quartic, ht]
      rw [h0, zero_add]
      change ‖y‖ ^ 4 ≤ φ y + ‖y‖ ^ 4 - u y
      exact le_sub_iff_add_le'.mpr (add_le_add_left hy' _)
    obtain ⟨y, hy, hy0, l, hm⟩ := tilt_contact hr hc hd hw
    have hm' : IsLocalMin (ψ + ⇑l - u) y := by
      rw [add_sub_right_comm]
      exact hm
    have hψy : ContDiffAt ℝ 2 ψ y := (hball hy).1
    have hc' := elliptic_contact he (show ContDiffAt ℝ 2 (ψ + ⇑l) y from
      hψy.add l.contDiff.contDiffAt) (hs y hy0) hm'
    rw [hp y hy0, hessMatrix_add_linear hψy l] at hc'
    exact (not_lt.mpr hc') (hball hy).2.2
  · have hm : IsLocalMin (φ - u) x := by
      filter_upwards [hub] with y hy
      rw [Pi.sub_apply, ht, sub_self, Pi.sub_apply]
      exact sub_nonneg.mpr hy
    exact (hp x hx) ▸ elliptic_contact he hφ (hs x hx) hm

private lemma elliptic_reflection {F : Sym → ℝ} (he : elliptic F) :
    elliptic (fun M => -F (-M)) := by
  obtain ⟨l, L, hl, hL, h⟩ := he
  refine ⟨l, L, hl, hL, ?_⟩
  intro M N hN
  have hb := h (-(M + N)) N hN
  rw [show -(M + N) + N = -M by abel] at hb
  rw [neg_sub_neg]
  exact hb

/-- A differentiable function solving a continuous elliptic equation
classically off the origin solves it everywhere in the viscosity sense. -/
theorem viscosity_of_punctured {F : Sym → ℝ} {u : Rn 4 → ℝ}
    (hF : Continuous F) (he : elliptic F) (hu : Differentiable ℝ u)
    (hs : ∀ x : Rn 4, x ≠ 0 → ContDiffAt ℝ 2 u x)
    (hp : ∀ x : Rn 4, x ≠ 0 → ∃ M : Sym, has_hessian u x M ∧ F M = 0) :
    viscosity F u := by
  have hp' : ∀ x : Rn 4, x ≠ 0 → F (hessMatrix u x) = 0 := by
    intro x hx
    obtain ⟨M, hM, heq⟩ := hp x hx
    rw [hessMatrix_eq_of_has_hessian hM, heq]
  refine ⟨hu.continuous, ?_⟩
  intro x φ hφ ht
  refine ⟨hessMatrix φ x, hessMatrix_spec hφ, upper_test hF he hu hs hp' hφ ht, ?_⟩
  intro hlo
  have hφ' : ContDiffAt ℝ 2 (-φ) x := hφ.neg
  have ht' : (-φ) x = (-u) x := congrArg Neg.neg ht
  have hub : ∀ᶠ y in 𝓝 x, (-u) y ≤ (-φ) y := hlo.mono fun _ hy => neg_le_neg hy
  have hp'' : ∀ y : Rn 4, y ≠ 0 → -F (-hessMatrix (-u) y) = 0 := by
    intro y hy
    rw [hessMatrix_neg, neg_neg, hp' y hy, neg_zero]
  have h := upper_test (F := fun M => -F (-M)) (u := -u)
    (hF.comp continuous_neg).neg (elliptic_reflection he) hu.neg (fun y hy => (hs y hy).neg)
    hp'' hφ' ht' hub
  simpa only [hessMatrix_neg, neg_neg, neg_nonneg] using h

end FourDimensions.Internal

end
end
