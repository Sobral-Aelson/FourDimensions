module

public import FourDimensions.Internal.Stage.ScaledJetBounds
public import FourDimensions.Internal.Stage.LaplaceMaximum
import FourDimensions.Internal.Stage.EllipticFrame
import FourDimensions.Internal.Rational.Linearization

/-! # A priori estimates from bounded solvability of the frozen equation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace FourDimensions.Internal

variable {n : ℕ} {α : Ioo (0 : ℝ) 1}
  {L : (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) →L[ℝ] ℝ}

/-- Two bounded classical solutions with the same shifted contraction
agree, even without any Hölder control on their Hessians. -/
theorem constant_shift_unique
    (hL : ∀ D : Rn n →L[ℝ] Rn n →L[ℝ] ℝ, (∀ a b, D a b = D b a) →
      (∀ v, D v v ≤ 0) → L D ≤ 0)
    {u v : Rn n → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    {B D κ : ℝ} (hb : ∀ x, ‖u x‖ ≤ B) (hd : ∀ x, ‖v x‖ ≤ D) (hk : 0 < κ)
    (hr : ∀ x, L (fderiv ℝ (fderiv ℝ u) x) - κ * u x =
      L (fderiv ℝ (fderiv ℝ v) x) - κ * v x) : u = v := by
  have hm (x : Rn n) : |u x - v x| ≤ B + D := by
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (hb x) (hd x))
  have he (x : Rn n) :
      |L (fderiv ℝ (fderiv ℝ (fun y => u y - v y)) x) - κ * (u x - v x)| ≤ 0 := by
    have h := (line_jet (y := x) hu.contDiffAt hv.contDiffAt (-1)).2
    rw [show u + (-1 : ℝ) • v = fun y => u y - v y by
      rw [neg_one_smul, ← sub_eq_add_neg]; rfl] at h
    rw [h, map_add, map_smul, smul_eq_mul, abs_nonpos_iff]
    linarith only [hr x]
  funext x
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right
    (constant_shift_bound L hL (hu.sub hv) hm hk he x) hk))

/-- A bounded classical field with Hölder residual inherits all five
estimates of the solution operator with exactly the same constant. -/
theorem FrozenSolvability.estimate (hs : FrozenSolvability α L)
    (hL : ∀ D : Rn n →L[ℝ] Rn n →L[ℝ] ℝ, (∀ a b, D a b = D b a) →
      (∀ v, D v v ≤ 0) → L D ≤ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ κ : ℝ, 1 ≤ κ → ∀ M : ℝ, 0 ≤ M →
    ∀ f : Rn n → ℝ, ContDiff ℝ 2 f → (∃ B, ∀ x, ‖f x‖ ≤ B) →
      let w := fun x => L (fderiv ℝ (fderiv ℝ f) x) - κ * f x
      (∀ x, ‖w x‖ ≤ M) → (∀ x y, ‖w x - w y‖ ≤ M * dist x y ^ α.val) →
      ScaledJetBounds α κ (K * M) f := by
  obtain ⟨K,hK,hsolve⟩ := hs
  refine ⟨K,hK,?_⟩
  rintro κ hk M hM f hf ⟨B,hB⟩ w hw hα
  have hcont : Continuous w :=
    (L.continuous.comp ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
      (by simp))).sub (continuous_const.mul hf.continuous)
  obtain ⟨g,hg,he,hb⟩ := hsolve κ hk M hM w hcont hw hα
  have heq : g = f := constant_shift_unique hL hg hf hb.1 hB (zero_lt_one.trans_le hk) he
  exact heq ▸ hb

/-- Contraction with a frozen coefficient array, as a bounded linear functional. -/
def frozenTrace (a : Fin n → Fin n → ℝ) :
    (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ i, ∑ j, a i j •
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (Rn n →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)))

theorem frozenTrace_apply (a : Fin n → Fin n → ℝ) (D : Rn n →L[ℝ] Rn n →L[ℝ] ℝ) :
    frozenTrace a D =
      ∑ i, ∑ j, a i j * D (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  unfold frozenTrace
  simp only [sum_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]

/-- The extremum sign follows from strict positivity of the principal
symbol, without imposing symmetry of the given array. -/
theorem frozenTrace_nonpos {a : Fin n → Fin n → ℝ}
    (ha : ∀ ζ : Rn n, ζ ≠ 0 → 0 < ∑ i, ∑ j, (ζ i * ζ j) * a i j)
    (D : Rn n →L[ℝ] Rn n →L[ℝ] ℝ) (hs : ∀ a b, D a b = D b a)
    (hd : ∀ v, D v v ≤ 0) : frozenTrace a D ≤ 0 := by
  obtain ⟨T,hT⟩ := elliptic_frame a ha
  rw [frozenTrace_apply,hT D hs]
  exact Finset.sum_nonpos (fun k _ => hd _)

/-- A single estimate applies to all shifts and all bounded classical
trial fields for this fixed elliptic principal symbol. -/
theorem frozen_estimate {a : Fin n → Fin n → ℝ}
    (ha : ∀ ζ : Rn n, ζ ≠ 0 → 0 < ∑ i, ∑ j, (ζ i * ζ j) * a i j)
    (hs : FrozenSolvability α (fun D => ∑ i, ∑ j,
      a i j * D (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ κ : ℝ, 1 ≤ κ → ∀ M : ℝ, 0 ≤ M →
    ∀ f : Rn n → ℝ, ContDiff ℝ 2 f → (∃ B, ∀ x, ‖f x‖ ≤ B) →
      let w := fun x => frozenTrace a (fderiv ℝ (fderiv ℝ f) x) - κ * f x
      (∀ x, ‖w x‖ ≤ M) → (∀ x y, ‖w x - w y‖ ≤ M * dist x y ^ α.val) →
      ScaledJetBounds α κ (K * M) f := by
  have h : FrozenSolvability α (frozenTrace a) := by
    rw [show ⇑(frozenTrace a) = _ from funext (frozenTrace_apply a)]
    exact hs
  exact h.estimate (frozenTrace_nonpos ha)

end FourDimensions.Internal
end
end
